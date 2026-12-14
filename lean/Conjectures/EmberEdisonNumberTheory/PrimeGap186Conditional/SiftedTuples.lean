import Conjectures.EmberEdisonNumberTheory.PrimeGap186Conditional.CorrelationEstimates

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors.
Adapted from https://github.com/openai/PrimeGaps186/blob/61340d0b74163003b32756bb16e91d9209a5e330/PrimeGaps186.lean.
-/

private alias gap186AddLeAdd := add_le_add
private alias gap186AddPow := add_pow
private alias gap186IntegralComplexOfReal := integral_complex_ofReal
private alias gap186IntegralOneDivOfPos := integral_one_div_of_pos
private alias gap186MapNeZero := map_ne_zero
private alias gap186MulInvRev := mul_inv_rev
private alias gap186NeZeroOfDvdNeZero := ne_zero_of_dvd_ne_zero
private alias gap186NegApply := neg_apply
private alias gap186PermOfProdEqProd := perm_of_prod_eq_prod
private abbrev gap186Primorial := primorial
private alias gap186SumApply := sum_apply
private alias gap186TendstoRpowAtTop := tendsto_rpow_atTop
private alias gap186TsumSubtype := tsum_subtype

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

namespace PrimeGap186

open Classical in
theorem sourceTheta_pair_smooth_correlation_bounds
    (T A₀ A₁ E₀ E₁ Csrc ε : ℝ)
    (hT : 1 ≤ T) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r q₀ q₁ q₂ s₁ s₂ a b₁ b₂ : ℕ),
        Squarefree (r * q₀ * q₁ * q₂) →
        Squarefree (r * q₀ * s₁ * s₂) →
        Nat.Coprime a r → Nat.Coprime b₁ q₀ →
        ∀ (ℓ h₁ h₂ : ℤ),
        let P : ℕ := Nat.lcm (r * q₀ * q₁ * q₂) (r * q₀ * s₁ * s₂)
        ∀ (N t₀ : ℝ), (q₀ : ℝ) ≤ N → N ≤ (P : ℝ) ^ Csrc →
        ∀ (ψ : ℝ → ℂ), ContDiff ℝ 1 ψ →
        Function.support ψ ⊆ Set.Icc (-T) T →
        (∀ t : ℝ,
          ‖ψ t‖ ≤ A₀ * (Real.log (2 * (P : ℝ) * N)) ^ E₀ ∧
          ‖deriv ψ t‖ ≤ A₁ * (Real.log (2 * (P : ℝ) * N)) ^ E₁) →
        let Δ : ℤ := h₁ * (s₁ : ℤ) * (s₂ : ℤ) - h₂ * (q₁ : ℤ) * (q₂ : ℤ)
        let g : ℕ := Int.gcd (q₀ : ℤ) ℓ
        let D : ℕ := Int.gcd (r : ℤ) Δ
        let F : ℤ → ℂ := fun n =>
          ψ (((n : ℝ) - t₀) / N) * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
            (sourceTheta r q₀ 1 q₁ q₂ a b₁ b₂ ℓ n h₁ *
              star (sourceTheta r q₀ 1 s₁ s₂ a b₁ b₂ ℓ n h₂))
        let S : ℂ :=
          ∑ n ∈ Finset.Icc (⌈t₀ - T * N⌉ : ℤ) (⌊t₀ + T * N⌋ : ℤ), F n
        (∑' n : ℤ, F n) = S ∧
          ‖S‖ ≤ C * (P : ℝ) ^ ε * (g : ℝ) *
            (Real.sqrt ((P / q₀ : ℕ) : ℝ) +
              (N / (q₀ : ℝ)) * ((D : ℝ) / (r : ℝ))) ∧
          ∀ (Y : Set.Ici (1 : ℝ)),
            Nonempty (DenseDivisibilityWitness
              Y 1 (r * q₀ * q₁)) →
            Nonempty (DenseDivisibilityWitness
              Y 1 (r * q₀ * q₂)) →
            Nonempty (DenseDivisibilityWitness
              Y 1 (r * q₀ * s₁)) →
            Nonempty (DenseDivisibilityWitness
              Y 1 (r * q₀ * s₂)) →
            ‖S‖ ≤ C * (P : ℝ) ^ ε * (g : ℝ) *
              (Real.sqrt (N / (q₀ : ℝ)) * ((P : ℝ) * (Y : ℝ)) ^ (1 / 6 : ℝ) +
                (N / (q₀ : ℝ)) * ((D : ℝ) / (r : ℝ))) := by
  have hsquarefree_lcm {u v : ℕ} (hu : Squarefree u) (hv : Squarefree v) :
      Squarefree (Nat.lcm u v) := by
    apply Nat.squarefree_of_factorization_le_one (Nat.lcm_ne_zero hu.ne_zero hv.ne_zero)
    intro p
    rw [Nat.factorization_lcm hu.ne_zero hv.ne_zero, Finsupp.sup_apply]
    exact max_le (hu.natFactorization_le_one p) (hv.natFactorization_le_one p)
  have hunit_cast (d m : ℕ) (hd : d ∣ m) (n : ℤ)
      (hn : IsUnit (n : ZMod m)) : IsUnit (n : ZMod d) := by
    simpa only [map_intCast] using hn.map (ZMod.castHom hd (ZMod d))
  have hunit_lcm (d e : ℕ) (n : ℤ) :
      IsUnit (n : ZMod (Nat.lcm d e)) ↔
        IsUnit (n : ZMod d) ∧ IsUnit (n : ZMod e) := by
    constructor
    · intro hn
      exact ⟨hunit_cast d _ (Nat.dvd_lcm_left d e) n hn,
        hunit_cast e _ (Nat.dvd_lcm_right d e) n hn⟩
    · rintro ⟨hd, he⟩
      apply (ZMod.isUnit_intCast_iff_isCoprime _ _).mpr
      have hp := ((ZMod.isUnit_intCast_iff_isCoprime _ _).mp hd).mul_left
        ((ZMod.isUnit_intCast_iff_isCoprime _ _).mp he)
      apply hp.of_isCoprime_of_dvd_left
      exact_mod_cast Nat.lcm_dvd_mul d e
  have hchar_inflate (d m : ℕ) [NeZero d] [NeZero m]
      (hd : d ∣ m) (z : ZMod m) :
      ZMod.stdAddChar (ZMod.castHom hd (ZMod d) z) =
        ZMod.stdAddChar (((m / d : ℕ) : ZMod m) * z) := by
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective z
    rw [map_intCast, ← Int.cast_natCast (m / d), ← Int.cast_mul,
      ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    congr 1
    simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_div_charZero hd]
    field_simp [NeZero.ne (d : ℂ), NeZero.ne (m : ℂ)]
  have hphase_inflate (d m : ℕ) [NeZero d] [NeZero m]
      (hd : d ∣ m) (c : ZMod d) (n : ℤ) (hn : IsUnit (n : ZMod m)) :
      reciprocalUnitPhase d c (n : ZMod d) =
        ZMod.stdAddChar (((m / d : ℕ) : ZMod m) *
          (c.val : ZMod m) * (n : ZMod m)⁻¹) := by
    have hnd := hunit_cast d m hd n hn
    let π := ZMod.castHom hd (ZMod d)
    have hinv : π ((n : ZMod m)⁻¹) = (n : ZMod d)⁻¹ := by
      symm
      apply ZMod.inv_eq_of_mul_eq_one
      rw [← map_intCast π n, ← map_mul, ZMod.mul_inv_of_unit _ hn, map_one]
    have hc : π (c.val : ZMod m) = c := by
      simp only [map_natCast, ZMod.natCast_zmod_val]
    rw [reciprocalUnitPhase, ite_eq_left hnd]
    calc
      _ = ZMod.stdAddChar (π ((c.val : ZMod m) * (n : ZMod m)⁻¹)) := by
        rw [map_mul π, hc, hinv]
      _ = _ := by rw [hchar_inflate d m hd]; congr 1; ring
  have hphase_scale (q : ℕ) [NeZero q] (c x y : ZMod q) (hy : IsUnit y) :
      reciprocalUnitPhase q c (x * y) =
        reciprocalUnitPhase q (c * y⁻¹) x := by
    by_cases hx : IsUnit x
    · have hi : (x * y)⁻¹ = y⁻¹ * x⁻¹ := by
        apply ZMod.inv_eq_of_mul_eq_one
        calc
          x * y * (y⁻¹ * x⁻¹) = (x * x⁻¹) * (y * y⁻¹) := by ring
          _ = 1 := by rw [ZMod.mul_inv_of_unit _ hx, ZMod.mul_inv_of_unit _ hy, one_mul]
      simp only [reciprocalUnitPhase, ite_eq_left hx,
        ite_eq_left (hx.mul hy), hi, mul_assoc]
    · have hxy : ¬ IsUnit (x * y) := fun h => hx (IsUnit.mul_iff.mp h).1
      simp only [reciprocalUnitPhase, ite_eq_right hx, ite_eq_right hxy]
  have hphase_modulus (d e : ℕ) [NeZero d] [NeZero e] (hde : d = e)
      (b : ℕ) (h n : ℤ) (k : ℕ) :
      reciprocalUnitPhase d ((b : ZMod d) * (h : ZMod d))
        ((n : ZMod d) * (k : ZMod d)) =
      reciprocalUnitPhase e ((b : ZMod e) * (h : ZMod e))
        ((n : ZMod e) * (k : ZMod e)) := by
    subst e
    rfl
  have hchar_star (q : ℕ) [NeZero q] (c : ZMod q) :
      star (ZMod.stdAddChar c) = ZMod.stdAddChar (-c) := by
    simpa only [Complex.star_def] using (AddChar.map_neg_eq_conj ZMod.stdAddChar c).symm
  have hphase_star (q : ℕ) [NeZero q] (c x : ZMod q) :
      star (reciprocalUnitPhase q c x) =
        reciprocalUnitPhase q (-c) x := by
    by_cases hx : IsUnit x
    · simp only [reciprocalUnitPhase, ite_eq_left hx, hchar_star, neg_mul]
    · simp only [reciprocalUnitPhase, ite_eq_right hx, star_zero]
  have hphase_add (q : ℕ) [NeZero q] (c d x : ZMod q) :
      reciprocalUnitPhase q c x *
        reciprocalUnitPhase q d x =
          reciprocalUnitPhase q (c + d) x := by
    by_cases hx : IsUnit x
    · simp only [reciprocalUnitPhase, ite_eq_left hx,
        (add_mul), AddChar.map_add_eq_mul]
    · simp only [reciprocalUnitPhase, ite_eq_right hx, zero_mul]
  have hdense_lcm (Y : Set.Ici (1 : ℝ)) (m n : ℕ)
      (hm : Nonempty (DenseDivisibilityWitness Y 1 m))
      (hn : Nonempty (DenseDivisibilityWitness Y 1 n)) :
      Nonempty (DenseDivisibilityWitness Y 1 (Nat.lcm m n)) :=
    sourceTheta_single_dense_lcm Y m n hm hn
  have hdense_any (q : ℕ) (hq : 0 < q) :
      ∀ X : ℝ, 1 ≤ X → X ≤ (q : ℝ) * (q : ℝ) →
        ∃ d : ℕ, d ∣ q ∧ X / (q : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ X := by
    have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
    intro X hX hXsq
    by_cases hXq : X ≤ (q : ℝ)
    · refine ⟨1, one_dvd q, (div_le_iff₀ hqR).2 ?_, ?_⟩
      · simpa only [Nat.cast_one, one_mul] using hXq
      · simpa only [Nat.cast_one] using hX
    · exact ⟨q, dvd_rfl, (div_le_iff₀ hqR).2 hXsq, le_of_not_ge hXq⟩
  have hgcd_unit (r : ℕ) [NeZero r] (c d : ℤ) (u : ZMod r)
      (hu : IsUnit u) (h : (c : ZMod r) = u * (d : ZMod r)) :
      Int.gcd c (r : ℤ) = Int.gcd d (r : ℤ) := by
    have huc : Nat.Coprime u.val r :=
      (ZMod.isUnit_iff_coprime u.val r).mp (by
        simpa only [ZMod.natCast_zmod_val] using hu)
    have huG : Int.gcd (u.val : ℤ) (r : ℤ) = 1 := by
      simpa only [Int.gcd_natCast_natCast] using huc.gcd_eq_one
    have hmod : Int.ModEq (r : ℤ) c ((u.val : ℤ) * d) :=
      (ZMod.intCast_eq_intCast_iff c ((u.val : ℤ) * d) r).mp (by
        simpa only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using h)
    simpa only [Int.gcd_emod, Int.gcd_mul_right_left_of_gcd_eq_one huG] using
      congrArg (fun a : ℤ => Int.gcd a (r : ℤ)) hmod.eq
  have hgcd_ratio (c : ℤ) (r d : ℕ) (hr : 0 < r) (hd : 0 < d) (hrd : r ∣ d) :
      (Nat.gcd c.natAbs d : ℝ) / (d : ℝ) ≤
        (Nat.gcd c.natAbs r : ℝ) / (r : ℝ) := by
    obtain ⟨k, rfl⟩ := hrd
    have hk : 0 < k := Nat.pos_of_mul_pos_left hd
    have hdiv : Nat.gcd c.natAbs (r * k) ∣ Nat.gcd c.natAbs r * k :=
      (Nat.gcd_mul_right_dvd_mul_gcd c.natAbs r k).trans
        (Nat.mul_dvd_mul (dvd_refl _) (Nat.gcd_dvd_right c.natAbs k))
    have hle : Nat.gcd c.natAbs (r * k) ≤ Nat.gcd c.natAbs r * k :=
      Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right c.natAbs hr) hk) hdiv
    have hcross : Nat.gcd c.natAbs (r * k) * r ≤
        Nat.gcd c.natAbs r * (r * k) := by
      calc
        Nat.gcd c.natAbs (r * k) * r ≤ (Nat.gcd c.natAbs r * k) * r :=
          Nat.mul_le_mul_right r hle
        _ = Nat.gcd c.natAbs r * (r * k) := by ring
    apply (div_le_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast hr)).2
    exact_mod_cast hcross
  have hdiv_remove (r m n : ℕ) (hrm : r ∣ m) (hcop : Nat.Coprime r n) :
      r ∣ m / Nat.gcd m n := by
    have hc : Nat.Coprime r (Nat.gcd m n) :=
      hcop.of_dvd_right (Nat.gcd_dvd_right m n)
    apply hc.dvd_of_dvd_mul_left
    simpa only [Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)] using hrm
  have hcompat_decompose (q₀ r b₁ b₂ : ℕ) [NeZero q₀] (ℓ : ℤ)
      (I : Finset ℤ) (f : ℤ → ℂ) :
      (∑ n ∈ I, (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) * f n) =
        ∑ a ∈ (Finset.Icc 1 q₀).filter (fun a : ℕ =>
          sourceCompatibility r q₀ b₁ b₂ ℓ (a : ℤ) = 1),
          ∑ n ∈ I, if Int.ModEq (q₀ : ℤ) n (a : ℤ) then f n else 0 :=
    sourceTheta_single_compat_decompose q₀ r b₁ b₂ ℓ I f
  have hphase_merge (d e : ℕ) [NeZero d] [NeZero e] [NeZero (Nat.lcm d e)]
      (c : ZMod d) (f : ZMod e) (n : ℤ) :
      reciprocalUnitPhase d c (n : ZMod d) *
          reciprocalUnitPhase e f (n : ZMod e) =
        reciprocalUnitPhase (Nat.lcm d e)
          (((Nat.lcm d e / d : ℕ) : ZMod (Nat.lcm d e)) *
              (c.val : ZMod (Nat.lcm d e)) +
            ((Nat.lcm d e / e : ℕ) : ZMod (Nat.lcm d e)) *
              (f.val : ZMod (Nat.lcm d e))) (n : ZMod (Nat.lcm d e)) := by
    by_cases hn : IsUnit (n : ZMod (Nat.lcm d e))
    · rw [hphase_inflate d (Nat.lcm d e) (Nat.dvd_lcm_left d e) c n hn,
        hphase_inflate e (Nat.lcm d e) (Nat.dvd_lcm_right d e) f n hn]
      simp only [reciprocalUnitPhase, ite_eq_left hn,
        (add_mul), AddChar.map_add_eq_mul]
    · by_cases hnd : IsUnit (n : ZMod d)
      · have hne : ¬ IsUnit (n : ZMod e) :=
          fun hne => hn ((hunit_lcm d e n).2 ⟨hnd, hne⟩)
        simp only [reciprocalUnitPhase, ite_eq_right hne,
          ite_eq_right hn, mul_zero]
      · simp only [reciprocalUnitPhase, ite_eq_right hnd,
          ite_eq_right hn, zero_mul]
  have hphase_merge_three (d e f : ℕ) [NeZero d] [NeZero e] [NeZero f]
      [NeZero (Nat.lcm d (Nat.lcm e f))]
      (cd : ZMod d) (ce : ZMod e) (cf : ZMod f) (n : ℤ) :
      reciprocalUnitPhase d cd (n : ZMod d) *
          reciprocalUnitPhase e ce (n : ZMod e) *
          reciprocalUnitPhase f cf (n : ZMod f) =
        reciprocalUnitPhase (Nat.lcm d (Nat.lcm e f))
          (((Nat.lcm d (Nat.lcm e f) / d : ℕ) : ZMod (Nat.lcm d (Nat.lcm e f))) *
              (cd.val : ZMod (Nat.lcm d (Nat.lcm e f))) +
            ((Nat.lcm d (Nat.lcm e f) / e : ℕ) : ZMod (Nat.lcm d (Nat.lcm e f))) *
              (ce.val : ZMod (Nat.lcm d (Nat.lcm e f))) +
            ((Nat.lcm d (Nat.lcm e f) / f : ℕ) : ZMod (Nat.lcm d (Nat.lcm e f))) *
              (cf.val : ZMod (Nat.lcm d (Nat.lcm e f))))
          (n : ZMod (Nat.lcm d (Nat.lcm e f))) := by
    have hedvd : e ∣ Nat.lcm d (Nat.lcm e f) :=
      (Nat.dvd_lcm_left e f).trans (Nat.dvd_lcm_right d (Nat.lcm e f))
    have hfdvd : f ∣ Nat.lcm d (Nat.lcm e f) :=
      (Nat.dvd_lcm_right e f).trans (Nat.dvd_lcm_right d (Nat.lcm e f))
    by_cases hn : IsUnit (n : ZMod (Nat.lcm d (Nat.lcm e f)))
    · rw [hphase_inflate d (Nat.lcm d (Nat.lcm e f))
          (Nat.dvd_lcm_left d (Nat.lcm e f)) cd n hn,
        hphase_inflate e (Nat.lcm d (Nat.lcm e f)) hedvd ce n hn,
        hphase_inflate f (Nat.lcm d (Nat.lcm e f)) hfdvd cf n hn]
      simp only [reciprocalUnitPhase, ite_eq_left hn,
        (add_mul), AddChar.map_add_eq_mul]
    · by_cases hnd : IsUnit (n : ZMod d)
      · have hnef : ¬ IsUnit (n : ZMod (Nat.lcm e f)) :=
          fun hef => hn ((hunit_lcm d (Nat.lcm e f) n).2 ⟨hnd, hef⟩)
        by_cases hne : IsUnit (n : ZMod e)
        · have hnf : ¬ IsUnit (n : ZMod f) :=
            fun hnf => hnef ((hunit_lcm e f n).2 ⟨hne, hnf⟩)
          simp only [reciprocalUnitPhase, ite_eq_right hnf,
            ite_eq_right hn, mul_zero]
        · simp only [reciprocalUnitPhase, ite_eq_right hne,
            ite_eq_right hn, mul_zero, zero_mul]
      · simp only [reciprocalUnitPhase, ite_eq_right hnd,
          ite_eq_right hn, zero_mul]
  have hgcd_inflated (r u v m : ℕ) [NeZero r] [NeZero u] [NeZero v] [NeZero m]
      (hr : r ∣ m) (hu : u ∣ m) (hv : v ∣ m)
      (hru : Nat.Coprime r u) (hrv : Nat.Coprime r v)
      (hmr : Nat.Coprime (m / r) r)
      (cr : ZMod r) (cu : ZMod u) (cv : ZMod v)
      (Δ : ℤ) (w : ZMod r) (hw : IsUnit w) (hcr : cr = w * (Δ : ZMod r)) :
      let c : ZMod m :=
        ((m / r : ℕ) : ZMod m) * (cr.val : ZMod m) +
          ((m / u : ℕ) : ZMod m) * (cu.val : ZMod m) +
          ((m / v : ℕ) : ZMod m) * (cv.val : ZMod m)
      Int.gcd (c.val : ℤ) (r : ℤ) = Int.gcd Δ (r : ℤ) := by
    intro c
    have hdivu : r ∣ m / u := by
      apply hru.dvd_of_dvd_mul_left
      simpa only [Nat.mul_div_cancel' hu] using hr
    have hdivv : r ∣ m / v := by
      apply hrv.dvd_of_dvd_mul_left
      simpa only [Nat.mul_div_cancel' hv] using hr
    have hmu : ((m / u : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff (m / u) r).mpr hdivu
    have hmv : ((m / v : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff (m / v) r).mpr hdivv
    have hproj : (c.val : ZMod r) = ((m / r : ℕ) : ZMod r) * cr := by
      calc
        (c.val : ZMod r) = ZMod.castHom hr (ZMod r) c := by
          simp only [ZMod.castHom_apply, ZMod.natCast_val]
        _ = ((m / r : ℕ) : ZMod r) * cr := by
          dsimp only [c]
          simp only [map_add, map_mul, map_natCast, hmu, hmv, zero_mul, add_zero,
            ZMod.natCast_zmod_val]
    apply hgcd_unit r (c.val : ℤ) Δ (((m / r : ℕ) : ZMod r) * w)
      (((ZMod.isUnit_iff_coprime (m / r) r).mpr hmr).mul hw)
    rw [Int.cast_natCast, hproj, hcr, mul_assoc]
  obtain ⟨K, hK, hbound⟩ := reciprocalUnitPhase_pair_smooth_class_bounds
    T A₀ A₁ E₀ E₁ Csrc ε hT hA₀ hA₁ hε
  refine ⟨2 * K, mul_pos (by norm_num) hK, ?_⟩
  intro r q₀ q₁ q₂ s₁ s₂ a b₁ b₂ hsq₁ hsq₂ ha hb₁ ℓ h₁ h₂ P
    N t₀ hNd hN ψ hψ hψs hψb Δ g D F S
  let u₁ := q₀ * q₁
  let u₂ := q₀ * s₁
  have hs₁ : Squarefree (r * (u₁ * q₂)) := by
    simpa only [u₁, Nat.mul_assoc] using hsq₁
  have hs₂ : Squarefree (r * (u₂ * s₂)) := by
    simpa only [u₂, Nat.mul_assoc] using hsq₂
  have hr : Squarefree r := hs₁.of_mul_left
  have hu₁ : Squarefree u₁ := hs₁.of_mul_right.of_mul_left
  have hu₂ : Squarefree u₂ := hs₂.of_mul_right.of_mul_left
  have hq₂ : Squarefree q₂ := hs₁.of_mul_right.of_mul_right
  have hs₂sf : Squarefree s₂ := hs₂.of_mul_right.of_mul_right
  have hq₀ : Squarefree q₀ := hu₁.of_mul_left
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero u₁ := ⟨hu₁.ne_zero⟩
  let : NeZero u₂ := ⟨hu₂.ne_zero⟩
  let : NeZero q₂ := ⟨hq₂.ne_zero⟩
  let : NeZero s₂ := ⟨hs₂sf.ne_zero⟩
  let : NeZero q₀ := ⟨hq₀.ne_zero⟩
  have hr₁ : Nat.Coprime r (u₁ * q₂) := Nat.coprime_of_squarefree_mul hs₁
  have hr₂ : Nat.Coprime r (u₂ * s₂) := Nat.coprime_of_squarefree_mul hs₂
  have huq : Nat.Coprime u₁ q₂ := Nat.coprime_of_squarefree_mul hs₁.of_mul_right
  have hus : Nat.Coprime u₂ s₂ := Nat.coprime_of_squarefree_mul hs₂.of_mul_right
  have hru₁ : Nat.Coprime r u₁ := hr₁.coprime_mul_right_right
  have hru₂ : Nat.Coprime r u₂ := hr₂.coprime_mul_right_right
  have hrq₂ : Nat.Coprime r q₂ := hr₁.coprime_mul_left_right
  have hrs₂ : Nat.Coprime r s₂ := hr₂.coprime_mul_left_right
  have hq₀u₁ : q₀ ∣ u₁ := ⟨q₁, rfl⟩
  have hrq₀ : Nat.Coprime r q₀ := hru₁.of_dvd_right hq₀u₁
  let m₀ := Nat.lcm r (Nat.lcm u₁ u₂)
  let m₁ := Nat.lcm q₂ s₂
  have hm₀sf : Squarefree m₀ := hsquarefree_lcm hr (hsquarefree_lcm hu₁ hu₂)
  have hm₁sf : Squarefree m₁ := hsquarefree_lcm hq₂ hs₂sf
  let : NeZero m₀ := ⟨hm₀sf.ne_zero⟩
  let : NeZero m₁ := ⟨hm₁sf.ne_zero⟩
  have hrm₀ : r ∣ m₀ := Nat.dvd_lcm_left _ _
  have hu₁m₀ : u₁ ∣ m₀ := (Nat.dvd_lcm_left u₁ u₂).trans (Nat.dvd_lcm_right _ _)
  have hu₂m₀ : u₂ ∣ m₀ := (Nat.dvd_lcm_right u₁ u₂).trans (Nat.dvd_lcm_right _ _)
  have hq₂m₁ : q₂ ∣ m₁ := Nat.dvd_lcm_left _ _
  have hs₂m₁ : s₂ ∣ m₁ := Nat.dvd_lcm_right _ _
  have hrm₁ : Nat.Coprime r m₁ :=
    (hrq₂.mul_right hrs₂).of_dvd_right (Nat.lcm_dvd_mul q₂ s₂)
  have hP₁ : Nat.lcm (Nat.lcm r u₁) q₂ = r * q₀ * q₁ * q₂ := by
    rw [hru₁.lcm_eq_mul, (hrq₂.mul_left huq).lcm_eq_mul]
    simp only [u₁, Nat.mul_assoc]
  have hP₂ : Nat.lcm (Nat.lcm r u₂) s₂ = r * q₀ * s₁ * s₂ := by
    rw [hru₂.lcm_eq_mul, (hrs₂.mul_left hus).lcm_eq_mul]
    simp only [u₂, Nat.mul_assoc]
  have hmP : Nat.lcm m₀ m₁ = P := by
    have hleft : Nat.lcm (Nat.lcm r u₁) q₂ ∣ P := by
      rw [hP₁]
      exact Nat.dvd_lcm_left _ _
    have hright : Nat.lcm (Nat.lcm r u₂) s₂ ∣ P := by
      rw [hP₂]
      exact Nat.dvd_lcm_right _ _
    apply Nat.dvd_antisymm
    · apply Nat.lcm_dvd
      · exact Nat.lcm_dvd
          ((Nat.dvd_lcm_left r u₁).trans ((Nat.dvd_lcm_left _ _).trans hleft))
          (Nat.lcm_dvd
            ((Nat.dvd_lcm_right r u₁).trans ((Nat.dvd_lcm_left _ _).trans hleft))
            ((Nat.dvd_lcm_right r u₂).trans ((Nat.dvd_lcm_left _ _).trans hright)))
      · exact Nat.lcm_dvd ((Nat.dvd_lcm_right _ _).trans hleft)
          ((Nat.dvd_lcm_right _ _).trans hright)
    · apply Nat.lcm_dvd
      · rw [← hP₁]
        exact Nat.lcm_dvd
          (Nat.lcm_dvd (hrm₀.trans (Nat.dvd_lcm_left _ _))
            (hu₁m₀.trans (Nat.dvd_lcm_left _ _)))
          (hq₂m₁.trans (Nat.dvd_lcm_right _ _))
      · rw [← hP₂]
        exact Nat.lcm_dvd
          (Nat.lcm_dvd (hrm₀.trans (Nat.dvd_lcm_left _ _))
            (hu₂m₀.trans (Nat.dvd_lcm_left _ _)))
          (hs₂m₁.trans (Nat.dvd_lcm_right _ _))
  have hPpos : 0 < P := by rw [← hmP]; exact Nat.lcm_pos (NeZero.pos _) (NeZero.pos _)
  have hq₀P : q₀ ∣ P := by
    rw [← hmP]
    exact hq₀u₁.trans (hu₁m₀.trans (Nat.dvd_lcm_left _ _))
  have hNpos : 0 < N := lt_of_lt_of_le (by exact_mod_cast NeZero.pos q₀) hNd
  let ar₁ : ZMod r := (a : ZMod r) * (h₁ : ZMod r) * ((u₁ * q₂ : ℕ) : ZMod r)⁻¹
  let ar₂ : ZMod r := (a : ZMod r) * (h₂ : ZMod r) * ((u₂ * s₂ : ℕ) : ZMod r)⁻¹
  let cu₁ : ZMod u₁ := (b₁ : ZMod u₁) * (h₁ : ZMod u₁) * ((r * q₂ : ℕ) : ZMod u₁)⁻¹
  let cu₂ : ZMod u₂ := (b₁ : ZMod u₂) * (h₂ : ZMod u₂) * ((r * s₂ : ℕ) : ZMod u₂)⁻¹
  let cv₁ : ZMod q₂ := (b₂ : ZMod q₂) * (h₁ : ZMod q₂) * ((r * u₁ : ℕ) : ZMod q₂)⁻¹
  let cv₂ : ZMod s₂ := (b₂ : ZMod s₂) * (h₂ : ZMod s₂) * ((r * u₂ : ℕ) : ZMod s₂)⁻¹
  let cr : ZMod r := ar₁ - ar₂
  let c₀ : ZMod m₀ := ((m₀ / r : ℕ) : ZMod m₀) * cr.val +
    ((m₀ / u₁ : ℕ) : ZMod m₀) * cu₁.val +
    ((m₀ / u₂ : ℕ) : ZMod m₀) * (-cu₂).val
  let c₁ : ZMod m₁ := ((m₁ / q₂ : ℕ) : ZMod m₁) * cv₁.val +
    ((m₁ / s₂ : ℕ) : ZMod m₁) * (-cv₂).val
  have hΘ₁ (n : ℤ) : sourceTheta r q₀ 1 q₁ q₂ a b₁ b₂ ℓ n h₁ =
      reciprocalUnitPhase r ar₁ (n : ZMod r) *
        reciprocalUnitPhase u₁ cu₁ (n : ZMod u₁) *
        reciprocalUnitPhase q₂ cv₁ ((n + ℓ * (r : ℤ) : ℤ) : ZMod q₂) := by
    have hp : r ≠ 0 ∧ q₀ * 1 * q₁ ≠ 0 ∧ q₂ ≠ 0 :=
      ⟨hr.ne_zero, by simpa only [Nat.mul_one] using hu₁.ne_zero, hq₂.ne_zero⟩
    let : NeZero (q₀ * 1 * q₁) := ⟨hp.2.1⟩
    rw [sourceTheta, dite_eq_left hp]
    dsimp only
    rw [hphase_modulus (q₀ * 1 * q₁) u₁ (by simp only [u₁, Nat.mul_one]) b₁ h₁ n (r * q₂)]
    simp only [Nat.mul_one]
    rw [show r * q₀ * q₁ = r * u₁ by simp only [u₁, Nat.mul_assoc]]
    rw [hphase_scale r _ _ _ ((ZMod.isUnit_iff_coprime _ _).2 hr₁.symm),
      hphase_scale u₁ _ _ _ ((ZMod.isUnit_iff_coprime _ _).2 (hru₁.mul_left huq.symm)),
      hphase_scale q₂ _ _ _ ((ZMod.isUnit_iff_coprime _ _).2 (hrq₂.mul_left huq))]
  have hΘ₂ (n : ℤ) : sourceTheta r q₀ 1 s₁ s₂ a b₁ b₂ ℓ n h₂ =
      reciprocalUnitPhase r ar₂ (n : ZMod r) *
        reciprocalUnitPhase u₂ cu₂ (n : ZMod u₂) *
        reciprocalUnitPhase s₂ cv₂ ((n + ℓ * (r : ℤ) : ℤ) : ZMod s₂) := by
    have hp : r ≠ 0 ∧ q₀ * 1 * s₁ ≠ 0 ∧ s₂ ≠ 0 :=
      ⟨hr.ne_zero, by simpa only [Nat.mul_one] using hu₂.ne_zero, hs₂sf.ne_zero⟩
    let : NeZero (q₀ * 1 * s₁) := ⟨hp.2.1⟩
    rw [sourceTheta, dite_eq_left hp]
    dsimp only
    rw [hphase_modulus (q₀ * 1 * s₁) u₂ (by simp only [u₂, Nat.mul_one]) b₁ h₂ n (r * s₂)]
    simp only [Nat.mul_one]
    rw [show r * q₀ * s₁ = r * u₂ by simp only [u₂, Nat.mul_assoc]]
    rw [hphase_scale r _ _ _ ((ZMod.isUnit_iff_coprime _ _).2 hr₂.symm),
      hphase_scale u₂ _ _ _ ((ZMod.isUnit_iff_coprime _ _).2 (hru₂.mul_left hus.symm)),
      hphase_scale s₂ _ _ _ ((ZMod.isUnit_iff_coprime _ _).2 (hrs₂.mul_left hus))]
  have hphase (n : ℤ) :
      sourceTheta r q₀ 1 q₁ q₂ a b₁ b₂ ℓ n h₁ *
        star (sourceTheta r q₀ 1 s₁ s₂ a b₁ b₂ ℓ n h₂) =
      reciprocalUnitPhase m₀ c₀ (n : ZMod m₀) *
        reciprocalUnitPhase m₁ c₁ ((n + ℓ * (r : ℤ) : ℤ) : ZMod m₁) := by
    rw [hΘ₁, hΘ₂, star_mul, star_mul, hphase_star, hphase_star, hphase_star]
    calc
      _ = ((reciprocalUnitPhase r ar₁ (n : ZMod r) *
          reciprocalUnitPhase r (-ar₂) (n : ZMod r)) *
          reciprocalUnitPhase u₁ cu₁ (n : ZMod u₁) *
          reciprocalUnitPhase u₂ (-cu₂) (n : ZMod u₂)) *
          (reciprocalUnitPhase q₂ cv₁ ((n + ℓ * (r : ℤ) : ℤ) : ZMod q₂) *
          reciprocalUnitPhase s₂ (-cv₂) ((n + ℓ * (r : ℤ) : ℤ) : ZMod s₂)) := by ring
      _ = _ := by
        rw [hphase_add, hphase_merge_three, hphase_merge]
        simp only [c₀, c₁, cr, m₀, m₁, sub_eq_add_neg]
  let t : ZMod r := ((q₀ * q₁ * q₂ * s₁ * s₂ : ℕ) : ZMod r)
  have ht : IsUnit t := by
    apply (ZMod.isUnit_iff_coprime _ _).2
    simpa only [u₁, u₂, Nat.mul_assoc] using
      (hr₁.mul_right (hr₂.coprime_mul_right_right.coprime_mul_left_right.mul_right hrs₂)).symm
  have hi₁ : ((u₁ * q₂ : ℕ) : ZMod r)⁻¹ = ((s₁ * s₂ : ℕ) : ZMod r) * t⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    calc
      _ = t * t⁻¹ := by dsimp [t, u₁]; push_cast; ring
      _ = 1 := ZMod.mul_inv_of_unit _ ht
  have hi₂ : ((u₂ * s₂ : ℕ) : ZMod r)⁻¹ = ((q₁ * q₂ : ℕ) : ZMod r) * t⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    calc
      _ = t * t⁻¹ := by dsimp [t, u₂]; push_cast; ring
      _ = 1 := ZMod.mul_inv_of_unit _ ht
  have htinv : IsUnit t⁻¹ := by
    obtain ⟨v, hv⟩ := ht
    rw [← hv, ZMod.inv_coe_unit]
    exact (v⁻¹).isUnit
  have hcr : cr = ((a : ZMod r) * t⁻¹) * (Δ : ZMod r) := by
    dsimp only [cr, ar₁, ar₂]
    rw [hi₁, hi₂]
    dsimp only [Δ]
    push_cast
    ring
  have hmr : Nat.Coprime (m₀ / r) r := by
    apply Nat.coprime_of_squarefree_mul
    simpa only [Nat.div_mul_cancel hrm₀] using hm₀sf
  have hc₀gcd : Nat.gcd c₀.val r = D := by
    have hc := hgcd_inflated r u₁ u₂ m₀ hrm₀ hu₁m₀ hu₂m₀ hru₁ hru₂ hmr
      cr cu₁ (-cu₂) Δ ((a : ZMod r) * t⁻¹)
      (((ZMod.isUnit_iff_coprime _ _).2 ha).mul htinv) hcr
    change Nat.gcd c₀.val r = Int.gcd Δ (r : ℤ) at hc
    exact hc.trans (Int.gcd_comm Δ (r : ℤ))
  let d₀ := m₀ / Nat.gcd m₀ m₁
  let d₁ := m₁ / Nat.gcd m₀ m₁
  let e₀ := d₀ / Nat.gcd q₀ d₀
  let e₁ := d₁ / Nat.gcd q₀ d₁
  have hd₀ : 0 < d₀ := Nat.div_gcd_pos_of_pos_left _ (NeZero.pos _)
  have hd₁ : 0 < d₁ := Nat.div_gcd_pos_of_pos_right _ (NeZero.pos _)
  have he₀ : 0 < e₀ := Nat.div_gcd_pos_of_pos_right _ hd₀
  have he₁ : 0 < e₁ := Nat.div_gcd_pos_of_pos_right _ hd₁
  have hre₀ : r ∣ e₀ := by
    have hrd₀ := hdiv_remove r m₀ m₁ hrm₀ hrm₁
    simpa only [e₀, Nat.gcd_comm] using hdiv_remove r d₀ q₀ hrd₀ hrq₀
  have hratio₀ : (Nat.gcd c₀.val e₀ : ℝ) / (e₀ : ℝ) ≤ (D : ℝ) / (r : ℝ) := by
    simpa only [Int.natAbs_natCast, hc₀gcd] using
      hgcd_ratio (c₀.val : ℤ) r e₀ (NeZero.pos _) he₀ hre₀
  have hratio₁ : (Nat.gcd c₁.val e₁ : ℝ) / (e₁ : ℝ) ≤ 1 := by
    apply (div_le_one (by exact_mod_cast he₁)).2
    exact_mod_cast Nat.gcd_le_right c₁.val he₁
  let m : Fin 2 → ℕ := ![m₀, m₁]
  let c : Fin 2 → ℤ := ![(c₀.val : ℤ), (c₁.val : ℤ)]
  let shifts : Fin 2 → ℤ := ![0, ℓ * (r : ℤ)]
  have hm : ∀ i, Squarefree (m i) := by intro i; fin_cases i <;> assumption
  let mean : ℝ := ∏ i : Fin 2,
    (Nat.gcd (c i).natAbs (m i / Nat.gcd (m 0) (m 1) /
      Nat.gcd q₀ (m i / Nat.gcd (m 0) (m 1))) : ℝ) /
      (m i / Nat.gcd (m 0) (m 1) / Nat.gcd q₀ (m i / Nat.gcd (m 0) (m 1)) : ℕ)
  have hmean : mean ≤ (D : ℝ) / (r : ℝ) := by
    dsimp only [mean]
    rw [Fin.prod_univ_two]
    change ((Nat.gcd c₀.val e₀ : ℝ) / (e₀ : ℝ)) *
      ((Nat.gcd c₁.val e₁ : ℝ) / (e₁ : ℝ)) ≤ _
    exact (mul_le_of_le_one_right (by positivity) hratio₁).trans hratio₀
  let I := Finset.Icc (⌈t₀ - T * N⌉ : ℤ) (⌊t₀ + T * N⌋ : ℤ)
  let f : ℤ → ℂ := fun n => ψ (((n : ℝ) - t₀) / N) *
    (reciprocalUnitPhase m₀ c₀ (n : ZMod m₀) *
      reciprocalUnitPhase m₁ c₁ ((n + ℓ * (r : ℤ) : ℤ) : ZMod m₁))
  let R := (Finset.Icc 1 q₀).filter (fun z : ℕ => sourceCompatibility r q₀ b₁ b₂ ℓ (z : ℤ) = 1)
  let W : ℕ → ℂ := fun z => ∑ n ∈ I, if Int.ModEq (q₀ : ℤ) n (z : ℤ) then f n else 0
  have hF (n : ℤ) : F n = (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) * f n := by
    dsimp only [F, f]
    rw [hphase]
    ring
  have hS : S = ∑ z ∈ R, W z := by
    change (∑ n ∈ I, F n) = _
    simp_rw [hF]
    exact hcompat_decompose q₀ r b₁ b₂ ℓ I f
  have hcard : (R.card : ℝ) ≤ 2 * (g : ℝ) := by
    have hh := sourceCompatibility_fixed_shift_count_le q₀ r b₁ b₂ q₀ ℓ hb₁ hrq₀
    simpa only [R, g, div_self (show (q₀ : ℝ) ≠ 0 by exact_mod_cast NeZero.ne q₀),
      one_add_one_eq_two, mul_comm] using hh
  have hsum (B₀ : ℝ) (hB₀ : 0 ≤ B₀) (hw : ∀ z ∈ R, ‖W z‖ ≤ K * (P : ℝ) ^ ε * B₀) :
      ‖S‖ ≤ (2 * K) * (P : ℝ) ^ ε * (g : ℝ) * B₀ := by
    rw [hS]
    calc
      ‖∑ z ∈ R, W z‖ ≤ ∑ _z ∈ R, K * (P : ℝ) ^ ε * B₀ := norm_sum_le_of_le _ hw
      _ = (R.card : ℝ) * (K * (P : ℝ) ^ ε * B₀) := by simp
      _ ≤ (2 * (g : ℝ)) * (K * (P : ℝ) ^ ε * B₀) :=
        mul_le_mul_of_nonneg_right hcard
          (mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hB₀)
      _ = _ := by ring
  have hlocal (y : ℝ) (hy : 1 ≤ y)
      (hdense : ∀ X : ℝ, 1 ≤ X → X ≤ y * (P : ℝ) →
        ∃ d : ℕ, d ∣ P ∧ X / y ≤ (d : ℝ) ∧ (d : ℝ) ≤ X) (z : ℕ) :
      ‖W z‖ ≤ K * (P : ℝ) ^ ε *
        (Real.sqrt (N / (q₀ : ℝ)) * ((P : ℝ) * y) ^ (1 / 6 : ℝ) +
          (N / (q₀ : ℝ)) * ((D : ℝ) / (r : ℝ))) ∧
      ‖W z‖ ≤ K * (P : ℝ) ^ ε *
        (Real.sqrt ((P / q₀ : ℕ) : ℝ) + (N / (q₀ : ℝ)) * ((D : ℝ) / (r : ℝ))) := by
    have hmp : Nat.lcm (m 0) (m 1) = P := hmP
    have hh := hbound m hm y hy (by simpa only [hmp] using hdense)
      q₀ (by simpa only [hmp] using hq₀P) c shifts (z : ℤ) N t₀ hNd
      (by simpa only [hmp] using hN) ψ hψ hψs (by simpa only [hmp] using hψb)
    have hphase' (n : ℤ) :
        (∏ i : Fin 2, letI : NeZero (m i) := ⟨(hm i).ne_zero⟩
          reciprocalUnitPhase (m i) (c i : ZMod (m i))
            ((n + shifts i : ℤ) : ZMod (m i))) =
          reciprocalUnitPhase m₀ c₀ (n : ZMod m₀) *
            reciprocalUnitPhase m₁ c₁ ((n + ℓ * (r : ℤ) : ℤ) : ZMod m₁) := by
      rw [Fin.prod_univ_two]
      change reciprocalUnitPhase m₀ ((c₀.val : ℤ) : ZMod m₀)
        ((n + 0 : ℤ) : ZMod m₀) *
        reciprocalUnitPhase m₁ ((c₁.val : ℤ) : ZMod m₁)
          ((n + ℓ * (r : ℤ) : ℤ) : ZMod m₁) = _
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, add_zero]
    dsimp only at hh
    simp_rw [hphase'] at hh
    change (∑' n : ℤ, if Int.ModEq (q₀ : ℤ) n (z : ℤ) then f n else 0) = W z ∧
      ‖W z‖ ≤ K * (Nat.lcm (m 0) (m 1) : ℝ) ^ ε *
        (Real.sqrt (N / (q₀ : ℝ)) * ((Nat.lcm (m 0) (m 1) : ℝ) * y) ^ (1 / 6 : ℝ) +
          (N / (q₀ : ℝ)) * mean) ∧
      ‖W z‖ ≤ K * (Nat.lcm (m 0) (m 1) : ℝ) ^ ε *
        (Real.sqrt ((Nat.lcm (m 0) (m 1) / q₀ : ℕ) : ℝ) + (N / (q₀ : ℝ)) * mean) at hh
    rw [hmp] at hh
    have hb : (N / (q₀ : ℝ)) * mean ≤ (N / (q₀ : ℝ)) * ((D : ℝ) / (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hmean (div_nonneg hNpos.le (Nat.cast_nonneg _))
    have hk : 0 ≤ K * (P : ℝ) ^ ε := mul_nonneg hK.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact ⟨hh.2.1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) hk),
      hh.2.2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) hk)⟩
  refine ⟨?_, ?_, ?_⟩
  · change (∑' n : ℤ, F n) = ∑ n ∈ I, F n
    apply tsum_eq_sum
    intro n hn
    have hz : ψ (((n : ℝ) - t₀) / N) = 0 := by
      by_contra hz
      have hsupport := hψs (show ((n : ℝ) - t₀) / N ∈ Function.support ψ from hz)
      have hlow := (le_div_iff₀ hNpos).1 hsupport.1
      have hupp := (div_le_iff₀ hNpos).1 hsupport.2
      apply hn
      exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith only [hlow]),
        Int.le_floor.mpr (by linarith only [hupp])⟩
    simp only [F, hz, zero_mul]
  · apply hsum _ (by positivity)
    intro z _
    exact (hlocal (P : ℝ) (by exact_mod_cast hPpos) (hdense_any P hPpos) z).2
  · intro Y hY₁ hY₂ hY₃ hY₄
    have hq₁q₂ : Nat.Coprime q₁ q₂ := huq.of_dvd_left (by dsimp [u₁]; exact dvd_mul_left _ _)
    have hs₁s₂ : Nat.Coprime s₁ s₂ := hus.of_dvd_left (by dsimp [u₂]; exact dvd_mul_left _ _)
    have hPY : Nat.lcm (Nat.lcm (r * q₀ * q₁) (r * q₀ * q₂))
        (Nat.lcm (r * q₀ * s₁) (r * q₀ * s₂)) = P := by
      rw [Nat.lcm_mul_left, Nat.lcm_mul_left, hq₁q₂.lcm_eq_mul, hs₁s₂.lcm_eq_mul]
      simp only [P, Nat.mul_assoc]
    have hY : Nonempty (DenseDivisibilityWitness Y 1 P) := by
      rw [← hPY]
      exact hdense_lcm Y _ _ (hdense_lcm Y _ _ hY₁ hY₂) (hdense_lcm Y _ _ hY₃ hY₄)
    have hdense : ∀ X : ℝ, 1 ≤ X → X ≤ (Y : ℝ) * (P : ℝ) →
        ∃ d : ℕ, d ∣ P ∧ X / (Y : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ X := by
      intro X hX hXY
      obtain ⟨u, v, huv, _, _, hlow, hupp⟩ :=
        (denseDivisibility_succ_iff.mp hY).2 0 0 rfl X hX hXY
      exact ⟨v, ⟨u, by simpa only [Nat.mul_comm] using huv⟩, hlow, hupp⟩
    apply hsum _ (add_nonneg
      (mul_nonneg (Real.sqrt_nonneg _)
        (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans Y.property)) _))
      (mul_nonneg (div_nonneg hNpos.le (Nat.cast_nonneg _))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
    intro z _
    exact (hlocal (Y : ℝ) Y.property hdense z).1

section
open scoped ContDiff
open Classical in
theorem sourceTheta_pair_finite_cauchy_bounds
    (T A₀ A₁ Csrc ε : ℝ)
    (hT : 1 ≤ T) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r q₀ a b₁ b₂ N₀ : ℕ),
      ∀ (F : Finset (ℕ × ℕ)) (J : Finset ℤ),
        (∀ q ∈ F, Squarefree (r * q₀ * q.1 * q.2)) →
        Nat.Coprime a r → Nat.Coprime b₁ q₀ →
        ∀ (ℓ : ℤ) (N t₀ W L : ℝ),
          (q₀ : ℝ) ≤ N → 0 ≤ W → 0 ≤ L →
          (∀ q ∈ F, ∀ s ∈ F,
            N ≤ (Nat.lcm (r * q₀ * q.1 * q.2)
              (r * q₀ * s.1 * s.2) : ℝ) ^ Csrc) →
        ∀ (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ →
          Function.support ψ ⊆ Set.Icc (-T) T →
          (∀ t : ℝ, 0 ≤ ψ t) →
          (∀ t : ℝ, |ψ t| ≤ A₀ ∧ |deriv ψ t| ≤ A₁) →
        ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 N₀ →
          (∀ n ∈ β.support, ‖β n‖ ≤ W) →
          (∀ n ∈ β.support, 1 ≤ ψ (((n : ℝ) - t₀) / N)) →
        ∀ (c : (ℕ × ℕ) → ℤ → ℂ),
          (∀ q ∈ F, ∀ h ∈ J, ‖c q h‖ ≤ L) →
        let γ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
        let g : ℕ := Int.gcd (q₀ : ℤ) ℓ
        let P : (ℕ × ℕ) → (ℕ × ℕ) → ℕ := fun q s =>
          Nat.lcm (r * q₀ * q.1 * q.2) (r * q₀ * s.1 * s.2)
        let V : ℝ := (∑ q ∈ F, ‖∑ n ∈ γ.support,
          γ n * star (γ (n + ℓ * (r : ℤ))) *
            (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
            ∑ h ∈ J, c q h * sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h‖) ^ 2
        V ≤
          C * W ^ 4 * (g : ℝ) ^ 2 * (1 + (N₀ : ℝ) / (q₀ : ℝ)) * L ^ 2 *
            ∑ q ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J,
              (P q s : ℝ) ^ ε *
                (Real.sqrt ((P q s / q₀ : ℕ) : ℝ) +
                  (N / (q₀ : ℝ)) *
                    ((Int.gcd (r : ℤ)
                      (h * (s.1 : ℤ) * (s.2 : ℤ) -
                        k * (q.1 : ℤ) * (q.2 : ℤ)) : ℝ) / (r : ℝ))) ∧
        ∀ (Y : Set.Ici (1 : ℝ)),
          (∀ q ∈ F,
            Nonempty (DenseDivisibilityWitness
              Y 1 (r * q₀ * q.1)) ∧
            Nonempty (DenseDivisibilityWitness
              Y 1 (r * q₀ * q.2))) →
          V ≤
            C * W ^ 4 * (g : ℝ) ^ 2 * (1 + (N₀ : ℝ) / (q₀ : ℝ)) * L ^ 2 *
              ∑ q ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J,
                (P q s : ℝ) ^ ε *
                  (Real.sqrt (N / (q₀ : ℝ)) *
                    ((P q s : ℝ) * (Y : ℝ)) ^ (1 / 6 : ℝ) +
                    (N / (q₀ : ℝ)) *
                      ((Int.gcd (r : ℤ)
                        (h * (s.1 : ℤ) * (s.2 : ℤ) -
                          k * (q.1 : ℤ) * (q.2 : ℤ)) : ℝ) / (r : ℝ))) := by
  obtain ⟨C, hC, hcorr⟩ := sourceTheta_pair_smooth_correlation_bounds
    T A₀ A₁ 0 0 Csrc ε hT hA₀ hA₁ hε
  refine ⟨C, hC, ?_⟩
  intro r q₀ a b₁ b₂ N₀ F J hF ha hb₁ ℓ N t₀ W L hN hW hL
    hNP ψ hψ hψsupport hψnonneg hψbound β hβsupport hβ hψmajor c hc γ g P V
  by_cases hFempty : F = ∅
  · simp [V, hFempty]
  obtain ⟨q, hqF⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
  have hrq : Squarefree (r * q₀) := (hF q hqF).of_mul_left.of_mul_left
  have hq₀ : 0 < q₀ := Nat.pos_of_ne_zero hrq.of_mul_right.ne_zero
  have hq₀R : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hNpos : 0 < N := hq₀R.trans_le hN
  let : NeZero q₀ := ⟨hq₀.ne'⟩
  have hγ (n : ℤ) : ‖γ n‖ ≤ W := by
    by_cases hn : n ∈ γ.support
    · change n ∈ β.support.map (Nat.castEmbedding : ℕ ↪ ℤ) at hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hn
      simpa only [γ, Finsupp.embDomain_apply_self] using hβ m hm
    · rw [Finsupp.notMem_support_iff.mp hn, norm_zero]
      exact hW
  let b : ℤ → ℂ := fun n => γ n * star (γ (n + ℓ * (r : ℤ)))
  let χ : ℤ → ℝ := fun n => ψ (((n : ℝ) - t₀) / N)
  let I := Finset.Icc (⌈t₀ - T * N⌉ : ℤ) (⌊t₀ + T * N⌋ : ℤ)
  let K := γ.support ∪ I
  let S := K.filter (fun n => sourceCompatibility r q₀ b₁ b₂ ℓ n = 1)
  let f : (ℕ × ℕ) → ℤ → ℂ := fun q n =>
    ∑ h ∈ J, c q h * sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h
  have hcompat (n : ℤ) : sourceCompatibility r q₀ b₁ b₂ ℓ n = 1 ∨
      sourceCompatibility r q₀ b₁ b₂ ℓ n = 0 := ite_eq_or_eq _ _ _
  have hχzero (n : ℤ) (hn : n ∉ I) : χ n = 0 := by
    by_contra hne
    have ht := hψsupport hne
    have hlow : t₀ - T * N ≤ (n : ℝ) := by
      have := (le_div_iff₀ hNpos).mp ht.1
      linarith
    have hupp : (n : ℝ) ≤ t₀ + T * N := by
      have := (div_le_iff₀ hNpos).mp ht.2
      linarith
    exact hn (Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hlow, Int.le_floor.mpr hupp⟩)
  have hbzero (n : ℤ) (hn : n ∉ γ.support) : b n = 0 := by
    simp [b, Finsupp.notMem_support_iff.mp hn]
  have hmajor (n : ℤ) (_hn : n ∈ S) (hb : b n ≠ 0) : 1 ≤ χ n := by
    have hn : n ∈ γ.support := by
      by_contra hn
      exact hb (hbzero n hn)
    change n ∈ β.support.map (Nat.castEmbedding : ℕ ↪ ℤ) at hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hn
    simpa only [χ, Nat.castEmbedding_apply, Int.cast_natCast] using hψmajor m hm
  have hleft (q : ℕ × ℕ) :
      (∑ n ∈ γ.support, b n * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) * f q n) =
        ∑ n ∈ S, b n * f q n := by
    calc
      _ = ∑ n ∈ K, b n * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) * f q n := by
        apply Finset.sum_subset Finset.subset_union_left
        intro n _ hn
        simp only [hbzero n hn, zero_mul]
      _ = _ := by
        dsimp only [S]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n _
        rcases hcompat n with hn | hn <;> simp [hn]
  have hmoment : (∑ n ∈ S, ‖b n‖ ^ 2) ≤
      (g : ℝ) * (1 + (N₀ : ℝ) / (q₀ : ℝ)) * W ^ 4 := by
    have hb (n : ℤ) : ‖b n‖ ^ 2 ≤ W ^ 4 := by
      calc
        ‖b n‖ ^ 2 = (‖γ n‖ * ‖γ (n + ℓ * (r : ℤ))‖) ^ 2 := by
          simp only [b, norm_mul, norm_star]
        _ ≤ (W * W) ^ 2 := pow_le_pow_left₀ (by positivity)
          (mul_le_mul (hγ n) (hγ _) (norm_nonneg _) hW) 2
        _ = _ := by ring
    calc
      (∑ n ∈ S, ‖b n‖ ^ 2) =
          ∑ n ∈ γ.support,
            if sourceCompatibility r q₀ b₁ b₂ ℓ n = 1 then ‖b n‖ ^ 2 else 0 := by
        dsimp only [S]
        rw [Finset.sum_filter]
        symm
        apply Finset.sum_subset Finset.subset_union_left
        intro n _ hn
        simp only [hbzero n hn, norm_zero, zero_pow (by decide : 2 ≠ 0), ite_self]
      _ ≤ ∑ n ∈ γ.support,
          if sourceCompatibility r q₀ b₁ b₂ ℓ n = 1 then W ^ 4 else 0 := by
        apply Finset.sum_le_sum
        intro n _
        split_ifs
        · exact hb n
        · exact le_refl _
      _ = ∑ n ∈ β.support,
          if sourceCompatibility r q₀ b₁ b₂ ℓ (n : ℤ) = 1 then W ^ 4 else 0 := by
        simp [γ]
      _ ≤ ∑ n ∈ Finset.Icc 1 N₀,
          if sourceCompatibility r q₀ b₁ b₂ ℓ (n : ℤ) = 1 then W ^ 4 else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg hβsupport
          (fun _ _ _ => ite_nonneg (pow_nonneg hW 4) le_rfl)
      _ = (((Finset.Icc 1 N₀).filter (fun n : ℕ =>
          sourceCompatibility r q₀ b₁ b₂ ℓ (n : ℤ) = 1)).card : ℝ) * W ^ 4 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (sourceCompatibility_fixed_shift_count_le q₀ r b₁ b₂ N₀ ℓ hb₁
          (Nat.coprime_of_squarefree_mul hrq)) (pow_nonneg hW 4)
  let Ψ : ℝ → ℂ := fun t => (ψ t : ℂ)
  have hΨ : ContDiff ℝ 1 Ψ := Complex.ofRealCLM.contDiff.comp hψ
  have hΨsupport : Function.support Ψ ⊆ Set.Icc (-T) T :=
    (Function.support_comp_subset Complex.ofReal_zero ψ).trans hψsupport
  have hderiv : deriv Ψ = fun t => ((deriv ψ t : ℝ) : ℂ) := by
    funext t
    exact ((hψ.differentiable (by norm_num) t).hasDerivAt.ofReal_comp).deriv
  have hgram (q s : ℕ × ℕ) :
      (∑ n ∈ S, (χ n : ℂ) * f q n * star (f s n)) =
        ∑ h ∈ J, ∑ k ∈ J, c q h * star (c s k) *
          ∑ n ∈ I, (χ n : ℂ) * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
            (sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h *
              star (sourceTheta r q₀ 1 s.1 s.2 a b₁ b₂ ℓ n k)) := by
    calc
      _ = ∑ n ∈ K, (χ n : ℂ) * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          f q n * star (f s n) := by
        dsimp only [S]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n _
        rcases hcompat n with hn | hn <;> simp [hn]
      _ = ∑ n ∈ I, (χ n : ℂ) * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          f q n * star (f s n) := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro n _ hn
        simp only [hχzero n hn, Complex.ofReal_zero, zero_mul]
      _ = ∑ n ∈ I, ∑ h ∈ J, ∑ k ∈ J,
          c q h * star (c s k) *
            ((χ n : ℂ) * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
              (sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h *
                star (sourceTheta r q₀ 1 s.1 s.2 a b₁ b₂ ℓ n k))) := by
        simp only [f, star_sum, star_mul, Finset.mul_sum,
          mul_assoc, mul_left_comm, mul_comm]
        apply Finset.sum_congr rfl
        intro n _
        exact Finset.sum_comm
      _ = _ := by
        rw [← Finset.sum_comm_cycle]
        simp only [Finset.mul_sum]
  have hconsume (E : (ℕ × ℕ) → (ℕ × ℕ) → ℤ → ℤ → ℝ)
      (hpair : ∀ q ∈ F, ∀ s ∈ F, ∀ h k : ℤ,
        ‖∑ n ∈ I, (χ n : ℂ) * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          (sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h *
            star (sourceTheta r q₀ 1 s.1 s.2 a b₁ b₂ ℓ n k))‖ ≤
              C * (g : ℝ) * E q s h k) :
      V ≤ C * W ^ 4 * (g : ℝ) ^ 2 * (1 + (N₀ : ℝ) / (q₀ : ℝ)) * L ^ 2 *
        ∑ q ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J, E q s h k := by
    have hgrambound (q : ℕ × ℕ) (hq : q ∈ F) (s : ℕ × ℕ) (hs : s ∈ F) :
        ‖∑ n ∈ S, (χ n : ℂ) * f q n * star (f s n)‖ ≤
          L ^ 2 * C * (g : ℝ) * ∑ h ∈ J, ∑ k ∈ J, E q s h k := by
      rw [hgram]
      conv_rhs => simp only [Finset.mul_sum]
      refine norm_sum_le_of_le _ (fun h hh => ?_)
      refine norm_sum_le_of_le _ (fun k hk => ?_)
      have hcoeff : ‖c q h * star (c s k)‖ ≤ L ^ 2 := by
        simpa only [norm_mul, norm_star, pow_two] using
          mul_le_mul (hc q hq h hh) (hc s hs k hk) (norm_nonneg _) hL
      calc
        _ = ‖c q h * star (c s k)‖ * ‖∑ n ∈ I,
            (χ n : ℂ) * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
              (sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h *
                star (sourceTheta r q₀ 1 s.1 s.2 a b₁ b₂ ℓ n k))‖ := norm_mul _ _
        _ ≤ L ^ 2 * (C * (g : ℝ) * E q s h k) :=
          mul_le_mul hcoeff (hpair q hq s hs h k) (norm_nonneg _) (sq_nonneg _)
        _ = _ := by ring
    have henergy : (∑ q ∈ F, ∑ s ∈ F,
        ‖∑ n ∈ S, (χ n : ℂ) * f q n * star (f s n)‖) ≤
          L ^ 2 * C * (g : ℝ) * ∑ q ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J, E q s h k := by
      calc
        _ ≤ ∑ q ∈ F, ∑ s ∈ F,
            L ^ 2 * C * (g : ℝ) * ∑ h ∈ J, ∑ k ∈ J, E q s h k :=
          Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun s hs => hgrambound q hq s hs
        _ = _ := by simp only [Finset.mul_sum]
    have hcs := sourceTheta_finite_weighted_cauchy F S b f χ
      (fun n _ => hψnonneg _) hmajor
    change (∑ q ∈ F, ‖∑ n ∈ γ.support,
      b n * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) * f q n‖) ^ 2 ≤ _
    simp_rw [hleft]
    calc
      _ ≤ (∑ n ∈ S, ‖b n‖ ^ 2) * ∑ q ∈ F, ∑ s ∈ F,
          ‖∑ n ∈ S, (χ n : ℂ) * f q n * star (f s n)‖ := hcs
      _ ≤ ((g : ℝ) * (1 + (N₀ : ℝ) / (q₀ : ℝ)) * W ^ 4) *
          (L ^ 2 * C * (g : ℝ) * ∑ q ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J, E q s h k) :=
        mul_le_mul hmoment henergy (by positivity) (by positivity)
      _ = _ := by ring
  have hΨbound (q s : ℕ × ℕ) : ∀ t : ℝ,
      ‖Ψ t‖ ≤ A₀ * (Real.log (2 * (P q s : ℝ) * N)) ^ (0 : ℝ) ∧
      ‖deriv Ψ t‖ ≤ A₁ * (Real.log (2 * (P q s : ℝ) * N)) ^ (0 : ℝ) := by
    intro t
    simpa only [Ψ, hderiv, Complex.norm_real, Real.norm_eq_abs,
      Real.rpow_zero, mul_one] using hψbound t
  constructor
  · apply hconsume
    intro q hq s hs h k
    have hh := (hcorr r q₀ q.1 q.2 s.1 s.2 a b₁ b₂
      (hF q hq) (hF s hs) ha hb₁ ℓ h k N t₀ hN (hNP q hq s hs)
      Ψ hΨ hΨsupport (hΨbound q s)).2.1
    change _ ≤ C * (P q s : ℝ) ^ ε * (g : ℝ) * _ at hh
    calc
      _ ≤ C * (P q s : ℝ) ^ ε * (g : ℝ) * _ := hh
      _ = _ := by ring
  · intro Y hY
    apply hconsume
    intro q hq s hs h k
    have hh := (hcorr r q₀ q.1 q.2 s.1 s.2 a b₁ b₂
      (hF q hq) (hF s hs) ha hb₁ ℓ h k N t₀ hN (hNP q hq s hs)
      Ψ hΨ hΨsupport (hΨbound q s)).2.2 Y
        (hY q hq).1 (hY q hq).2 (hY s hs).1 (hY s hs).2
    change _ ≤ C * (P q s : ℝ) ^ ε * (g : ℝ) * _ at hh
    calc
      _ ≤ C * (P q s : ℝ) ^ ε * (g : ℝ) * _ := hh
      _ = _ := by ring

set_option maxRecDepth 8192 in
open Classical in
theorem sourceTheta_near_typeII_uniform_power_saving
    (sieveOmega δ ε C T TN A₀ A₁ L : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hε : 0 < ε)
    (hworking : 72 * sieveOmega + 24 * δ < 1)
    (hsmall : ε < δ / 10 ^ 100)
    (hC : 1 ≤ C) (hT : 1 ≤ T) (hTN : 1 ≤ TN)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hL : 0 ≤ L) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M N R Q H γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q →
        x / C ≤ M * N → N = x ^ γ →
        N ≤ C * x ^ (δ + 4 * ε) * R →
        R ≤ C * x ^ (-2 * ε) * N →
        R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε) →
        1 / 2 - 2 * sieveOmega - δ / 2 ≤ γ → γ ≤ 1 / 2 →
      ∀ r q₀ a b₁ b₂ : ℕ,
        R ≤ (r : ℝ) → (r : ℝ) ≤ 2 * R →
        H = x ^ ε * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
      ∀ (F : Finset (ℕ × ℕ)) (J : Finset ℤ),
        (∀ q ∈ F,
          Squarefree (r * q₀ * q.1 * q.2) ∧
          Q ≤ (q₀ * q.1 : ℕ) ∧ (q₀ * q.1 : ℕ) ≤ 2 * Q ∧
          Q ≤ (q₀ * q.2 : ℕ) ∧ (q₀ * q.2 : ℕ) ≤ 2 * Q) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        Nat.Coprime a r → Nat.Coprime b₁ q₀ →
      ∀ (ℓ : ℤ) (t₀ : ℝ) (ψ : ℝ → ℝ),
        ContDiff ℝ 1 ψ → Function.support ψ ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψ t) →
        (∀ t : ℝ, |ψ t| ≤ A₀ ∧ |deriv ψ t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 ⌊TN * N⌋₊ →
        (∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ε / 100)) →
        (∀ n ∈ β.support, 1 ≤ ψ (((n : ℝ) - t₀) / N)) →
      ∀ (c : (ℕ × ℕ) → ℤ → ℂ),
        (∀ q ∈ F, ∀ h ∈ J, ‖c q h‖ ≤ L) →
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      (∑ q ∈ F, ‖∑ n ∈ βℤ.support,
        βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
          (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          ∑ h ∈ J, c q h * sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h‖) ≤
        K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) ^ 2 *
          x ^ (-ε / 4) := by
  norm_num at hsmall
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hTNpos : 0 < TN := zero_lt_one.trans_le hTN
  have hεsmall : ε ≤ 1 / 100 := by
    nlinarith only [hsmall, hworking, hω, hε, hδ]
  have hδsmall : δ + 4 * ε ≤ 1 / 12 := by
    nlinarith only [hsmall, hworking, hω, hε, hδ]
  have hRQexponent : 1 / 2 + 2 * sieveOmega + ε ≤ 7 / 12 := by
    linarith only [hworking, hδ, hεsmall]
  obtain ⟨C₀, hC₀, hphase⟩ := sourceTheta_pair_finite_cauchy_bounds
    T A₀ A₁ 3 (ε / 1000) hT hA₀ hA₁ (by positivity)
  obtain ⟨Xg, hXg, hgcd⟩ := sourceSignedProduct_pair_gcd_sum_uniform
    10 (ε / 100) (by norm_num) (by positivity)
  obtain ⟨Xc, hXc⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_ge_atTop (100 * C))
  let K := Real.sqrt (2600 * C₀ * (1 + TN) * L ^ 2 * C ^ 12 + 1)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, max 1 (max Xg Xc), hK, le_max_left _ _, ?_⟩
  intro x hx M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQ hγlo hγhi
    r q₀ a b₁ b₂ hRr hrR hH hHone F J hF hJ ha hb₁ ℓ t₀ ψ hψ hψs hψ0 hψb
    β hβs hβ hψmajor c hc βℤ
  have hxone : 1 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hxg : Xg ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxc : Xc ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hxlarge : 100 * C ≤ x ^ (1 / 100 : ℝ) := hXc x hxc
  by_cases hFempty : F = ∅
  · simp only [hFempty, Finset.sum_empty]
    positivity
  have hγlower : 5 / 12 ≤ γ := by linarith only [hγlo, hworking, hω, hδ]
  let P : (ℕ × ℕ) → (ℕ × ℕ) → ℕ := fun t s =>
    Nat.lcm (r * q₀ * t.1 * t.2) (r * q₀ * s.1 * s.2)
  let HN : ℕ := ⌊2 * H⌋₊
  let KN : ℕ := ⌊4 * Q ^ 2 / (q₀ : ℝ) ^ 2⌋₊
  obtain ⟨hq₀, hq₀N, hrx, hPbounds, hJcard, hFcard, hHK, hHKx, hJnat, hFnat⟩ :=
    sourceHighGamma_near_geometry sieveOmega δ ε C x M N R Q H γ r q₀ F J
      hC hxone hxlarge hε hεsmall hδsmall hRQexponent hM hN hR hQ
      hMN hNγ hNR hRN hRQ hγlower hγhi hRr hrR hH hHone
      (Finset.nonempty_iff_ne_empty.mpr hFempty) hF hJ
  have hq₀R : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hq₀one : 1 ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hrpos : 0 < (r : ℝ) := hR.trans_le hRr
  have hrnat : 0 < r := by exact_mod_cast hrpos
  have hHpos : 0 < H := zero_lt_one.trans_le hHone
  have hPscale (t : ℕ × ℕ) (ht : t ∈ F) (s : ℕ × ℕ) (hs : s ∈ F) :
      N ≤ (P t s : ℝ) ^ (3 : ℝ) ∧ (P t s : ℝ) ≤ x ^ (10 : ℝ) :=
    ⟨(hPbounds t ht s hs).1, (hPbounds t ht s hs).2.1⟩
  have hPsqrt (t : ℕ × ℕ) (ht : t ∈ F) (s : ℕ × ℕ) (hs : s ∈ F) :
      Real.sqrt ((P t s / q₀ : ℕ) : ℝ) ≤ 6 * Real.sqrt R * Q ^ 2 / (q₀ : ℝ) ^ 2 :=
    (hPbounds t ht s hs).2.2
  let D : ℝ := x ^ (ε / 100)
  have hDpos : 0 < D := Real.rpow_pos_of_pos hxpos _
  have hDone : 1 ≤ D := Real.one_le_rpow hxone (by positivity)
  have hPε (t : ℕ × ℕ) (ht : t ∈ F) (s : ℕ × ℕ) (hs : s ∈ F) :
      (P t s : ℝ) ^ (ε / 1000) ≤ D := by
    calc
      _ ≤ (x ^ (10 : ℝ)) ^ (ε / 1000) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (hPscale t ht s hs).2 (by positivity)
      _ = D := by rw [← Real.rpow_mul hxpos.le]; congr 1; ring
  let G : ℝ := ∑ t ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J,
    (Int.gcd (r : ℤ) (h * (s.1 : ℤ) * (s.2 : ℤ) -
      k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ)
  have hG : G ≤ D * (5 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
      (8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 + 2 * R) := by
    have hraw := hgcd x hxg r HN KN hrnat hrx hHKx J F hJnat hFnat
    have heq : G = ∑ h ∈ J, ∑ s ∈ F, ∑ k ∈ J, ∑ t ∈ F,
        (Int.gcd (h * (s.1 : ℤ) * (s.2 : ℤ) -
          k * (t.1 : ℤ) * (t.2 : ℤ)) (r : ℤ) : ℝ) := by
      calc
        G = ∑ s ∈ F, ∑ t ∈ F, ∑ h ∈ J, ∑ k ∈ J,
            (Int.gcd (r : ℤ) (h * (s.1 : ℤ) * (s.2 : ℤ) -
              k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ) := Finset.sum_comm
        _ = ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J, ∑ t ∈ F,
            (Int.gcd (r : ℤ) (h * (s.1 : ℤ) * (s.2 : ℤ) -
              k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ) := by
          apply Finset.sum_congr rfl
          intro s _
          exact Finset.sum_comm_cycle.symm
        _ = ∑ h ∈ J, ∑ s ∈ F, ∑ k ∈ J, ∑ t ∈ F,
            (Int.gcd (r : ℤ) (h * (s.1 : ℤ) * (s.2 : ℤ) -
              k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ) := Finset.sum_comm
        _ = _ := by simp only [Int.gcd_comm]
    rw [heq]
    apply hraw.trans
    change D * (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ)) ≤ _
    gcongr
  let B : ℝ := 6 * Real.sqrt R * Q ^ 2 / (q₀ : ℝ) ^ 2
  let A : ℝ := (N / (q₀ : ℝ) / (r : ℝ))
  let E : ℝ := ∑ t ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J,
    (P t s : ℝ) ^ (ε / 1000) *
      (Real.sqrt ((P t s / q₀ : ℕ) : ℝ) +
        (N / (q₀ : ℝ)) *
          ((Int.gcd (r : ℤ) (h * (s.1 : ℤ) * (s.2 : ℤ) -
            k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ) / (r : ℝ)))
  have hEsum : E ≤ D *
      ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * B + A * G) := by
    calc
      E ≤ ∑ t ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J,
          D * (B + A * (Int.gcd (r : ℤ)
            (h * (s.1 : ℤ) * (s.2 : ℤ) -
              k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ)) := by
        apply Finset.sum_le_sum
        intro t ht
        apply Finset.sum_le_sum
        intro s hs
        apply Finset.sum_le_sum
        intro h _
        apply Finset.sum_le_sum
        intro k _
        apply mul_le_mul (hPε t ht s hs) ?_ (by positivity) hDpos.le
        have hh := hPsqrt t ht s hs
        simpa only [A, B, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, add_comm] using
          (add_le_add_right) hh ((N / (q₀ : ℝ)) *
            ((Int.gcd (r : ℤ) (h * (s.1 : ℤ) * (s.2 : ℤ) -
              k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ) / (r : ℝ)))
      _ = _ := sourceHighGamma_four_sum_affine F J D B A
        (fun t s h k => (Int.gcd (r : ℤ)
          (h * (s.1 : ℤ) * (s.2 : ℤ) - k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ))
  have hEbound : E ≤ D ^ 2 *
      ((5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B +
        A * (5 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
          (8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 + 2 * R)) := by
    apply hEsum.trans
    have hB0 : 0 ≤ B := by dsimp only [B]; positivity
    have hA0 : 0 ≤ A := by dsimp only [A]; positivity
    have hcards : (J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * B ≤
        (5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hJcard 2)
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hFcard 2) (sq_nonneg _) (sq_nonneg _)) hB0
    calc
      D * ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * B + A * G) ≤
          D * ((5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B +
            A * (D * (5 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
              (8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 + 2 * R))) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hcards (mul_le_mul_of_nonneg_left hG hA0)) hDpos.le
      _ ≤ D * (D *
          ((5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B +
            A * (5 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
              (8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 + 2 * R))) := by
        have hh : (5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B ≤
            D * ((5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B) :=
          le_mul_of_one_le_left (by positivity) hDone
        nlinarith only [mul_le_mul_of_nonneg_left hh hDpos.le]
      _ = _ := by ring
  let U : ℝ := ∑ t ∈ F, ‖∑ n ∈ βℤ.support,
    βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
      (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
      ∑ h ∈ J, c t h * sourceTheta r q₀ 1 t.1 t.2 a b₁ b₂ ℓ n h‖
  let g : ℝ := (Int.gcd (q₀ : ℤ) ℓ : ℝ)
  let Z : ℝ := Q ^ 2 * N * g / (q₀ : ℝ) ^ 2
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hg : 0 ≤ g := Nat.cast_nonneg _
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hraw := (hphase r q₀ a b₁ b₂ ⌊TN * N⌋₊ F J
    (fun t ht => (hF t ht).1) ha hb₁ ℓ N t₀ D L hq₀N hDpos.le hL
    (fun t ht s hs => (hPscale t ht s hs).1) ψ hψ hψs hψ0 hψb
    β hβs hβ hψmajor c hc).1
  change U ^ 2 ≤ C₀ * D ^ 4 * g ^ 2 *
    (1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ)) * L ^ 2 * E at hraw
  have hmass : 1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ) ≤ (1 + TN) * N / (q₀ : ℝ) := by
    have hf := Nat.floor_le (show 0 ≤ TN * N by positivity)
    calc
      _ ≤ N / (q₀ : ℝ) + (TN * N) / (q₀ : ℝ) :=
        (add_le_add) ((one_le_div hq₀R).mpr hq₀N)
          (div_le_div_of_nonneg_right hf hq₀R.le)
      _ = _ := by ring
  have hscale := (sourceHighGamma_scale_envelopes sieveOmega δ ε C x M N R Q H
    (q₀ : ℝ) γ hω hδ hε hworking (by norm_num at ⊢; exact hsmall) hC hxone hM hN hR hQ hq₀one
    hMN hNγ hNR hRN hRQ hH hγhi).1 hγlo
  rw [← Real.sqrt_eq_rpow] at hscale
  have hnormalized := sourceHighGamma_normalized_completion_envelope
    H N R Q (r : ℝ) (q₀ : ℝ) (C ^ 12 * x ^ (-ε)) hHpos.le hN hR hQ hRr hq₀one
      hscale.1 hscale.2.1 hscale.2.2
  have hE0 : 0 ≤ E := by dsimp only [E]; positivity
  have hUfinal : U ^ 2 ≤
      (2600 * C₀ * (1 + TN) * L ^ 2 * C ^ 12) * Z ^ 2 * D ^ 6 * x ^ (-ε) := by
    apply hraw.trans
    calc
      C₀ * D ^ 4 * g ^ 2 * (1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ)) * L ^ 2 * E ≤
          C₀ * D ^ 4 * g ^ 2 * ((1 + TN) * N / (q₀ : ℝ)) * L ^ 2 *
            (D ^ 2 * ((5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B +
              A * (5 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
                (8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 + 2 * R))) := by
        gcongr
      _ = (C₀ * (1 + TN) * L ^ 2 * g ^ 2 * D ^ 6) *
          ((N / (q₀ : ℝ)) *
            ((5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B +
              A * (5 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
                (8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 + 2 * R))) := by ring
      _ ≤ (C₀ * (1 + TN) * L ^ 2 * g ^ 2 * D ^ 6) *
          (2600 * (Q ^ 2 * N / (q₀ : ℝ) ^ 2) ^ 2 * (C ^ 12 * x ^ (-ε))) :=
        mul_le_mul_of_nonneg_left hnormalized (by positivity)
      _ = _ := by dsimp only [Z]; ring
  have hpower : D ^ 6 * x ^ (-ε) ≤ x ^ (-ε / 2) := by
    calc
      D ^ 6 * x ^ (-ε) = x ^ (6 * (ε / 100) - ε) := by
        dsimp only [D]
        rw [← Real.rpow_mul_natCast hxpos.le, ← Real.rpow_add hxpos]
        congr 1
        ring
      _ ≤ x ^ (-ε / 2) := Real.rpow_le_rpow_of_exponent_le hxone (by linarith only [hε])
  have hKsq : K ^ 2 = 2600 * C₀ * (1 + TN) * L ^ 2 * C ^ 12 + 1 := by
    exact Real.sq_sqrt (by positivity)
  have hsq : U ^ 2 ≤ (K * Z * x ^ (-ε / 4)) ^ 2 := by
    calc
      U ^ 2 ≤ (2600 * C₀ * (1 + TN) * L ^ 2 * C ^ 12) * Z ^ 2 *
          (D ^ 6 * x ^ (-ε)) := by simpa only [mul_assoc] using hUfinal
      _ ≤ K ^ 2 * Z ^ 2 * x ^ (-ε / 2) := by
        gcongr
        · rw [hKsq]
          linarith
      _ = _ := by
        rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hxpos.le]
        congr 1
        ring_nf
  have hfinal : U ≤ K * Z * x ^ (-ε / 4) :=
    (sq_le_sq₀ hU (by positivity)).mp hsq
  change U ≤ _
  convert hfinal using 1
  dsimp only [Z, g]
  ring

open Classical in
theorem sourceTheta_split_fiber_dense_cauchy_bound
    (T A₀ A₁ κ η : ℝ)
    (hT : 1 ≤ T) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (hκ : 0 < κ) (hη : 0 < η) :
    ∃ C X : ℝ, 0 < C ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ r q₀ u q₂ a b₁ b₂ N₀ H K : ℕ,
        0 < r → 0 < q₀ → 0 < u → 0 < q₂ →
        (r : ℝ) ≤ x ^ κ → (H : ℝ) * (K : ℝ) ≤ x ^ κ →
        (r : ℝ) * (q₀ : ℝ) * (u : ℝ) * (K : ℝ) ^ 2 * (q₂ : ℝ) ≤ x ^ κ →
      ∀ (F : Finset ℕ) (J : Finset ℤ),
        (∀ v ∈ F, 0 < v ∧ v ≤ K ∧ Squarefree (r * q₀ * (u * v) * q₂)) →
        (∀ h ∈ J, h ≠ 0 ∧ -(H : ℤ) ≤ h ∧ h ≤ (H : ℤ)) →
        Nat.Coprime a r → Nat.Coprime b₁ q₀ →
      ∀ (ℓ : ℤ) (N t₀ W L : ℝ),
        (q₀ : ℝ) ≤ N → N ≤ (r : ℝ) ^ (3 : ℝ) → 0 ≤ W → 0 ≤ L →
      ∀ (Y : Set.Ici (1 : ℝ)),
        (∀ v ∈ F,
          Nonempty (DenseDivisibilityWitness
            Y 1 (r * q₀ * (u * v))) ∧
          Nonempty (DenseDivisibilityWitness
            Y 1 (r * q₀ * q₂))) →
      ∀ (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ →
        Function.support ψ ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψ t) →
        (∀ t : ℝ, |ψ t| ≤ A₀ ∧ |deriv ψ t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 N₀ →
        (∀ n ∈ β.support, ‖β n‖ ≤ W) →
        (∀ n ∈ β.support, 1 ≤ ψ (((n : ℝ) - t₀) / N)) →
      ∀ (c : ℕ → ℤ → ℂ), (∀ v ∈ F, ∀ h ∈ J, ‖c v h‖ ≤ L) →
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      let P₀ : ℝ := (r : ℝ) * (q₀ : ℝ) * (u : ℝ) * (K : ℝ) ^ 2 * (q₂ : ℝ)
      (∑ v ∈ F, ‖∑ n ∈ βℤ.support,
        βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
          (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          ∑ h ∈ J, c v h * sourceTheta r q₀ 1 (u * v) q₂ a b₁ b₂ ℓ n h‖) ^ 2 ≤
        C * W ^ 4 * (Int.gcd (q₀ : ℤ) ℓ : ℝ) ^ 2 *
          (1 + (N₀ : ℝ) / (q₀ : ℝ)) * L ^ 2 * x ^ η *
          ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 *
              (Real.sqrt (N / (q₀ : ℝ)) * (P₀ * (Y : ℝ)) ^ (1 / 6 : ℝ)) +
            (N / (q₀ : ℝ) / (r : ℝ)) *
              (x ^ η * (J.card : ℝ) * (F.card : ℝ) *
                ((H : ℝ) * (K : ℝ) + (r : ℝ)))) := by
  obtain ⟨C, hC, hphase⟩ := sourceTheta_pair_finite_cauchy_bounds
    T A₀ A₁ 3 (η / κ) hT hA₀ hA₁ (div_pos hη hκ)
  obtain ⟨X, hX, hgcd⟩ := sourceSignedProduct_pair_gcd_sum_uniform κ η hκ hη
  refine ⟨C, X, hC, hX, ?_⟩
  intro x hx r q₀ u q₂ a b₁ b₂ N₀ H K hr hq₀ hu hq₂ hrx hHKx hP₀x
    F J hF hJ ha hb₁ ℓ N t₀ W L hN hNr hW hL Y hY ψ hψ hψs hψ0 hψb
    β hβs hβ hψmajor c hc βℤ P₀
  have hxone : 1 ≤ x := hX.trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr
  have hq₀pos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hNpos : 0 < N := hq₀pos.trans_le hN
  have hYpos : 0 < (Y : ℝ) := zero_lt_one.trans_le Y.property
  by_cases hFempty : F = ∅
  · simp only [hFempty, Finset.sum_empty, zero_pow (by decide : 2 ≠ 0),
      Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero, add_zero, le_refl]
  obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
  have hK : 0 < K := (hF v₀ hv₀).1.trans_le (hF v₀ hv₀).2.1
  have hP₀pos : 0 < P₀ := by dsimp only [P₀]; positivity
  let f : ℕ → ℕ × ℕ := fun v => (u * v, q₂)
  let Fq : Finset (ℕ × ℕ) := F.image f
  have hfinj : Function.Injective f := by
    intro v w hvw
    exact Nat.eq_of_mul_eq_mul_left hu (congrArg Prod.fst hvw)
  have hsum (g : (ℕ × ℕ) → ℝ) :
      (∑ q ∈ Fq, g q) = ∑ v ∈ F, g (f v) :=
    Finset.sum_image (fun _ _ _ _ hvw => hfinj hvw)
  have hFq (q : ℕ × ℕ) (hq : q ∈ Fq) : Squarefree (r * q₀ * q.1 * q.2) := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact (hF v hv).2.2
  have hYq (q : ℕ × ℕ) (hq : q ∈ Fq) :
      Nonempty (DenseDivisibilityWitness Y 1 (r * q₀ * q.1)) ∧
      Nonempty (DenseDivisibilityWitness Y 1 (r * q₀ * q.2)) := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact hY v hv
  let P : ℕ → ℕ → ℕ := fun v w =>
    Nat.lcm (r * q₀ * (u * v) * q₂) (r * q₀ * (u * w) * q₂)
  have hP (v : ℕ) (hv : v ∈ F) (w : ℕ) (hw : w ∈ F) :
      0 < P v w ∧ (r : ℝ) ≤ (P v w : ℝ) ∧ (P v w : ℝ) ≤ P₀ := by
    have hvpos : 0 < v := (hF v hv).1
    have hwpos : 0 < w := (hF w hw).1
    have hp : 0 < P v w := Nat.pos_of_ne_zero
      (Nat.lcm_ne_zero (hF v hv).2.2.ne_zero (hF w hw).2.2.ne_zero)
    have hdr : r ∣ P v w :=
      (show r ∣ r * q₀ * (u * v) * q₂ from ⟨q₀ * (u * v) * q₂, by ring⟩).trans
        (Nat.dvd_lcm_left _ _)
    have hdP : P v w ∣ r * q₀ * u * v * w * q₂ := by
      apply Nat.lcm_dvd
      · exact ⟨w, by ring⟩
      · exact ⟨v, by ring⟩
    refine ⟨hp, by exact_mod_cast Nat.le_of_dvd hp hdr, ?_⟩
    calc
      (P v w : ℝ) ≤ ((r * q₀ * u * v * w * q₂ : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (by positivity) hdP
      _ = (r : ℝ) * (q₀ : ℝ) * (u : ℝ) * ((v : ℝ) * (w : ℝ)) * (q₂ : ℝ) := by
        push_cast
        ring
      _ ≤ P₀ := by
        dsimp only [P₀]
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul (Nat.cast_le.mpr (hF v hv).2.1)
              (Nat.cast_le.mpr (hF w hw).2.1) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (by positivity)) (Nat.cast_nonneg q₂)
  have hNP (q : ℕ × ℕ) (hq : q ∈ Fq) (s : ℕ × ℕ) (hs : s ∈ Fq) :
      N ≤ (Nat.lcm (r * q₀ * q.1 * q.2) (r * q₀ * s.1 * s.2) : ℝ) ^ (3 : ℝ) := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
    exact hNr.trans (Real.rpow_le_rpow hrpos.le (hP v hv w hw).2.1 (by norm_num))
  have hPη (v : ℕ) (hv : v ∈ F) (w : ℕ) (hw : w ∈ F) :
      (P v w : ℝ) ^ (η / κ) ≤ x ^ η := by
    calc
      _ ≤ (x ^ κ) ^ (η / κ) := Real.rpow_le_rpow (Nat.cast_nonneg _)
        ((hP v hv w hw).2.2.trans hP₀x) (div_nonneg hη.le hκ.le)
      _ = x ^ η := by rw [← Real.rpow_mul hxpos.le]; congr 1; field_simp
  have hcop : Int.gcd ((u * q₂ : ℕ) : ℤ) (r : ℤ) = 1 := by
    have hsf : Squarefree (r * (u * q₂)) := by
      have hh : Squarefree ((r * (u * q₂)) * (q₀ * v₀)) := by
        convert (hF v₀ hv₀).2.2 using 1
        ring
      exact hh.of_mul_left
    have hh := (Nat.coprime_of_squarefree_mul hsf).symm.gcd_eq_one
    simpa only [Int.gcd_natCast_natCast] using hh
  have hdet (v w : ℕ) (h k : ℤ) :
      Int.gcd (r : ℤ) (h * ((u * w : ℕ) : ℤ) * (q₂ : ℤ) -
        k * ((u * v : ℕ) : ℤ) * (q₂ : ℤ)) =
      Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) := by
    rw [Int.gcd_comm]
    have heq : h * ((u * w : ℕ) : ℤ) * (q₂ : ℤ) -
        k * ((u * v : ℕ) : ℤ) * (q₂ : ℤ) =
        ((u * q₂ : ℕ) : ℤ) * (h * (w : ℤ) - k * (v : ℤ)) := by push_cast; ring
    rw [heq, Int.gcd_mul_right_left_of_gcd_eq_one hcop]
  let F₁ : Finset (ℕ × ℕ) := F.image (fun v => (v, 1))
  have hsum₁ (g : (ℕ × ℕ) → ℝ) :
      (∑ q ∈ F₁, g q) = ∑ v ∈ F, g (v, 1) :=
    Finset.sum_image (fun _ _ _ _ hvw => congrArg Prod.fst hvw)
  have hcard₁ : F₁.card = F.card :=
    Finset.card_image_of_injective F (fun _ _ hvw => congrArg Prod.fst hvw)
  have hG₁ := hgcd x hx r H K hr hrx hHKx J F₁ hJ (by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨(hF v hv).1, by norm_num, by simpa using (hF v hv).2.1⟩)
  simp_rw [hsum₁] at hG₁
  simp only [Nat.cast_one, mul_one, hcard₁] at hG₁
  let G : ℝ := ∑ v ∈ F, ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J,
    (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ)
  have hG : G ≤ x ^ η * (J.card : ℝ) * (F.card : ℝ) *
      ((H : ℝ) * (K : ℝ) + (r : ℝ)) := by
    have heq : G = ∑ h ∈ J, ∑ w ∈ F, ∑ k ∈ J, ∑ v ∈ F,
        (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) := by
      calc
        G = ∑ w ∈ F, ∑ v ∈ F, ∑ h ∈ J, ∑ k ∈ J,
            (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) := Finset.sum_comm
        _ = ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J, ∑ v ∈ F,
            (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) := by
          apply Finset.sum_congr rfl
          intro w _
          exact Finset.sum_comm_cycle.symm
        _ = _ := Finset.sum_comm
    rw [heq]
    exact hG₁
  let c' : (ℕ × ℕ) → ℤ → ℂ := fun q h => c (q.1 / u) h
  have hc' (q : ℕ × ℕ) (hq : q ∈ Fq) (h : ℤ) (hh : h ∈ J) : ‖c' q h‖ ≤ L := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    simpa only [c', f, Nat.mul_div_cancel_left _ hu] using hc v hv h hh
  have hraw := (hphase r q₀ a b₁ b₂ N₀ Fq J hFq ha hb₁ ℓ N t₀ W L
    hN hW hL hNP ψ hψ hψs hψ0 hψb β hβs hβ hψmajor c' hc').2 Y hYq
  simp_rw [hsum] at hraw
  simp only [f, c', Nat.mul_div_cancel_left _ hu] at hraw
  change _ ≤ C * W ^ 4 * (Int.gcd (q₀ : ℤ) ℓ : ℝ) ^ 2 *
    (1 + (N₀ : ℝ) / (q₀ : ℝ)) * L ^ 2 *
      ∑ v ∈ F, ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J,
        (P v w : ℝ) ^ (η / κ) *
          (Real.sqrt (N / (q₀ : ℝ)) * ((P v w : ℝ) * (Y : ℝ)) ^ (1 / 6 : ℝ) +
            (N / (q₀ : ℝ)) * ((Int.gcd (r : ℤ)
              (h * ((u * w : ℕ) : ℤ) * (q₂ : ℤ) -
                k * ((u * v : ℕ) : ℤ) * (q₂ : ℤ)) : ℝ) / (r : ℝ))) at hraw
  simp_rw [hdet] at hraw
  let B : ℝ := Real.sqrt (N / (q₀ : ℝ)) * (P₀ * (Y : ℝ)) ^ (1 / 6 : ℝ)
  let A : ℝ := N / (q₀ : ℝ) / (r : ℝ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hmain : (∑ v ∈ F, ‖∑ n ∈ βℤ.support,
      βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
        (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
        ∑ h ∈ J, c v h * sourceTheta r q₀ 1 (u * v) q₂ a b₁ b₂ ℓ n h‖) ^ 2 ≤
      C * W ^ 4 * (Int.gcd (q₀ : ℤ) ℓ : ℝ) ^ 2 *
      (1 + (N₀ : ℝ) / (q₀ : ℝ)) * L ^ 2 *
      ∑ v ∈ F, ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J,
        x ^ η * (B + A * (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ)) := by
    apply hraw.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro v hv
    apply Finset.sum_le_sum
    intro w hw
    apply Finset.sum_le_sum
    intro h _
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul (hPη v hv w hw) ?_ (by positivity) (Real.rpow_nonneg hxpos.le _)
    have hroot : Real.sqrt (N / (q₀ : ℝ)) *
        ((P v w : ℝ) * (Y : ℝ)) ^ (1 / 6 : ℝ) ≤ B := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right (hP v hv w hw).2.2 (zero_le_one.trans Y.property))
        (by norm_num)
    have hmean : (N / (q₀ : ℝ)) *
        ((Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) / (r : ℝ)) =
        A * (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) := by
      dsimp only [A]
      ring
    rw [hmean]
    exact add_le_add hroot le_rfl
  have hsumAffine : (∑ v ∈ F, ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J,
        x ^ η * (B + A * (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ))) =
      x ^ η * ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * B + A * G) :=
    sourceHighGamma_four_sum_affine F J (x ^ η) B A
      (fun v w h k => (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ))
  rw [hsumAffine] at hmain
  apply hmain.trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hG hA)

set_option maxRecDepth 8192 in
open Classical in
theorem sourceTheta_split_typeI_uniform_power_saving
    (sieveOmega δ ε C T TN A₀ A₁ L : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hε : 0 < ε)
    (hworking : 72 * sieveOmega + 24 * δ < 1) (hsmall : ε < δ / 10 ^ 100)
    (hC : 1 ≤ C) (hT : 1 ≤ T) (hTN : 1 ≤ TN)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hL : 0 ≤ L) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M N R Q H V γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q → 0 < V →
        x / C ≤ M * N → N = x ^ γ →
        N ≤ C * x ^ (δ + 4 * ε) * R →
        R ≤ C * x ^ (-2 * ε) * N →
        R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε) →
        1 / 4 + 14 * sieveOmega + 4 * δ + 100 * ε ≤ γ →
        γ ≤ 1 / 2 - 2 * sieveOmega - δ / 2 →
      ∀ r q₀ u q₂ a b₁ b₂ : ℕ,
        R ≤ (r : ℝ) → (r : ℝ) ≤ 2 * R →
        H = x ^ ε * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
        (u : ℝ) * V ≤ C * Q / (q₀ : ℝ) →
        (q₀ : ℝ) * (q₂ : ℝ) ≤ C * Q →
        x ^ (5 * ε) * H / (q₀ : ℝ) ≤ C * V →
        V ≤ C * x ^ (δ + 5 * ε) * H →
      ∀ (F : Finset ℕ) (J : Finset ℤ),
        (∀ v ∈ F, 0 < v ∧ (v : ℝ) ≤ C * V ∧ Squarefree (r * q₀ * (u * v) * q₂)) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        Nat.Coprime a r → Nat.Coprime b₁ q₀ →
      ∀ (ℓ : ℤ) (t₀ : ℝ) (Y : Set.Ici (1 : ℝ)), (Y : ℝ) ≤ x ^ δ →
        (∀ v ∈ F,
          Nonempty (DenseDivisibilityWitness
            Y 1 (r * q₀ * (u * v))) ∧
          Nonempty (DenseDivisibilityWitness
            Y 1 (r * q₀ * q₂))) →
      ∀ (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ → Function.support ψ ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψ t) →
        (∀ t : ℝ, |ψ t| ≤ A₀ ∧ |deriv ψ t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 ⌊TN * N⌋₊ →
        (∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ε / 100)) →
        (∀ n ∈ β.support, 1 ≤ ψ (((n : ℝ) - t₀) / N)) →
      ∀ (c : ℕ → ℤ → ℂ), (∀ v ∈ F, ∀ h ∈ J, ‖c v h‖ ≤ L) →
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      (∑ v ∈ F, ‖∑ n ∈ βℤ.support,
        βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
          (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          ∑ h ∈ J, c v h * sourceTheta r q₀ 1 (u * v) q₂ a b₁ b₂ ℓ n h‖) ≤
        K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * V * x ^ (-2 * ε) := by
  norm_num at hsmall
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hTNpos : 0 < TN := zero_lt_one.trans_le hTN
  have hεδ : 1000 * ε ≤ δ := by
    nlinarith only [hsmall, hε]
  have hεsmall : ε ≤ 1 / 100 := by linarith only [hεδ, hworking, hω, hδ]
  have hδsmall : δ + 4 * ε ≤ 1 / 12 := by linarith only [hεδ, hworking, hω, hδ]
  have hδ₅ : δ + 5 * ε ≤ 1 / 10 := by linarith only [hεδ, hworking, hω, hδ]
  have hRQexponent : 1 / 2 + 2 * sieveOmega + ε ≤ 7 / 12 := by
    linarith only [hworking, hδ, hεsmall]
  obtain ⟨C₀, X₀, hC₀, hX₀, hraw⟩ := sourceTheta_split_fiber_dense_cauchy_bound
    T A₀ A₁ 10 (ε / 100) hT hA₀ hA₁ (by norm_num) (by positivity)
  obtain ⟨Xc, hXc⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_ge_atTop (100 * C))
  let K := Real.sqrt (65 * C₀ * (1 + TN) * L ^ 2 * C ^ 15 + 1)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, max 1 (max X₀ Xc), hK, le_max_left _ _, ?_⟩
  intro x hx M N R Q H V γ hM hN hR hQ hV hMN hNγ hNR hRN hRQ hγlo hγcut
    r q₀ u q₂ a b₁ b₂ hRr hrR hH hHone huV hq₂Q hVlower hVupper F J hF hJ
    ha hb₁ ℓ t₀ Y hYx hY ψ hψ hψs hψ0 hψb β hβs hβ hψmajor c hc βℤ
  have hxone : 1 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hx₀ : X₀ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxc : Xc ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hxlarge : 100 * C ≤ x ^ (1 / 100 : ℝ) := hXc x hxc
  by_cases hFempty : F = ∅
  · simp only [hFempty, Finset.sum_empty]
    positivity
  obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
  have hsf := (hF v₀ hv₀).2.2
  have hq₀ : 0 < q₀ := Nat.pos_of_ne_zero hsf.of_mul_left.of_mul_left.of_mul_right.ne_zero
  have hu : 0 < u := Nat.pos_of_ne_zero hsf.of_mul_left.of_mul_right.of_mul_left.ne_zero
  have hq₂ : 0 < q₂ := Nat.pos_of_ne_zero hsf.of_mul_right.ne_zero
  have hqpos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hqone : 1 ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hrpos : 0 < (r : ℝ) := hR.trans_le hRr
  have hrnat : 0 < r := by exact_mod_cast hrpos
  have hHpos : 0 < H := zero_lt_one.trans_le hHone
  have hγlower : 1 / 4 ≤ γ := by linarith only [hγlo, hω, hδ, hε]
  have hγhi : γ ≤ 1 / 2 := by linarith only [hγcut, hω, hδ]
  let HN : ℕ := ⌊2 * H⌋₊
  let KN : ℕ := ⌊C * V⌋₊
  let P₀ : ℝ := (r : ℝ) * (q₀ : ℝ) * (u : ℝ) * (KN : ℝ) ^ 2 * (q₂ : ℝ)
  obtain ⟨hqN, hNr, hrx, hHKx, hPx, hPupper, hHK⟩ :=
    sourceHighGamma_split_geometry sieveOmega δ ε C x M N R Q H V γ r q₀ u q₂ hω.le hδ.le
      hC hxone hxlarge hε hεsmall hδsmall hδ₅ hRQexponent hM hN hR hQ hV hq₀ hu hq₂
      hMN hNγ hNR hRN hRQ hγlo hγlower hγhi hRr hrR hH hHone huV hq₂Q hVupper
  have hHN : (HN : ℝ) ≤ 2 * H := Nat.floor_le (by positivity)
  have hKN : (KN : ℝ) ≤ C * V := Nat.floor_le (by positivity)
  have hFnat (v : ℕ) (hv : v ∈ F) : 0 < v ∧ v ≤ KN ∧ Squarefree (r * q₀ * (u * v) * q₂) :=
    ⟨(hF v hv).1, (Nat.le_floor_iff (by positivity)).mpr (hF v hv).2.1, (hF v hv).2.2⟩
  have hKNpos : 0 < KN := (hFnat v₀ hv₀).1.trans_le (hFnat v₀ hv₀).2.1
  have hPpos : 0 < P₀ := by dsimp only [P₀]; positivity
  have hJnat (h : ℤ) (hh : h ∈ J) : h ≠ 0 ∧ -(HN : ℤ) ≤ h ∧ h ≤ (HN : ℤ) := by
    have hreal : (h.natAbs : ℝ) ≤ 2 * H := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact (hJ h hh).2
    have habs : h.natAbs ≤ HN := (Nat.le_floor_iff (by positivity)).mpr hreal
    exact ⟨(hJ h hh).1, by omega, by omega⟩
  have hFcard : (F.card : ℝ) ≤ C * V := by
    have hsub : F ⊆ Finset.Icc 1 KN := fun v hv =>
      Finset.mem_Icc.mpr ⟨(hFnat v hv).1, (hFnat v hv).2.1⟩
    have hh : F.card ≤ KN := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hh).trans hKN
  have hJcard : (J.card : ℝ) ≤ 5 * H := by
    have hsub : J ⊆ Finset.Icc (-(HN : ℤ)) (HN : ℤ) :=
      fun h hh => Finset.mem_Icc.mpr (hJnat h hh).2
    have hcard := Int.card_Icc_of_le (a := -(HN : ℤ)) (b := (HN : ℤ)) (by omega)
    have hcardR : ((Finset.Icc (-(HN : ℤ)) (HN : ℤ)).card : ℝ) =
        (HN : ℝ) + 1 - (-(HN : ℝ)) := by exact_mod_cast hcard
    have hh : (J.card : ℝ) ≤ ((Finset.Icc (-(HN : ℤ)) (HN : ℤ)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith only [hh, hcardR, hHN, hHone]
  let D : ℝ := x ^ (ε / 100)
  have hDpos : 0 < D := Real.rpow_pos_of_pos hxpos _
  have hDone : 1 ≤ D := Real.one_le_rpow hxone (by positivity)
  let A : ℝ := Real.sqrt (N / (q₀ : ℝ)) * (P₀ * (Y : ℝ)) ^ (1 / 6 : ℝ)
  let B : ℝ := N / (q₀ : ℝ) / (r : ℝ)
  have hYpos : 0 < (Y : ℝ) := zero_lt_one.trans_le Y.property
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have hS0 : 0 ≤ (J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A +
      B * (D * (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ))) :=
    (add_nonneg) (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hA0)
      (mul_nonneg hB0 (mul_nonneg
        (mul_nonneg (mul_nonneg hDpos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))))
  let U : ℝ := ∑ v ∈ F, ‖∑ n ∈ βℤ.support,
    βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
      (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
      ∑ h ∈ J, c v h * sourceTheta r q₀ 1 (u * v) q₂ a b₁ b₂ ℓ n h‖
  let g : ℝ := (Int.gcd (q₀ : ℤ) ℓ : ℝ)
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hg : 0 ≤ g := Nat.cast_nonneg _
  have hbound := hraw x hx₀ r q₀ u q₂ a b₁ b₂ ⌊TN * N⌋₊ HN KN
    hrnat hq₀ hu hq₂ hrx hHKx hPx F J hFnat hJnat ha hb₁
    ℓ N t₀ D L hqN hNr hDpos.le hL Y hY ψ hψ hψs hψ0 hψb β hβs hβ hψmajor c hc
  clear hraw
  change U ^ 2 ≤ C₀ * D ^ 4 * g ^ 2 * (1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ)) * L ^ 2 * D *
    ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A +
      B * (D * (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ)))) at hbound
  have hmass : 1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ) ≤ (1 + TN) * N / (q₀ : ℝ) := by
    have hf := Nat.floor_le (show 0 ≤ TN * N by positivity)
    calc
      _ ≤ N / (q₀ : ℝ) + (TN * N) / (q₀ : ℝ) :=
        (add_le_add) ((one_le_div hqpos).mpr hqN) (div_le_div_of_nonneg_right hf hqpos.le)
      _ = _ := by ring
  have hparts : (J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A ≤ (5 * H) ^ 2 * (C * V) ^ 2 * A :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hJcard 2)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hFcard 2) (sq_nonneg _) (sq_nonneg _)) hA0
  have hmean : (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ)) ≤
      (5 * H) * (C * V) * (2 * C * H * V + (r : ℝ)) := by gcongr
  have hbracket : (J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A +
      B * (D * (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ))) ≤
      D * ((5 * H) ^ 2 * (C * V) ^ 2 * A + B * (5 * H) * (C * V) *
        (2 * C * H * V + (r : ℝ))) := by
    have hfirst : (J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A ≤
        D * ((5 * H) ^ 2 * (C * V) ^ 2 * A) :=
      hparts.trans (le_mul_of_one_le_left (by positivity) hDone)
    have hsecond := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hmean hDpos.le) hB0
    nlinarith only [hfirst, hsecond]
  have hscale := ((sourceHighGamma_scale_envelopes sieveOmega δ ε C x M N R Q H
    (q₀ : ℝ) γ hω hδ hε hworking (by norm_num at ⊢; exact hsmall) hC hxone hM hN hR hQ hqone
      hMN hNγ hNR hRN hRQ hH hγhi).2 hγlo hγcut).2 V hV hVlower
  have hnormalized := sourceHighGamma_split_normalized_envelope
    δ ε C x H N R Q V (r : ℝ) (q₀ : ℝ) P₀ (Y : ℝ) (C ^ 12 * x ^ (-5 * ε))
      hC hxone hHpos hN hR hQ hV hRr hqone hPpos
      (zero_lt_one.trans_le Y.property) hYx hPupper hVupper hscale.1 hscale.2.1 hscale.2.2
  change U ≤ K * g * N * V * x ^ (-2 * ε)
  exact sourceHighGamma_split_energy_finish C₀ C TN L x ε N V (q₀ : ℝ) U g
    (1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ))
    ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A +
      B * (D * (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ))))
    ((5 * H) ^ 2 * (C * V) ^ 2 * A + B * (5 * H) * (C * V) *
      (2 * C * H * V + (r : ℝ)))
    hC₀ hC hTN hxone hε hN hV hqpos hU hg hS0
    hbound hmass hbracket hnormalized

set_option maxRecDepth 8192 in
open Classical in
theorem sourceHighGamma_near_uniform_band
    (sieveOmega δ ε C cM TM TN T A₀ A₁ LM : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hε : 0 < ε)
    (hworking : 72 * sieveOmega + 24 * δ < 1) (hsmall : ε < δ / 10 ^ 100)
    (hC : 1 ≤ C) (hcM : 0 < cM) (hMT : cM ≤ TM)
    (hTN : 1 ≤ TN) (hT : 1 ≤ T) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hLM : 0 ≤ LM) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M N R Q H γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q →
        x / C ≤ M * N → N = x ^ γ →
        N ≤ C * x ^ (δ + 4 * ε) * R →
        R ≤ C * x ^ (-2 * ε) * N →
        R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε) →
        1 / 2 - 2 * sieveOmega - δ / 2 ≤ γ → γ ≤ 1 / 2 →
      ∀ q₀ a b₁ b₂ : ℕ,
        H = x ^ ε * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
      ∀ (𝒜 : Finset (ℕ × ℕ × ℕ × ℕ)) (J : Finset ℤ),
        (∀ t ∈ 𝒜,
          t.2.1 = 1 ∧ 0 < t.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
          Squarefree (t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2) ∧
          R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
          Q ≤ (q₀ * t.2.2.1 : ℕ) ∧ (q₀ * t.2.2.1 : ℕ) ≤ 2 * Q ∧
          Q ≤ (q₀ * t.2.2.2 : ℕ) ∧ (q₀ * t.2.2.2 : ℕ) ≤ 2 * Q) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        (∀ t ∈ 𝒜, Nat.Coprime a t.1) → Nat.Coprime b₁ q₀ →
      ∀ (ν : ℕ × ℕ → ℂ),
        (∀ t ∈ 𝒜,
          ‖ν (q₀ * t.2.1 * t.2.2.1, t.1)‖ ≤ 1 ∧
          ‖ν (q₀ * t.2.2.2, t.1)‖ ≤ 1) →
      ∀ (ℓ : ℤ) (t₀ : ℝ) (ψM ψN : ℝ → ℝ),
        Function.support ψM ⊆ Set.Icc cM TM → (∀ t : ℝ, |ψM t| ≤ LM) →
        ContDiff ℝ 1 ψN → Function.support ψN ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψN t) →
        (∀ t : ℝ, |ψN t| ≤ A₀ ∧ |deriv ψN t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 ⌊TN * N⌋₊ →
        (∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ε / 100)) →
        (∀ n ∈ β.support, 1 ≤ ψN (((n : ℝ) - t₀) / N)) →
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      let P : (ℕ × ℕ × ℕ × ℕ) → ℕ := fun t =>
        t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2
      (∑ t ∈ 𝒜,
        ‖ν (q₀ * t.2.1 * t.2.2.1, t.1) * star (ν (q₀ * t.2.2.2, t.1)) *
          ((M : ℂ) / (P t : ℂ)) *
            ∑ n ∈ βℤ.support.filter (fun n =>
              Int.gcd n ((t.1 * q₀ * t.2.1 * t.2.2.1 : ℕ) : ℤ) = 1 ∧
              Int.gcd (n + ℓ * (t.1 : ℤ)) ((q₀ * t.2.2.2 : ℕ) : ℤ) = 1),
              βℤ n * star (βℤ (n + ℓ * (t.1 : ℤ))) *
                (sourceCompatibility t.1 q₀ b₁ b₂ ℓ n : ℂ) *
                  ∑ h ∈ J, sourcePhi ψM M (P t) h *
                    sourceTheta t.1 q₀ t.2.1 t.2.2.1 t.2.2.2 a b₁ b₂ ℓ n h‖) ≤
        K * M * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) * x ^ (-ε / 4) := by
  norm_num at hsmall
  have hTM : 0 < TM := hcM.trans_le hMT
  have hPhiBound : 0 ≤ TM * LM := mul_nonneg hTM.le hLM
  obtain ⟨K, X, hK, hX, hnear⟩ := sourceTheta_near_typeII_uniform_power_saving
    sieveOmega δ ε C T TN A₀ A₁ (TM * LM) hω hδ hε hworking (by norm_num at ⊢; exact hsmall) hC hT hTN hA₀
      hA₁ hPhiBound
  refine ⟨2 * K, X, mul_pos (by norm_num) hK, hX, ?_⟩
  intro x hx M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQ hγlo hγhi
    q₀ a b₁ b₂ hH hHone 𝒜 J h𝒜 hJ ha hb₁ ν hν ℓ t₀ ψM ψN hψMs hψMb
    hψN hψNs hψN0 hψNb β hβs hβ hψmajor βℤ P
  have hxone : 1 ≤ x := hX.trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  by_cases h𝒜empty : 𝒜 = ∅
  · simp only [h𝒜empty, Finset.sum_empty]
    positivity
  obtain ⟨t₀', ht₀'⟩ := Finset.nonempty_iff_ne_empty.mpr h𝒜empty
  have hsf := (h𝒜 t₀' ht₀').2.2.2.2.1
  have hq₀ : 0 < q₀ :=
    Nat.pos_of_ne_zero hsf.of_mul_left.of_mul_left.of_mul_left.of_mul_right.ne_zero
  have hqpos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hPhi (d : ℕ) (h : ℤ) : ‖sourcePhi ψM M d h‖ ≤ TM * LM := by
    have hb := sourcePhiRealFactor_sampling_and_norm cM TM M LM hcM hMT hM hLM
      ψM hψMs hψMb d h
    have heq := hb.2.1 1
    simp only [Nat.cast_one, Nat.one_mul] at heq
    simpa only [heq] using hb.2.2 (1 : ℝ)
  let Rs : Finset ℕ := 𝒜.image Prod.fst
  let F : ℕ → Finset (ℕ × ℕ) := fun r =>
    (𝒜.filter (fun t => t.1 = r)).image (fun t => t.2.2)
  let w : ℕ → (ℕ × ℕ) → ℝ := fun r q =>
    ‖∑ n ∈ βℤ.support, βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
      (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
        ∑ h ∈ J, sourcePhi ψM M (r * q₀ * q.1 * q.2) h *
          sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h‖
  have hw (r : ℕ) (q : ℕ × ℕ) : 0 ≤ w r q := norm_nonneg _
  have hF (r : ℕ) (q : ℕ × ℕ) (hq : q ∈ F r) :
      Squarefree (r * q₀ * q.1 * q.2) ∧
        Q ≤ (q₀ * q.1 : ℕ) ∧ (q₀ * q.1 : ℕ) ≤ 2 * Q ∧
        Q ≤ (q₀ * q.2 : ℕ) ∧ (q₀ * q.2 : ℕ) ≤ 2 * Q := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨htA, htr⟩ := Finset.mem_filter.mp ht
    obtain ⟨hu, _, _, _, hsf, _, _, hq₁lo, hq₁hi, hq₂lo, hq₂hi⟩ := h𝒜 t htA
    refine ⟨?_, hq₁lo, hq₁hi, hq₂lo, hq₂hi⟩
    simpa only [hu, Nat.mul_one, htr] using hsf
  have hrow (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ 𝒜) := by
    obtain ⟨hu, hr, hv, hq₂, _, hRr, _, hQ₁, _, hQ₂, _⟩ := h𝒜 t ht
    have hraw := sourceHighGamma_weighted_row_norm t.1 q₀ t.2.1 t.2.2.1 t.2.2.2
      a b₁ b₂ ℓ M R Q hM hR hQ hr hq₀ (by omega) hv hq₂ hRr
      (by simpa only [hu, Nat.mul_one] using hQ₁) hQ₂
      (ν (q₀ * t.2.1 * t.2.2.1, t.1)) (ν (q₀ * t.2.2.2, t.1))
      (hν t ht).1 (hν t ht).2 βℤ.support J βℤ (fun h => sourcePhi ψM M (P t) h)
    dsimp only at hraw
    conv_rhs at hraw => simp only [P, hu, Nat.mul_one]
    exact hraw
  have hlocal (r : ℕ) (hr : r ∈ Rs) :
      (∑ q ∈ F r, w r q) ≤
        K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) ^ 2 * x ^ (-ε / 4) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨_, _, _, _, _, hRr, hrR, _, _, _, _⟩ := h𝒜 t ht
    exact hnear x hx M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQ hγlo hγhi
      t.1 q₀ a b₁ b₂ hRr hrR hH hHone (F t.1) J (hF t.1) hJ (ha t ht) hb₁
      ℓ t₀ ψN hψN hψNs hψN0 hψNb β hβs hβ hψmajor
      (fun q h => sourcePhi ψM M (t.1 * q₀ * q.1 * q.2) h)
      (fun _ _ h _ => hPhi _ h)
  have hsumr (r : ℕ) :
      (∑ t ∈ 𝒜.filter (fun t => t.1 = r), w t.1 t.2.2) = ∑ q ∈ F r, w r q := by
    have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2)
        (𝒜.filter (fun t => t.1 = r) : Set _) := by
      intro t ht s hs heq
      obtain ⟨htA, htr⟩ := Finset.mem_filter.mp ht
      obtain ⟨hsA, hsr⟩ := Finset.mem_filter.mp hs
      exact Prod.ext (htr.trans hsr.symm)
        (Prod.ext ((h𝒜 t htA).1.trans (h𝒜 s hsA).1.symm) heq)
    calc
      _ = ∑ t ∈ 𝒜.filter (fun t => t.1 = r), w r t.2.2 := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [(Finset.mem_filter.mp ht).2]
      _ = _ := (Finset.sum_image hinj).symm
  have hRcard : (Rs.card : ℝ) ≤ 2 * R := by
    have hsub : Rs ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := by
      intro r hr
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨_, hr, _, _, _, _, hrR, _, _, _, _⟩ := h𝒜 t ht
      exact Finset.mem_Icc.mpr ⟨hr, (Nat.le_floor_iff (by positivity)).mpr hrR⟩
    have hh : Rs.card ≤ ⌊2 * R⌋₊ := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by positivity))
  have hfamily : (∑ t ∈ 𝒜, w t.1 t.2.2) ≤
      (2 * R) * (K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) /
        (q₀ : ℝ) ^ 2 * x ^ (-ε / 4)) := by
    calc
      _ = ∑ r ∈ Rs, ∑ t ∈ 𝒜.filter (fun t => t.1 = r), w t.1 t.2.2 :=
        (Finset.sum_fiberwise_of_maps_to (s := 𝒜) (t := Rs) (g := Prod.fst)
          (fun t ht => Finset.mem_image_of_mem Prod.fst ht) _).symm
      _ = ∑ r ∈ Rs, ∑ q ∈ F r, w r q := Finset.sum_congr rfl (fun r _ => hsumr r)
      _ ≤ ∑ _r ∈ Rs,
          K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) ^ 2 * x ^ (-ε / 4) :=
        Finset.sum_le_sum hlocal
      _ = (Rs.card : ℝ) *
          (K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) ^ 2 * x ^ (-ε / 4)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hRcard (by positivity)
  calc
    _ ≤ ∑ t ∈ 𝒜, (M * (q₀ : ℝ) / (R * Q ^ 2)) * w t.1 t.2.2 := Finset.sum_le_sum hrow
    _ = (M * (q₀ : ℝ) / (R * Q ^ 2)) * ∑ t ∈ 𝒜, w t.1 t.2.2 := (Finset.mul_sum ..).symm
    _ ≤ (M * (q₀ : ℝ) / (R * Q ^ 2)) *
        ((2 * R) * (K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) /
          (q₀ : ℝ) ^ 2 * x ^ (-ε / 4))) :=
      mul_le_mul_of_nonneg_left hfamily (by positivity)
    _ = _ := by field_simp [hR.ne', hQ.ne', hqpos.ne']

set_option maxRecDepth 8192 in
open Classical in
theorem sourceHighGamma_split_uniform_band
    (sieveOmega δ ε C cM TM TN T A₀ A₁ LM : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hε : 0 < ε)
    (hworking : 72 * sieveOmega + 24 * δ < 1) (hsmall : ε < δ / 10 ^ 100)
    (hC : 1 ≤ C) (hcM : 0 < cM) (hMT : cM ≤ TM)
    (hTN : 1 ≤ TN) (hT : 1 ≤ T) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hLM : 0 ≤ LM) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M N R Q H U V γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q → 0 < U → 0 < V →
        x / C ≤ M * N → N = x ^ γ →
        N ≤ C * x ^ (δ + 4 * ε) * R →
        R ≤ C * x ^ (-2 * ε) * N →
        R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε) →
        1 / 4 + 14 * sieveOmega + 4 * δ + 100 * ε ≤ γ →
        γ ≤ 1 / 2 - 2 * sieveOmega - δ / 2 →
      ∀ q₀ a b₁ b₂ : ℕ, 0 < q₀ →
        H = x ^ ε * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
        U * V ≤ C * Q / (q₀ : ℝ) →
        x ^ (5 * ε) * H / (q₀ : ℝ) ≤ C * V →
        V ≤ C * x ^ (δ + 5 * ε) * H →
      ∀ (Y : Set.Ici (1 : ℝ)), (Y : ℝ) ≤ x ^ δ →
      ∀ (𝒜 : Finset (ℕ × ℕ × ℕ × ℕ)) (J : Finset ℤ),
        (∀ t ∈ 𝒜,
          0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
          Squarefree (t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2) ∧
          R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
          (t.2.1 : ℝ) ≤ C * U ∧ (t.2.2.1 : ℝ) ≤ C * V ∧
          Q ≤ (q₀ * t.2.1 * t.2.2.1 : ℕ) ∧
          Q ≤ (q₀ * t.2.2.2 : ℕ) ∧ (q₀ * t.2.2.2 : ℕ) ≤ C * Q) →
        (∀ t ∈ 𝒜,
          Nonempty (DenseDivisibilityWitness
            Y 1 (t.1 * q₀ * t.2.1 * t.2.2.1)) ∧
          Nonempty (DenseDivisibilityWitness
            Y 1 (t.1 * q₀ * t.2.2.2))) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        (∀ t ∈ 𝒜, Nat.Coprime a t.1) → Nat.Coprime b₁ q₀ →
      ∀ (ν : ℕ × ℕ → ℂ),
        (∀ t ∈ 𝒜,
          ‖ν (q₀ * t.2.1 * t.2.2.1, t.1)‖ ≤ 1 ∧
          ‖ν (q₀ * t.2.2.2, t.1)‖ ≤ 1) →
      ∀ (ℓ : ℤ) (t₀ : ℝ) (ψM ψN : ℝ → ℝ),
        Function.support ψM ⊆ Set.Icc cM TM → (∀ t : ℝ, |ψM t| ≤ LM) →
        ContDiff ℝ 1 ψN → Function.support ψN ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψN t) →
        (∀ t : ℝ, |ψN t| ≤ A₀ ∧ |deriv ψN t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 ⌊TN * N⌋₊ →
        (∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ε / 100)) →
        (∀ n ∈ β.support, 1 ≤ ψN (((n : ℝ) - t₀) / N)) →
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      let P : (ℕ × ℕ × ℕ × ℕ) → ℕ := fun t =>
        t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2
      (∑ t ∈ 𝒜,
        ‖ν (q₀ * t.2.1 * t.2.2.1, t.1) * star (ν (q₀ * t.2.2.2, t.1)) *
          ((M : ℂ) / (P t : ℂ)) *
            ∑ n ∈ βℤ.support.filter (fun n =>
              Int.gcd n ((t.1 * q₀ * t.2.1 * t.2.2.1 : ℕ) : ℤ) = 1 ∧
              Int.gcd (n + ℓ * (t.1 : ℤ)) ((q₀ * t.2.2.2 : ℕ) : ℤ) = 1),
              βℤ n * star (βℤ (n + ℓ * (t.1 : ℤ))) *
                (sourceCompatibility t.1 q₀ b₁ b₂ ℓ n : ℂ) *
                  ∑ h ∈ J, sourcePhi ψM M (P t) h *
                    sourceTheta t.1 q₀ t.2.1 t.2.2.1 t.2.2.2 a b₁ b₂ ℓ n h‖) ≤
        K * M * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) * x ^ (-ε / 4) := by
  norm_num at hsmall
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hTM : 0 < TM := hcM.trans_le hMT
  let D : ℝ := 4 * C ^ 2
  have hCD : C ≤ D := by dsimp only [D]; nlinarith only [hC, sq_nonneg (C - 1)]
  have hC₂D : C ^ 2 ≤ D := by dsimp only [D]; nlinarith only [sq_nonneg C]
  have hD : 1 ≤ D := hC.trans hCD
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  obtain ⟨K, X, hK, hX, hsplit⟩ := sourceTheta_split_typeI_uniform_power_saving
    sieveOmega δ ε D T TN A₀ A₁ (TM * LM) hω hδ hε hworking (by norm_num at ⊢; exact hsmall) hD hT hTN
      hA₀ hA₁ (mul_nonneg hTM.le hLM)
  refine ⟨2 * C ^ 3 * K, X, by positivity, hX, ?_⟩
  intro x hx M N R Q H U V γ hM hN hR hQ hU hV hMN hNγ hNR hRN hRQ hγlo hγcut
    q₀ a b₁ b₂ hq₀ hH hHone hUV hVlo hVhi Y hYx 𝒜 J h𝒜 h𝒜Y hJ ha hb₁
    ν hν ℓ t₀ ψM ψN hψMs hψMb hψN hψNs hψN0 hψNb β hβs hβ hψmajor βℤ P
  have hxone : 1 ≤ x := hX.trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hqpos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hMN' : x / D ≤ M * N :=
    (div_le_div_of_nonneg_left hxpos.le hCpos hCD).trans hMN
  have hNR' : N ≤ D * x ^ (δ + 4 * ε) * R := hNR.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hxpos.le _)) hR.le)
  have hRN' : R ≤ D * x ^ (-2 * ε) * N := hRN.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hxpos.le _)) hN.le)
  have hRQ' : R * Q ≤ D * x ^ (1 / 2 + 2 * sieveOmega + ε) := hRQ.trans
    (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hxpos.le _))
  have hVlo' : x ^ (5 * ε) * H / (q₀ : ℝ) ≤ D * V :=
    hVlo.trans (mul_le_mul_of_nonneg_right hCD hV.le)
  have hVhi' : V ≤ D * x ^ (δ + 5 * ε) * H := hVhi.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hxpos.le _))
      (zero_le_one.trans hHone))
  have hPhi (d : ℕ) (h : ℤ) : ‖sourcePhi ψM M d h‖ ≤ TM * LM := by
    have hh := sourcePhiRealFactor_sampling_and_norm cM TM M LM hcM hMT hM hLM
      ψM hψMs hψMb d h
    have heq := hh.2.1 1
    simp only [Nat.cast_one, Nat.one_mul] at heq
    simpa only [heq] using hh.2.2 (1 : ℝ)
  let π : (ℕ × ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ := fun t => (t.1, t.2.1, t.2.2.2)
  let I : Finset (ℕ × ℕ × ℕ) := 𝒜.image π
  let F : (ℕ × ℕ × ℕ) → Finset ℕ := fun i =>
    (𝒜.filter (fun t => π t = i)).image (fun t => t.2.2.1)
  let w : (ℕ × ℕ × ℕ) → ℕ → ℝ := fun i v =>
    ‖∑ n ∈ βℤ.support, βℤ n * star (βℤ (n + ℓ * (i.1 : ℤ))) *
      (sourceCompatibility i.1 q₀ b₁ b₂ ℓ n : ℂ) *
        ∑ h ∈ J, sourcePhi ψM M (i.1 * q₀ * (i.2.1 * v) * i.2.2) h *
          sourceTheta i.1 q₀ 1 (i.2.1 * v) i.2.2 a b₁ b₂ ℓ n h‖
  have hFmem (i : ℕ × ℕ × ℕ) (v : ℕ) (hv : v ∈ F i) :
      (i.1, i.2.1, v, i.2.2) ∈ 𝒜 := by
    obtain ⟨t, ht, htv⟩ := Finset.mem_image.mp hv
    obtain ⟨htA, hti⟩ := Finset.mem_filter.mp ht
    have hfirst : t.1 = i.1 := congrArg (fun p : ℕ × ℕ × ℕ => p.1) hti
    have hsecond : t.2.1 = i.2.1 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hti
    have hfourth : t.2.2.2 = i.2.2 := by
      simpa only [π] using congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hti
    have heq : t = (i.1, i.2.1, v, i.2.2) :=
      Prod.ext hfirst (Prod.ext hsecond (Prod.ext htv hfourth))
    exact heq ▸ htA
  have hTheta (r u v q₂ : ℕ) (n h : ℤ) :
      sourceTheta r q₀ u v q₂ a b₁ b₂ ℓ n h =
        sourceTheta r q₀ 1 (u * v) q₂ a b₁ b₂ ℓ n h := by
    let θ : ℕ → ℂ := fun z =>
      if hp : r ≠ 0 ∧ z ≠ 0 ∧ q₂ ≠ 0 then
        let _ : NeZero r := ⟨hp.1⟩
        let _ : NeZero z := ⟨hp.2.1⟩
        let _ : NeZero q₂ := ⟨hp.2.2⟩
        reciprocalUnitPhase r ((a : ZMod r) * (h : ZMod r))
          ((n : ZMod r) * ((z * q₂ : ℕ) : ZMod r)) *
        reciprocalUnitPhase z ((b₁ : ZMod z) * (h : ZMod z))
          ((n : ZMod z) * ((r * q₂ : ℕ) : ZMod z)) *
        reciprocalUnitPhase q₂ ((b₂ : ZMod q₂) * (h : ZMod q₂))
          (((n + ℓ * (r : ℤ) : ℤ) : ZMod q₂) * ((r * z : ℕ) : ZMod q₂))
      else 0
    have hf (u v : ℕ) : sourceTheta r q₀ u v q₂ a b₁ b₂ ℓ n h = θ (q₀ * u * v) := by
      unfold sourceTheta
      dsimp only [θ]
      split_ifs
      · congr 3
        push_cast
        ring
      · rfl
    rw [hf u v, hf 1 (u * v)]
    congr 1
    ring
  have hrow (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ 𝒜) :
      ‖ν (q₀ * t.2.1 * t.2.2.1, t.1) * star (ν (q₀ * t.2.2.2, t.1)) *
        ((M : ℂ) / (P t : ℂ)) *
          ∑ n ∈ βℤ.support.filter (fun n =>
            Int.gcd n ((t.1 * q₀ * t.2.1 * t.2.2.1 : ℕ) : ℤ) = 1 ∧
            Int.gcd (n + ℓ * (t.1 : ℤ)) ((q₀ * t.2.2.2 : ℕ) : ℤ) = 1),
            βℤ n * star (βℤ (n + ℓ * (t.1 : ℤ))) *
              (sourceCompatibility t.1 q₀ b₁ b₂ ℓ n : ℂ) *
                ∑ h ∈ J, sourcePhi ψM M (P t) h *
                  sourceTheta t.1 q₀ t.2.1 t.2.2.1 t.2.2.2 a b₁ b₂ ℓ n h‖ ≤
        (M * (q₀ : ℝ) / (R * Q ^ 2)) * w (π t) t.2.2.1 := by
    obtain ⟨hr, hu, hv, hq₂, _, hRr, _, _, _, hQ₁, hQ₂, _⟩ := h𝒜 t ht
    have hh := sourceHighGamma_weighted_row_norm t.1 q₀ t.2.1 t.2.2.1 t.2.2.2
      a b₁ b₂ ℓ M R Q hM hR hQ hr hq₀ hu hv hq₂ hRr hQ₁ hQ₂
      (ν (q₀ * t.2.1 * t.2.2.1, t.1)) (ν (q₀ * t.2.2.2, t.1))
      (hν t ht).1 (hν t ht).2 βℤ.support J βℤ (fun h => sourcePhi ψM M (P t) h)
    dsimp only at hh
    have hTh : sourceTheta t.1 q₀ t.2.1 t.2.2.1 t.2.2.2 a b₁ b₂ ℓ =
        sourceTheta t.1 q₀ 1 (t.2.1 * t.2.2.1) t.2.2.2 a b₁ b₂ ℓ :=
      funext fun n => funext fun h => hTheta _ _ _ _ n h
    conv_rhs at hh => rw [hTh]
    simpa only [P, w, π, Nat.mul_assoc] using hh
  have hlocal (i : ℕ × ℕ × ℕ) (hi : i ∈ I) :
      (∑ v ∈ F i, w i v) ≤
        K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * V * x ^ (-2 * ε) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨_, _, _, _, _, hRr, hrR, huU, _, _, _, hq₂Q⟩ := h𝒜 t ht
    have huV : (t.2.1 : ℝ) * V ≤ D * Q / (q₀ : ℝ) := by
      calc
        _ ≤ (C * U) * V := mul_le_mul_of_nonneg_right huU hV.le
        _ = C * (U * V) := by ring
        _ ≤ C * (C * Q / (q₀ : ℝ)) := mul_le_mul_of_nonneg_left hUV hCpos.le
        _ = C ^ 2 * Q / (q₀ : ℝ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC₂D hQ.le) hqpos.le
    have hq₂Q' : (q₀ : ℝ) * (t.2.2.2 : ℝ) ≤ D * Q := by
      have hh : (q₀ : ℝ) * (t.2.2.2 : ℝ) ≤ C * Q := by
        simpa only [Nat.cast_mul] using hq₂Q
      exact hh.trans (mul_le_mul_of_nonneg_right hCD hQ.le)
    have hFdata (v : ℕ) (hv : v ∈ F (π t)) :
        0 < v ∧ (v : ℝ) ≤ D * V ∧ Squarefree (t.1 * q₀ * (t.2.1 * v) * t.2.2.2) := by
      obtain ⟨_, _, hvpos, _, hsf, _, _, _, hvV, _, _, _⟩ :=
        h𝒜 _ (hFmem (π t) v hv)
      refine ⟨hvpos, hvV.trans (mul_le_mul_of_nonneg_right hCD hV.le), ?_⟩
      simpa only [π, Nat.mul_assoc] using hsf
    have hFdense (v : ℕ) (hv : v ∈ F (π t)) :
        Nonempty (DenseDivisibilityWitness
          Y 1 (t.1 * q₀ * (t.2.1 * v))) ∧
        Nonempty (DenseDivisibilityWitness
          Y 1 (t.1 * q₀ * t.2.2.2)) := by
      simpa only [π, Nat.mul_assoc] using h𝒜Y _ (hFmem (π t) v hv)
    exact hsplit x hx M N R Q H V γ hM hN hR hQ hV hMN' hNγ hNR' hRN' hRQ'
      hγlo hγcut t.1 q₀ t.2.1 t.2.2.2 a b₁ b₂ hRr hrR hH hHone huV hq₂Q'
      hVlo' hVhi' (F (π t)) J hFdata hJ (ha t ht) hb₁ ℓ t₀ Y hYx hFdense
      ψN hψN hψNs hψN0 hψNb β hβs hβ hψmajor
      (fun v h => sourcePhi ψM M (t.1 * q₀ * (t.2.1 * v) * t.2.2.2) h)
      (fun _ _ h _ => hPhi _ h)
  have hsumfiber (i : ℕ × ℕ × ℕ) :
      (∑ t ∈ 𝒜.filter (fun t => π t = i), w (π t) t.2.2.1) =
        ∑ v ∈ F i, w i v := by
    have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1)
        (𝒜.filter (fun t => π t = i) : Set _) := by
      intro t ht s hs hv
      have heq : π t = π s := (Finset.mem_filter.mp ht).2.trans
        (Finset.mem_filter.mp hs).2.symm
      have hfirst : t.1 = s.1 := congrArg (fun p : ℕ × ℕ × ℕ => p.1) heq
      have hsecond : t.2.1 = s.2.1 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) heq
      have hfourth : t.2.2.2 = s.2.2.2 := by
        simpa only [π] using congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) heq
      exact Prod.ext hfirst (Prod.ext hsecond (Prod.ext hv hfourth))
    calc
      _ = ∑ t ∈ 𝒜.filter (fun t => π t = i), w i t.2.2.1 := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [(Finset.mem_filter.mp ht).2]
      _ = _ := (Finset.sum_image hinj).symm
  have hIcard : (I.card : ℝ) ≤ 2 * C ^ 2 * R * U * Q / (q₀ : ℝ) := by
    let IR := Finset.Icc 1 ⌊2 * R⌋₊
    let IU := Finset.Icc 1 ⌊C * U⌋₊
    let IQ := Finset.Icc 1 ⌊C * Q / (q₀ : ℝ)⌋₊
    have hsub : I ⊆ IR ×ˢ (IU ×ˢ IQ) := by
      intro i hi
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hr, hu, _, hq₂, _, _, hrR, huU, _, _, _, hq₂Q⟩ := h𝒜 t ht
      have hq₂bound : (t.2.2.2 : ℝ) ≤ C * Q / (q₀ : ℝ) := by
        apply (le_div_iff₀ hqpos).mpr
        simpa only [Nat.cast_mul, mul_comm] using hq₂Q
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hr, Nat.le_floor hrR⟩,
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu, Nat.le_floor huU⟩,
            Finset.mem_Icc.mpr ⟨hq₂, Nat.le_floor hq₂bound⟩⟩⟩
    have hc : I.card ≤ ⌊2 * R⌋₊ * (⌊C * U⌋₊ * ⌊C * Q / (q₀ : ℝ)⌋₊) := by
      simpa only [Finset.card_product, IR, IU, IQ, Nat.card_Icc, Nat.add_sub_cancel] using
        Finset.card_le_card hsub
    calc
      (I.card : ℝ) ≤ (⌊2 * R⌋₊ : ℝ) *
          ((⌊C * U⌋₊ : ℝ) * (⌊C * Q / (q₀ : ℝ)⌋₊ : ℝ)) := by exact_mod_cast hc
      _ ≤ (2 * R) * ((C * U) * (C * Q / (q₀ : ℝ))) := by
        gcongr <;> exact Nat.floor_le (by positivity)
      _ = _ := by ring
  have hfamily : (∑ t ∈ 𝒜, w (π t) t.2.2.1) ≤
      (2 * C ^ 2 * R * U * Q / (q₀ : ℝ)) *
        (K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * V * x ^ (-2 * ε)) := by
    calc
      _ = ∑ i ∈ I, ∑ t ∈ 𝒜.filter (fun t => π t = i), w (π t) t.2.2.1 :=
        (Finset.sum_fiberwise_of_maps_to (s := 𝒜) (t := I) (g := π)
          (fun t ht => Finset.mem_image_of_mem π ht) _).symm
      _ = ∑ i ∈ I, ∑ v ∈ F i, w i v :=
        Finset.sum_congr rfl (fun i _ => hsumfiber i)
      _ ≤ ∑ _i ∈ I, K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * V * x ^ (-2 * ε) :=
        Finset.sum_le_sum hlocal
      _ = (I.card : ℝ) *
          (K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * V * x ^ (-2 * ε)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hIcard (by positivity)
  have hpow : x ^ (-2 * ε) ≤ x ^ (-ε / 4) :=
    Real.rpow_le_rpow_of_exponent_le hxone (by linarith only [hε])
  calc
    _ ≤ ∑ t ∈ 𝒜, (M * (q₀ : ℝ) / (R * Q ^ 2)) * w (π t) t.2.2.1 :=
      Finset.sum_le_sum hrow
    _ = (M * (q₀ : ℝ) / (R * Q ^ 2)) * ∑ t ∈ 𝒜, w (π t) t.2.2.1 :=
      (Finset.mul_sum ..).symm
    _ ≤ (M * (q₀ : ℝ) / (R * Q ^ 2)) *
        ((2 * C ^ 2 * R * U * Q / (q₀ : ℝ)) *
          (K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * V * x ^ (-2 * ε))) :=
      mul_le_mul_of_nonneg_left hfamily (by positivity)
    _ = (2 * C ^ 2 * K * M * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ)) *
        ((U * V) / Q) * x ^ (-2 * ε) := by
      field_simp [hR.ne', hQ.ne', hqpos.ne']
    _ ≤ (2 * C ^ 2 * K * M * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ)) *
        (C / (q₀ : ℝ)) * x ^ (-ε / 4) := by
      apply mul_le_mul _ hpow (Real.rpow_nonneg hxpos.le _) (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        (U * V) / Q ≤ (C * Q / (q₀ : ℝ)) / Q :=
          div_le_div_of_nonneg_right hUV hQ.le
        _ = C / (q₀ : ℝ) := by field_simp [hQ.ne', hqpos.ne']
    _ = _ := by ring

set_option maxRecDepth 8192 in
theorem sourceDeltaZero_rough_dyadic_largeGamma_uniform_log_saving_of_deligne
    (_hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (sieveOmega δ ε C cM TM cN TN : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hε : 0 < ε)
    (hworking : 72 * sieveOmega + 24 * δ < 1) (hsmall : ε < δ / 10 ^ 100)
    (hC : 1 ≤ C) (hcM : 0 < cM) (hMT : cM ≤ TM)
    (hcN : 0 < cN) (hNT : cN ≤ TN)
    (dα dβ : ℕ) (Eα Eβ A η : ℝ) (hA : 0 < A) (hη : 0 < η) :
    ∃ X₀ : ℝ, Real.exp 1 ≤ X₀ ∧
      ∀ (x : ℝ), X₀ ≤ x →
      ∀ (M N R Q γ : ℝ),
      0 < M → 0 < N → 0 < R → 0 < Q →
      x / C ≤ M * N → M * N ≤ C * x → N = x ^ γ →
      1 / 4 + 14 * sieveOmega + 4 * δ + 100 * ε ≤ γ →
      γ ≤ 1 / 2 →
      N ≤ C * x ^ (δ + 4 * ε) * R →
      R ≤ C * x ^ (-2 * ε) * N →
      x ^ (1 / 2 - ε) ≤ C * R * Q →
      R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε) →
      ∀ (α β : ℕ →₀ ℂ),
      (∀ n ∈ α.support,
        cM * M ≤ (n : ℝ) ∧ (n : ℝ) ≤ TM * M ∧
        ‖α n‖ ≤ C * (n.divisors.card : ℝ) ^ dα * (Real.log x) ^ Eα) →
      (∀ n ∈ β.support,
        cN * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ TN * N ∧
        ‖β n‖ ≤ C * (n.divisors.card : ℝ) ^ dβ * (Real.log x) ^ Eβ) →
      ∀ (S : Finset (ℕ × ℕ)),
      (∀ p ∈ S,
        0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) ∧
        Q ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * Q ∧
        R ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * R ∧
        Nonempty (DenseDivisibilityWitness
          ⟨max 1 (x ^ δ), show (1 : ℝ) ≤ max 1 (x ^ δ) from le_max_left _ _⟩ 1 p.1) ∧
        Nonempty (DenseDivisibilityWitness
          ⟨max 1 (x ^ δ), show (1 : ℝ) ≤ max 1 (x ^ δ) from le_max_left _ _⟩ 1 p.2) ∧
        (∀ t ∈ p.1.primeFactors,
          Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (t : ℝ))) →
      ∀ (a b₁ b₂ : ℕ),
      (∀ p ∈ S, Nat.Coprime (a * b₁ * b₂) (p.1 * p.2)) →
      (∑ p ∈ S,
        ‖deltaZero (finiteConvolution α β) p.1 p.2 a b₁ b₂‖) ≤
          η * (M * N) * (Real.log x) ^ (-A)
:= by
  norm_num at hsmall
  classical
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hTMpos : 0 < TM := hcM.trans_le hMT
  have hTNpos : 0 < TN := hcN.trans_le hNT
  have hεone : ε ≤ 1 := by
    have hεδ : ε < δ := hsmall.trans_le (div_le_self hδ.le (by norm_num))
    linarith only [hεδ, hworking, hω]
  obtain ⟨ψM, hψM, hsM, hMnonneg, hMmajor, hMderivatives⟩ := opening_majorant cM TM hcM hMT
  obtain ⟨ψN, hψN, hsN, hNnonneg, hNmajor, hNderivatives⟩ := opening_majorant cN TN hcN hNT
  choose CM hCM hCMbound using hMderivatives
  choose CN hCN hCNbound using hNderivatives
  let C₀ : ℝ := 4 * (C + TM + TN + 1)
  have hC₀four : 4 ≤ C₀ := by dsimp only [C₀]; nlinarith
  have hC₀ : 1 ≤ C₀ := by linarith
  have hC₀pos : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hCC₀ : C ≤ C₀ := by dsimp only [C₀]; nlinarith
  have hTN₀ : 2 * TN ≤ C₀ := by dsimp only [C₀]; nlinarith
  have hMinterval : cM / 2 ≤ 2 * TM := by linarith
  have hNinterval : cN / 2 ≤ 2 * TN := by linarith
  obtain ⟨Knear, Xnear, hKnear, hXnear, hNearAt⟩ :=
    sourceHighGamma_near_uniform_band sieveOmega δ ε C₀ (cM / 2) (2 * TM)
      C₀ C₀ (CN 0) (CN 1) (CM 0)
      hω hδ hε hworking (by norm_num at ⊢; exact hsmall) hC₀ (by positivity) hMinterval
      hC₀ hC₀ (hCN 0) (hCN 1) (hCM 0)
  obtain ⟨Ksplit, Xsplit, hKsplit, hXsplit, hSplitAt⟩ :=
    sourceHighGamma_split_uniform_band sieveOmega δ ε C₀ (cM / 2) (2 * TM)
      C₀ C₀ (CN 0) (CN 1) (CM 0)
      hω hδ hε hworking (by norm_num at ⊢; exact hsmall) hC₀ (by positivity) hMinterval
      hC₀ hC₀ (hCN 0) (hCN 1) (hCM 0)
  let Kband : ℝ := max Knear Ksplit
  let Xband : ℝ := max Xnear Xsplit
  have hKband : 0 < Kband := hKnear.trans_le (le_max_left _ _)
  have hNearK : Knear ≤ Kband := le_max_left _ _
  have hSplitK : Ksplit ≤ Kband := le_max_right _ _
  have hψN1 : ContDiff ℝ 1 ψN := hψN.of_le (by simp)
  have hsNsym : Function.support ψN ⊆ Set.Icc (-C₀) C₀ :=
    hsN.trans (Set.Icc_subset_Icc (by linarith only [hcN, hC₀pos]) hTN₀)
  have hMbound : ∀ t : ℝ, |ψM t| ≤ CM 0 := by
    intro t
    simpa only [iteratedDeriv_zero, Real.norm_eq_abs] using hCMbound 0 t
  have hNbound : ∀ t : ℝ, |ψN t| ≤ CN 0 ∧ |deriv ψN t| ≤ CN 1 := by
    intro t
    exact ⟨by simpa only [iteratedDeriv_zero, Real.norm_eq_abs] using hCNbound 0 t,
      by simpa only [iteratedDeriv_one, Real.norm_eq_abs] using hCNbound 1 t⟩
  have hBetaAt := opening_high_beta_subpower dβ Eβ C TN ε hCpos.le hTNpos hε
  obtain ⟨Kα, Fα, hKα, hMomentAt⟩ := opening_moment dα Eα C TM hCpos.le hTMpos
  let D : ℝ := 2 * A + |Fα| + 2
  have hD : 0 < D := by dsimp only [D]; positivity
  let k : ℕ := Nat.ceil ((1 + ((2 * dβ + 5 : ℕ) : ℝ) * 2 + 2) / ε)
  let Ltail : ℝ := max (CM 0) (CM (k + 2))
  have hLtail : 0 ≤ Ltail := (hCM 0).trans (le_max_left _ _)
  have hTailAt := (opening_padded_truncation dβ Eβ 2 C ε 1
    (by norm_num) hCpos.le hε (by norm_num)).2
      (cM / 2) (2 * TM) Ltail 0 (by positivity) hMinterval hLtail
  let Lzero : ℝ := max (CM 0) (max (CM 1) (CM 2))
  have hLzero : 0 ≤ Lzero := (hCM 0).trans (le_max_left _ _)
  have hZeroAt := opening_zero_mode dβ Eβ C TN (2 * TM) Lzero ε D
    hCpos hTNpos (by positivity) hLzero hε ψM (hψM.of_le (by simp))
    (hsM.trans (Set.Icc_subset_Icc_left (by linarith))) (by
      intro t
      refine ⟨(by simpa only [iteratedDeriv_zero, Real.norm_eq_abs] using
        (hCMbound 0 t).trans (le_max_left _ _)), ?_, ?_⟩
      · simpa only [iteratedDeriv_one, Real.norm_eq_abs] using
          (hCMbound 1 t).trans ((le_max_left _ _).trans (le_max_right _ _))
      · simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero,
          Real.norm_eq_abs] using
          (hCMbound 2 t).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hDiagonalAt := opening_high_diagonal dβ sieveOmega δ ε C₀
    (2 * TM) C (CM 0) Eβ 0 D hω hδ hε hC₀ (by positivity) hCpos.le (hCM 0) hD.le
  let Bcount : ℝ := 2 + 4 / Real.log 2
  have hBcount : 0 < Bcount := by
    dsimp only [Bcount]
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  let Koff : ℝ := 36 * Kband * Bcount ^ 2 * (2 * TN)
  have hKoff : 0 < Koff := by dsimp only [Koff]; positivity
  have hLogAbsorb (K E ρ : ℝ) (hρ : 0 < ρ) :
      ∀ᶠ x : ℝ in Filter.atTop, K * (Real.log x) ^ E ≤ x ^ ρ := by
    clear * - hρ
    filter_upwards [((isLittleO_log_rpow_rpow_atTop E hρ).const_mul_left K).eventuallyLE,
      Filter.eventually_ge_atTop (0 : ℝ)] with x hx hx0
    exact (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 ρ)] using hx)
  have hmain : ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (M N R Q γ : ℝ), 0 < M → 0 < N → 0 < R → 0 < Q →
      x / C ≤ M * N → M * N ≤ C * x → N = x ^ γ →
      1 / 4 + 14 * sieveOmega + 4 * δ + 100 * ε ≤ γ →
      γ ≤ 1 / 2 →
      N ≤ C * x ^ (δ + 4 * ε) * R → R ≤ C * x ^ (-2 * ε) * N →
      x ^ (1 / 2 - ε) ≤ C * R * Q → R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε) →
      ∀ (α β : ℕ →₀ ℂ),
      (∀ n ∈ α.support, cM * M ≤ (n : ℝ) ∧ (n : ℝ) ≤ TM * M ∧
        ‖α n‖ ≤ C * (n.divisors.card : ℝ) ^ dα * (Real.log x) ^ Eα) →
      (∀ n ∈ β.support, cN * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ TN * N ∧
        ‖β n‖ ≤ C * (n.divisors.card : ℝ) ^ dβ * (Real.log x) ^ Eβ) →
      ∀ (S : Finset (ℕ × ℕ)),
      (∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) ∧
        Q ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * Q ∧
        R ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * R ∧
        Nonempty (DenseDivisibilityWitness
          ⟨max 1 (x ^ δ), show (1 : ℝ) ≤ max 1 (x ^ δ) from le_max_left _ _⟩ 1 p.1) ∧
        Nonempty (DenseDivisibilityWitness
          ⟨max 1 (x ^ δ), show (1 : ℝ) ≤ max 1 (x ^ δ) from le_max_left _ _⟩ 1 p.2) ∧
        (∀ t ∈ p.1.primeFactors,
          Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (t : ℝ))) →
      ∀ (a b₁ b₂ : ℕ), (∀ p ∈ S, Nat.Coprime (a * b₁ * b₂) (p.1 * p.2)) →
      (∑ p ∈ S, ‖deltaZero (finiteConvolution α β) p.1 p.2 a b₁ b₂‖) ≤
        η * (M * N) * (Real.log x) ^ (-A) := by
    filter_upwards [opening_high_scale_resources C₀ sieveOmega δ ε hC₀ hω hδ hε hworking
      (by norm_num at ⊢; exact hsmall),
      hMomentAt, hBetaAt, hZeroAt, hDiagonalAt, hTailAt,
      hLogAbsorb Koff (4 + D) (ε / 4) (by positivity),
      hLogAbsorb 1 D 1 zero_lt_one,
      Filter.eventually_ge_atTop Xband,
      Filter.eventually_ge_atTop (max (C₀ ^ 2) (max (2 * TN)
        (Real.exp (max 1 (26 * Kα / η ^ 2)))))]
      with x hscales hmomentAt hbetaAt hzeroAt hdiagonalAt htailAt hoffAbsorb
        htailAbsorb hxband hxlarge
    obtain ⟨hxexp, hxtwo, htarget, hscaleAt⟩ := hscales
    have hx1 : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hxtwo
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxexp
    have hlog0 : 0 < Real.log x := zero_lt_one.trans_le hlog1
    have hC₀square : C₀ ^ 2 ≤ x := (le_max_left _ _).trans hxlarge
    have hTNx : 2 * TN ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hxlarge)
    intro M N R Q γ hM hN hR hQ hMNlo hMNhi hNγ hγlo hγhi hNR hRhi hRQlo hRQhi
      α β hα hβ S hS a b₁ b₂ hprim
    have hMNlo₀ : x / C₀ ≤ M * N :=
      (div_le_div_of_nonneg_left hx0.le hCpos hCC₀).trans hMNlo
    have hMNhi₀ : M * N ≤ C₀ * x := hMNhi.trans
      (mul_le_mul_of_nonneg_right hCC₀ hx0.le)
    have hNR₀ : N ≤ C₀ * x ^ (δ + 4 * ε) * R := hNR.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCC₀ (Real.rpow_nonneg hx0.le _)) hR.le)
    have hRhi₀ : R ≤ C₀ * x ^ (-2 * ε) * N := hRhi.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCC₀ (Real.rpow_nonneg hx0.le _)) hN.le)
    have hRQlo₀ : x ^ (1 / 2 - ε) ≤ C₀ * R * Q := hRQlo.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC₀ hR.le) hQ.le)
    have hRQhi₀ : R * Q ≤ C₀ * x ^ (1 / 2 + 2 * sieveOmega + ε) := hRQhi.trans
      (mul_le_mul_of_nonneg_right hCC₀ (Real.rpow_nonneg hx0.le _))
    obtain ⟨hNone, hNx, hMone, hMx, hRx, hQx, hMshort⟩ :=
      hscaleAt M N R Q γ hM hN hR hQ hMNlo₀ hMNhi₀ hNγ hγlo hγhi hNR₀ hRhi₀ hRQhi₀
    have hSsimple : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) := by
      intro p hp
      exact ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2.1⟩
    have hScoprime : ∀ p ∈ S, Nat.Coprime p.1 p.2 :=
      fun p hp => Nat.coprime_of_squarefree_mul (hSsimple p hp).2.2
    have hβpos (n : ℕ) (hn : n ∈ β.support) : 0 < n := by
      exact_mod_cast (mul_pos hcN hN).trans_le (hβ n hn).1
    have hαpos (n : ℕ) (hn : n ∈ α.support) : 0 < n := by
      exact_mod_cast (mul_pos hcM hM).trans_le (hα n hn).1
    let NI : ℕ := ⌊TN * N⌋₊
    have hβsupport : β.support ⊆ Finset.Icc 1 NI := fun n hn =>
      Finset.mem_Icc.mpr ⟨hβpos n hn, Nat.le_floor (hβ n hn).2.1⟩
    have hNI : (NI : ℝ) ≤ TN * N := Nat.floor_le (by positivity)
    have hNIx : (NI : ℝ) ≤ x ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      calc
        (NI : ℝ) ≤ TN * N := hNI
        _ ≤ x * x := mul_le_mul (by linarith only [hTNx, hTNpos]) hNx hN.le hx0.le
        _ = x ^ 2 := (pow_two x).symm
    have hNIscale : (NI : ℝ) ≤ C₀ * N := hNI.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hTN₀, hTNpos]) hN.le)
    let sm : Finset ℕ := Finset.Icc 1 ⌊(2 * TM) * M⌋₊
    let w : ℕ → ℝ := fun n => ψM ((n : ℝ) / M)
    have hsm : α.support ⊆ sm := by
      intro n hn
      refine Finset.mem_Icc.mpr ⟨hαpos n hn, Nat.le_floor ?_⟩
      exact (hα n hn).2.1.trans (by nlinarith only [hTMpos, hM])
    have hw0 : ∀ n ∈ sm, 0 ≤ w n := fun n _ => hMnonneg _
    have hw1 : ∀ n ∈ α.support, 1 ≤ w n := by
      intro n hn
      exact hMmajor _ ⟨(le_div_iff₀ hM).mpr (hα n hn).1,
        (div_le_iff₀ hM).mpr (hα n hn).2.1⟩
    have hψNmajor : ∀ n ∈ β.support, 1 ≤ ψN ((n : ℝ) / N) := by
      intro n hn
      exact hNmajor _ ⟨(le_div_iff₀ hN).mpr (hβ n hn).1,
        (div_le_iff₀ hN).mpr (hβ n hn).2.1⟩
    have hαmoment := hmomentAt M hM hMx α (fun n hn =>
      ⟨hαpos n hn, (hα n hn).2.1, (hα n hn).2.2⟩)
    let H : ℕ → ℝ := fun g => x ^ ε * R * Q ^ 2 / ((g : ℝ) * M)
    let X : ℕ → ℝ := fun g => x ^ (-5 * ε) * Q / H g
    let Y : Set.Ici (1 : ℝ) :=
      ⟨max 1 (x ^ δ), show (1 : ℝ) ≤ max 1 (x ^ δ) from le_max_left _ _⟩
    obtain ⟨u₀, hu₀⟩ := opening_coherent_dense_selector Y Q hQ X
    let u : ℕ → ℕ → ℕ := fun g q =>
      if γ ≤ 1 / 2 - 2 * sieveOmega - δ / 2 ∧ 1 ≤ H g then u₀ g (g * q) else 1
    let shells : ℕ → ℕ := fun g => if H g < 1 then 0 else Nat.log 2 ⌊H g⌋₊ + 1
    let J : ℕ → Finset ℤ := fun g =>
      (Finset.Ioo (-((2 : ℤ) ^ shells g)) ((2 : ℤ) ^ shells g)).erase 0
    have hXwindow (g : ℕ) (hg : 0 < g)
        (hcut : γ ≤ 1 / 2 - 2 * sieveOmega - δ / 2) (hH : 1 ≤ H g) :
        1 ≤ X g ∧ X g ≤ Q := by
      have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
      have hlower := ((sourceHighGamma_scale_envelopes sieveOmega δ ε C₀ x M N R Q
        (H g) (g : ℝ) γ hω hδ hε hworking (by norm_num at ⊢; exact hsmall) hC₀ hx1 hM hN hR hQ hg1
        hMNlo₀ hNγ hNR₀ hRhi₀ hRQhi₀ rfl hγhi).2 hγlo hcut).1
      exact opening_selector_target_window C₀ x ε Q (H g) (δ / 2 - 7 * ε) 1
        hC₀ hx1 hε.le hQ hH (by norm_num) htarget (by
          simpa only [Nat.cast_one, Real.rpow_neg hC₀pos.le, Real.rpow_two,
            one_div] using hlower)
    have hu : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.2 = p₂.2 →
        let g := Nat.gcd p₁.1 p₂.1
        0 < u g (p₁.1 / g) ∧ u g (p₁.1 / g) ∣ p₁.1 / g := by
      intro p₁ hp₁ p₂ hp₂ _ g
      have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (hSsimple p₁ hp₁).1
      have hgq : g ∣ p₁.1 := Nat.gcd_dvd_left _ _
      by_cases huse : γ ≤ 1 / 2 - 2 * sieveOmega - δ / 2 ∧ 1 ≤ H g
      · have hrec : g * (p₁.1 / g) = p₁.1 := Nat.mul_div_cancel' hgq
        have hw := hXwindow g hg huse.1 huse.2
        obtain ⟨_, _, _, hlo, hhi, _, _, hdense, _, _⟩ := hS p₁ hp₁
        have hs := hu₀ g p₁.1 hg hgq hlo hhi hdense hw.1 hw.2
        simpa only [u, ite_eq_left huse, hrec] using ⟨hs.1, hs.2.2.1⟩
      · simp only [u, ite_eq_right huse, zero_lt_one, one_dvd, and_self]
    let Ω : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
      (S ×ˢ S).filter (fun p => p.1.2 = p.2.2)
    let G : Finset ℕ := Ω.image (fun p => Nat.gcd p.1.1 p.2.1)
    let 𝒜 : ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun g =>
      (Ω.filter (fun p => Nat.gcd p.1.1 p.2.1 = g)).image (fun p =>
        (p.1.2, u g (p.1.1 / g), (p.1.1 / g) / u g (p.1.1 / g), p.2.1 / g))
    let γβ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
    let L : ℕ → Finset ℤ := fun r =>
      ((γβ.support ×ˢ γβ.support).filter
        (fun p => p.1 ≠ p.2 ∧ Int.ModEq (r : ℤ) p.1 p.2)).image
          (fun p => (p.2 - p.1) / (r : ℤ))
    let LI : ℕ := ⌊(2 * TN) * N / R⌋₊
    let Lall : Finset ℤ := (Finset.Icc (-(LI : ℤ)) (LI : ℤ)).erase 0
    let bins : ℕ → Finset ℕ := fun g => (𝒜 g).image (fun t => Nat.log 2 t.2.1)
    let block : ℕ → ℤ → ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun g ℓ i =>
      (𝒜 g).filter (fun t => ℓ ∈ L t.1 ∧ Nat.log 2 t.2.1 = i)
    have hfactor := mixedFourier_offDiagonal_gcd_shift_factorization
      sm w S β (fun _ => 0) a b₁ b₂ J u hSsimple hprim hu
    have hGdata (g : ℕ) (hg : g ∈ G) :
        0 < g ∧ Squarefree g ∧ (g : ℝ) ≤ 2 * Q ∧
        Nat.Coprime (a * b₁ * b₂) g ∧
        ∀ p ∈ g.primeFactors,
          Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (p : ℝ) := by
      obtain ⟨p, hpΩ, hpg⟩ := Finset.mem_image.mp hg
      obtain ⟨hp₁, _⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hpΩ).1
      obtain ⟨hq, _, hsf, _, hqhi, _, _, _, _, hrough⟩ := hS p.1 hp₁
      have hgdvd : g ∣ p.1.1 := by
        rw [← hpg]
        exact Nat.gcd_dvd_left _ _
      have hgpos : 0 < g := by
        rw [← hpg]
        exact Nat.gcd_pos_of_pos_left _ hq
      have hgle : (g : ℝ) ≤ (p.1.1 : ℝ) := by
        exact_mod_cast Nat.le_of_dvd hq hgdvd
      refine ⟨hgpos, hsf.of_mul_left.squarefree_of_dvd hgdvd, hgle.trans hqhi,
        (hprim p.1 hp₁).of_dvd_right (dvd_mul_of_dvd_left hgdvd p.1.2), ?_⟩
      intro t ht
      exact hrough t (Nat.primeFactors_mono hgdvd hq.ne' ht)
    have hLall : ∀ r ∈ S.image Prod.snd, L r ⊆ Lall := by
      intro r hr ℓ hℓ
      have hℓne : ℓ ≠ 0 := (hfactor.2.1 r hr ℓ hℓ).1
      have hsupport0 : β.support ⊆ Finset.Icc 0 (0 + NI) := by
        intro n hn
        exact Finset.mem_Icc.mpr
          ⟨Nat.zero_le n, by simpa only [zero_add] using (Finset.mem_Icc.mp (hβsupport hn)).2⟩
      have hnat : ℓ.natAbs * r ≤ NI := hfactor.2.2.1 0 NI hsupport0 r hr ℓ hℓ
      have hRr : R ≤ (r : ℝ) := by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨_, _, _, _, _, hrlow, _, _, _, _⟩ := hS p hp
        exact hrlow
      have hreal : (ℓ.natAbs : ℝ) * (r : ℝ) ≤ (NI : ℝ) := by exact_mod_cast hnat
      have hratio : (ℓ.natAbs : ℝ) ≤ (2 * TN) * N / R := by
        apply (le_div_iff₀ hR).2
        calc
          (ℓ.natAbs : ℝ) * R ≤ (ℓ.natAbs : ℝ) * (r : ℝ) :=
            mul_le_mul_of_nonneg_left hRr (Nat.cast_nonneg _)
          _ ≤ (NI : ℝ) := hreal
          _ ≤ TN * N := hNI
          _ ≤ (2 * TN) * N :=
            mul_le_mul_of_nonneg_right (by linarith only [hTNpos]) hN.le
      have hℓLI : ℓ.natAbs ≤ LI := Nat.le_floor hratio
      have hℓabs : |ℓ| ≤ (LI : ℤ) := by
        have hh : (ℓ.natAbs : ℤ) ≤ (LI : ℤ) := by exact_mod_cast hℓLI
        simpa only [Int.natCast_natAbs] using hh
      exact Finset.mem_erase.mpr ⟨hℓne, Finset.mem_Icc.mpr (abs_le.mp hℓabs)⟩
    have hSelected (g : ℕ) (hg : g ∈ G)
        (hcut : γ ≤ 1 / 2 - 2 * sieveOmega - δ / 2) (hH : 1 ≤ H g)
        (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ 𝒜 g) :
        X g / ((g : ℝ) * x ^ δ) ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ X g := by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
      have hpg := (Finset.mem_filter.mp hp).2
      have hpΩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      obtain ⟨hp₁, _⟩ := Finset.mem_product.mp hpΩ.1
      have hgpos := (hGdata g hg).1
      have hgq : g ∣ p.1.1 := by rw [← hpg]; exact Nat.gcd_dvd_left _ _
      have hrec' : g * (p.1.1 / g) = p.1.1 := Nat.mul_div_cancel' hgq
      obtain ⟨_, _, _, hqlo, hqhi, _, _, hdense, _, _⟩ := hS p.1 hp₁
      have hwindow := hXwindow g hgpos hcut hH
      have hchoice := hu₀ g p.1.1 hgpos hgq hqlo hqhi hdense hwindow.1 hwindow.2
      have hY : (Y : ℝ) = x ^ δ := max_eq_right (Real.one_le_rpow hx1 hδ.le)
      simpa only [u, ite_eq_left (And.intro hcut hH), hrec', hY] using
        And.intro hchoice.2.2.2.2.1 hchoice.2.2.2.2.2.1
    have hBins (g : ℕ) (hg : g ∈ G) :
        ((bins g).card : ℝ) ≤ Bcount * Real.log x := by
      have hgpos := (hGdata g hg).1
      have hQsquare : 2 * Q ≤ x ^ 2 :=
        (opening_frequency_cutoff_power_bounds x ε M R Q g hxtwo hεone hMone
          hR.le hQ.le hRx hQx hgpos).2
      have hsubset : bins g ⊆ Finset.range (⌊2 * Real.log x / Real.log 2⌋₊ + 1) := by
        intro i hi
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨_, huPos, _, _, htS, _, _, _, _, _⟩ := (hfactor.1 g hg).2 t ht
        have hqPos : 0 < g * t.2.1 * t.2.2.1 := (hSsimple _ htS).1
        have huDvd : t.2.1 ∣ g * t.2.1 * t.2.2.1 :=
          dvd_mul_of_dvd_left (dvd_mul_left t.2.1 g) t.2.2.1
        have huUpper : (t.2.1 : ℝ) ≤ x ^ 2 := by
          calc
            (t.2.1 : ℝ) ≤ ((g * t.2.1 * t.2.2.1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_of_dvd hqPos huDvd
            _ ≤ 2 * Q := by
              obtain ⟨_, _, _, _, hqhi, _, _, _, _, _⟩ := hS _ htS
              exact hqhi
            _ ≤ x ^ 2 := hQsquare
        simpa only [Nat.log2_eq_log_two] using
          (opening_selected_dyadic_log_budget x hx1 t.2.1 huPos huUpper).1
      have hcard : ((bins g).card : ℝ) ≤
          ((Finset.range (⌊2 * Real.log x / Real.log 2⌋₊ + 1)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsubset
      have hbudget := (opening_selected_dyadic_log_budget x hx1 1 (by decide)
        (by simpa only [Nat.cast_one] using
          (show (1 : ℝ) ≤ x ^ 2 from by nlinarith only [hxtwo]))).2
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hnonneg : 0 ≤ (2 / Real.log 2) * Real.log x := by positivity
      calc
        ((bins g).card : ℝ) ≤ 2 * Real.log x / Real.log 2 + 1 := hcard.trans hbudget
        _ = (2 / Real.log 2) * Real.log x + 1 := by ring
        _ ≤ (2 / Real.log 2) * Real.log x + Real.log x := add_le_add_right hlog1 _
        _ ≤ 2 * ((2 / Real.log 2) * Real.log x + Real.log x) := by
          linarith only [hnonneg, hlog0.le]
        _ = Bcount * Real.log x := by dsimp only [Bcount]; ring
    have hShells (g : ℕ) (hg : g ∈ G) : (shells g : ℝ) ≤ Bcount * Real.log x := by
      have hupper := (opening_frequency_cutoff_power_bounds x ε M R Q g
        hxtwo hεone hMone hR.le hQ.le
        hRx hQx (hGdata g hg).1).1
      have hupperReal : H g ≤ x ^ (4 : ℝ) := by
        simpa only [H, Real.rpow_ofNat] using hupper
      simpa only [shells, Bcount] using opening_padded_count x (H g) hxexp hupperReal
    let Ebase : ℝ := M * N ^ 2 / R * (Real.log x) ^ (-D)
    have hEbase : 0 ≤ Ebase := by dsimp only [Ebase]; positivity
    have hSwitch (q : ℕ) (hq : Nat.Coprime (a * b₁ * b₂) q)
        (b : ℕ) (hb : b ∈ ({b₁, b₂} : Finset ℕ))
        (b' : ℕ) (hb' : b' ∈ ({b₁, b₂} : Finset ℕ)) :
        Nat.Coprime (a * b * b') q := by
      have ha : Nat.Coprime a q := hq.coprime_mul_right.coprime_mul_right
      have h₁ : Nat.Coprime b₁ q := hq.coprime_mul_right.coprime_mul_left
      have h₂ : Nat.Coprime b₂ q := hq.coprime_mul_left
      have hside (z : ℕ) (hz : z ∈ ({b₁, b₂} : Finset ℕ)) : Nat.Coprime z q := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact h₁
        · exact h₂
      exact (ha.mul_left (hside b hb)).mul_left (hside b' hb')
    have hOffDiagonalBound (c : ℕ × ℕ → ℂ)
        (hc : ∀ p ∈ S, ‖c p‖ ≤ 1)
        (b : ℕ) (hb : b ∈ ({b₁, b₂} : Finset ℕ))
        (b' : ℕ) (hb' : b' ∈ ({b₁, b₂} : Finset ℕ)) :
        ‖∑ r ∈ S.image Prod.snd,
          ∑ p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ p₂ ∈ S.filter (fun p => p.2 = r),
              c p₁ * star (c p₂) *
                ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                  if n₁ = n₂ then 0 else
                    β n₁ * star (β n₂) *
                      ∑ h ∈ J (Nat.gcd p₁.1 p₂.1),
                        mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a b b' n₁ n₂
                          ((h : ZMod (r * Nat.lcm p₁.1 p₂.1)).val)‖ ≤ Ebase := by
      clear htailAt hzeroAt hdiagonalAt hαmoment
      have hprimSides : ∀ p ∈ S, Nat.Coprime (a * b * b') (p.1 * p.2) :=
        fun p hp => hSwitch _ (hprim p hp) b hb b' hb'
      let F : ℕ → ℤ → Finset (ℕ × ℕ × ℕ × ℕ) → Finset ℤ → ℂ :=
        fun g ℓ B J' =>
          ∑ t ∈ B,
            c (g * t.2.1 * t.2.2.1, t.1) * star (c (g * t.2.2.2, t.1)) *
              ((M : ℂ) / ((t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2 : ℕ) : ℂ)) *
                ∑ n ∈ γβ.support.filter (fun n =>
                  Int.gcd n ((t.1 * g * t.2.1 * t.2.2.1 : ℕ) : ℤ) = 1 ∧
                  Int.gcd (n + ℓ * (t.1 : ℤ)) ((g * t.2.2.2 : ℕ) : ℤ) = 1),
                  γβ n * star (γβ (n + ℓ * (t.1 : ℤ))) *
                    (sourceCompatibility t.1 g b b' ℓ n : ℂ) *
                      ∑ h ∈ J', sourcePhi ψM M
                        (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2) h *
                          sourceTheta t.1 g t.2.1 t.2.2.1 t.2.2.2 a b b' ℓ n h
      let Jpos : ℕ → Finset ℤ := fun j =>
        Finset.Ico ((2 : ℤ) ^ j) ((2 : ℤ) ^ (j + 1))
      let Jneg : ℕ → Finset ℤ := fun j =>
        Finset.Ioc (-((2 : ℤ) ^ (j + 1))) (-((2 : ℤ) ^ j))
      let Fband : ℕ → ℤ → ℕ → ℕ → Bool → ℂ := fun g ℓ i j side =>
        F g ℓ (block g ℓ i) (if side then Jneg j else Jpos j)
      have hPoint : ∀ g ∈ G, ∀ ℓ ∈ (Finset.Icc (-(LI : ℤ)) (LI : ℤ)).erase 0,
          ∀ i ∈ bins g, ∀ j ∈ Finset.range (shells g), ∀ side : Bool,
            ‖Fband g ℓ i j side‖ ≤
              Kband * M * N * (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ) *
                x ^ (-ε / 4) := by
        intro g hg ℓ _hℓ i _hi j hj side
        have hgpos : 0 < g := (hGdata g hg).1
        by_cases hempty : block g ℓ i = ∅
        · simp only [Fband, F, hempty, Finset.sum_empty, norm_zero]
          positivity
        have hHone : 1 ≤ H g := by
          by_contra hbad
          have hsmallH : H g < 1 := lt_of_not_ge hbad
          simp [shells, hsmallH] at hj
        have hBlockGpos : 0 < (g : ℝ) := by exact_mod_cast hgpos
        have hBlockHpos : 0 < H g := zero_lt_one.trans_le hHone
        have hBlockTwo : (2 : ℝ) ≤ C₀ := (by norm_num : (2 : ℝ) ≤ 4).trans hC₀four
        have hPhase : ∀ t ∈ block g ℓ i,
            ‖c (g * t.2.1 * t.2.2.1, t.1)‖ ≤ 1 ∧
            ‖c (g * t.2.2.2, t.1)‖ ≤ 1 := by
          intro t ht
          obtain ⟨_, _, _, _, hp₁, hp₂, _, _, _, _⟩ :=
            (hfactor.1 g hg).2 t (Finset.mem_filter.mp ht).1
          exact ⟨hc _ hp₁, hc _ hp₂⟩
        have hPrimitive : ∀ t ∈ block g ℓ i, Nat.Coprime a t.1 := by
          intro t ht
          obtain ⟨_, _, _, _, hp₁, _, _, _, _, _⟩ :=
            (hfactor.1 g hg).2 t (Finset.mem_filter.mp ht).1
          have hp := hprimSides _ hp₁
          exact hp.coprime_mul_right.coprime_mul_right.of_dvd_right (dvd_mul_left _ _)
        have hbg : Nat.Coprime b g :=
          (hSwitch _ (hGdata g hg).2.2.2.1 b hb b' hb').coprime_mul_right.coprime_mul_left
        have hβCarrier : β.support ⊆ Finset.Icc 1 ⌊C₀ * N⌋₊ := by
          intro n hn
          refine Finset.mem_Icc.mpr ⟨hβpos n hn, Nat.le_floor ?_⟩
          exact (hβ n hn).2.1.trans (mul_le_mul_of_nonneg_right
            (by linarith only [hTN₀, hTNpos]) hN.le)
        have hβBound : ∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ε / 100) := by
          intro n hn
          exact (hβ n hn).2.2.trans (hbetaAt n (hβpos n hn)
            ((hβ n hn).2.1.trans (mul_le_mul_of_nonneg_left hNx hTNpos.le)))
        have hβMajor : ∀ n ∈ β.support, 1 ≤ ψN (((n : ℝ) - 0) / N) := by
          intro n hn
          simpa only [sub_zero] using hψNmajor n hn
        have hjShell : j ∈ Finset.range (Nat.log 2 ⌊H g⌋₊ + 1) := by
          simpa only [shells, ite_eq_right (not_lt_of_ge hHone)] using hj
        have hShellWindow : 1 ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ H g :=
          (padded_dyadic_cutoff_bounds (H g) hHone).2.2.2.2.2.2 j hjShell
        have hShellUpper : (2 : ℝ) ^ (j + 1) ≤ 2 * H g := by
          calc
            (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ, mul_comm]
            _ ≤ 2 * H g := mul_le_mul_of_nonneg_left hShellWindow.2 zero_le_two
        have hJband : ∀ h ∈ (if side then Jneg j else Jpos j),
            h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H g := by
          intro h hh
          cases side with
          | false =>
            change h ∈ Finset.Ico ((2 : ℤ) ^ j) ((2 : ℤ) ^ (j + 1)) at hh
            have hmem := Finset.mem_Ico.mp hh
            have hpos : 0 < h := (pow_pos (by norm_num : (0 : ℤ) < 2) j).trans_le hmem.1
            refine ⟨ne_of_gt hpos, ?_⟩
            have hreal : (h : ℝ) < (2 : ℝ) ^ (j + 1) := by exact_mod_cast hmem.2
            have hrealpos : 0 ≤ (h : ℝ) := by exact_mod_cast hpos.le
            rw [abs_of_nonneg hrealpos]
            exact hreal.le.trans hShellUpper
          | true =>
            change h ∈ Finset.Ioc (-((2 : ℤ) ^ (j + 1))) (-((2 : ℤ) ^ j)) at hh
            have hmem := Finset.mem_Ioc.mp hh
            have hneg : h < 0 := hmem.2.trans_lt
              (neg_lt_zero.mpr (pow_pos (by norm_num : (0 : ℤ) < 2) j))
            refine ⟨ne_of_lt hneg, ?_⟩
            have hreal : -((2 : ℝ) ^ (j + 1)) < (h : ℝ) := by exact_mod_cast hmem.1
            have hrealneg : (h : ℝ) ≤ 0 := by exact_mod_cast hneg.le
            rw [abs_of_nonpos hrealneg]
            exact (show -(h : ℝ) ≤ (2 : ℝ) ^ (j + 1) by linarith only [hreal]).trans
              hShellUpper
        have hKbound (K : ℝ) (hK : K ≤ Kband) :
            K * M * N * (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ) * x ^ (-ε / 4) ≤
              Kband * M * N * (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ) * x ^ (-ε / 4) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hM.le) hN.le)
                (Nat.cast_nonneg _)) hBlockGpos.le)
            (Real.rpow_nonneg hx0.le _)
        by_cases hcut : γ ≤ 1 / 2 - 2 * sieveOmega - δ / 2
        · obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
          let U : ℝ := (2 : ℝ) ^ i
          let V : ℝ := Q / ((g : ℝ) * U)
          have hU : 0 < U := by dsimp only [U]; positivity
          have hTupleGeometry (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ block g ℓ i) :
              0 < U ∧ 0 < V ∧ U * V = Q / (g : ℝ) ∧
              U ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ 2 * U ∧
              V / 2 ≤ (t.2.2.1 : ℝ) ∧ (t.2.2.1 : ℝ) ≤ 2 * V ∧
              x ^ (-δ - 5 * ε) * Q / ((g : ℝ) * H g) ≤ 2 * U ∧
              U ≤ x ^ (-5 * ε) * Q / H g ∧
              x ^ (5 * ε) * H g / (g : ℝ) ≤ V ∧
              V ≤ 2 * x ^ (δ + 5 * ε) * H g := by
            have htA : t ∈ 𝒜 g := (Finset.mem_filter.mp ht).1
            have htbin : Nat.log 2 t.2.1 = i := (Finset.mem_filter.mp ht).2.2
            obtain ⟨_, htu, _, _, htS, _, _, _, _, _⟩ := (hfactor.1 g hg).2 t htA
            have huLo : U ≤ (t.2.1 : ℝ) := by
              have hn : 2 ^ i ≤ t.2.1 := by
                simpa only [htbin] using Nat.pow_log_le_self 2 htu.ne'
              dsimp only [U]
              exact_mod_cast hn
            have huHi : (t.2.1 : ℝ) < 2 * U := by
              have hn : t.2.1 < 2 ^ (i + 1) := by
                simpa only [htbin] using
                  Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) t.2.1
              have hr : (t.2.1 : ℝ) < (2 : ℝ) ^ (i + 1) := by exact_mod_cast hn
              simpa only [U, pow_succ, mul_comm] using hr
            obtain ⟨_, _, _, hqLo, hqHi, _, _, _, _, _⟩ := hS _ htS
            have hselection := hSelected g hg hcut hHone t htA
            exact opening_one_bin_geometry x δ ε Q (H g) U g t.2.1 t.2.2.1
              hx1 hQ hBlockHpos hU hgpos huLo huHi.le
              (by simpa only [Nat.cast_mul] using hqLo)
              (by simpa only [Nat.cast_mul] using hqHi) hselection.1 hselection.2
          obtain ⟨_, hV, hUV, _, _, _, _, _, _, hVloOne, hVhiTwo⟩ :=
            hTupleGeometry t₀ ht₀
          have hVlo : x ^ (5 * ε) * H g / (g : ℝ) ≤ C₀ * V :=
            hVloOne.trans (le_mul_of_one_le_left hV.le hC₀)
          have hVhi : V ≤ C₀ * x ^ (δ + 5 * ε) * H g :=
            hVhiTwo.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hBlockTwo (Real.rpow_nonneg hx0.le _))
              hBlockHpos.le)
          have hUVhi : U * V ≤ C₀ * Q / (g : ℝ) := by
            rw [hUV]
            exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hQ.le hC₀)
              hBlockGpos.le
          have hFamily : ∀ t ∈ block g ℓ i,
              0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
              Squarefree (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2) ∧
              R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
              (t.2.1 : ℝ) ≤ C₀ * U ∧ (t.2.2.1 : ℝ) ≤ C₀ * V ∧
              Q ≤ ((g * t.2.1 * t.2.2.1 : ℕ) : ℝ) ∧
              Q ≤ ((g * t.2.2.2 : ℕ) : ℝ) ∧
              ((g * t.2.2.2 : ℕ) : ℝ) ≤ C₀ * Q := by
            intro t ht
            have htA : t ∈ 𝒜 g := (Finset.mem_filter.mp ht).1
            obtain ⟨hrt, htu, htv, htq, htS₁, htS₂, _, _, hsf, _⟩ :=
              (hfactor.1 g hg).2 t htA
            obtain ⟨_, _, _, hq₁lo, _, hrlo, hrhi, _, _, _⟩ := hS _ htS₁
            obtain ⟨_, _, _, hq₂lo, hq₂hi, _, _, _, _, _⟩ := hS _ htS₂
            obtain ⟨_, _, _, _, huHi, _, hvHi, _, _, _, _⟩ := hTupleGeometry t ht
            exact ⟨hrt, htu, htv, htq, hsf, hrlo, hrhi,
              huHi.trans (mul_le_mul_of_nonneg_right hBlockTwo hU.le),
              hvHi.trans (mul_le_mul_of_nonneg_right hBlockTwo hV.le),
              hq₁lo, hq₂lo, hq₂hi.trans (mul_le_mul_of_nonneg_right hBlockTwo hQ.le)⟩
          have hDense : ∀ t ∈ block g ℓ i,
              Nonempty (DenseDivisibilityWitness
                Y 1 (t.1 * g * t.2.1 * t.2.2.1)) ∧
              Nonempty (DenseDivisibilityWitness
                Y 1 (t.1 * g * t.2.2.2)) := by
            intro t ht
            obtain ⟨_, _, _, _, htS₁, htS₂, _, _, _, _⟩ :=
              (hfactor.1 g hg).2 t (Finset.mem_filter.mp ht).1
            obtain ⟨_, _, _, _, _, _, _, hdq₁, hdr, _⟩ := hS _ htS₁
            obtain ⟨_, _, _, _, _, _, _, hdq₂, _, _⟩ := hS _ htS₂
            have hd₁ := source_single_dense_mul_same Y t.1 (g * t.2.1 * t.2.2.1) hdr hdq₁
            have hd₂ := source_single_dense_mul_same Y t.1 (g * t.2.2.2) hdr hdq₂
            simpa only [Nat.mul_assoc] using And.intro hd₁ hd₂
          have hYbound : (Y : ℝ) ≤ x ^ δ :=
            max_le (Real.one_le_rpow hx1 hδ.le) le_rfl
          have hraw := hSplitAt x ((le_max_right Xnear Xsplit).trans hxband)
            M N R Q (H g) U V γ hM hN hR hQ hU hV
            hMNlo₀ hNγ hNR₀ hRhi₀ hRQhi₀ hγlo hcut
            g a b b' hgpos rfl hHone hUVhi hVlo hVhi Y hYbound
            (block g ℓ i) (if side then Jneg j else Jpos j)
            hFamily hDense hJband hPrimitive hbg c hPhase ℓ 0 ψM ψN
            hsM hMbound hψN1 hsNsym hNnonneg hNbound β hβCarrier hβBound hβMajor
          dsimp only at hraw
          dsimp only [Fband, F]
          exact (norm_sum_le _ _).trans (hraw.trans (hKbound Ksplit hSplitK))
        · have hunit (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ block g ℓ i) : t.2.1 = 1 := by
            have htA : t ∈ 𝒜 g := (Finset.mem_filter.mp ht).1
            obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp htA
            have huse : ¬ (γ ≤ 1 / 2 - 2 * sieveOmega - δ / 2 ∧ 1 ≤ H g) :=
              fun h => hcut h.1
            simp only [u, ite_eq_right huse]
          have hFamily : ∀ t ∈ block g ℓ i,
              t.2.1 = 1 ∧ 0 < t.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
              Squarefree (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2) ∧
              R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
              Q ≤ ((g * t.2.2.1 : ℕ) : ℝ) ∧
              ((g * t.2.2.1 : ℕ) : ℝ) ≤ 2 * Q ∧
              Q ≤ ((g * t.2.2.2 : ℕ) : ℝ) ∧
              ((g * t.2.2.2 : ℕ) : ℝ) ≤ 2 * Q := by
            intro t ht
            have htA : t ∈ 𝒜 g := (Finset.mem_filter.mp ht).1
            obtain ⟨hrt, _, htv, htq, htS₁, htS₂, _, _, hsf, _⟩ :=
              (hfactor.1 g hg).2 t htA
            obtain ⟨_, _, _, hq₁lo, hq₁hi, hrlo, hrhi, _, _, _⟩ := hS _ htS₁
            obtain ⟨_, _, _, hq₂lo, hq₂hi, _, _, _, _, _⟩ := hS _ htS₂
            refine ⟨hunit t ht, hrt, htv, htq, hsf, hrlo, hrhi, ?_, ?_, hq₂lo, hq₂hi⟩
            · simpa only [hunit t ht, Nat.mul_one] using hq₁lo
            · simpa only [hunit t ht, Nat.mul_one] using hq₁hi
          have hraw := hNearAt x ((le_max_left Xnear Xsplit).trans hxband)
            M N R Q (H g) γ hM hN hR hQ hMNlo₀ hNγ hNR₀ hRhi₀ hRQhi₀
            (le_of_not_ge hcut) hγhi g a b b' rfl hHone
            (block g ℓ i) (if side then Jneg j else Jpos j)
            hFamily hJband hPrimitive hbg c hPhase ℓ 0 ψM ψN
            hsM hMbound hψN1 hsNsym hNnonneg hNbound β hβCarrier hβBound hβMajor
          dsimp only at hraw
          dsimp only [Fband, F]
          exact (norm_sum_le _ _).trans (hraw.trans (hKbound Knear hNearK))
      have htwoQ : 2 * Q ≤ x ^ 2 := by
        calc
          2 * Q ≤ 2 * x := mul_le_mul_of_nonneg_left hQx (by norm_num)
          _ ≤ x * x := mul_le_mul_of_nonneg_right hxtwo hx0.le
          _ = x ^ 2 := (pow_two x).symm
      have hQI : (⌊2 * Q⌋₊ : ℝ) ≤ x ^ 2 :=
        (Nat.floor_le (by positivity : 0 ≤ 2 * Q)).trans htwoQ
      have hGI : ∀ g ∈ G, 0 < g ∧ g ≤ ⌊2 * Q⌋₊ :=
        fun g hg => ⟨(hGdata g hg).1, Nat.le_floor (hGdata g hg).2.2.1⟩
      have hLI : (LI : ℝ) ≤ (2 * TN) * N / R := Nat.floor_le (by positivity)
      have hsum := opening_summed_bands x (ε / 6) Kband Bcount (2 * TN) M N R
        hxexp hKband.le hBcount.le (by positivity) hM.le hN.le hR
        G ⌊2 * Q⌋₊ LI bins shells Fband hGI hQI hLI hBins hShells (by
          simpa only [show -3 * (ε / 6) / 2 = -ε / 4 by ring] using hPoint)
      have hsplit := opening_off_diagonal_split (cM / 2) (2 * TM) M
        (by positivity) hMinterval hM ψM hsM S β c a b b' shells u
        hSsimple hprimSides hu Lall hLall
      have hLogProduct :
          (Real.log x) ^ (4 + D) * (Real.log x) ^ (-D) = (Real.log x) ^ 4 := by
        rw [← Real.rpow_add hlog0, show (4 + D) + (-D) = (4 : ℝ) by ring]
        norm_num
      have hXProduct : x ^ (ε / 4) * x ^ (-ε / 4) = 1 := by
        rw [← Real.rpow_add hx0, show ε / 4 + (-ε / 4) = 0 by ring,
          Real.rpow_zero]
      have hOffScalar :
          Koff * (Real.log x) ^ 4 * x ^ (-ε / 4) ≤ (Real.log x) ^ (-D) := by
        calc
          _ = (Koff * (Real.log x) ^ (4 + D)) *
              ((Real.log x) ^ (-D) * x ^ (-ε / 4)) := by
            calc
              _ = Koff * ((Real.log x) ^ (4 + D) * (Real.log x) ^ (-D)) *
                  x ^ (-ε / 4) := by rw [hLogProduct]
              _ = _ := by ring
          _ ≤ x ^ (ε / 4) *
              ((Real.log x) ^ (-D) * x ^ (-ε / 4)) :=
            mul_le_mul_of_nonneg_right hoffAbsorb (by positivity)
          _ = (Real.log x) ^ (-D) := by
            calc
              _ = (Real.log x) ^ (-D) *
                  (x ^ (ε / 4) * x ^ (-ε / 4)) := by ring
              _ = _ := by rw [hXProduct, mul_one]
      calc
        _ ≤ ∑ g ∈ G, ∑ ℓ ∈ Lall, ∑ i ∈ bins g, ∑ j ∈ Finset.range (shells g),
            (‖F g ℓ (block g ℓ i) (Jpos j)‖ +
              ‖F g ℓ (block g ℓ i) (Jneg j)‖) := hsplit
        _ ≤ 36 * Kband * Bcount ^ 2 * (2 * TN) * (M * N ^ 2 / R) *
            (Real.log x) ^ 4 * x ^ (-ε / 4) := by
          simpa only [Fband, Bool.false_eq_true, ↓reduceIte,
            show -3 * (ε / 6) / 2 = -ε / 4 by ring] using hsum
        _ = (M * N ^ 2 / R) *
            (Koff * (Real.log x) ^ 4 * x ^ (-ε / 4)) := by
          dsimp only [Koff]
          ring
        _ ≤ (M * N ^ 2 / R) * (Real.log x) ^ (-D) :=
          mul_le_mul_of_nonneg_left hOffScalar (by positivity)
        _ = Ebase := rfl
    clear hNearAt hSplitAt hfactor hSelected hGdata hLall hBins hShells hu hu₀ hXwindow hψNmajor
    have hbaseOne : 1 ≤ M * N ^ 2 / R := by
      have hRsmall : R ≤ C₀ * N := hRhi₀.trans (by
        have hpow := Real.rpow_le_one_of_one_le_of_nonpos hx1
          (show -2 * ε ≤ 0 by linarith only [hε])
        simpa only [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow hC₀pos.le) hN.le)
      have hMNbig : C₀ ≤ M * N := by
        calc
          C₀ = C₀ ^ 2 / C₀ := by field_simp
          _ ≤ x / C₀ := div_le_div_of_nonneg_right hC₀square hC₀pos.le
          _ ≤ M * N := hMNlo₀
      apply (le_div_iff₀ hR).mpr
      calc
        1 * R = R := one_mul R
        _ ≤ C₀ * N := hRsmall
        _ ≤ (M * N) * N := mul_le_mul_of_nonneg_right hMNbig hN.le
        _ = M * N ^ 2 := by ring
    have hTailSmall : x ^ (-1 : ℝ) ≤ Ebase := by
      have hlogpower : (Real.log x) ^ D ≤ x := by
        simpa only [one_mul, Real.rpow_one] using htailAbsorb
      have hinv := inv_anti₀ (Real.rpow_pos_of_pos hlog0 D) hlogpower
      calc
        x ^ (-1 : ℝ) ≤ (Real.log x) ^ (-D) := by
          simpa only [Real.rpow_neg_one, Real.rpow_neg hlog0.le] using hinv
        _ ≤ M * N ^ 2 / R * (Real.log x) ^ (-D) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hlog0.le _) hbaseOne
    have hRlower : x ^ (-δ - 4 * ε) * N / C₀ ≤ R := by
      calc
        x ^ (-δ - 4 * ε) * N / C₀ = N / (C₀ * x ^ (δ + 4 * ε)) := by
          rw [show -δ - 4 * ε = -(δ + 4 * ε) by ring, Real.rpow_neg hx0.le]
          ring_nf
        _ ≤ R := (div_le_iff₀ (mul_pos hC₀pos (Real.rpow_pos_of_pos hx0 _))).mpr
          (by simpa only [mul_comm, mul_left_comm, mul_assoc] using hNR₀)
    have hScales : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧
        Q ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * Q ∧
        R ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * R ∧
        (p.1 : ℝ) ≤ x ^ (2 : ℝ) ∧ (p.2 : ℝ) ≤ x ^ (2 : ℝ) := by
      intro p hp
      obtain ⟨hq, hr, _, hqlo, hqhi, hrlo, hrhi, _, _, _⟩ := hS p hp
      have hQ2 : 2 * Q ≤ x ^ 2 := by nlinarith only [hQx, hxtwo]
      have hR2 : 2 * R ≤ x ^ 2 := by nlinarith only [hRx, hxtwo]
      exact ⟨hq, hr, hScoprime p hp, hqlo, hqhi, hrlo, hrhi,
        by simpa only [Real.rpow_two] using hqhi.trans hQ2,
        by simpa only [Real.rpow_two] using hrhi.trans hR2⟩
    have hEnergy : ∀ c : ℕ × ℕ → ℂ, (∀ p ∈ S, ‖c p‖ = 1) →
        dispersionEnergy sm w S β c a b₁ b₂ ≤ 13 * Ebase := by
      intro c hc
      have hc' : ∀ p ∈ S, ‖c p‖ ≤ 1 := fun p hp => (hc p hp).le
      let Dcorr : ℕ → ℕ → ℂ := fun b b' =>
        ∑ r ∈ S.image Prod.snd,
          ∑ p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ p₂ ∈ S.filter (fun p => p.2 = r),
              c p₁ * star (c p₂) *
                ∑ n ∈ β.support, β n * star (β n) *
                  (mixedFiberMass sm w p₁.1 p₂.1 r a b b' n n : ℂ)
      let Ocorr : ℕ → ℕ → ℂ := fun b b' =>
        ∑ r ∈ S.image Prod.snd,
          ∑ p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ p₂ ∈ S.filter (fun p => p.2 = r),
              c p₁ * star (c p₂) *
                ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                  if n₁ = n₂ then 0 else β n₁ * star (β n₂) *
                    ∑ h ∈ J (Nat.gcd p₁.1 p₂.1),
                      mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a b b' n₁ n₂
                        ((h : ZMod (r * Nat.lcm p₁.1 p₂.1)).val)
      apply opening_four_energy sm w S β c a b₁ b₂ Ebase Dcorr Ocorr
      · intro b hb b' hb'
        have hprimitive : ∀ p ∈ S, Nat.Coprime (a * b * b') (p.1 * p.2) :=
          fun p hp => hSwitch _ (hprim p hp) b hb b' hb'
        have htail := htailAt S β c NI M Q R hM hQ hR hβsupport hNIx
          (fun n hn => (hβ n hn).2.2) hc' hScales a b b' hprimitive ψM hψM hsM
          (by
            intro t
            simp only [Real.rpow_zero, mul_one]
            exact ⟨by simpa only [iteratedDeriv_zero] using
              (hCMbound 0 t).trans (le_max_left _ _),
              (hCMbound (k + 2) t).trans (le_max_right _ _)⟩) hMshort
        let V : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun r q₁ q₂ n₁ n₂ =>
          if n₁ = n₂ then (mixedFiberMass sm w q₁ q₂ r a b b' n₁ n₂ : ℂ)
          else mixedFiberFourierCoefficient sm w q₁ q₂ r a b b' n₁ n₂ 0 +
            ∑ h ∈ J (Nat.gcd q₁ q₂),
              mixedFiberFourierCoefficient sm w q₁ q₂ r a b b' n₁ n₂
                ((h : ZMod (r * Nat.lcm q₁ q₂)).val)
        have htail' :
            ‖mixedCorrelation sm w S β c a b b' -
                (∑ r ∈ S.image Prod.snd,
                  ∑ p₁ ∈ S.filter (fun p => p.2 = r),
                    ∑ p₂ ∈ S.filter (fun p => p.2 = r),
                      c p₁ * star (c p₂) *
                        ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                          β n₁ * star (β n₂) * V r p₁.1 p₂.1 n₁ n₂)‖ ≤ x ^ (-1 : ℝ) := by
          clear * - htail
          simpa only [opening_padded_window, V, J, shells, H, sm, w] using htail
        have hidentity := opening_truncated_identity sm w S β c a b b' J
        change
          (∑ r ∈ S.image Prod.snd,
            ∑ p₁ ∈ S.filter (fun p => p.2 = r),
              ∑ p₂ ∈ S.filter (fun p => p.2 = r),
                c p₁ * star (c p₂) *
                  ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                    β n₁ * star (β n₂) * V r p₁.1 p₂.1 n₁ n₂) =
            Dcorr b b' + offDiagonalZeroMode sm w S β c a b b' + Ocorr b b' at hidentity
        rw [hidentity] at htail'
        refine ⟨htail'.trans hTailSmall, ?_, hOffDiagonalBound c hc' b hb b' hb'⟩
        have hdiag := hdiagonalAt γ M Q R NI hγlo hγhi hM hQ hR
          (by simpa only [← hNγ] using hMNlo₀)
          (by simpa only [← hNγ] using hMNhi₀)
          (by simpa only [← hNγ] using hRlower)
          (by simpa only [← hNγ] using hRhi₀) hRQhi₀
          (by simpa only [← hNγ] using hNIscale) S β c hβsupport
          (fun n hn => (hβ n hn).2.2) hc'
          (fun p hp => by
            obtain ⟨hq, hr, hcp, hqlo, hqhi, hrlo, hrhi, _, _⟩ := hScales p hp
            exact ⟨hq, hr, hcp, hqlo, hqhi, hrlo, hrhi⟩)
          a b b' ψM (by
            intro t
            simpa only [Real.rpow_zero, mul_one, iteratedDeriv_zero, Real.norm_eq_abs]
              using hCMbound 0 t)
        calc
          ‖Dcorr b b'‖ ≤
              ∑ r ∈ S.image Prod.snd,
                ∑ p₁ ∈ S.filter (fun p => p.2 = r),
                  ∑ p₂ ∈ S.filter (fun p => p.2 = r),
                    ‖c p₁ * star (c p₂) *
                      (∑ n ∈ β.support, β n * star (β n) *
                        (mixedFiberMass sm w p₁.1 p₂.1 r a b b' n n : ℂ))‖ := by
            dsimp only [Dcorr]
            apply norm_sum_le_of_le
            intro r _
            apply norm_sum_le_of_le
            intro p₁ _
            exact norm_sum_le _ _
          _ ≤ Ebase := by simpa only [← hNγ, sm, w, Ebase] using hdiag
      · have hz := hzeroAt M N R Q hM hN hR hQ hMone hNx hQx hRhi
          sm S β c a b₁ b₂
          (fun n hn => ⟨hβpos n hn, (hβ n hn).2.1, (hβ n hn).2.2⟩) hc'
          (fun p hp => by
            obtain ⟨hq, hr, hcp, _, hqhi, hrlo, hrhi, _, _⟩ := hScales p hp
            exact ⟨hq, hr, hcp, hrlo, hrhi, hqhi⟩)
          hprim (fun p hp => (hS p hp).2.2.2.2.2.2.2.2.2)
        exact hz
    clear hOffDiagonalBound htailAt hzeroAt hdiagonalAt
    have hCauchy := opening_final_cauchy α β S sm w a b₁ b₂ R (13 * Ebase) hR
      (mul_nonneg (by norm_num) hEbase)
      (fun p hp => by
        obtain ⟨hq, hr, _, _, _, _, hrhi, _, _, _⟩ := hS p hp
        exact ⟨hq, hr, hrhi⟩) hprim hsm hw0 hw1 hEnergy
    refine opening_cauchy_logarithmic_absorption
      hM hN hR hKα hη hlog1
      ((le_max_right _ _).trans ((le_max_right _ _).trans hxlarge))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) hαmoment ?_
    simpa only [Ebase, D] using hCauchy
  obtain ⟨X₀, hX₀⟩ := hmain.exists_forall_of_atTop
  refine ⟨max (Real.exp 1) X₀, le_max_left _ _, ?_⟩
  intro x hx
  exact hX₀ x ((le_max_right _ _).trans hx)

end

set_option maxRecDepth 8192 in
open scoped Classical in
theorem sourceTypeI_II_triply_dense_uniform_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (sieveOmega δ σ : ℝ) (hω : 0 < sieveOmega) (hδ : 0 < δ) (hσ : 0 < σ)
    (hA : 72 * sieveOmega + 24 * δ < 1)
    (hB : 48 * sieveOmega + 16 * δ + 4 * σ < 1)
    (hC : 64 * sieveOmega + 20 * δ + 2 * σ < 1)
    {ι : Type*} (M N : ℝ → ι → ℝ) (α β : ℝ → ι → ℕ →₀ ℂ)
    (c C W X₀ : ℝ) (k s : ℕ)
    (hc : 0 < c) (hCscale : 1 ≤ C) (hW : 0 ≤ W) (hX₀ : Real.exp 1 ≤ X₀)
    (hscale : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι,
      x / C ≤ M x i * N x i ∧ M x i * N x i ≤ C * x ∧
      x ^ (1 / 2 - σ) ≤ N x i ∧ N x i ≤ x ^ (1 / 2 : ℝ))
    (hsupport : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι,
      (∀ n ∈ (α x i).support,
        c * M x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ C * M x i) ∧
      (∀ n ∈ (β x i).support,
        c * N x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ C * N x i))
    (hcoeff : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι, ∀ n : ℕ,
      ‖α x i n‖ ≤ W * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ k ∧
      ‖β x i n‖ ≤ W * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ k)
    (hSW : ∀ A : ℝ, 0 < A →
      ∃ KSW XSW : ℝ, 0 < KSW ∧ X₀ ≤ XSW ∧
        ∀ x : ℝ, XSW ≤ x → ∀ i : ι,
        ∀ q r a : ℕ, 0 < q → 0 < r → Nat.Coprime a q →
          ‖fullDiscrepancy
              ((β x i).filter (fun n : ℕ => Nat.Coprime n r)) q a‖ ≤
            KSW * ((q * r).divisors.card : ℝ) ^ s * N x i /
              (Real.log x) ^ A) :
    ∀ A : ℝ, 0 < A →
      ∃ K X : ℝ, 0 < K ∧ X₀ ≤ X ∧
        ∀ x : ℝ, X ≤ x → ∀ i : ι,
        ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
        ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
          (∑ q ∈ tripleSourceModuli
              ⟨max 1 (x ^ δ), show (1 : ℝ) ≤ max 1 (x ^ δ) from le_max_left _ _⟩
              ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊ I,
            ‖fullDiscrepancy (finiteConvolution (α x i) (β x i)) q a‖) ≤
              K * x / (Real.log x) ^ A := by
  classical
  have hdyadic_bin_count (x θ : ℝ) (Q : ℕ) (hx : Real.exp 1 ≤ x)
      (hθ : 0 ≤ θ) (hQ : Q ≤ ⌊x ^ θ⌋₊) :
      ((Nat.log 2 Q + 1 : ℕ) : ℝ) ≤
        (1 + θ / Real.log 2) * Real.log x := by
    have hxpos : 0 < x := (Real.exp_pos 1).trans_le hx
    have hlogx : 1 ≤ Real.log x := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
    have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hQreal : (Q : ℝ) ≤ x ^ θ :=
      (show (Q : ℝ) ≤ (⌊x ^ θ⌋₊ : ℝ) by exact_mod_cast hQ).trans
        (Nat.floor_le (Real.rpow_nonneg hxpos.le θ))
    have hlogbound : (Nat.log 2 Q : ℝ) * Real.log 2 ≤ θ * Real.log x := by
      by_cases hQzero : Q = 0
      · simpa only [hQzero, Nat.log_zero_right, Nat.cast_zero, zero_mul] using
          mul_nonneg hθ (zero_le_one.trans hlogx)
      · have hpow : (2 : ℝ) ^ Nat.log 2 Q ≤ x ^ θ :=
          (show (2 : ℝ) ^ Nat.log 2 Q ≤ (Q : ℝ) by
            exact_mod_cast Nat.pow_log_le_self 2 hQzero).trans hQreal
        have h := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpow
        simpa only [Real.log_pow, Real.log_rpow hxpos] using h
    have hquot : (Nat.log 2 Q : ℝ) ≤ θ * Real.log x / Real.log 2 :=
      (le_div_iff₀ hlogtwo).2 hlogbound
    calc
      ((Nat.log 2 Q + 1 : ℕ) : ℝ) = (Nat.log 2 Q : ℝ) + 1 := by norm_num
      _ ≤ θ * Real.log x / Real.log 2 + Real.log x := add_le_add hquot hlogx
      _ = (1 + θ / Real.log 2) * Real.log x := by ring
  have hpair_dyadic_cover (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (U V : ℕ)
      (hS : ∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ U ∧ 0 < p.2 ∧ p.2 ≤ V)
      (hw : ∀ p ∈ S, 0 ≤ w p) :
      (∑ p ∈ S, w p) ≤
        ∑ j ∈ Finset.Icc 0 (Nat.log 2 U),
          ∑ k ∈ Finset.Icc 0 (Nat.log 2 V),
            ∑ p ∈ S.filter (fun p =>
              2 ^ j ≤ p.1 ∧ p.1 ≤ 2 * 2 ^ j ∧
              2 ^ k ≤ p.2 ∧ p.2 ≤ 2 * 2 ^ k), w p := by
    have hmap : ∀ p ∈ S, (Nat.log 2 p.1, Nat.log 2 p.2) ∈
        (Finset.Icc 0 (Nat.log 2 U)) ×ˢ (Finset.Icc 0 (Nat.log 2 V)) := by
      intro p hp
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.log_mono_right (b := 2) (hS p hp).2.1⟩,
          Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.log_mono_right (b := 2) (hS p hp).2.2.2⟩⟩
    calc
      (∑ p ∈ S, w p) = ∑ j ∈ Finset.Icc 0 (Nat.log 2 U),
          ∑ k ∈ Finset.Icc 0 (Nat.log 2 V),
            ∑ p ∈ S.filter (fun p => Nat.log 2 p.1 = j ∧ Nat.log 2 p.2 = k), w p := by
        simpa only [Finset.sum_product, Prod.mk.injEq] using
          (Finset.sum_fiberwise_of_maps_to hmap w).symm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro k _
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨hpS, hj, hk⟩ := Finset.mem_filter.mp hp
          refine Finset.mem_filter.mpr ⟨hpS, ?_, ?_, ?_, ?_⟩
          · simpa only [hj] using Nat.pow_log_le_self 2 (hS p hpS).1.ne'
          · simpa only [hj, pow_succ, Nat.mul_comm] using
              (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p.1).le
          · simpa only [hk] using Nat.pow_log_le_self 2 (hS p hpS).2.2.1.ne'
          · simpa only [hk, pow_succ, Nat.mul_comm] using
              (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p.2).le
        · intro p hp _
          exact hw p (Finset.mem_filter.mp hp).1
  have hprime_product_pos (P : Finset ℕ) (hP : ∀ t ∈ P, Nat.Prime t) :
      0 < ∏ t ∈ P, t :=
    Finset.prod_pos (fun t ht => (hP t ht).pos)
  have hrough_data (Y Z : Set.Ici (1 : ℝ)) (B cutoff D U V : ℕ)
      (T : ℝ) (P : Finset ℕ) (hP : ∀ t ∈ P, Nat.Prime t)
      (p : ℕ × ℕ) (hp : p ∈ roughTripleFactorPairs Y Z B cutoff D U V T P) :
      0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) ∧
        p.1 * p.2 ∣ (∏ t ∈ P, t) ∧ D ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ 2 * D ∧
        (smallPrimePart B (p.1 * p.2) : ℝ) ≤ (Z : ℝ) ∧
        T / (Y : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ T * (Z : ℝ) ∧
        Nonempty (DenseDivisibilityWitness
          (inflatedScale Y Z) 1 p.1) ∧
        Nonempty (DenseDivisibilityWitness
          (inflatedScale Y Z) 1 p.2) ∧
        (∀ t ∈ p.1.primeFactors, B < t) := by
    classical
    obtain ⟨hrect, hsource, hsmall, hrough, hlo, hhi, hdense₁, hdense₂⟩ :=
      Finset.mem_filter.mp hp
    obtain ⟨htriple, hDlo, hDhi⟩ := Finset.mem_filter.mp hsource
    obtain ⟨_, hprodDiv, _⟩ := Finset.mem_filter.mp htriple
    have hsfP : Squarefree (∏ t ∈ P, t) := by
      apply Finset.squarefree_prod_of_pairwise_isCoprime
      · intro s hs t ht hst
        exact Nat.coprime_iff_isRelPrime.mp
          ((Nat.coprime_primes (hP s hs) (hP t ht)).mpr hst)
      · intro t ht
        exact (hP t ht).squarefree
    refine ⟨(Finset.mem_Ioc.mp (Finset.mem_product.mp hrect).1).1,
      (Finset.mem_Ioc.mp (Finset.mem_product.mp hrect).2).1,
      hsfP.squarefree_of_dvd hprodDiv, hprodDiv, hDlo, hDhi, hsmall,
      hlo, hhi, hdense₁, hdense₂, ?_⟩
    intro t ht
    have hPrough : ∀ s ∈ P.filter (fun s => B < s), Nat.Prime s :=
      fun s hs => hP s (Finset.mem_filter.mp hs).1
    have ht' : t ∈ P.filter (fun s => B < s) := by
      rw [← Nat.primeFactors_prod hPrough]
      exact Nat.primeFactors_mono hrough
        (hprime_product_pos (P.filter (fun s => B < s)) hPrough).ne' ht
    exact (Finset.mem_filter.mp ht').2
  have hprimitive_average_le (G : ℕ) (hG : 0 < G) (F : ℕ → ℝ) (E : ℝ)
      (hF : ∀ b ∈ primitiveResidues G, F b ≤ E) :
      (∑ b ∈ primitiveResidues G, F b) / (G.totient : ℝ) ≤ E := by
    have hcard : (primitiveResidues G).card = G.totient := by
      unfold primitiveResidues
      rw [Nat.totient_eq_card_coprime]
      congr 1
      ext b
      simp only [Finset.mem_filter, Nat.coprime_comm]
    have hphi : (G.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr hG).ne'
    calc
      (∑ b ∈ primitiveResidues G, F b) / (G.totient : ℝ) ≤
          (∑ b ∈ primitiveResidues G, E) / (G.totient : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum hF) (Nat.cast_nonneg _)
      _ = E := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        exact mul_div_cancel_left₀ E hphi
  have hselect_pairs (Y Z : Set.Ici (1 : ℝ)) (B cutoff : ℕ)
      (T : ℝ) (P : Finset ℕ) (hP : ∀ t ∈ P, Nat.Prime t) (hT : 1 ≤ T)
      (E : Finset ℕ)
      (hE : ∀ n ∈ E, n ∈ tripleSourceModuli Y cutoff P ∧ T ≤ (n : ℝ) ∧
        (smallPrimePart B n : ℝ) ≤ (Z : ℝ)) :
      ∃ S : Finset (ℕ × ℕ),
        (∀ F : ℕ → ℝ, (∑ n ∈ E, F n) = ∑ p ∈ S, F (p.1 * p.2)) ∧
        ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) ∧
          p.1 * p.2 ∈ E ∧ p.1 * p.2 ∣ (∏ t ∈ P, t) ∧
          T / (Y : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ T * (Z : ℝ) ∧
          Nonempty (DenseDivisibilityWitness
            (inflatedScale Y Z) 1 p.1) ∧
          Nonempty (DenseDivisibilityWitness
            (inflatedScale Y Z) 1 p.2) ∧
          (∀ t ∈ p.1.primeFactors, B < t) := by
    classical
    let U : ℕ := ⌈2 * (cutoff : ℝ) * (Y : ℝ) / T⌉₊
    let V : ℕ := ⌈T * (Z : ℝ)⌉₊
    have hTpos : 0 < T := zero_lt_one.trans_le hT
    have hYpos : 0 < (Y : ℝ) := zero_lt_one.trans_le Y.property
    have hV : T * (Z : ℝ) ≤ (V : ℝ) := Nat.le_ceil _
    have hex : ∀ n : ℕ, ∃ p : ℕ × ℕ, n ∈ E →
        p ∈ roughTripleFactorPairs Y Z B cutoff n U V T P ∧ p.1 * p.2 = n := by
      intro n
      by_cases hn : n ∈ E
      · obtain ⟨hsource, hTn, hsmall⟩ := hE n hn
        have hncut : n ≤ cutoff :=
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hsource).1).2
        have hncutR : (n : ℝ) ≤ (cutoff : ℝ) := by exact_mod_cast hncut
        have hU : 2 * (n : ℝ) * (Y : ℝ) / T ≤ (U : ℝ) := by
          calc
            2 * (n : ℝ) * (Y : ℝ) / T ≤
                2 * (cutoff : ℝ) * (Y : ℝ) / T :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hncutR (by norm_num)) hYpos.le) hTpos.le
            _ ≤ (U : ℝ) := Nat.le_ceil _
        have hdyadic : n ∈ dyadicTripleSourceModuli Y cutoff n P :=
          Finset.mem_filter.mpr ⟨hsource, le_rfl, by omega⟩
        obtain ⟨p, hp, hprod⟩ :=
          exists_roughTripleFactorPair Y Z B cutoff n U V T P hP hT hTn hU hV
            hdyadic hsmall
        exact ⟨p, fun _ => ⟨hp, hprod⟩⟩
      · exact ⟨(0, 0), fun h => (hn h).elim⟩
    choose pick hpick using hex
    have hinj : Set.InjOn pick E := by
      intro n hn m hm hnm
      exact (hpick n hn).2.symm.trans
        ((congrArg (fun p : ℕ × ℕ => p.1 * p.2) hnm).trans (hpick m hm).2)
    refine ⟨E.image pick, ?_, ?_⟩
    · intro F
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro n hn
      rw [(hpick n hn).2]
    · intro p hp
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hp, hprod⟩ := hpick n hn
      obtain ⟨hpos₁, hpos₂, hsf, hdiv, _, _, _, hlo, hhi, hdense₁, hdense₂,
        hrough⟩ := hrough_data Y Z B cutoff n U V T P hP (pick n) hp
      refine ⟨hpos₁, hpos₂, hsf, ?_, hdiv, hlo, hhi, hdense₁, hdense₂, hrough⟩
      simpa only [hprod] using hn
  obtain ⟨ω', δ', ε, hωw, hδw, hε, hεsmall, _, hεδ, hwork, _, _,
    hγlower, hγoverlap, hσlt, _, _, hωsmall, hδsmall⟩ :=
    source_typeI_II_parameter_retreat sieveOmega δ σ hω hδ hA hB hC
  norm_num at hεsmall
  have hω' : 0 < ω' := hω.trans hωw
  have hδ' : 0 < δ' := hδ.trans hδw
  have hεltδ : ε < δ' := hεsmall.trans_le
    (div_le_self hδ'.le (by norm_num))
  have hεbound : ε < 1 / 24 := hεltδ.trans hδsmall
  have hσgap : 0 < 1 / 2 - σ := by linarith only [hσ, hσlt]
  let θ : ℝ := 1 / 2 + 2 * sieveOmega
  have hθpos : 0 < θ := by dsimp only [θ]; linarith only [hω]
  have hθlt : θ < 1 := by dsimp only [θ]; linarith only [hωw, hωsmall]
  have hCpos : 0 < C := zero_lt_one.trans_le hCscale
  let C' : ℝ := max 4 (max C W)
  let c' : ℝ := min c 1
  have hC'4 : 4 ≤ C' := le_max_left _ _
  have hC'C : C ≤ C' := (le_max_left C W).trans (le_max_right _ _)
  have hC'W : W ≤ C' := (le_max_right C W).trans (le_max_right _ _)
  have hC' : 1 ≤ C' := by linarith only [hC'4]
  have hc' : 0 < c' := lt_min hc zero_lt_one
  have hc'c : c' ≤ c := min_le_left _ _
  have hc'C' : c' ≤ C' := (min_le_right _ _).trans hC'
  have hCevent : ∀ᶠ x : ℝ in Filter.atTop, C ≤ x ^ (1 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually
      (Filter.eventually_ge_atTop C)
  obtain ⟨XC, hXC⟩ := Filter.eventually_atTop.mp hCevent
  let Xbase : ℝ := max X₀ XC
  have hXbase₀ : X₀ ≤ Xbase := le_max_left _ _
  have hXbase : Real.exp 1 ≤ Xbase := hX₀.trans hXbase₀
  have hbalanced : ∀ x : ℝ, Xbase ≤ x → ∀ i : ι,
      x / C ≤ M x i * N x i ∧ M x i * N x i ≤ C * x ∧
      x ^ (1 / 8 : ℝ) ≤ M x i ∧ x ^ (1 / 8 : ℝ) ≤ N x i := by
    intro x hx i
    have hx₀ : X₀ ≤ x := hXbase₀.trans hx
    have hxexp : Real.exp 1 ≤ x := hX₀.trans hx₀
    have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxexp
    have hx1 : 1 ≤ x :=
      (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)).trans hxexp
    obtain ⟨hMNlo, hMNhi, hNlo, hNhi⟩ := hscale x hx₀ i
    have hNpos : 0 < N x i := (Real.rpow_pos_of_pos hxpos _).trans_le hNlo
    have hMpos : 0 < M x i :=
      pos_of_mul_pos_left ((div_pos hxpos hCpos).trans_le hMNlo) hNpos.le
    have hCp : C ≤ x ^ (1 / 4 : ℝ) := hXC x ((le_max_right _ _).trans hx)
    have hMquarter : x ^ (1 / 4 : ℝ) ≤ M x i := by
      refine le_of_mul_le_mul_right ?_ (mul_pos hCpos hNpos)
      calc
        x ^ (1 / 4 : ℝ) * (C * N x i) ≤
            x ^ (1 / 4 : ℝ) * (x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hCp hNhi hNpos.le (Real.rpow_nonneg hxpos.le _))
            (Real.rpow_nonneg hxpos.le _)
        _ = x := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
          norm_num
        _ ≤ M x i * (C * N x i) := by
          have hm := (div_le_iff₀ hCpos).mp hMNlo
          nlinarith only [hm]
    refine ⟨hMNlo, hMNhi, ?_, ?_⟩
    · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans hMquarter
    · exact (Real.rpow_le_rpow_of_exponent_le hx1
        (by linarith only [hσlt] : (1 / 8 : ℝ) ≤ 1 / 2 - σ)).trans hNlo
  have hsupportBase := fun x (hx : Xbase ≤ x) => hsupport x (hXbase₀.trans hx)
  have hcoeffBase := fun x (hx : Xbase ≤ x) => hcoeff x (hXbase₀.trans hx)
  have hSWbase : ∀ A : ℝ, 0 < A →
      ∃ KSW XSW : ℝ, 0 < KSW ∧ Xbase ≤ XSW ∧
        ∀ x : ℝ, XSW ≤ x → ∀ i : ι,
        ∀ q r a : ℕ, 0 < q → 0 < r → Nat.Coprime a q →
          ‖fullDiscrepancy ((β x i).filter (fun n : ℕ => Nat.Coprime n r)) q a‖ ≤
            KSW * ((q * r).divisors.card : ℝ) ^ s * N x i / (Real.log x) ^ A := by
    intro A hA
    obtain ⟨KSW, XSW, hKSW, _, hSW'⟩ := hSW A hA
    exact ⟨KSW, max Xbase XSW, hKSW, le_max_left _ _,
      fun x hx => hSW' x ((le_max_right _ _).trans hx)⟩
  intro A hA
  obtain ⟨B, KBV, XBV, hBpos, hKBV, hXBV, hBV⟩ :=
    balanced_bv_masked_uniform_log_saving M N α β c C W (1 / 8) Xbase k s
      hc hCscale hW (by norm_num) hXbase hbalanced hsupportBase hcoeffBase hSWbase A hA
  obtain ⟨KM, XM, hKM, hXM, hMean⟩ :=
    balanced_bv_meanTerm_uniform_log_saving M N α β c C W (1 / 8) Xbase k s
      hc hCscale hW (by norm_num) hXbase hbalanced hsupportBase hcoeffBase hSWbase
      θ (1 / 2 - 2 * ε) hθpos.le (by linarith only [hε]) A hA
  obtain ⟨KE, XE, hKE, hXE, hExceptional⟩ :=
    exceptional_smallPrimePart_fullDiscrepancy_log_saving
      θ hθpos hθlt (2 * k + 1) 0 (2 * k : ℕ) (C ^ 3)
      (one_le_pow₀ hCscale) A hA
  obtain ⟨XL, hXL, hLow⟩ :=
    sourceDeltaZero_rough_dyadic_uniform_log_saving_of_deligne
      hDeligne ω' δ' ε C' c' C' c' C' hω' hδ' hε hwork (by norm_num at ⊢; exact hεsmall)
      hC' hc' hc'C' hc' hc'C' k k k k (A + 2) 1 (by linarith only [hA]) zero_lt_one
  suffices hHighSource :
      ∃ XH : ℝ, Real.exp 1 ≤ XH ∧
        ∀ x : ℝ, XH ≤ x → ∀ M N R Q γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q →
        x / C' ≤ M * N → M * N ≤ C' * x → N = x ^ γ →
        1 / 4 + 14 * ω' + 4 * δ' + 100 * ε ≤ γ → γ ≤ 1 / 2 →
        N ≤ C' * x ^ (δ' + 4 * ε) * R →
        R ≤ C' * x ^ (-2 * ε) * N →
        x ^ (1 / 2 - ε) ≤ C' * R * Q →
        R * Q ≤ C' * x ^ (1 / 2 + 2 * ω' + ε) →
        ∀ α' β' : ℕ →₀ ℂ,
        (∀ n ∈ α'.support,
          c' * M ≤ (n : ℝ) ∧ (n : ℝ) ≤ C' * M ∧
          ‖α' n‖ ≤ C' * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ (k : ℝ)) →
        (∀ n ∈ β'.support,
          c' * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ C' * N ∧
          ‖β' n‖ ≤ C' * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ (k : ℝ)) →
        ∀ S : Finset (ℕ × ℕ),
        (∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) ∧
          Q ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * Q ∧
          R ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * R ∧
          Nonempty (DenseDivisibilityWitness
            ⟨max 1 (x ^ δ'), le_max_left (1 : ℝ) (x ^ δ')⟩ 1 p.1) ∧
          Nonempty (DenseDivisibilityWitness
            ⟨max 1 (x ^ δ'), le_max_left (1 : ℝ) (x ^ δ')⟩ 1 p.2) ∧
          (∀ t ∈ p.1.primeFactors,
            Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (t : ℝ))) →
        ∀ a b₁ b₂ : ℕ,
        (∀ p ∈ S, Nat.Coprime (a * b₁ * b₂) (p.1 * p.2)) →
        (∑ p ∈ S, ‖deltaZero (finiteConvolution α' β') p.1 p.2 a b₁ b₂‖) ≤
          1 * (M * N) * (Real.log x) ^ (-(A + 2)) by
    obtain ⟨XH, hXH, hHigh⟩ := hHighSource
    have hZevent : ∀ᶠ x : ℝ in Filter.atTop,
        Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ x ^ ε := by
      simpa only [Real.rpow_zero, one_mul] using
        small_prime_density_scale_absorption 0 ε hε
    have hLogevent : ∀ᶠ x : ℝ in Filter.atTop,
        ‖(Real.log x) ^ B‖ ≤ ‖x ^ ε‖ := by
      simpa only [one_mul] using
        (isLittleO_log_rpow_rpow_atTop B hε).bound (by norm_num : (0 : ℝ) < 1)
    obtain ⟨XZ, hXZ⟩ := Filter.eventually_atTop.mp hZevent
    obtain ⟨XP, hXP⟩ := Filter.eventually_atTop.mp hLogevent
    let X : ℝ := max XBV (max XM (max XE (max XL (max XH (max XZ XP)))))
    let Dθ : ℝ := 1 + θ / Real.log 2
    have hDθ : 0 < Dθ := by
      dsimp only [Dθ]
      exact add_pos zero_lt_one (div_pos hθpos (Real.log_pos (by norm_num)))
    let K : ℝ := KBV + KE * W ^ 2 + KM + C * Dθ ^ 2
    have hK : 0 < K := by
      dsimp only [K]
      positivity
    refine ⟨K, X, hK, hXbase₀.trans (hXBV.trans (le_max_left _ _)), ?_⟩
    intro x hx i I hI a ha
    have hxBV : XBV ≤ x := (le_max_left _ _).trans hx
    have hxM : XM ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
    have hxE : XE ≤ x := (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
    have hxL : XL ≤ x := (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx)))
    have hxH : XH ≤ x := (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hx))))
    have hxZ : XZ ≤ x := (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hx)))))
    have hxP : XP ≤ x := (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hx)))))
    have hxbase : Xbase ≤ x := hXBV.trans hxBV
    have hx₀ : X₀ ≤ x := hXbase₀.trans hxbase
    have hxexp : Real.exp 1 ≤ x := hX₀.trans hx₀
    have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxexp
    have hx1 : 1 ≤ x :=
      (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)).trans hxexp
    have hlog1 : 1 ≤ Real.log x := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxexp
    have hlogpos : 0 < Real.log x := zero_lt_one.trans_le hlog1
    obtain ⟨hMNlo, hMNhi, hNlo, hNhi⟩ := hscale x hx₀ i
    have hNpos : 0 < N x i := (Real.rpow_pos_of_pos hxpos _).trans_le hNlo
    have hMpos : 0 < M x i :=
      pos_of_mul_pos_left ((div_pos hxpos hCpos).trans_le hMNlo) hNpos.le
    have hMNpos : 0 < M x i * N x i := mul_pos hMpos hNpos
    let f : ℕ →₀ ℂ := finiteConvolution (α x i) (β x i)
    let Y : Set.Ici (1 : ℝ) :=
      ⟨max 1 (x ^ δ), le_max_left (1 : ℝ) (x ^ δ)⟩
    let Z : Set.Ici (1 : ℝ) :=
      ⟨Real.exp ((Real.log x) ^ (2 / 3 : ℝ)),
        Real.one_le_exp_iff.mpr (Real.rpow_nonneg hlogpos.le _)⟩
    let cutoff : ℕ := ⌊x ^ θ⌋₊
    let cutoffSmall : ℕ := ⌊x ^ (1 / 2 - ε)⌋₊
    let Brough : ℕ := ⌊Real.exp ((Real.log x) ^ (1 / 3 : ℝ))⌋₊
    let S₀ : Finset ℕ := tripleSourceModuli Y cutoff I
    let E : Finset ℕ := S₀.filter fun q =>
      cutoffSmall < q ∧ (smallPrimePart Brough q : ℝ) ≤ (Z : ℝ)
    let T : ℝ := x ^ (-3 * ε) * N x i
    have hY : (Y : ℝ) = x ^ δ := max_eq_right
      (Real.one_le_rpow hx1 hδ.le)
    have hZ : (Z : ℝ) ≤ x ^ ε := hXZ x hxZ
    have hYworking : (inflatedScale Y Z : ℝ) ≤ max 1 (x ^ δ') := by
      change (Y : ℝ) * (Z : ℝ) ≤ max 1 (x ^ δ')
      calc
        (Y : ℝ) * (Z : ℝ) ≤ x ^ δ * x ^ ε := by
          rw [hY]
          exact mul_le_mul_of_nonneg_left hZ (Real.rpow_nonneg hxpos.le _)
        _ = x ^ (δ + ε) := (Real.rpow_add hxpos _ _).symm
        _ ≤ x ^ δ' := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hεδ, hε])
        _ ≤ max 1 (x ^ δ') := le_max_right _ _
    have hT : 1 ≤ T := by
      calc
        1 ≤ x ^ (-3 * ε + (1 / 2 - σ)) :=
          Real.one_le_rpow hx1 (by linarith only [hεbound, hσlt])
        _ = x ^ (-3 * ε) * x ^ (1 / 2 - σ) := Real.rpow_add hxpos _ _
        _ ≤ T := mul_le_mul_of_nonneg_left hNlo (Real.rpow_nonneg hxpos.le _)
    have hTsmall : T ≤ x ^ (1 / 2 - ε) := by
      calc
        T ≤ x ^ (-3 * ε) * x ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hNhi (Real.rpow_nonneg hxpos.le _)
        _ = x ^ (-3 * ε + 1 / 2) := (Real.rpow_add hxpos _ _).symm
        _ ≤ x ^ (1 / 2 - ε) := Real.rpow_le_rpow_of_exponent_le hx1
          (by linarith only [hε])
    have hTZ : T * (Z : ℝ) ≤ x ^ (-2 * ε) * N x i := by
      calc
        T * (Z : ℝ) ≤ (x ^ (-3 * ε) * N x i) * x ^ ε :=
          mul_le_mul_of_nonneg_left hZ (zero_le_one.trans hT)
        _ = x ^ (-2 * ε) * N x i := by
          rw [mul_right_comm, ← Real.rpow_add hxpos,
            show -3 * ε + ε = -2 * ε by ring]
    have hS₀data (q : ℕ) (hq : q ∈ S₀) :
        0 < q ∧ q ≤ cutoff ∧ q ∣ ∏ p ∈ I, p := by
      obtain ⟨hinterval, hdiv, _⟩ := Finset.mem_filter.mp hq
      exact ⟨(Finset.mem_Icc.mp hinterval).1,
        (Finset.mem_Icc.mp hinterval).2, hdiv⟩
    have hS₀subset : S₀ ⊆ Finset.Icc 1 ⌊x ^ θ⌋₊ := by
      intro q hq
      exact Finset.mem_Icc.mpr ⟨(hS₀data q hq).1, (hS₀data q hq).2.1⟩
    have hS₀primitive (q : ℕ) (hq : q ∈ S₀) : Nat.Coprime a q :=
      ha.of_dvd_right (hS₀data q hq).2.2
    have hlogB : (Real.log x) ^ B ≤ x ^ ε := by
      simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hlogpos.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)] using hXP x hxP
    have hsmallcut : x ^ (1 / 2 - ε) ≤ Real.sqrt x / (Real.log x) ^ B := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogpos B)).mpr
      calc
        x ^ (1 / 2 - ε) * (Real.log x) ^ B ≤ x ^ (1 / 2 - ε) * x ^ ε :=
          mul_le_mul_of_nonneg_left hlogB (Real.rpow_nonneg hxpos.le _)
        _ = x ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hxpos]
          congr 1
          ring
        _ = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
    let U : ℕ := ⌊Real.sqrt x / (Real.log x) ^ B⌋₊
    have hsmallU : cutoffSmall ≤ U := Nat.floor_mono hsmallcut
    let F (q : ℕ) : ℝ := ⨆ b : (ZMod q)ˣ, ‖fullDiscrepancy f q (b : ZMod q).val‖
    have hFnonneg (q : ℕ) (hq : 0 < q) : 0 ≤ F q := by
      let : NeZero q := ⟨hq.ne'⟩
      have hb : BddAbove (Set.range fun b : (ZMod q)ˣ =>
          ‖fullDiscrepancy f q (b : ZMod q).val‖) := (Set.finite_range _).bddAbove
      exact (norm_nonneg _).trans (le_ciSup hb (1 : (ZMod q)ˣ))
    have hFbound (q : ℕ) (hq : q ∈ S₀) : ‖fullDiscrepancy f q a‖ ≤ F q := by
      let : NeZero q := ⟨(hS₀data q hq).1.ne'⟩
      have hb : BddAbove (Set.range fun b : (ZMod q)ˣ =>
          ‖fullDiscrepancy f q (b : ZMod q).val‖) := (Set.finite_range _).bddAbove
      have heq : ‖fullDiscrepancy f q
          (ZMod.unitOfCoprime a (hS₀primitive q hq) : ZMod q).val‖ =
            ‖fullDiscrepancy f q a‖ := by
        simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast, fullDiscrepancy,
          progressionMass, Nat.mod_mod]
      exact heq.symm.trans_le (le_ciSup hb (ZMod.unitOfCoprime a (hS₀primitive q hq)))
    have hfilterOne : f.filter (fun n : ℕ => Nat.Coprime n 1) = f := by
      ext n
      simp only [Finsupp.filter_apply]
      exact ite_eq_left (Nat.coprime_one_right n)
    have hBVone : (∑ q ∈ Finset.Ioc 0 U, F q) ≤ KBV * x / (Real.log x) ^ A := by
      have hb := hBV x hxBV i 1 zero_lt_one
      change (∑ q ∈ Finset.Ioc 0 U,
        ⨆ b : (ZMod q)ˣ, ‖fullDiscrepancy
          (f.filter (fun n : ℕ => Nat.Coprime n 1)) q (b : ZMod q).val‖) ≤ _ at hb
      rw [hfilterOne] at hb
      simpa only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one,
        one_pow, mul_one, F] using hb
    have hsmallBound :
        (∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), ‖fullDiscrepancy f q a‖) ≤
          KBV * x / (Real.log x) ^ A := by
      calc
        (∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), ‖fullDiscrepancy f q a‖) ≤
            ∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), F q :=
          Finset.sum_le_sum fun q hq => hFbound q (Finset.mem_filter.mp hq).1
        _ ≤ ∑ q ∈ Finset.Ioc 0 U, F q := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro q hq
            obtain ⟨hqS, hqcut⟩ := Finset.mem_filter.mp hq
            exact Finset.mem_Ioc.mpr ⟨(hS₀data q hqS).1, hqcut.trans hsmallU⟩
          · intro q hq _
            exact hFnonneg q (Finset.mem_Ioc.mp hq).1
        _ ≤ KBV * x / (Real.log x) ^ A := hBVone
    obtain ⟨hfSupport, hfCoeff⟩ := finiteConvolution_support_and_divisor_bound
      (α x i) (β x i) x (M x i) (N x i) c C W k
        hx1 hMpos hNpos hc hCscale hW hMNhi
        (hsupport x hx₀ i).1 (hsupport x hx₀ i).2
        (fun n _ => (hcoeff x hx₀ i n).1) (fun n _ => (hcoeff x hx₀ i n).2)
    have hExceptionalBound :
        (∑ q ∈ S₀.filter (fun q => (Z : ℝ) < (smallPrimePart Brough q : ℝ)),
          ‖fullDiscrepancy f q a‖) ≤ KE * W ^ 2 * x / (Real.log x) ^ A := by
      have hcoefE : ∀ n ∈ f.support,
          ‖f n‖ ≤ W ^ 2 * (n.divisors.card : ℝ) ^ (2 * k + 1) *
            (Real.log x) ^ ((2 * k : ℕ) : ℝ) := by
        intro n _
        simpa only [Real.rpow_natCast, f] using hfCoeff n
      have he := hExceptional x hxE (W ^ 2) (sq_nonneg W) S₀ hS₀subset
        (fun _ => a) hS₀primitive f hfSupport hcoefE
      simpa only [pow_zero, one_mul, Brough, Z] using he
    have hEdata (n : ℕ) (hn : n ∈ E) :
        n ∈ tripleSourceModuli Y cutoff I ∧ T ≤ (n : ℝ) ∧
          (smallPrimePart Brough n : ℝ) ≤ (Z : ℝ) := by
      obtain ⟨hnS, hnlarge, hnsmall⟩ := Finset.mem_filter.mp hn
      exact ⟨hnS, hTsmall.trans (Nat.lt_of_floor_lt hnlarge).le, hnsmall⟩
    obtain ⟨S, hSsum, hS⟩ := hselect_pairs Y Z Brough cutoff T I hI hT E hEdata
    have hSpair (p : ℕ × ℕ) (hp : p ∈ S) :
        0 < p.1 ∧ 0 < p.2 ∧ p.1 ≤ cutoff ∧ p.2 ≤ cutoff ∧
          Nat.Coprime p.1 p.2 ∧ Nat.Coprime a (p.1 * p.2) := by
      obtain ⟨hq, hr, hsf, hpE, _, _, _, _, _, _⟩ := hS p hp
      have hpS : p.1 * p.2 ∈ S₀ := (Finset.mem_filter.mp hpE).1
      have hcut := (hS₀data _ hpS).2.1
      exact ⟨hq, hr, (Nat.le_mul_of_pos_right _ hr).trans hcut,
        (Nat.le_mul_of_pos_left _ hq).trans hcut,
        Nat.coprime_of_squarefree_mul hsf, hS₀primitive _ hpS⟩
    have hSmean (p : ℕ × ℕ) (hp : p ∈ S) :
        0 < p.1 ∧ p.1 ≤ ⌊x ^ θ⌋₊ ∧
          0 < p.2 ∧ p.2 ≤ ⌊x ^ (1 / 2 - 2 * ε)⌋₊ ∧ Nat.Coprime p.1 p.2 := by
      obtain ⟨hq, hr, hqcut, _, hcop, _⟩ := hSpair p hp
      refine ⟨hq, hqcut, hr, ?_, hcop⟩
      apply (Nat.le_floor_iff (Real.rpow_nonneg hxpos.le _)).mpr
      calc
        (p.2 : ℝ) ≤ T * (Z : ℝ) := (hS p hp).2.2.2.2.2.2.1
        _ ≤ x ^ (-2 * ε) * N x i := hTZ
        _ ≤ x ^ (-2 * ε) * x ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hNhi (Real.rpow_nonneg hxpos.le _)
        _ = x ^ (1 / 2 - 2 * ε) := by
          rw [← Real.rpow_add hxpos]
          congr 1
          ring
    have hMeanBound : (∑ p ∈ S, ‖meanTerm f p.1 p.2 a‖) ≤
        KM * x / (Real.log x) ^ A :=
      hMean x hxM i S hSmean a (fun p hp => (hSpair p hp).2.2.2.2.2)
    let γ : ℝ := Real.log (N x i) / Real.log x
    have hNγ : N x i = x ^ γ := by
      apply Real.log_injOn_pos (Set.mem_Ioi.mpr hNpos)
        (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos hxpos γ))
      rw [Real.log_rpow hxpos]
      dsimp only [γ]
      field_simp
    have hγlo : 1 / 2 - σ ≤ γ := by
      apply (le_div_iff₀ hlogpos).mpr
      have hn := Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hNlo
      rwa [Real.log_rpow hxpos] at hn
    have hγhi : γ ≤ 1 / 2 := by
      apply (div_le_iff₀ hlogpos).mpr
      have hn := Real.log_le_log hNpos hNhi
      rwa [Real.log_rpow hxpos] at hn
    have hMNlo' : x / C' ≤ M x i * N x i :=
      (div_le_div_of_nonneg_left hxpos.le hCpos hC'C).trans hMNlo
    have hMNhi' : M x i * N x i ≤ C' * x :=
      hMNhi.trans (mul_le_mul_of_nonneg_right hC'C hxpos.le)
    have hαOpen : ∀ n ∈ (α x i).support,
        c' * M x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ C' * M x i ∧
        ‖α x i n‖ ≤ C' * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ (k : ℝ) := by
      intro n hn
      obtain ⟨hnlo, hnhi⟩ := (hsupport x hx₀ i).1 n hn
      refine ⟨(mul_le_mul_of_nonneg_right hc'c hMpos.le).trans hnlo,
        hnhi.trans (mul_le_mul_of_nonneg_right hC'C hMpos.le), ?_⟩
      rw [Real.rpow_natCast]
      exact (hcoeff x hx₀ i n).1.trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC'W (pow_nonneg (Nat.cast_nonneg _) _))
          (pow_nonneg hlogpos.le _))
    have hβOpen : ∀ n ∈ (β x i).support,
        c' * N x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ C' * N x i ∧
        ‖β x i n‖ ≤ C' * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ (k : ℝ) := by
      intro n hn
      obtain ⟨hnlo, hnhi⟩ := (hsupport x hx₀ i).2 n hn
      refine ⟨(mul_le_mul_of_nonneg_right hc'c hNpos.le).trans hnlo,
        hnhi.trans (mul_le_mul_of_nonneg_right hC'C hNpos.le), ?_⟩
      rw [Real.rpow_natCast]
      exact (hcoeff x hx₀ i n).2.trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC'W (pow_nonneg (Nat.cast_nonneg _) _))
          (pow_nonneg hlogpos.le _))
    let G : ℕ := ∏ p ∈ I, p
    have hG : 0 < G := hprime_product_pos I hI
    have hDeltaBound (b : ℕ) (hb : b ∈ primitiveResidues G) :
        (∑ p ∈ S, ‖deltaZero f p.1 p.2 a a b‖) ≤
          C * Dθ ^ 2 * x / (Real.log x) ^ A := by
      have hbG : Nat.Coprime b G := (Finset.mem_filter.mp hb).2
      have habG : Nat.Coprime (a * a * b) G := (ha.mul_left ha).mul_left hbG
      let J : Finset ℕ := Finset.Icc 0 (Nat.log 2 cutoff)
      let E₀ : ℝ := (M x i * N x i) * (Real.log x) ^ (-(A + 2))
      have hE₀ : 0 ≤ E₀ := mul_nonneg hMNpos.le (Real.rpow_nonneg hlogpos.le _)
      have hBand (j k' : ℕ) :
          (∑ p ∈ S.filter (fun p =>
              2 ^ j ≤ p.1 ∧ p.1 ≤ 2 * 2 ^ j ∧
              2 ^ k' ≤ p.2 ∧ p.2 ≤ 2 * 2 ^ k'),
            ‖deltaZero f p.1 p.2 a a b‖) ≤ E₀ := by
        let Q : ℝ := (2 ^ j : ℕ)
        let R : ℝ := (2 ^ k' : ℕ)
        let S' : Finset (ℕ × ℕ) := S.filter fun p =>
          2 ^ j ≤ p.1 ∧ p.1 ≤ 2 * 2 ^ j ∧
          2 ^ k' ≤ p.2 ∧ p.2 ≤ 2 * 2 ^ k'
        have hQ : 0 < Q := Nat.cast_pos.mpr (pow_pos (by norm_num) _)
        have hR : 0 < R := Nat.cast_pos.mpr (pow_pos (by norm_num) _)
        by_cases hS' : S' = ∅
        · change (∑ p ∈ S', ‖deltaZero f p.1 p.2 a a b‖) ≤ E₀
          simpa only [hS', Finset.sum_empty] using hE₀
        obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hS'
        obtain ⟨hpS, hqloN, hqhiN, hrloN, hrhiN⟩ := Finset.mem_filter.mp hp
        obtain ⟨hqpos, hrpos, hsf, hpE, hpdiv, hrloT, hrhiT, hdq, hdr, hrough⟩ :=
          hS p hpS
        have hqlo : Q ≤ (p.1 : ℝ) := by dsimp only [Q]; exact_mod_cast hqloN
        have hqhi : (p.1 : ℝ) ≤ 2 * Q := by dsimp only [Q]; exact_mod_cast hqhiN
        have hrlo : R ≤ (p.2 : ℝ) := by dsimp only [R]; exact_mod_cast hrloN
        have hrhi : (p.2 : ℝ) ≤ 2 * R := by dsimp only [R]; exact_mod_cast hrhiN
        have hqp : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
        have hrp : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
        have hprodlo : R * Q ≤ (p.1 : ℝ) * p.2 := by
          simpa only [mul_comm] using mul_le_mul hqlo hrlo hR.le hqp
        have hprodhi : (p.1 : ℝ) * p.2 ≤ 4 * (R * Q) := by
          have hm := mul_le_mul hqhi hrhi hrp (by positivity : 0 ≤ 2 * Q)
          nlinarith only [hm]
        obtain ⟨hpSource, hpLarge, _⟩ := Finset.mem_filter.mp hpE
        have hlarge : x ^ (1 / 2 - ε) < (p.1 : ℝ) * p.2 := by
          exact_mod_cast Nat.lt_of_floor_lt hpLarge
        have hupper : (p.1 : ℝ) * p.2 ≤ x ^ θ := by
          have hh : ((p.1 * p.2 : ℕ) : ℝ) ≤ (cutoff : ℝ) :=
            Nat.cast_le.mpr (hS₀data _ hpSource).2.1
          have hpcast : (p.1 : ℝ) * p.2 ≤ (cutoff : ℝ) := by
            simpa only [Nat.cast_mul] using hh
          exact hpcast.trans (Nat.floor_le (Real.rpow_nonneg hxpos.le _))
        have hRQlo : x ^ (1 / 2 - ε) ≤ C' * R * Q := by
          have hc := mul_le_mul_of_nonneg_right hC'4 (mul_nonneg hR.le hQ.le)
          nlinarith only [hlarge, hprodhi, hc]
        have hRQhi : R * Q ≤ C' * x ^ (1 / 2 + 2 * ω' + ε) := by
          calc
            R * Q ≤ x ^ θ := hprodlo.trans hupper
            _ ≤ x ^ (1 / 2 + 2 * ω' + ε) :=
              Real.rpow_le_rpow_of_exponent_le hx1
                (by dsimp only [θ]; linarith only [hωw, hε])
            _ ≤ C' * x ^ (1 / 2 + 2 * ω' + ε) :=
              le_mul_of_one_le_left (Real.rpow_nonneg hxpos.le _) hC'
        have hRhi : R ≤ C' * x ^ (-2 * ε) * N x i := by
          calc
            R ≤ (p.2 : ℝ) := hrlo
            _ ≤ T * (Z : ℝ) := hrhiT
            _ ≤ x ^ (-2 * ε) * N x i := hTZ
            _ ≤ C' * x ^ (-2 * ε) * N x i :=
              mul_le_mul_of_nonneg_right
                (le_mul_of_one_le_left (Real.rpow_nonneg hxpos.le (-2 * ε)) hC')
                hNpos.le
        have hNfromR : N x i ≤ C' * x ^ (δ' + 4 * ε) * R := by
          have hYpos : 0 < (Y : ℝ) := zero_lt_one.trans_le Y.property
          have ht := (div_le_iff₀ hYpos).mp hrloT
          have hNr : N x i ≤ x ^ (δ + 3 * ε) * (p.2 : ℝ) := by
            calc
              N x i = x ^ (3 * ε) * T := by
                dsimp only [T]
                rw [← mul_assoc, ← Real.rpow_add hxpos]
                rw [show 3 * ε + -3 * ε = 0 by ring, Real.rpow_zero, one_mul]
              _ ≤ x ^ (3 * ε) * ((p.2 : ℝ) * (Y : ℝ)) :=
                mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hxpos.le _)
              _ = x ^ (δ + 3 * ε) * (p.2 : ℝ) := by
                rw [hY]
                calc
                  x ^ (3 * ε) * ((p.2 : ℝ) * x ^ δ) =
                      (x ^ (3 * ε) * x ^ δ) * (p.2 : ℝ) := by ring
                  _ = x ^ (δ + 3 * ε) * (p.2 : ℝ) := by
                    rw [← Real.rpow_add hxpos,
                      show 3 * ε + δ = δ + 3 * ε by ring]
          calc
            N x i ≤ x ^ (δ + 3 * ε) * (p.2 : ℝ) := hNr
            _ ≤ x ^ (δ + 3 * ε) * (2 * R) :=
              mul_le_mul_of_nonneg_left hrhi (Real.rpow_nonneg hxpos.le _)
            _ ≤ x ^ (δ' + 4 * ε) * (2 * R) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hδw, hε]))
                (by positivity)
            _ ≤ C' * x ^ (δ' + 4 * ε) * R := by
              calc
                x ^ (δ' + 4 * ε) * (2 * R) = (2 * x ^ (δ' + 4 * ε)) * R := by ring
                _ ≤ (C' * x ^ (δ' + 4 * ε)) * R :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (by linarith only [hC'4] : (2 : ℝ) ≤ C')
                      (Real.rpow_nonneg hxpos.le (δ' + 4 * ε))) hR.le
        have hSource : ∀ t ∈ S',
            0 < t.1 ∧ 0 < t.2 ∧ Squarefree (t.1 * t.2) ∧
            Q ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * Q ∧
            R ≤ (t.2 : ℝ) ∧ (t.2 : ℝ) ≤ 2 * R ∧
            Nonempty (DenseDivisibilityWitness
              ⟨max 1 (x ^ δ'), le_max_left (1 : ℝ) (x ^ δ')⟩ 1 t.1) ∧
            Nonempty (DenseDivisibilityWitness
              ⟨max 1 (x ^ δ'), le_max_left (1 : ℝ) (x ^ δ')⟩ 1 t.2) ∧
            (∀ u ∈ t.1.primeFactors,
              Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (u : ℝ)) := by
          intro t ht
          obtain ⟨htS, htqlo, htqhi, htrlo, htrhi⟩ := Finset.mem_filter.mp ht
          obtain ⟨htq, htr, htsf, _, _, _, _, htdq, htdr, htrough⟩ := hS t htS
          refine ⟨htq, htr, htsf, ?_, ?_, ?_, ?_,
            denseDivisibility_mono_scale hYworking htdq,
            denseDivisibility_mono_scale hYworking htdr, ?_⟩
          · dsimp only [Q]
            exact_mod_cast htqlo
          · dsimp only [Q]
            exact_mod_cast htqhi
          · dsimp only [R]
            exact_mod_cast htrlo
          · dsimp only [R]
            exact_mod_cast htrhi
          · intro u hu
            exact Nat.lt_of_floor_lt (htrough u hu)
        have hPrimitive : ∀ t ∈ S', Nat.Coprime (a * a * b) (t.1 * t.2) := by
          intro t ht
          exact habG.of_dvd_right (hS t (Finset.mem_filter.mp ht).1).2.2.2.2.1
        by_cases hγcap : γ ≤ 1 / 2 - 4 * ω' - 2 * δ' - 50 * ε
        · simpa only [one_mul, f, S', E₀] using
            hLow x hxL (M x i) (N x i) R Q γ hMpos hNpos hR hQ
              hMNlo' hMNhi' hNγ (hγlower.le.trans hγlo) hγcap
              hNfromR hRhi hRQlo hRQhi (α x i) (β x i) hαOpen hβOpen S' hSource
              a a b hPrimitive
        · have hγhigh : 1 / 4 + 14 * ω' + 4 * δ' + 100 * ε ≤ γ :=
            hγoverlap.le.trans (le_of_lt (lt_of_not_ge hγcap))
          simpa only [one_mul, f, S', E₀] using
            hHigh x hxH (M x i) (N x i) R Q γ hMpos hNpos hR hQ
              hMNlo' hMNhi' hNγ hγhigh hγhi
              hNfromR hRhi hRQlo hRQhi (α x i) (β x i) hαOpen hβOpen S' hSource
              a a b hPrimitive
      have hcover := hpair_dyadic_cover S
        (fun p => ‖deltaZero f p.1 p.2 a a b‖) cutoff cutoff
        (fun p hp => ⟨(hSpair p hp).1, (hSpair p hp).2.2.1,
          (hSpair p hp).2.1, (hSpair p hp).2.2.2.1⟩)
        (fun _ _ => norm_nonneg _)
      have hcard : (J.card : ℝ) ≤ Dθ * Real.log x :=
        by simpa only [J, Nat.card_Icc, Nat.sub_zero, Dθ] using
          hdyadic_bin_count x θ cutoff hxexp hθpos.le le_rfl
      calc
        (∑ p ∈ S, ‖deltaZero f p.1 p.2 a a b‖) ≤
            ∑ j ∈ J, ∑ k' ∈ J,
              ∑ p ∈ S.filter (fun p =>
                2 ^ j ≤ p.1 ∧ p.1 ≤ 2 * 2 ^ j ∧
                2 ^ k' ≤ p.2 ∧ p.2 ≤ 2 * 2 ^ k'),
                ‖deltaZero f p.1 p.2 a a b‖ := hcover
        _ ≤ ∑ _j ∈ J, ∑ _k ∈ J, E₀ :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k' _ => hBand j k'
        _ = (J.card : ℝ) ^ 2 * E₀ := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
        _ ≤ (Dθ * Real.log x) ^ 2 * E₀ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hE₀
        _ ≤ (Dθ * Real.log x) ^ 2 * ((C * x) * (Real.log x) ^ (-(A + 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hMNhi (Real.rpow_nonneg hlogpos.le _))
            (sq_nonneg _)
        _ = C * Dθ ^ 2 * x / (Real.log x) ^ A := by
          rw [Real.rpow_neg hlogpos.le, Real.rpow_add hlogpos, Real.rpow_two]
          field_simp
    have hDispersionBound : (∑ p ∈ S, ‖dispersionTerm f p.1 p.2 a‖) ≤
        C * Dθ ^ 2 * x / (Real.log x) ^ A := by
      apply (sum_norm_dispersion_le_global_average f hG S ?_ a).trans
        (hprimitive_average_le G hG
          (fun b => ∑ p ∈ S, ‖deltaZero f p.1 p.2 a a b‖)
          (C * Dθ ^ 2 * x / (Real.log x) ^ A) hDeltaBound)
      intro p hp
      exact ⟨(hSpair p hp).2.2.2.2.1,
        (dvd_mul_right p.1 p.2).trans (hS p hp).2.2.2.2.1⟩
    have hGoodBound : (∑ q ∈ E, ‖fullDiscrepancy f q a‖) ≤
        (C * Dθ ^ 2 + KM) * x / (Real.log x) ^ A := by
      rw [hSsum]
      calc
        (∑ p ∈ S, ‖fullDiscrepancy f (p.1 * p.2) a‖) ≤
            ∑ p ∈ S, (‖dispersionTerm f p.1 p.2 a‖ + ‖meanTerm f p.1 p.2 a‖) := by
          apply Finset.sum_le_sum
          intro p _
          rw [fullDiscrepancy_eq_dispersion_add_mean]
          exact norm_add_le _ _
        _ = (∑ p ∈ S, ‖dispersionTerm f p.1 p.2 a‖) +
            ∑ p ∈ S, ‖meanTerm f p.1 p.2 a‖ := Finset.sum_add_distrib
        _ ≤ C * Dθ ^ 2 * x / (Real.log x) ^ A + KM * x / (Real.log x) ^ A :=
          (add_le_add) hDispersionBound hMeanBound
        _ = (C * Dθ ^ 2 + KM) * x / (Real.log x) ^ A := by ring
    have hSplit : (∑ q ∈ S₀, ‖fullDiscrepancy f q a‖) ≤
        (∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), ‖fullDiscrepancy f q a‖) +
        (∑ q ∈ S₀.filter (fun q => (Z : ℝ) < (smallPrimePart Brough q : ℝ)),
          ‖fullDiscrepancy f q a‖) +
        ∑ q ∈ E, ‖fullDiscrepancy f q a‖ := by
      dsimp only [E]
      simp only [Finset.sum_filter]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro q _
      by_cases hsmall : q ≤ cutoffSmall
      · by_cases hbad : (Z : ℝ) < (smallPrimePart Brough q : ℝ)
        · simp only [hsmall, hbad, not_lt_of_ge hsmall, false_and,
            ite_true, ite_false, add_zero]
          exact le_add_of_nonneg_right (norm_nonneg _)
        · simp only [hsmall, hbad, not_lt_of_ge hsmall, false_and,
            ite_true, ite_false, add_zero, le_refl]
      · have hlarge : cutoffSmall < q := lt_of_not_ge hsmall
        by_cases hbad : (Z : ℝ) < (smallPrimePart Brough q : ℝ)
        · simp only [hsmall, hbad, hlarge, not_le_of_gt hbad, and_false,
            ite_true, ite_false, zero_add, add_zero, le_refl]
        · have hgood : (smallPrimePart Brough q : ℝ) ≤ (Z : ℝ) := le_of_not_gt hbad
          simp only [hsmall, hbad, hlarge, hgood, and_self,
            ite_true, ite_false, zero_add, le_refl]
    change (∑ q ∈ S₀, ‖fullDiscrepancy f q a‖) ≤ K * x / (Real.log x) ^ A
    calc
      (∑ q ∈ S₀, ‖fullDiscrepancy f q a‖) ≤
          (∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), ‖fullDiscrepancy f q a‖) +
          (∑ q ∈ S₀.filter (fun q => (Z : ℝ) < (smallPrimePart Brough q : ℝ)),
            ‖fullDiscrepancy f q a‖) +
          ∑ q ∈ E, ‖fullDiscrepancy f q a‖ := hSplit
      _ ≤ KBV * x / (Real.log x) ^ A + KE * W ^ 2 * x / (Real.log x) ^ A +
          (C * Dθ ^ 2 + KM) * x / (Real.log x) ^ A :=
        (add_le_add) (add_le_add hsmallBound hExceptionalBound) hGoodBound
      _ = K * x / (Real.log x) ^ A := by dsimp only [K]; ring
  exact sourceDeltaZero_rough_dyadic_largeGamma_uniform_log_saving_of_deligne
      hDeligne ω' δ' ε C' c' C' c' C' hω' hδ' hε hwork (by norm_num at ⊢; exact hεsmall)
      hC' hc' hc'C' hc' hc'C' k k k k (A + 2) 1 (by linarith only [hA]) zero_lt_one

section
open scoped ContDiff

open Classical in
theorem sourceTheta_fixed_first_fiber_dense_cauchy_bound
    (T A₀ A₁ κ η : ℝ)
    (hT : 1 ≤ T) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (hκ : 0 < κ) (hη : 0 < η) :
    ∃ C X : ℝ, 0 < C ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ r q₀ q₁ a b₁ b₂ N₀ H K : ℕ,
        0 < r → 0 < q₀ → 0 < q₁ →
        (r : ℝ) ≤ x ^ κ → (H : ℝ) * (K : ℝ) ≤ x ^ κ →
        (r : ℝ) * (q₀ : ℝ) * (q₁ : ℝ) * (K : ℝ) ^ 2 ≤ x ^ κ →
      ∀ (F : Finset ℕ) (J : Finset ℤ),
        (∀ v ∈ F, 0 < v ∧ v ≤ K ∧ Squarefree (r * q₀ * q₁ * v)) →
        (∀ h ∈ J, h ≠ 0 ∧ -(H : ℤ) ≤ h ∧ h ≤ (H : ℤ)) →
        Nat.Coprime a r → Nat.Coprime b₁ q₀ →
      ∀ (ℓ : ℤ) (N t₀ W L : ℝ),
        (q₀ : ℝ) ≤ N → N ≤ (r : ℝ) ^ (3 : ℝ) → 0 ≤ W → 0 ≤ L →
      ∀ (Y : Set.Ici (1 : ℝ)),
        (∀ v ∈ F,
          Nonempty (DenseDivisibilityWitness
            Y 1 (r * q₀ * q₁)) ∧
          Nonempty (DenseDivisibilityWitness
            Y 1 (r * q₀ * v))) →
      ∀ (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ →
        Function.support ψ ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψ t) →
        (∀ t : ℝ, |ψ t| ≤ A₀ ∧ |deriv ψ t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 N₀ →
        (∀ n ∈ β.support, ‖β n‖ ≤ W) →
        (∀ n ∈ β.support, 1 ≤ ψ (((n : ℝ) - t₀) / N)) →
      ∀ (c : ℕ → ℤ → ℂ), (∀ v ∈ F, ∀ h ∈ J, ‖c v h‖ ≤ L) →
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      let P₀ : ℝ := (r : ℝ) * (q₀ : ℝ) * (q₁ : ℝ) * (K : ℝ) ^ 2
      (∑ v ∈ F, ‖∑ n ∈ βℤ.support,
        βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
          (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          ∑ h ∈ J, c v h * sourceTheta r q₀ 1 q₁ v a b₁ b₂ ℓ n h‖) ^ 2 ≤
        C * W ^ 4 * (Int.gcd (q₀ : ℤ) ℓ : ℝ) ^ 2 *
          (1 + (N₀ : ℝ) / (q₀ : ℝ)) * L ^ 2 * x ^ η *
          ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 *
              (Real.sqrt (N / (q₀ : ℝ)) * (P₀ * (Y : ℝ)) ^ (1 / 6 : ℝ)) +
            (N / (q₀ : ℝ) / (r : ℝ)) *
              (x ^ η * (J.card : ℝ) * (F.card : ℝ) *
                ((H : ℝ) * (K : ℝ) + (r : ℝ)))) := by
  obtain ⟨C, hC, hphase⟩ := sourceTheta_pair_finite_cauchy_bounds
    T A₀ A₁ 3 (η / κ) hT hA₀ hA₁ (div_pos hη hκ)
  obtain ⟨X, hX, hgcd⟩ := sourceSignedProduct_pair_gcd_sum_uniform κ η hκ hη
  refine ⟨C, X, hC, hX, ?_⟩
  intro x hx r q₀ q₁ a b₁ b₂ N₀ H K hr hq₀ hq₁ hrx hHKx hP₀x
    F J hF hJ ha hb₁ ℓ N t₀ W L hN hNr hW hL Y hY ψ hψ hψs hψ0 hψb
    β hβs hβ hψmajor c hc βℤ P₀
  have hxone : 1 ≤ x := hX.trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr
  have hq₀pos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hNpos : 0 < N := hq₀pos.trans_le hN
  have hYpos : 0 < (Y : ℝ) := zero_lt_one.trans_le Y.property
  by_cases hFempty : F = ∅
  · simp only [hFempty, Finset.sum_empty, zero_pow (by decide : 2 ≠ 0),
      Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero, add_zero, le_refl]
  obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
  have hK : 0 < K := (hF v₀ hv₀).1.trans_le (hF v₀ hv₀).2.1
  have hP₀pos : 0 < P₀ := by dsimp only [P₀]; positivity
  let f : ℕ → ℕ × ℕ := fun v => (q₁, v)
  let Fq : Finset (ℕ × ℕ) := F.image f
  have hfinj : Function.Injective f := by
    intro v w hvw
    exact congrArg Prod.snd hvw
  have hsum (g : (ℕ × ℕ) → ℝ) :
      (∑ q ∈ Fq, g q) = ∑ v ∈ F, g (f v) :=
    Finset.sum_image (fun _ _ _ _ hvw => hfinj hvw)
  have hFq (q : ℕ × ℕ) (hq : q ∈ Fq) : Squarefree (r * q₀ * q.1 * q.2) := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact (hF v hv).2.2
  have hYq (q : ℕ × ℕ) (hq : q ∈ Fq) :
      Nonempty (DenseDivisibilityWitness Y 1 (r * q₀ * q.1)) ∧
      Nonempty (DenseDivisibilityWitness Y 1 (r * q₀ * q.2)) := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact hY v hv
  let P : ℕ → ℕ → ℕ := fun v w =>
    Nat.lcm (r * q₀ * q₁ * v) (r * q₀ * q₁ * w)
  have hP (v : ℕ) (hv : v ∈ F) (w : ℕ) (hw : w ∈ F) :
      0 < P v w ∧ (r : ℝ) ≤ (P v w : ℝ) ∧ (P v w : ℝ) ≤ P₀ := by
    have hvpos : 0 < v := (hF v hv).1
    have hwpos : 0 < w := (hF w hw).1
    have hp : 0 < P v w := Nat.pos_of_ne_zero
      (Nat.lcm_ne_zero (hF v hv).2.2.ne_zero (hF w hw).2.2.ne_zero)
    have hdr : r ∣ P v w :=
      (show r ∣ r * q₀ * q₁ * v from ⟨q₀ * q₁ * v, by ring⟩).trans
        (Nat.dvd_lcm_left _ _)
    have hdP : P v w ∣ r * q₀ * q₁ * v * w := by
      apply Nat.lcm_dvd
      · exact ⟨w, by ring⟩
      · exact ⟨v, by ring⟩
    refine ⟨hp, by exact_mod_cast Nat.le_of_dvd hp hdr, ?_⟩
    calc
      (P v w : ℝ) ≤ ((r * q₀ * q₁ * v * w : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (by positivity) hdP
      _ = (r : ℝ) * (q₀ : ℝ) * (q₁ : ℝ) * ((v : ℝ) * (w : ℝ)) := by
        push_cast
        ring
      _ ≤ P₀ := by
        dsimp only [P₀]
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (Nat.cast_le.mpr (hF v hv).2.1)
            (Nat.cast_le.mpr (hF w hw).2.1) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (by positivity)
  have hNP (q : ℕ × ℕ) (hq : q ∈ Fq) (s : ℕ × ℕ) (hs : s ∈ Fq) :
      N ≤ (Nat.lcm (r * q₀ * q.1 * q.2) (r * q₀ * s.1 * s.2) : ℝ) ^ (3 : ℝ) := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
    exact hNr.trans (Real.rpow_le_rpow hrpos.le (hP v hv w hw).2.1 (by norm_num))
  have hPη (v : ℕ) (hv : v ∈ F) (w : ℕ) (hw : w ∈ F) :
      (P v w : ℝ) ^ (η / κ) ≤ x ^ η := by
    calc
      _ ≤ (x ^ κ) ^ (η / κ) := Real.rpow_le_rpow (Nat.cast_nonneg _)
        ((hP v hv w hw).2.2.trans hP₀x) (div_nonneg hη.le hκ.le)
      _ = x ^ η := by rw [← Real.rpow_mul hxpos.le]; congr 1; field_simp
  have hcop : Int.gcd (q₁ : ℤ) (r : ℤ) = 1 := by
    have hsf : Squarefree (r * q₁) := by
      have hh : Squarefree ((r * q₁) * (q₀ * v₀)) := by
        convert (hF v₀ hv₀).2.2 using 1
        ring
      exact hh.of_mul_left
    have hh := (Nat.coprime_of_squarefree_mul hsf).symm.gcd_eq_one
    simpa only [Int.gcd_natCast_natCast] using hh
  have hdet (v w : ℕ) (h k : ℤ) :
      Int.gcd (r : ℤ) (h * (q₁ : ℤ) * (w : ℤ) -
        k * (q₁ : ℤ) * (v : ℤ)) =
      Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) := by
    rw [Int.gcd_comm]
    have heq : h * (q₁ : ℤ) * (w : ℤ) -
        k * (q₁ : ℤ) * (v : ℤ) =
        (q₁ : ℤ) * (h * (w : ℤ) - k * (v : ℤ)) := by ring
    rw [heq, Int.gcd_mul_right_left_of_gcd_eq_one hcop]
  let F₁ : Finset (ℕ × ℕ) := F.image (fun v => (v, 1))
  have hsum₁ (g : (ℕ × ℕ) → ℝ) :
      (∑ q ∈ F₁, g q) = ∑ v ∈ F, g (v, 1) :=
    Finset.sum_image (fun _ _ _ _ hvw => congrArg Prod.fst hvw)
  have hcard₁ : F₁.card = F.card :=
    Finset.card_image_of_injective F (fun _ _ hvw => congrArg Prod.fst hvw)
  have hG₁ := hgcd x hx r H K hr hrx hHKx J F₁ hJ (by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨(hF v hv).1, by norm_num, by simpa using (hF v hv).2.1⟩)
  simp_rw [hsum₁] at hG₁
  simp only [Nat.cast_one, mul_one, hcard₁] at hG₁
  let G : ℝ := ∑ v ∈ F, ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J,
    (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ)
  have hG : G ≤ x ^ η * (J.card : ℝ) * (F.card : ℝ) *
      ((H : ℝ) * (K : ℝ) + (r : ℝ)) := by
    have heq : G = ∑ h ∈ J, ∑ w ∈ F, ∑ k ∈ J, ∑ v ∈ F,
        (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) := by
      calc
        G = ∑ w ∈ F, ∑ v ∈ F, ∑ h ∈ J, ∑ k ∈ J,
            (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) := Finset.sum_comm
        _ = ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J, ∑ v ∈ F,
            (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) := by
          apply Finset.sum_congr rfl
          intro w _
          exact Finset.sum_comm_cycle.symm
        _ = _ := Finset.sum_comm
    rw [heq]
    exact hG₁
  let c' : (ℕ × ℕ) → ℤ → ℂ := fun q h => c q.2 h
  have hc' (q : ℕ × ℕ) (hq : q ∈ Fq) (h : ℤ) (hh : h ∈ J) : ‖c' q h‖ ≤ L := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    simpa only [c', f] using hc v hv h hh
  have hraw := (hphase r q₀ a b₁ b₂ N₀ Fq J hFq ha hb₁ ℓ N t₀ W L
    hN hW hL hNP ψ hψ hψs hψ0 hψb β hβs hβ hψmajor c' hc').2 Y hYq
  simp_rw [hsum] at hraw
  simp only [f, c'] at hraw
  change _ ≤ C * W ^ 4 * (Int.gcd (q₀ : ℤ) ℓ : ℝ) ^ 2 *
    (1 + (N₀ : ℝ) / (q₀ : ℝ)) * L ^ 2 *
      ∑ v ∈ F, ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J,
        (P v w : ℝ) ^ (η / κ) *
          (Real.sqrt (N / (q₀ : ℝ)) * ((P v w : ℝ) * (Y : ℝ)) ^ (1 / 6 : ℝ) +
            (N / (q₀ : ℝ)) * ((Int.gcd (r : ℤ)
              (h * (q₁ : ℤ) * (w : ℤ) -
                k * (q₁ : ℤ) * (v : ℤ)) : ℝ) / (r : ℝ))) at hraw
  simp_rw [hdet] at hraw
  let B : ℝ := Real.sqrt (N / (q₀ : ℝ)) * (P₀ * (Y : ℝ)) ^ (1 / 6 : ℝ)
  let A : ℝ := N / (q₀ : ℝ) / (r : ℝ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hmain : (∑ v ∈ F, ‖∑ n ∈ βℤ.support,
      βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
        (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
        ∑ h ∈ J, c v h * sourceTheta r q₀ 1 q₁ v a b₁ b₂ ℓ n h‖) ^ 2 ≤
      C * W ^ 4 * (Int.gcd (q₀ : ℤ) ℓ : ℝ) ^ 2 *
      (1 + (N₀ : ℝ) / (q₀ : ℝ)) * L ^ 2 *
      ∑ v ∈ F, ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J,
        x ^ η * (B + A * (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ)) := by
    apply hraw.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro v hv
    apply Finset.sum_le_sum
    intro w hw
    apply Finset.sum_le_sum
    intro h _
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul (hPη v hv w hw) ?_ (by positivity) (Real.rpow_nonneg hxpos.le _)
    have hroot : Real.sqrt (N / (q₀ : ℝ)) *
        ((P v w : ℝ) * (Y : ℝ)) ^ (1 / 6 : ℝ) ≤ B := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right (hP v hv w hw).2.2 (zero_le_one.trans Y.property))
        (by norm_num)
    have hmean : (N / (q₀ : ℝ)) *
        ((Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) / (r : ℝ)) =
        A * (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) := by
      dsimp only [A]
      ring
    rw [hmean]
    exact add_le_add hroot le_rfl
  have hsumAffine : (∑ v ∈ F, ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J,
        x ^ η * (B + A * (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ))) =
      x ^ η * ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * B + A * G) := by
    simp only [G, mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  rw [hsumAffine] at hmain
  apply hmain.trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hG hA)

open Classical in
theorem sourceTheta_lower_typeIOne_uniform_power_saving
    (sieveOmega δ σ c₀ ρ C T TN A₀ A₁ L : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hσ : 0 ≤ σ) (hρ : 0 < ρ)
    (hmargin : 54 * sieveOmega + 15 * δ + 5 * σ + 10000 * ρ < 1)
    (hc₀ : 100 * ρ < c₀)
    (hC : 1 ≤ C) (hT : 1 ≤ T) (hTN : 1 ≤ TN)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hL : 0 ≤ L) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M N R Q H γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q →
        x / C ≤ M * N → N = x ^ γ →
        x ^ (-δ - 6 * ρ) * N ≤ R →
        R ≤ x ^ (-4 * ρ) * N →
        R * Q ≤ x ^ (1 / 2 + 2 * sieveOmega + ρ) →
        1 / 2 - σ ≤ γ → γ ≤ 1 / 2 - 2 * sieveOmega - c₀ →
      ∀ r q₀ q₁ a b₁ b₂ : ℕ,
        R ≤ (r : ℝ) → (r : ℝ) ≤ 2 * R →
        (q₀ : ℝ) * (q₁ : ℝ) ≤ 2 * Q →
        H = x ^ ρ * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
      ∀ (F : Finset ℕ) (J : Finset ℤ),
        (∀ v ∈ F, 0 < v ∧ (v : ℝ) ≤ 2 * Q / (q₀ : ℝ) ∧
          Squarefree (r * q₀ * q₁ * v)) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        Nat.Coprime a r → Nat.Coprime b₁ q₀ →
      ∀ (ℓ : ℤ) (t₀ : ℝ) (Y : Set.Ici (1 : ℝ)), (Y : ℝ) ≤ x ^ δ →
        (∀ v ∈ F,
          Nonempty (DenseDivisibilityWitness
            Y 1 (r * q₀ * q₁)) ∧
          Nonempty (DenseDivisibilityWitness
            Y 1 (r * q₀ * v))) →
      ∀ (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ →
        Function.support ψ ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψ t) →
        (∀ t : ℝ, |ψ t| ≤ A₀ ∧ |deriv ψ t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 ⌊TN * N⌋₊ →
        (∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ρ / 100)) →
        (∀ n ∈ β.support, 1 ≤ ψ (((n : ℝ) - t₀) / N)) →
      ∀ (c : ℕ → ℤ → ℂ), (∀ v ∈ F, ∀ h ∈ J, ‖c v h‖ ≤ L) →
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      (∑ v ∈ F, ‖∑ n ∈ βℤ.support,
        βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
          (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          ∑ h ∈ J, c v h * sourceTheta r q₀ 1 q₁ v a b₁ b₂ ℓ n h‖) ≤
        K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * Q / (q₀ : ℝ) * x ^ (-ρ / 2) := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hTNpos : 0 < TN := zero_lt_one.trans_le hTN
  have hc₀pos : 0 < c₀ := by linarith only [hc₀, hρ]
  obtain ⟨C₀, X₀, hC₀, hX₀, hraw⟩ := sourceTheta_fixed_first_fiber_dense_cauchy_bound
    T A₀ A₁ 10 (ρ / 100) hT hA₀ hA₁ (by norm_num) (by positivity)
  obtain ⟨Xρ, hXρ⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hρ).eventually_ge_atTop (max C 2))
  let K := Real.sqrt (250 * C₀ * (1 + TN) * L ^ 2 + 1)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, max 16 (max X₀ Xρ), hK,
    le_trans (by norm_num : (1 : ℝ) ≤ 16) (le_max_left _ _), ?_⟩
  intro x hx M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQ hγlo hγcut
    r q₀ q₁ a b₁ b₂ hRr hrR hq₁Q hH hHone F J hF hJ ha hb₁
    ℓ t₀ Y hYx hY ψ hψ hψs hψ0 hψb β hβs hβ hψmajor c hc βℤ
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hxgt : 1 < x := by linarith only [hx16]
  have hxone : 1 ≤ x := hxgt.le
  have hxpos : 0 < x := zero_lt_one.trans hxgt
  have hx₀ : X₀ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxρ : Xρ ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hCpower : C ≤ x ^ ρ := (le_max_left _ _).trans (hXρ x hxρ)
  have htwopower : 2 ≤ x ^ ρ := (le_max_right _ _).trans (hXρ x hxρ)
  have hMNcost : x ^ (1 - ρ) ≤ M * N := by
    calc
      x ^ (1 - ρ) = x / x ^ ρ := by rw [Real.rpow_sub hxpos, Real.rpow_one]
      _ ≤ x / C := div_le_div_of_nonneg_left hxpos.le hCpos hCpower
      _ ≤ M * N := hMN
  by_cases hFempty : F = ∅
  · simp only [hFempty, Finset.sum_empty]
    positivity
  obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
  have hsf := (hF v₀ hv₀).2.2
  have hq₀ : 0 < q₀ := Nat.pos_of_ne_zero hsf.of_mul_left.of_mul_left.of_mul_right.ne_zero
  have hq₁ : 0 < q₁ := Nat.pos_of_ne_zero hsf.of_mul_left.of_mul_right.ne_zero
  have hqpos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hqone : 1 ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hrpos : 0 < (r : ℝ) := hR.trans_le hRr
  have hrnat : 0 < r := by exact_mod_cast hrpos
  have hHpos : 0 < H := zero_lt_one.trans_le hHone
  have hγhi : γ ≤ 1 / 2 := by linarith only [hγcut, hω, hc₀pos]
  let HN : ℕ := ⌊2 * H⌋₊
  let KN : ℕ := ⌊2 * Q / (q₀ : ℝ)⌋₊
  let P₀ : ℝ := (r : ℝ) * (q₀ : ℝ) * (q₁ : ℝ) * (KN : ℝ) ^ 2
  obtain ⟨hqN, hNr, hrx, hHKx, hPx, hPupper, hHK⟩ :=
    sourceLowerTypeIOne_geometry sieveOmega δ σ ρ x M N R Q H γ r q₀ q₁
      hω hδ hσ hρ hmargin hx16 htwopower hM hN hR hQ hq₀ hq₁
      hMNcost hNγ hNR hRN hRQ hγlo hγhi hRr hrR hH hHone hq₁Q
  have hHN : (HN : ℝ) ≤ 2 * H := Nat.floor_le (by positivity)
  have hKN : (KN : ℝ) ≤ 2 * Q / (q₀ : ℝ) := Nat.floor_le (by positivity)
  have hFnat (v : ℕ) (hv : v ∈ F) : 0 < v ∧ v ≤ KN ∧ Squarefree (r * q₀ * q₁ * v) :=
    ⟨(hF v hv).1, (Nat.le_floor_iff (by positivity)).mpr (hF v hv).2.1, (hF v hv).2.2⟩
  have hKNpos : 0 < KN := (hFnat v₀ hv₀).1.trans_le (hFnat v₀ hv₀).2.1
  have hPpos : 0 < P₀ := by dsimp only [P₀]; positivity
  have hJnat (h : ℤ) (hh : h ∈ J) : h ≠ 0 ∧ -(HN : ℤ) ≤ h ∧ h ≤ (HN : ℤ) := by
    have hreal : (h.natAbs : ℝ) ≤ 2 * H := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact (hJ h hh).2
    have habs : h.natAbs ≤ HN := (Nat.le_floor_iff (by positivity)).mpr hreal
    exact ⟨(hJ h hh).1, by omega, by omega⟩
  have hFcard : (F.card : ℝ) ≤ 2 * Q / (q₀ : ℝ) := by
    have hsub : F ⊆ Finset.Icc 1 KN := fun v hv =>
      Finset.mem_Icc.mpr ⟨(hFnat v hv).1, (hFnat v hv).2.1⟩
    have hh : F.card ≤ KN := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hh).trans hKN
  have hJcard : (J.card : ℝ) ≤ 5 * H := by
    have hsub : J ⊆ Finset.Icc (-(HN : ℤ)) (HN : ℤ) :=
      fun h hh => Finset.mem_Icc.mpr (hJnat h hh).2
    have hcard := Int.card_Icc_of_le (a := -(HN : ℤ)) (b := (HN : ℤ)) (by omega)
    have hcardR : ((Finset.Icc (-(HN : ℤ)) (HN : ℤ)).card : ℝ) =
        (HN : ℝ) + 1 - (-(HN : ℝ)) := by exact_mod_cast hcard
    have hh : (J.card : ℝ) ≤ ((Finset.Icc (-(HN : ℤ)) (HN : ℤ)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith only [hh, hcardR, hHN, hHone]
  let D : ℝ := x ^ (ρ / 100)
  have hDpos : 0 < D := Real.rpow_pos_of_pos hxpos _
  have hDone : 1 ≤ D := Real.one_le_rpow hxone (by positivity)
  let A : ℝ := Real.sqrt (N / (q₀ : ℝ)) * (P₀ * (Y : ℝ)) ^ (1 / 6 : ℝ)
  let B : ℝ := N / (q₀ : ℝ) / (r : ℝ)
  have hYpos : 0 < (Y : ℝ) := zero_lt_one.trans_le Y.property
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  let S : ℝ := (J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A +
    B * (D * (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ)))
  have hS0 : 0 ≤ S :=
    (add_nonneg) (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hA0)
      (mul_nonneg hB0 (mul_nonneg
        (mul_nonneg (mul_nonneg hDpos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))))
  let U : ℝ := ∑ v ∈ F, ‖∑ n ∈ βℤ.support,
    βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
      (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
      ∑ h ∈ J, c v h * sourceTheta r q₀ 1 q₁ v a b₁ b₂ ℓ n h‖
  let g : ℝ := (Int.gcd (q₀ : ℤ) ℓ : ℝ)
  let Z : ℝ := g * N * Q / (q₀ : ℝ)
  have hU : 0 ≤ U := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hg : 0 ≤ g := Nat.cast_nonneg _
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hbound := hraw x hx₀ r q₀ q₁ a b₁ b₂ ⌊TN * N⌋₊ HN KN
    hrnat hq₀ hq₁ hrx hHKx hPx F J hFnat hJnat ha hb₁
    ℓ N t₀ D L hqN hNr hDpos.le hL Y hY ψ hψ hψs hψ0 hψb β hβs hβ hψmajor c hc
  clear hraw
  change U ^ 2 ≤ C₀ * D ^ 4 * g ^ 2 *
    (1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ)) * L ^ 2 * D * S at hbound
  have hmass : 1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ) ≤ (1 + TN) * N / (q₀ : ℝ) := by
    have hf := Nat.floor_le (show 0 ≤ TN * N by positivity)
    calc
      _ ≤ N / (q₀ : ℝ) + (TN * N) / (q₀ : ℝ) :=
        (add_le_add) ((one_le_div hqpos).mpr hqN) (div_le_div_of_nonneg_right hf hqpos.le)
      _ = _ := by ring
  let E : ℝ := (5 * H) ^ 2 * (2 * Q / (q₀ : ℝ)) ^ 2 * A +
    B * (5 * H) * (2 * Q / (q₀ : ℝ)) * (4 * H * Q / (q₀ : ℝ) + (r : ℝ))
  have hbracket : S ≤ D * E := by
    have hparts : (J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A ≤
        (5 * H) ^ 2 * (2 * Q / (q₀ : ℝ)) ^ 2 * A :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hJcard 2)
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hFcard 2) (sq_nonneg _) (sq_nonneg _)) hA0
    have hmean : (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ)) ≤
        (5 * H) * (2 * Q / (q₀ : ℝ)) * (4 * H * Q / (q₀ : ℝ) + (r : ℝ)) := by gcongr
    have hfirst := hparts.trans (le_mul_of_one_le_left (by positivity) hDone)
    have hsecond := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hmean hDpos.le) hB0
    dsimp only [S, E]
    nlinarith only [hfirst, hsecond]
  have hNloCost : x ^ (1 / 2 - σ) ≤ N := by
    rw [hNγ]
    exact Real.rpow_le_rpow_of_exponent_le hxone hγlo
  have hNhiCost : N ≤ x ^ (1 / 2 : ℝ) := by
    rw [hNγ]
    exact Real.rpow_le_rpow_of_exponent_le hxone hγhi
  have hNcutCost : N ≤ x ^ (1 / 2 - 2 * sieveOmega - c₀) := by
    rw [hNγ]
    exact Real.rpow_le_rpow_of_exponent_le hxone hγcut
  have hHcost : H ≤ x ^ ρ * R * Q ^ 2 / M := by
    rw [hH]
    exact div_le_div_of_nonneg_left (by positivity) hM
      (le_mul_of_one_le_left hM.le hqone)
  obtain ⟨hleadCost, _, hsecondaryCost, _, hcollisionCost, _⟩ :=
    lower_order_normalized_cost_bounds x M N R Q H sieveOmega δ σ c₀ ρ
      hxgt hM hN hR hQ hHpos.le hρ.le hMNcost hNloCost hNhiCost hNR hRN hRQ hHcost
  have hlead : H ^ 2 * Real.sqrt Q * R ^ (1 / 6 : ℝ) *
      x ^ (δ / 6) / Real.sqrt N ≤ x ^ (-2 * ρ) :=
    hleadCost.trans (Real.rpow_le_rpow_of_exponent_le hxone
      (by linarith only [hmargin, hρ]))
  have hsecondary : H ^ 2 / R ≤ x ^ (-2 * ρ) :=
    hsecondaryCost.trans (Real.rpow_le_rpow_of_exponent_le hxone
      (by linarith only [hmargin, hω, hδ, hσ, hρ]))
  have hcollision : H / Q ≤ x ^ (-2 * ρ) :=
    (hcollisionCost hNcutCost).trans (Real.rpow_le_rpow_of_exponent_le hxone
      (by linarith only [hc₀, hρ]))
  have hnormalized : (N / (q₀ : ℝ)) * E ≤
      250 * (N * Q / (q₀ : ℝ)) ^ 2 * x ^ (-2 * ρ) :=
    sourceLowerTypeIOne_normalized_envelope δ x H N R Q (r : ℝ) (q₀ : ℝ) P₀ (Y : ℝ)
      (x ^ (-2 * ρ)) hxone hHpos hN hR hQ hRr hqone hPpos hYpos hYx hPupper
      hlead hsecondary hcollision
  have hfinalsq : U ^ 2 ≤
      (250 * C₀ * (1 + TN) * L ^ 2) * Z ^ 2 * D ^ 6 * x ^ (-2 * ρ) := by
    apply hbound.trans
    calc
      _ ≤ C₀ * D ^ 4 * g ^ 2 * ((1 + TN) * N / (q₀ : ℝ)) * L ^ 2 * D * (D * E) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmass (by positivity)) (sq_nonneg L)) hDpos.le)
          hbracket hS0 (by positivity)
      _ = (C₀ * (1 + TN) * L ^ 2 * g ^ 2 * D ^ 6) * ((N / (q₀ : ℝ)) * E) := by ring
      _ ≤ (C₀ * (1 + TN) * L ^ 2 * g ^ 2 * D ^ 6) *
          (250 * (N * Q / (q₀ : ℝ)) ^ 2 * x ^ (-2 * ρ)) :=
        mul_le_mul_of_nonneg_left hnormalized (by positivity)
      _ = _ := by dsimp only [Z]; ring
  have hpower : D ^ 6 * x ^ (-2 * ρ) ≤ x ^ (-ρ) := by
    calc
      D ^ 6 * x ^ (-2 * ρ) = x ^ (6 * (ρ / 100) - 2 * ρ) := by
        dsimp only [D]
        rw [← Real.rpow_mul_natCast hxpos.le, ← Real.rpow_add hxpos]
        congr 1
        ring
      _ ≤ x ^ (-ρ) := Real.rpow_le_rpow_of_exponent_le hxone (by linarith only [hρ])
  have hKsq : K ^ 2 = 250 * C₀ * (1 + TN) * L ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hsq : U ^ 2 ≤ (K * Z * x ^ (-ρ / 2)) ^ 2 := by
    calc
      U ^ 2 ≤ (250 * C₀ * (1 + TN) * L ^ 2) * Z ^ 2 *
          (D ^ 6 * x ^ (-2 * ρ)) := by simpa only [mul_assoc] using hfinalsq
      _ ≤ K ^ 2 * Z ^ 2 * x ^ (-ρ) := by
        gcongr
        rw [hKsq]
        linarith
      _ = _ := by
        rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hxpos.le]
        congr 1
        ring_nf
  have hfinal : U ≤ K * Z * x ^ (-ρ / 2) := (sq_le_sq₀ hU (by positivity)).mp hsq
  change U ≤ _
  convert hfinal using 1
  dsimp only [Z, g]
  ring

open Classical in
theorem sourceLowerOne_uniform_band
    (sieveOmega δ σ c₀ ρ C cM TM TN T A₀ A₁ LM : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hσ : 0 ≤ σ) (hρ : 0 < ρ)
    (hmargin : 54 * sieveOmega + 15 * δ + 5 * σ + 10000 * ρ < 1)
    (hc₀ : 100 * ρ < c₀)
    (hC : 1 ≤ C) (hcM : 0 < cM) (hMT : cM ≤ TM)
    (hTN : 1 ≤ TN) (hT : 1 ≤ T) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hLM : 0 ≤ LM) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M N R Q H γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q →
        x / C ≤ M * N → N = x ^ γ →
        x ^ (-δ - 6 * ρ) * N ≤ R →
        R ≤ x ^ (-4 * ρ) * N →
        R * Q ≤ x ^ (1 / 2 + 2 * sieveOmega + ρ) →
        1 / 2 - σ ≤ γ → γ ≤ 1 / 2 - 2 * sieveOmega - c₀ →
      ∀ q₀ a b₁ b₂ : ℕ,
        H = x ^ ρ * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
      ∀ (𝒜 : Finset (ℕ × ℕ × ℕ × ℕ)) (J : Finset ℤ),
        (∀ t ∈ 𝒜,
          t.2.1 = 1 ∧ 0 < t.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
          Squarefree (t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2) ∧
          R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
          Q ≤ (q₀ * t.2.2.1 : ℕ) ∧ (q₀ * t.2.2.1 : ℕ) ≤ 2 * Q ∧
          Q ≤ (q₀ * t.2.2.2 : ℕ) ∧ (q₀ * t.2.2.2 : ℕ) ≤ 2 * Q) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        (∀ t ∈ 𝒜, Nat.Coprime a t.1) → Nat.Coprime b₁ q₀ →
      ∀ (ν : ℕ × ℕ → ℂ),
        (∀ t ∈ 𝒜,
          ‖ν (q₀ * t.2.1 * t.2.2.1, t.1)‖ ≤ 1 ∧
          ‖ν (q₀ * t.2.2.2, t.1)‖ ≤ 1) →
      ∀ (ℓ : ℤ) (t₀ : ℝ) (Y : Set.Ici (1 : ℝ)), (Y : ℝ) ≤ x ^ δ →
        (∀ t ∈ 𝒜,
          Nonempty (DenseDivisibilityWitness
            Y 1 (t.1 * q₀ * t.2.2.1)) ∧
          Nonempty (DenseDivisibilityWitness
            Y 1 (t.1 * q₀ * t.2.2.2))) →
      ∀ (ψM ψN : ℝ → ℝ),
        Function.support ψM ⊆ Set.Icc cM TM → (∀ t : ℝ, |ψM t| ≤ LM) →
        ContDiff ℝ 1 ψN → Function.support ψN ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψN t) →
        (∀ t : ℝ, |ψN t| ≤ A₀ ∧ |deriv ψN t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 ⌊TN * N⌋₊ →
        (∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ρ / 100)) →
        (∀ n ∈ β.support, 1 ≤ ψN (((n : ℝ) - t₀) / N)) →
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      let P : (ℕ × ℕ × ℕ × ℕ) → ℕ := fun t =>
        t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2
      (∑ t ∈ 𝒜,
        ‖ν (q₀ * t.2.1 * t.2.2.1, t.1) * star (ν (q₀ * t.2.2.2, t.1)) *
          ((M : ℂ) / (P t : ℂ)) *
            ∑ n ∈ βℤ.support.filter (fun n =>
              Int.gcd n ((t.1 * q₀ * t.2.1 * t.2.2.1 : ℕ) : ℤ) = 1 ∧
              Int.gcd (n + ℓ * (t.1 : ℤ)) ((q₀ * t.2.2.2 : ℕ) : ℤ) = 1),
              βℤ n * star (βℤ (n + ℓ * (t.1 : ℤ))) *
                (sourceCompatibility t.1 q₀ b₁ b₂ ℓ n : ℂ) *
                  ∑ h ∈ J, sourcePhi ψM M (P t) h *
                    sourceTheta t.1 q₀ t.2.1 t.2.2.1 t.2.2.2 a b₁ b₂ ℓ n h‖) ≤
        K * M * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) * x ^ (-ρ / 2) := by
  have hTM : 0 < TM := hcM.trans_le hMT
  have hPhiBound : 0 ≤ TM * LM := mul_nonneg hTM.le hLM
  obtain ⟨K, X, hK, hX, hnear⟩ := sourceTheta_lower_typeIOne_uniform_power_saving
    sieveOmega δ σ c₀ ρ C T TN A₀ A₁ (TM * LM) hω hδ hσ hρ hmargin hc₀
      hC hT hTN hA₀ hA₁ hPhiBound
  refine ⟨4 * K, X, mul_pos (by norm_num) hK, hX, ?_⟩
  intro x hx M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQ hγlo hγhi
    q₀ a b₁ b₂ hH hHone 𝒜 J h𝒜 hJ ha hb₁ ν hν ℓ t₀ Y hYx hY ψM ψN hψMs hψMb
    hψN hψNs hψN0 hψNb β hβs hβ hψmajor βℤ P
  have hxone : 1 ≤ x := hX.trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  by_cases h𝒜empty : 𝒜 = ∅
  · simp only [h𝒜empty, Finset.sum_empty]
    positivity
  obtain ⟨t₀', ht₀'⟩ := Finset.nonempty_iff_ne_empty.mpr h𝒜empty
  have hsf := (h𝒜 t₀' ht₀').2.2.2.2.1
  have hq₀ : 0 < q₀ :=
    Nat.pos_of_ne_zero hsf.of_mul_left.of_mul_left.of_mul_left.of_mul_right.ne_zero
  have hqpos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hPhi (d : ℕ) (h : ℤ) : ‖sourcePhi ψM M d h‖ ≤ TM * LM := by
    have hb := sourcePhiRealFactor_sampling_and_norm cM TM M LM hcM hMT hM hLM
      ψM hψMs hψMb d h
    have heq := hb.2.1 1
    simp only [Nat.cast_one, Nat.one_mul] at heq
    simpa only [heq] using hb.2.2 (1 : ℝ)
  let key : (ℕ × ℕ × ℕ × ℕ) → ℕ × ℕ := fun t => (t.1, t.2.2.1)
  let Bs : Finset (ℕ × ℕ) := 𝒜.image key
  let F : (ℕ × ℕ) → Finset ℕ := fun b =>
    (𝒜.filter (fun t => key t = b)).image (fun t => t.2.2.2)
  let w : (ℕ × ℕ) → ℕ → ℝ := fun b v =>
    ‖∑ n ∈ βℤ.support, βℤ n * star (βℤ (n + ℓ * (b.1 : ℤ))) *
      (sourceCompatibility b.1 q₀ b₁ b₂ ℓ n : ℂ) *
        ∑ h ∈ J, sourcePhi ψM M (b.1 * q₀ * b.2 * v) h *
          sourceTheta b.1 q₀ 1 b.2 v a b₁ b₂ ℓ n h‖
  have hw (b : ℕ × ℕ) (v : ℕ) : 0 ≤ w b v := norm_nonneg _
  have hF (b : ℕ × ℕ) (v : ℕ) (hv : v ∈ F b) :
      0 < v ∧ (v : ℝ) ≤ 2 * Q / (q₀ : ℝ) ∧ Squarefree (b.1 * q₀ * b.2 * v) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨htA, htb⟩ := Finset.mem_filter.mp ht
    have htr : t.1 = b.1 := congrArg Prod.fst htb
    have htq : t.2.2.1 = b.2 := congrArg Prod.snd htb
    obtain ⟨hu, _, _, hv, hsf, _, _, _, _, _, hq₂hi⟩ := h𝒜 t htA
    refine ⟨hv, ?_, ?_⟩
    · apply (le_div_iff₀ hqpos).mpr
      simpa only [Nat.cast_mul, mul_comm] using hq₂hi
    · simpa only [hu, Nat.mul_one, htr, htq] using hsf
  have hYF (b : ℕ × ℕ) (v : ℕ) (hv : v ∈ F b) :
      Nonempty (DenseDivisibilityWitness Y 1 (b.1 * q₀ * b.2)) ∧
      Nonempty (DenseDivisibilityWitness Y 1 (b.1 * q₀ * v)) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨htA, htb⟩ := Finset.mem_filter.mp ht
    have htr : t.1 = b.1 := congrArg Prod.fst htb
    have htq : t.2.2.1 = b.2 := congrArg Prod.snd htb
    simpa only [htr, htq] using hY t htA
  have hrow (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ 𝒜) := by
    obtain ⟨hu, hr, hv, hq₂, _, hRr, _, hQ₁, _, hQ₂, _⟩ := h𝒜 t ht
    have hraw := sourceHighGamma_weighted_row_norm t.1 q₀ t.2.1 t.2.2.1 t.2.2.2
      a b₁ b₂ ℓ M R Q hM hR hQ hr hq₀ (by omega) hv hq₂ hRr
      (by simpa only [hu, Nat.mul_one] using hQ₁) hQ₂
      (ν (q₀ * t.2.1 * t.2.2.1, t.1)) (ν (q₀ * t.2.2.2, t.1))
      (hν t ht).1 (hν t ht).2 βℤ.support J βℤ (fun h => sourcePhi ψM M (P t) h)
    dsimp only at hraw
    conv_rhs at hraw => simp only [P, hu, Nat.mul_one]
    exact hraw
  have hlocal (b : ℕ × ℕ) (hb : b ∈ Bs) :
      (∑ v ∈ F b, w b v) ≤
        K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * Q / (q₀ : ℝ) * x ^ (-ρ / 2) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨_, _, _, _, _, hRr, hrR, _, hq₁hi, _, _⟩ := h𝒜 t ht
    exact hnear x hx M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQ hγlo hγhi
      t.1 q₀ t.2.2.1 a b₁ b₂ hRr hrR (by simpa only [Nat.cast_mul] using hq₁hi)
      hH hHone (F (key t)) J (hF (key t)) hJ (ha t ht) hb₁
      ℓ t₀ Y hYx (hYF (key t)) ψN hψN hψNs hψN0 hψNb β hβs hβ hψmajor
      (fun v h => sourcePhi ψM M (t.1 * q₀ * t.2.2.1 * v) h)
      (fun _ _ h _ => hPhi _ h)
  have hsumr (b : ℕ × ℕ) :
      (∑ t ∈ 𝒜.filter (fun t => key t = b), w (key t) t.2.2.2) =
        ∑ v ∈ F b, w b v := by
    have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2)
        (𝒜.filter (fun t => key t = b) : Set _) := by
      intro t ht s hs heq
      obtain ⟨htA, htb⟩ := Finset.mem_filter.mp ht
      obtain ⟨hsA, hsb⟩ := Finset.mem_filter.mp hs
      have hkeys : key t = key s := htb.trans hsb.symm
      have htr : t.1 = s.1 := congrArg (fun b : ℕ × ℕ => b.1) hkeys
      have htq : t.2.2.1 = s.2.2.1 := congrArg (fun b : ℕ × ℕ => b.2) hkeys
      exact Prod.ext htr
        (Prod.ext ((h𝒜 t htA).1.trans (h𝒜 s hsA).1.symm)
          (Prod.ext htq heq))
    calc
      _ = ∑ t ∈ 𝒜.filter (fun t => key t = b), w b t.2.2.2 := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [(Finset.mem_filter.mp ht).2]
      _ = _ := (Finset.sum_image hinj).symm
  have hBcard : (Bs.card : ℝ) ≤ 4 * R * Q / (q₀ : ℝ) := by
    have hsub : Bs ⊆ (Finset.Icc 1 ⌊2 * R⌋₊) ×ˢ
        (Finset.Icc 1 ⌊2 * Q / (q₀ : ℝ)⌋₊) := by
      intro b hb
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨_, hr, hq₁, _, _, _, hrR, _, hq₁hi, _, _⟩ := h𝒜 t ht
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact Finset.mem_Icc.mpr ⟨hr, (Nat.le_floor_iff (by positivity)).mpr hrR⟩
      · refine Finset.mem_Icc.mpr ⟨hq₁, (Nat.le_floor_iff (by positivity)).mpr ?_⟩
        apply (le_div_iff₀ hqpos).mpr
        simpa only [Nat.cast_mul, mul_comm] using hq₁hi
    have hh : Bs.card ≤ ⌊2 * R⌋₊ * ⌊2 * Q / (q₀ : ℝ)⌋₊ := by
      simpa only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] using
        Finset.card_le_card hsub
    calc
      _ ≤ (⌊2 * R⌋₊ : ℝ) * (⌊2 * Q / (q₀ : ℝ)⌋₊ : ℝ) := by exact_mod_cast hh
      _ ≤ (2 * R) * (2 * Q / (q₀ : ℝ)) :=
        mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
          (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hfamily : (∑ t ∈ 𝒜, w (key t) t.2.2.2) ≤
      (4 * R * Q / (q₀ : ℝ)) *
        (K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * Q / (q₀ : ℝ) * x ^ (-ρ / 2)) := by
    calc
      _ = ∑ b ∈ Bs, ∑ t ∈ 𝒜.filter (fun t => key t = b), w (key t) t.2.2.2 :=
        (Finset.sum_fiberwise_of_maps_to (s := 𝒜) (t := Bs) (g := key)
          (fun t ht => Finset.mem_image_of_mem key ht) _).symm
      _ = ∑ b ∈ Bs, ∑ v ∈ F b, w b v := Finset.sum_congr rfl (fun b _ => hsumr b)
      _ ≤ ∑ _b ∈ Bs, K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * Q / (q₀ : ℝ) * x ^ (-ρ / 2) :=
        Finset.sum_le_sum hlocal
      _ = (Bs.card : ℝ) *
          (K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * Q / (q₀ : ℝ) * x ^ (-ρ / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hBcard (by positivity)
  calc
    _ ≤ ∑ t ∈ 𝒜, (M * (q₀ : ℝ) / (R * Q ^ 2)) * w (key t) t.2.2.2 :=
      Finset.sum_le_sum hrow
    _ = (M * (q₀ : ℝ) / (R * Q ^ 2)) * ∑ t ∈ 𝒜, w (key t) t.2.2.2 :=
      (Finset.mul_sum ..).symm
    _ ≤ (M * (q₀ : ℝ) / (R * Q ^ 2)) *
        ((4 * R * Q / (q₀ : ℝ)) *
          (K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * Q / (q₀ : ℝ) * x ^ (-ρ / 2))) :=
      mul_le_mul_of_nonneg_left hfamily (by positivity)
    _ = _ := by field_simp [hR.ne', hQ.ne', hqpos.ne']

open Classical in
theorem sourceTheta_lower_typeII_uniform_power_saving
    (sieveOmega δ c₀ ρ C T TN A₀ A₁ L : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hc₀ : 0 < c₀) (hρ : 0 < ρ)
    (hmargin : 68 * sieveOmega + 14 * δ + 100 * c₀ + 10000 * ρ < 1)
    (hC : 1 ≤ C) (hT : 1 ≤ T) (hTN : 1 ≤ TN)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hL : 0 ≤ L) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M N R Q H γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q →
        x / C ≤ M * N → N = x ^ γ →
        x ^ (-δ - 6 * ρ) * N ≤ R →
        R ≤ x ^ (-4 * ρ) * N →
        R * Q ≤ x ^ (1 / 2 + 2 * sieveOmega + ρ) →
        1 / 2 - 2 * sieveOmega - c₀ ≤ γ → γ ≤ 1 / 2 →
      ∀ r q₀ a b₁ b₂ : ℕ,
        R ≤ (r : ℝ) → (r : ℝ) ≤ 2 * R →
        H = x ^ ρ * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
      ∀ (F : Finset (ℕ × ℕ)) (J : Finset ℤ),
        (∀ q ∈ F,
          Squarefree (r * q₀ * q.1 * q.2) ∧
          Q ≤ (q₀ * q.1 : ℕ) ∧ (q₀ * q.1 : ℕ) ≤ 2 * Q ∧
          Q ≤ (q₀ * q.2 : ℕ) ∧ (q₀ * q.2 : ℕ) ≤ 2 * Q) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        Nat.Coprime a r → Nat.Coprime b₁ q₀ →
      ∀ (ℓ : ℤ) (t₀ : ℝ) (ψ : ℝ → ℝ),
        ContDiff ℝ 1 ψ → Function.support ψ ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψ t) →
        (∀ t : ℝ, |ψ t| ≤ A₀ ∧ |deriv ψ t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 ⌊TN * N⌋₊ →
        (∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ρ / 100)) →
        (∀ n ∈ β.support, 1 ≤ ψ (((n : ℝ) - t₀) / N)) →
      ∀ (c : (ℕ × ℕ) → ℤ → ℂ),
        (∀ q ∈ F, ∀ h ∈ J, ‖c q h‖ ≤ L) →
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      (∑ q ∈ F, ‖∑ n ∈ βℤ.support,
        βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
          (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          ∑ h ∈ J, c q h * sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h‖) ≤
        K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) ^ 2 *
          x ^ (-ρ / 2) := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hTNpos : 0 < TN := zero_lt_one.trans_le hTN
  have hρsmall : ρ ≤ 1 / 100 := by
    linarith
  have hδsmall : (δ + 2 * ρ) + 4 * ρ ≤ 1 / 12 := by
    linarith
  have hRQexponent : 1 / 2 + 2 * sieveOmega + ρ ≤ 7 / 12 := by
    linarith
  obtain ⟨C₀, hC₀, hphase⟩ := sourceTheta_pair_finite_cauchy_bounds
    T A₀ A₁ 3 (ρ / 1000) hT hA₀ hA₁ (by positivity)
  obtain ⟨Xg, hXg, hgcd⟩ := sourceSignedProduct_pair_gcd_sum_uniform
    10 (ρ / 100) (by norm_num) (by positivity)
  obtain ⟨Xc, hXc⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_ge_atTop (100 * C))
  obtain ⟨Xρ, hXρ⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hρ).eventually_ge_atTop C)
  let K := Real.sqrt (2600 * C₀ * (1 + TN) * L ^ 2 + 1)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, max 2 (max Xg (max Xc Xρ)), hK,
    le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_max_left _ _), ?_⟩
  intro x hx M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQ hγlo hγhi
    r q₀ a b₁ b₂ hRr hrR hH hHone F J hF hJ ha hb₁ ℓ t₀ ψ hψ hψs hψ0 hψb
    β hβs hβ hψmajor c hc βℤ
  have hxtwo : 2 ≤ x := (le_max_left _ _).trans hx
  have hxone : 1 ≤ x := by linarith
  have hxgt : 1 < x := by linarith
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hxg : Xg ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxc : Xc ≤ x := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hxρ : Xρ ≤ x := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hCpower : C ≤ x ^ ρ := hXρ x hxρ
  have hxlarge : 100 * C ≤ x ^ (1 / 100 : ℝ) := hXc x hxc
  by_cases hFempty : F = ∅
  · simp only [hFempty, Finset.sum_empty]
    positivity
  have hγlower : 5 / 12 ≤ γ := by linarith
  have hNRgeo : N ≤ C * x ^ ((δ + 2 * ρ) + 4 * ρ) * R := by
    calc
      N = x ^ (δ + 6 * ρ) * (x ^ (-δ - 6 * ρ) * N) := by
        rw [← mul_assoc, ← Real.rpow_add hxpos]
        simp only [show δ + 6 * ρ + (-δ - 6 * ρ) = 0 by ring, Real.rpow_zero, one_mul]
      _ ≤ x ^ (δ + 6 * ρ) * R := mul_le_mul_of_nonneg_left hNR (by positivity)
      _ ≤ C * x ^ (δ + 6 * ρ) * R := by
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (by positivity) hC) hR.le
      _ = _ := by
        rw [show δ + 6 * ρ = (δ + 2 * ρ) + 4 * ρ by ring]
  have hRNgeo : R ≤ C * x ^ (-2 * ρ) * N := by
    calc
      R ≤ x ^ (-4 * ρ) * N := hRN
      _ ≤ x ^ (-2 * ρ) * N := by gcongr; linarith
      _ ≤ C * x ^ (-2 * ρ) * N :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hC) hN.le
  have hRQgeo : R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ρ) :=
    hRQ.trans (le_mul_of_one_le_left (by positivity) hC)
  let P : (ℕ × ℕ) → (ℕ × ℕ) → ℕ := fun t s =>
    Nat.lcm (r * q₀ * t.1 * t.2) (r * q₀ * s.1 * s.2)
  let HN : ℕ := ⌊2 * H⌋₊
  let KN : ℕ := ⌊4 * Q ^ 2 / (q₀ : ℝ) ^ 2⌋₊
  obtain ⟨hq₀, hq₀N, hrx, hPbounds, hJcard, hFcard, hHK, hHKx, hJnat, hFnat⟩ :=
    sourceHighGamma_near_geometry sieveOmega (δ + 2 * ρ) ρ C x M N R Q H γ r q₀ F J
      hC hxone hxlarge hρ hρsmall hδsmall hRQexponent hM hN hR hQ
      hMN hNγ hNRgeo hRNgeo hRQgeo hγlower hγhi hRr hrR hH hHone
      (Finset.nonempty_iff_ne_empty.mpr hFempty) hF hJ
  have hq₀R : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hq₀one : 1 ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hrpos : 0 < (r : ℝ) := hR.trans_le hRr
  have hrnat : 0 < r := by exact_mod_cast hrpos
  have hHpos : 0 < H := zero_lt_one.trans_le hHone
  have hPscale (t : ℕ × ℕ) (ht : t ∈ F) (s : ℕ × ℕ) (hs : s ∈ F) :
      N ≤ (P t s : ℝ) ^ (3 : ℝ) ∧ (P t s : ℝ) ≤ x ^ (10 : ℝ) :=
    ⟨(hPbounds t ht s hs).1, (hPbounds t ht s hs).2.1⟩
  have hPsqrt (t : ℕ × ℕ) (ht : t ∈ F) (s : ℕ × ℕ) (hs : s ∈ F) :
      Real.sqrt ((P t s / q₀ : ℕ) : ℝ) ≤ 6 * Real.sqrt R * Q ^ 2 / (q₀ : ℝ) ^ 2 :=
    (hPbounds t ht s hs).2.2
  let D : ℝ := x ^ (ρ / 100)
  have hDpos : 0 < D := Real.rpow_pos_of_pos hxpos _
  have hDone : 1 ≤ D := Real.one_le_rpow hxone (by positivity)
  have hPρ (t : ℕ × ℕ) (ht : t ∈ F) (s : ℕ × ℕ) (hs : s ∈ F) :
      (P t s : ℝ) ^ (ρ / 1000) ≤ D := by
    calc
      _ ≤ (x ^ (10 : ℝ)) ^ (ρ / 1000) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (hPscale t ht s hs).2 (by positivity)
      _ = D := by rw [← Real.rpow_mul hxpos.le]; congr 1; ring
  let G : ℝ := ∑ t ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J,
    (Int.gcd (r : ℤ) (h * (s.1 : ℤ) * (s.2 : ℤ) -
      k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ)
  have hG : G ≤ D * (5 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
      (8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 + 2 * R) := by
    have hraw := hgcd x hxg r HN KN hrnat hrx hHKx J F hJnat hFnat
    have heq : G = ∑ h ∈ J, ∑ s ∈ F, ∑ k ∈ J, ∑ t ∈ F,
        (Int.gcd (h * (s.1 : ℤ) * (s.2 : ℤ) -
          k * (t.1 : ℤ) * (t.2 : ℤ)) (r : ℤ) : ℝ) := by
      calc
        G = ∑ s ∈ F, ∑ t ∈ F, ∑ h ∈ J, ∑ k ∈ J,
            (Int.gcd (r : ℤ) (h * (s.1 : ℤ) * (s.2 : ℤ) -
              k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ) := Finset.sum_comm
        _ = ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J, ∑ t ∈ F,
            (Int.gcd (r : ℤ) (h * (s.1 : ℤ) * (s.2 : ℤ) -
              k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ) := by
          apply Finset.sum_congr rfl
          intro s _
          exact Finset.sum_comm_cycle.symm
        _ = ∑ h ∈ J, ∑ s ∈ F, ∑ k ∈ J, ∑ t ∈ F,
            (Int.gcd (r : ℤ) (h * (s.1 : ℤ) * (s.2 : ℤ) -
              k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ) := Finset.sum_comm
        _ = _ := by simp only [Int.gcd_comm]
    rw [heq]
    apply hraw.trans
    change D * (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ)) ≤ _
    gcongr
  let B : ℝ := 6 * Real.sqrt R * Q ^ 2 / (q₀ : ℝ) ^ 2
  let A : ℝ := (N / (q₀ : ℝ) / (r : ℝ))
  let E : ℝ := ∑ t ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J,
    (P t s : ℝ) ^ (ρ / 1000) *
      (Real.sqrt ((P t s / q₀ : ℕ) : ℝ) +
        (N / (q₀ : ℝ)) *
          ((Int.gcd (r : ℤ) (h * (s.1 : ℤ) * (s.2 : ℤ) -
            k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ) / (r : ℝ)))
  have hEsum : E ≤ D *
      ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * B + A * G) := by
    calc
      E ≤ ∑ t ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J,
          D * (B + A * (Int.gcd (r : ℤ)
            (h * (s.1 : ℤ) * (s.2 : ℤ) -
              k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ)) := by
        apply Finset.sum_le_sum
        intro t ht
        apply Finset.sum_le_sum
        intro s hs
        apply Finset.sum_le_sum
        intro h _
        apply Finset.sum_le_sum
        intro k _
        apply mul_le_mul (hPρ t ht s hs) ?_ (by positivity) hDpos.le
        have hh := hPsqrt t ht s hs
        simpa only [A, B, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, add_comm] using
          (add_le_add_right) hh ((N / (q₀ : ℝ)) *
            ((Int.gcd (r : ℤ) (h * (s.1 : ℤ) * (s.2 : ℤ) -
              k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ) / (r : ℝ)))
      _ = _ := sourceHighGamma_four_sum_affine F J D B A
        (fun t s h k => (Int.gcd (r : ℤ)
          (h * (s.1 : ℤ) * (s.2 : ℤ) - k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ))
  have hEbound : E ≤ D ^ 2 *
      ((5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B +
        A * (5 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
          (8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 + 2 * R)) := by
    apply hEsum.trans
    have hB0 : 0 ≤ B := by dsimp only [B]; positivity
    have hA0 : 0 ≤ A := by dsimp only [A]; positivity
    have hcards : (J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * B ≤
        (5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hJcard 2)
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hFcard 2) (sq_nonneg _) (sq_nonneg _)) hB0
    calc
      D * ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * B + A * G) ≤
          D * ((5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B +
            A * (D * (5 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
              (8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 + 2 * R))) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hcards (mul_le_mul_of_nonneg_left hG hA0)) hDpos.le
      _ ≤ D * (D *
          ((5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B +
            A * (5 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
              (8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 + 2 * R))) := by
        have hh : (5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B ≤
            D * ((5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B) :=
          le_mul_of_one_le_left (by positivity) hDone
        nlinarith only [mul_le_mul_of_nonneg_left hh hDpos.le]
      _ = _ := by ring
  let U : ℝ := ∑ t ∈ F, ‖∑ n ∈ βℤ.support,
    βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
      (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
      ∑ h ∈ J, c t h * sourceTheta r q₀ 1 t.1 t.2 a b₁ b₂ ℓ n h‖
  let g : ℝ := (Int.gcd (q₀ : ℤ) ℓ : ℝ)
  let Z : ℝ := Q ^ 2 * N * g / (q₀ : ℝ) ^ 2
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hg : 0 ≤ g := Nat.cast_nonneg _
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hraw := (hphase r q₀ a b₁ b₂ ⌊TN * N⌋₊ F J
    (fun t ht => (hF t ht).1) ha hb₁ ℓ N t₀ D L hq₀N hDpos.le hL
    (fun t ht s hs => (hPscale t ht s hs).1) ψ hψ hψs hψ0 hψb
    β hβs hβ hψmajor c hc).1
  change U ^ 2 ≤ C₀ * D ^ 4 * g ^ 2 *
    (1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ)) * L ^ 2 * E at hraw
  have hmass : 1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ) ≤ (1 + TN) * N / (q₀ : ℝ) := by
    have hf := Nat.floor_le (show 0 ≤ TN * N by positivity)
    calc
      _ ≤ N / (q₀ : ℝ) + (TN * N) / (q₀ : ℝ) :=
        (add_le_add) ((one_le_div hq₀R).mpr hq₀N)
          (div_le_div_of_nonneg_right hf hq₀R.le)
      _ = _ := by ring
  have hMNcost : x ^ (1 - ρ) ≤ M * N := by
    calc
      x ^ (1 - ρ) = x / x ^ ρ := by rw [Real.rpow_sub hxpos, Real.rpow_one]
      _ ≤ x / C := div_le_div_of_nonneg_left hxpos.le hCpos hCpower
      _ ≤ M * N := hMN
  have hNloCost : x ^ (1 / 2 - (2 * sieveOmega + c₀)) ≤ N := by
    rw [hNγ]
    apply Real.rpow_le_rpow_of_exponent_le hxone
    linarith
  have hNhiCost : N ≤ x ^ (1 / 2 : ℝ) := by
    rw [hNγ]
    exact Real.rpow_le_rpow_of_exponent_le hxone hγhi
  have hHcost : H ≤ x ^ ρ * R * Q ^ 2 / M := by
    rw [hH]
    apply div_le_div_of_nonneg_left (by positivity) hM
    exact le_mul_of_one_le_left hM.le hq₀one
  obtain ⟨_, _, _, hcollision, _, hIIcost⟩ := lower_order_normalized_cost_bounds
    x M N R Q H sieveOmega δ (2 * sieveOmega + c₀) c₀ ρ hxgt hM hN hR hQ hHpos.le hρ.le
    hMNcost hNloCost hNhiCost hNR hRN hRQ hHcost
  obtain ⟨hleadCost, hsecondaryCost⟩ := hIIcost (by
    simpa only [sub_add_eq_sub_sub] using hNloCost)
  have hlead : H ^ 2 * Q ^ 2 * Real.sqrt R / N ≤ x ^ (-2 * ρ) :=
    hleadCost.trans (Real.rpow_le_rpow_of_exponent_le hxone (by linarith))
  have hsecondary : H ^ 2 / R ≤ x ^ (-2 * ρ) :=
    hsecondaryCost.trans (Real.rpow_le_rpow_of_exponent_le hxone (by linarith))
  have hnormalized := sourceHighGamma_normalized_completion_envelope
    H N R Q (r : ℝ) (q₀ : ℝ) (x ^ (-2 * ρ)) hHpos.le hN hR hQ hRr hq₀one
      hlead hsecondary hcollision
  have hE0 : 0 ≤ E := by dsimp only [E]; positivity
  have hUfinal : U ^ 2 ≤
      (2600 * C₀ * (1 + TN) * L ^ 2) * Z ^ 2 * D ^ 6 * x ^ (-2 * ρ) := by
    clear_value U E
    apply hraw.trans
    calc
      C₀ * D ^ 4 * g ^ 2 * (1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ)) * L ^ 2 * E ≤
          C₀ * D ^ 4 * g ^ 2 * ((1 + TN) * N / (q₀ : ℝ)) * L ^ 2 *
            (D ^ 2 * ((5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B +
              A * (5 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
                (8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 + 2 * R))) := by
        gcongr
      _ = (C₀ * (1 + TN) * L ^ 2 * g ^ 2 * D ^ 6) *
          ((N / (q₀ : ℝ)) *
            ((5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B +
              A * (5 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
                (8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 + 2 * R))) := by ring
      _ ≤ (C₀ * (1 + TN) * L ^ 2 * g ^ 2 * D ^ 6) *
          (2600 * (Q ^ 2 * N / (q₀ : ℝ) ^ 2) ^ 2 * (x ^ (-2 * ρ))) :=
        mul_le_mul_of_nonneg_left hnormalized (by positivity)
      _ = _ := by dsimp only [Z]; ring
  have hpower : D ^ 6 * x ^ (-2 * ρ) ≤ x ^ (-ρ) := by
    calc
      D ^ 6 * x ^ (-2 * ρ) = x ^ (6 * (ρ / 100) - 2 * ρ) := by
        dsimp only [D]
        rw [← Real.rpow_mul_natCast hxpos.le, ← Real.rpow_add hxpos]
        congr 1
        ring
      _ ≤ x ^ (-ρ) := Real.rpow_le_rpow_of_exponent_le hxone (by linarith only [hρ])
  have hKsq : K ^ 2 = 2600 * C₀ * (1 + TN) * L ^ 2 + 1 := by
    exact Real.sq_sqrt (by positivity)
  have hsq : U ^ 2 ≤ (K * Z * x ^ (-ρ / 2)) ^ 2 := by
    clear_value U
    calc
      U ^ 2 ≤ (2600 * C₀ * (1 + TN) * L ^ 2) * Z ^ 2 *
          (D ^ 6 * x ^ (-2 * ρ)) := by simpa only [mul_assoc] using hUfinal
      _ ≤ K ^ 2 * Z ^ 2 * x ^ (-ρ) := by
        gcongr
        · rw [hKsq]
          linarith
      _ = _ := by
        rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hxpos.le,
          show (-ρ / 2) * ((2 : ℕ) : ℝ) = -ρ by
            simpa only [Nat.cast_ofNat] using
              (div_mul_cancel₀ (-ρ) (by norm_num : (2 : ℝ) ≠ 0))]
  have hfinal : U ≤ K * Z * x ^ (-ρ / 2) :=
    (sq_le_sq₀ hU (by positivity)).mp hsq
  change U ≤ _
  apply hfinal.trans_eq
  dsimp only [Z, g]
  ring

open Classical in
theorem sourceLowerTypeII_uniform_band
    (sieveOmega δ c₀ ρ C cM TM TN T A₀ A₁ LM : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hc₀ : 0 < c₀) (hρ : 0 < ρ)
    (hmargin : 68 * sieveOmega + 14 * δ + 100 * c₀ + 10000 * ρ < 1)
    (hC : 1 ≤ C) (hcM : 0 < cM) (hMT : cM ≤ TM)
    (hTN : 1 ≤ TN) (hT : 1 ≤ T) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hLM : 0 ≤ LM) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M N R Q H γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q →
        x / C ≤ M * N → N = x ^ γ →
        x ^ (-δ - 6 * ρ) * N ≤ R →
        R ≤ x ^ (-4 * ρ) * N →
        R * Q ≤ x ^ (1 / 2 + 2 * sieveOmega + ρ) →
        1 / 2 - 2 * sieveOmega - c₀ ≤ γ → γ ≤ 1 / 2 →
      ∀ q₀ a b₁ b₂ : ℕ,
        H = x ^ ρ * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
      ∀ (𝒜 : Finset (ℕ × ℕ × ℕ × ℕ)) (J : Finset ℤ),
        (∀ t ∈ 𝒜,
          t.2.1 = 1 ∧ 0 < t.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
          Squarefree (t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2) ∧
          R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
          Q ≤ (q₀ * t.2.2.1 : ℕ) ∧ (q₀ * t.2.2.1 : ℕ) ≤ 2 * Q ∧
          Q ≤ (q₀ * t.2.2.2 : ℕ) ∧ (q₀ * t.2.2.2 : ℕ) ≤ 2 * Q) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        (∀ t ∈ 𝒜, Nat.Coprime a t.1) → Nat.Coprime b₁ q₀ →
      ∀ (ν : ℕ × ℕ → ℂ),
        (∀ t ∈ 𝒜,
          ‖ν (q₀ * t.2.1 * t.2.2.1, t.1)‖ ≤ 1 ∧
          ‖ν (q₀ * t.2.2.2, t.1)‖ ≤ 1) →
      ∀ (ℓ : ℤ) (t₀ : ℝ) (ψM ψN : ℝ → ℝ),
        Function.support ψM ⊆ Set.Icc cM TM → (∀ t : ℝ, |ψM t| ≤ LM) →
        ContDiff ℝ 1 ψN → Function.support ψN ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψN t) →
        (∀ t : ℝ, |ψN t| ≤ A₀ ∧ |deriv ψN t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 ⌊TN * N⌋₊ →
        (∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ρ / 100)) →
        (∀ n ∈ β.support, 1 ≤ ψN (((n : ℝ) - t₀) / N)) →
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      let P : (ℕ × ℕ × ℕ × ℕ) → ℕ := fun t =>
        t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2
      (∑ t ∈ 𝒜,
        ‖ν (q₀ * t.2.1 * t.2.2.1, t.1) * star (ν (q₀ * t.2.2.2, t.1)) *
          ((M : ℂ) / (P t : ℂ)) *
            ∑ n ∈ βℤ.support.filter (fun n =>
              Int.gcd n ((t.1 * q₀ * t.2.1 * t.2.2.1 : ℕ) : ℤ) = 1 ∧
              Int.gcd (n + ℓ * (t.1 : ℤ)) ((q₀ * t.2.2.2 : ℕ) : ℤ) = 1),
              βℤ n * star (βℤ (n + ℓ * (t.1 : ℤ))) *
                (sourceCompatibility t.1 q₀ b₁ b₂ ℓ n : ℂ) *
                  ∑ h ∈ J, sourcePhi ψM M (P t) h *
                    sourceTheta t.1 q₀ t.2.1 t.2.2.1 t.2.2.2 a b₁ b₂ ℓ n h‖) ≤
        K * M * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) * x ^ (-ρ / 2) := by
  have hTM : 0 < TM := hcM.trans_le hMT
  have hPhiBound : 0 ≤ TM * LM := mul_nonneg hTM.le hLM
  obtain ⟨K, X, hK, hX, hnear⟩ := sourceTheta_lower_typeII_uniform_power_saving
    sieveOmega δ c₀ ρ C T TN A₀ A₁ (TM * LM) hω hδ hc₀ hρ hmargin hC hT hTN hA₀ hA₁ hPhiBound
  refine ⟨2 * K, X, mul_pos (by norm_num) hK, hX, ?_⟩
  intro x hx M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQ hγlo hγhi
    q₀ a b₁ b₂ hH hHone 𝒜 J h𝒜 hJ ha hb₁ ν hν ℓ t₀ ψM ψN hψMs hψMb
    hψN hψNs hψN0 hψNb β hβs hβ hψmajor βℤ P
  have hxone : 1 ≤ x := hX.trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  by_cases h𝒜empty : 𝒜 = ∅
  · simp only [h𝒜empty, Finset.sum_empty]
    positivity
  obtain ⟨t₀', ht₀'⟩ := Finset.nonempty_iff_ne_empty.mpr h𝒜empty
  have hsf := (h𝒜 t₀' ht₀').2.2.2.2.1
  have hq₀ : 0 < q₀ :=
    Nat.pos_of_ne_zero hsf.of_mul_left.of_mul_left.of_mul_left.of_mul_right.ne_zero
  have hqpos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hPhi (d : ℕ) (h : ℤ) : ‖sourcePhi ψM M d h‖ ≤ TM * LM := by
    have hb := sourcePhiRealFactor_sampling_and_norm cM TM M LM hcM hMT hM hLM
      ψM hψMs hψMb d h
    have heq := hb.2.1 1
    simp only [Nat.cast_one, Nat.one_mul] at heq
    simpa only [heq] using hb.2.2 (1 : ℝ)
  let Rs : Finset ℕ := 𝒜.image Prod.fst
  let F : ℕ → Finset (ℕ × ℕ) := fun r =>
    (𝒜.filter (fun t => t.1 = r)).image (fun t => t.2.2)
  let w : ℕ → (ℕ × ℕ) → ℝ := fun r q =>
    ‖∑ n ∈ βℤ.support, βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
      (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
        ∑ h ∈ J, sourcePhi ψM M (r * q₀ * q.1 * q.2) h *
          sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h‖
  have hw (r : ℕ) (q : ℕ × ℕ) : 0 ≤ w r q := norm_nonneg _
  have hF (r : ℕ) (q : ℕ × ℕ) (hq : q ∈ F r) :
      Squarefree (r * q₀ * q.1 * q.2) ∧
        Q ≤ (q₀ * q.1 : ℕ) ∧ (q₀ * q.1 : ℕ) ≤ 2 * Q ∧
        Q ≤ (q₀ * q.2 : ℕ) ∧ (q₀ * q.2 : ℕ) ≤ 2 * Q := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨htA, htr⟩ := Finset.mem_filter.mp ht
    obtain ⟨hu, _, _, _, hsf, _, _, hq₁lo, hq₁hi, hq₂lo, hq₂hi⟩ := h𝒜 t htA
    refine ⟨?_, hq₁lo, hq₁hi, hq₂lo, hq₂hi⟩
    simpa only [hu, Nat.mul_one, htr] using hsf
  have hrow (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ 𝒜) := by
    obtain ⟨hu, hr, hv, hq₂, _, hRr, _, hQ₁, _, hQ₂, _⟩ := h𝒜 t ht
    have hraw := sourceHighGamma_weighted_row_norm t.1 q₀ t.2.1 t.2.2.1 t.2.2.2
      a b₁ b₂ ℓ M R Q hM hR hQ hr hq₀ (by omega) hv hq₂ hRr
      (by simpa only [hu, Nat.mul_one] using hQ₁) hQ₂
      (ν (q₀ * t.2.1 * t.2.2.1, t.1)) (ν (q₀ * t.2.2.2, t.1))
      (hν t ht).1 (hν t ht).2 βℤ.support J βℤ (fun h => sourcePhi ψM M (P t) h)
    dsimp only at hraw
    conv_rhs at hraw => simp only [P, hu, Nat.mul_one]
    exact hraw
  have hlocal (r : ℕ) (hr : r ∈ Rs) :
      (∑ q ∈ F r, w r q) ≤
        K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) ^ 2 * x ^ (-ρ / 2) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨_, _, _, _, _, hRr, hrR, _, _, _, _⟩ := h𝒜 t ht
    exact hnear x hx M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQ hγlo hγhi
      t.1 q₀ a b₁ b₂ hRr hrR hH hHone (F t.1) J (hF t.1) hJ (ha t ht) hb₁
      ℓ t₀ ψN hψN hψNs hψN0 hψNb β hβs hβ hψmajor
      (fun q h => sourcePhi ψM M (t.1 * q₀ * q.1 * q.2) h)
      (fun _ _ h _ => hPhi _ h)
  have hsumr (r : ℕ) :
      (∑ t ∈ 𝒜.filter (fun t => t.1 = r), w t.1 t.2.2) = ∑ q ∈ F r, w r q := by
    have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2)
        (𝒜.filter (fun t => t.1 = r) : Set _) := by
      intro t ht s hs heq
      obtain ⟨htA, htr⟩ := Finset.mem_filter.mp ht
      obtain ⟨hsA, hsr⟩ := Finset.mem_filter.mp hs
      exact Prod.ext (htr.trans hsr.symm)
        (Prod.ext ((h𝒜 t htA).1.trans (h𝒜 s hsA).1.symm) heq)
    calc
      _ = ∑ t ∈ 𝒜.filter (fun t => t.1 = r), w r t.2.2 := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [(Finset.mem_filter.mp ht).2]
      _ = _ := (Finset.sum_image hinj).symm
  have hRcard : (Rs.card : ℝ) ≤ 2 * R := by
    have hsub : Rs ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := by
      intro r hr
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨_, hr, _, _, _, _, hrR, _, _, _, _⟩ := h𝒜 t ht
      exact Finset.mem_Icc.mpr ⟨hr, (Nat.le_floor_iff (by positivity)).mpr hrR⟩
    have hh : Rs.card ≤ ⌊2 * R⌋₊ := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by positivity))
  have hfamily : (∑ t ∈ 𝒜, w t.1 t.2.2) ≤
      (2 * R) * (K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) /
        (q₀ : ℝ) ^ 2 * x ^ (-ρ / 2)) := by
    calc
      _ = ∑ r ∈ Rs, ∑ t ∈ 𝒜.filter (fun t => t.1 = r), w t.1 t.2.2 :=
        (Finset.sum_fiberwise_of_maps_to (s := 𝒜) (t := Rs) (g := Prod.fst)
          (fun t ht => Finset.mem_image_of_mem Prod.fst ht) _).symm
      _ = ∑ r ∈ Rs, ∑ q ∈ F r, w r q := Finset.sum_congr rfl (fun r _ => hsumr r)
      _ ≤ ∑ _r ∈ Rs,
          K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) ^ 2 * x ^ (-ρ / 2) :=
        Finset.sum_le_sum hlocal
      _ = (Rs.card : ℝ) *
          (K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) ^ 2 * x ^ (-ρ / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hRcard (by positivity)
  calc
    _ ≤ ∑ t ∈ 𝒜, (M * (q₀ : ℝ) / (R * Q ^ 2)) * w t.1 t.2.2 := Finset.sum_le_sum hrow
    _ = (M * (q₀ : ℝ) / (R * Q ^ 2)) * ∑ t ∈ 𝒜, w t.1 t.2.2 := (Finset.mul_sum ..).symm
    _ ≤ (M * (q₀ : ℝ) / (R * Q ^ 2)) *
        ((2 * R) * (K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) /
          (q₀ : ℝ) ^ 2 * x ^ (-ρ / 2))) :=
      mul_le_mul_of_nonneg_left hfamily (by positivity)
    _ = _ := by field_simp [hR.ne', hQ.ne', hqpos.ne']

open Classical in
theorem sourceTheta_lowerTwo_uniform_power_saving
    (sieveOmega δ σ ε C T TN A₀ A₁ L : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hσ : 0 < σ) (hε : 0 < ε)
    (hworking : 56 * sieveOmega + 16 * δ + 4 * σ + 10000 * ε < 1)
    (hC : 1 ≤ C) (hT : 1 ≤ T) (hTN : 1 ≤ TN)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hL : 0 ≤ L) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M N R Q H V γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q → 0 < V →
        x / C ≤ M * N → N = x ^ γ →
        N ≤ C * x ^ (δ + 4 * ε) * R →
        R ≤ C * x ^ (-2 * ε) * N →
        R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε) →
        1 / 2 - σ ≤ γ → γ ≤ 1 / 2 →
      ∀ r q₀ u q₂ a b₁ b₂ : ℕ,
        R ≤ (r : ℝ) → (r : ℝ) ≤ 2 * R →
        H = x ^ ε * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
        (u : ℝ) * V ≤ C * Q / (q₀ : ℝ) →
        (q₀ : ℝ) * (q₂ : ℝ) ≤ C * Q →
        x ^ (5 * ε) * H / (q₀ : ℝ) ≤ C * V →
        V ≤ C * x ^ (δ + 5 * ε) * H →
      ∀ (F : Finset ℕ) (J : Finset ℤ),
        (∀ v ∈ F, 0 < v ∧ (v : ℝ) ≤ C * V ∧ Squarefree (r * q₀ * (u * v) * q₂)) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        Nat.Coprime a r → Nat.Coprime b₁ q₀ →
      ∀ (ℓ : ℤ) (t₀ : ℝ) (Y : Set.Ici (1 : ℝ)), (Y : ℝ) ≤ x ^ δ →
        (∀ v ∈ F,
          Nonempty (DenseDivisibilityWitness
            Y 1 (r * q₀ * (u * v))) ∧
          Nonempty (DenseDivisibilityWitness
            Y 1 (r * q₀ * q₂))) →
      ∀ (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ → Function.support ψ ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψ t) →
        (∀ t : ℝ, |ψ t| ≤ A₀ ∧ |deriv ψ t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 ⌊TN * N⌋₊ →
        (∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ε / 100)) →
        (∀ n ∈ β.support, 1 ≤ ψ (((n : ℝ) - t₀) / N)) →
      ∀ (c : ℕ → ℤ → ℂ), (∀ v ∈ F, ∀ h ∈ J, ‖c v h‖ ≤ L) →
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      (∑ v ∈ F, ‖∑ n ∈ βℤ.support,
        βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
          (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          ∑ h ∈ J, c v h * sourceTheta r q₀ 1 (u * v) q₂ a b₁ b₂ ℓ n h‖) ≤
        K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * V * x ^ (-2 * ε) := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hTNpos : 0 < TN := zero_lt_one.trans_le hTN
  have hεsmall : ε ≤ 1 / 100 := by
    linarith only [hworking, hω, hδ, hσ]
  have hδsmall : δ + 4 * ε ≤ 1 / 12 := by
    linarith only [hworking, hω, hσ, hε]
  have hδ₅ : δ + 5 * ε ≤ 1 / 10 := by
    linarith only [hworking, hω, hσ, hε]
  have hRQexponent : 1 / 2 + 2 * sieveOmega + ε ≤ 7 / 12 := by
    linarith only [hworking, hδ, hσ, hε]
  obtain ⟨C₀, X₀, hC₀, hX₀, hraw⟩ := sourceTheta_split_fiber_dense_cauchy_bound
    T A₀ A₁ 10 (ε / 100) hT hA₀ hA₁ (by norm_num) (by positivity)
  obtain ⟨Xc, hXc⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_ge_atTop (100 * C))
  let K := Real.sqrt (65 * C₀ * (1 + TN) * L ^ 2 * C ^ 15 + 1)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, max 1 (max X₀ Xc), hK, le_max_left _ _, ?_⟩
  intro x hx M N R Q H V γ hM hN hR hQ hV hMN hNγ hNR hRN hRQ hγlo hγhi
    r q₀ u q₂ a b₁ b₂ hRr hrR hH hHone huV hq₂Q hVlower hVupper F J hF hJ
    ha hb₁ ℓ t₀ Y hYx hY ψ hψ hψs hψ0 hψb β hβs hβ hψmajor c hc βℤ
  have hxone : 1 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hx₀ : X₀ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxc : Xc ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hxlarge : 100 * C ≤ x ^ (1 / 100 : ℝ) := hXc x hxc
  by_cases hFempty : F = ∅
  · simp only [hFempty, Finset.sum_empty]
    positivity
  obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
  have hsf := (hF v₀ hv₀).2.2
  have hq₀ : 0 < q₀ := Nat.pos_of_ne_zero hsf.of_mul_left.of_mul_left.of_mul_right.ne_zero
  have hu : 0 < u := Nat.pos_of_ne_zero hsf.of_mul_left.of_mul_right.of_mul_left.ne_zero
  have hq₂ : 0 < q₂ := Nat.pos_of_ne_zero hsf.of_mul_right.ne_zero
  have hqpos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hqone : 1 ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hrpos : 0 < (r : ℝ) := hR.trans_le hRr
  have hrnat : 0 < r := by exact_mod_cast hrpos
  have hHpos : 0 < H := zero_lt_one.trans_le hHone
  have hγcritical : 1 / 4 + 14 * sieveOmega + 4 * δ + 100 * ε ≤ γ := by
    linarith only [hworking, hγlo, hε]
  have hγlower : 1 / 4 ≤ γ := by linarith only [hγcritical, hω, hδ, hε]
  let HN : ℕ := ⌊2 * H⌋₊
  let KN : ℕ := ⌊C * V⌋₊
  let P₀ : ℝ := (r : ℝ) * (q₀ : ℝ) * (u : ℝ) * (KN : ℝ) ^ 2 * (q₂ : ℝ)
  obtain ⟨hqN, hNr, hrx, hHKx, hPx, hPupper, hHK⟩ :=
    sourceHighGamma_split_geometry sieveOmega δ ε C x M N R Q H V γ r q₀ u q₂ hω.le hδ.le
      hC hxone hxlarge hε hεsmall hδsmall hδ₅ hRQexponent hM hN hR hQ hV hq₀ hu hq₂
      hMN hNγ hNR hRN hRQ hγcritical hγlower hγhi hRr hrR hH hHone huV hq₂Q hVupper
  have hHN : (HN : ℝ) ≤ 2 * H := Nat.floor_le (by positivity)
  have hKN : (KN : ℝ) ≤ C * V := Nat.floor_le (by positivity)
  have hFnat (v : ℕ) (hv : v ∈ F) : 0 < v ∧ v ≤ KN ∧ Squarefree (r * q₀ * (u * v) * q₂) :=
    ⟨(hF v hv).1, (Nat.le_floor_iff (by positivity)).mpr (hF v hv).2.1, (hF v hv).2.2⟩
  have hKNpos : 0 < KN := (hFnat v₀ hv₀).1.trans_le (hFnat v₀ hv₀).2.1
  have hPpos : 0 < P₀ := by dsimp only [P₀]; positivity
  have hJnat (h : ℤ) (hh : h ∈ J) : h ≠ 0 ∧ -(HN : ℤ) ≤ h ∧ h ≤ (HN : ℤ) := by
    have hreal : (h.natAbs : ℝ) ≤ 2 * H := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact (hJ h hh).2
    have habs : h.natAbs ≤ HN := (Nat.le_floor_iff (by positivity)).mpr hreal
    exact ⟨(hJ h hh).1, by omega, by omega⟩
  have hFcard : (F.card : ℝ) ≤ C * V := by
    have hsub : F ⊆ Finset.Icc 1 KN := fun v hv =>
      Finset.mem_Icc.mpr ⟨(hFnat v hv).1, (hFnat v hv).2.1⟩
    have hh : F.card ≤ KN := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hh).trans hKN
  have hJcard : (J.card : ℝ) ≤ 5 * H := by
    have hsub : J ⊆ Finset.Icc (-(HN : ℤ)) (HN : ℤ) :=
      fun h hh => Finset.mem_Icc.mpr (hJnat h hh).2
    have hcard := Int.card_Icc_of_le (a := -(HN : ℤ)) (b := (HN : ℤ)) (by omega)
    have hcardR : ((Finset.Icc (-(HN : ℤ)) (HN : ℤ)).card : ℝ) =
        (HN : ℝ) + 1 - (-(HN : ℝ)) := by exact_mod_cast hcard
    have hh : (J.card : ℝ) ≤ ((Finset.Icc (-(HN : ℤ)) (HN : ℤ)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith only [hh, hcardR, hHN, hHone]
  let D : ℝ := x ^ (ε / 100)
  have hDpos : 0 < D := Real.rpow_pos_of_pos hxpos _
  have hDone : 1 ≤ D := Real.one_le_rpow hxone (by positivity)
  let A : ℝ := Real.sqrt (N / (q₀ : ℝ)) * (P₀ * (Y : ℝ)) ^ (1 / 6 : ℝ)
  let B : ℝ := N / (q₀ : ℝ) / (r : ℝ)
  have hYpos : 0 < (Y : ℝ) := zero_lt_one.trans_le Y.property
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have hS0 : 0 ≤ (J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A +
      B * (D * (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ))) :=
    (add_nonneg) (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hA0)
      (mul_nonneg hB0 (mul_nonneg
        (mul_nonneg (mul_nonneg hDpos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))))
  let U : ℝ := ∑ v ∈ F, ‖∑ n ∈ βℤ.support,
    βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
      (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
      ∑ h ∈ J, c v h * sourceTheta r q₀ 1 (u * v) q₂ a b₁ b₂ ℓ n h‖
  let g : ℝ := (Int.gcd (q₀ : ℤ) ℓ : ℝ)
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hg : 0 ≤ g := Nat.cast_nonneg _
  have hbound := hraw x hx₀ r q₀ u q₂ a b₁ b₂ ⌊TN * N⌋₊ HN KN
    hrnat hq₀ hu hq₂ hrx hHKx hPx F J hFnat hJnat ha hb₁
    ℓ N t₀ D L hqN hNr hDpos.le hL Y hY ψ hψ hψs hψ0 hψb β hβs hβ hψmajor c hc
  clear hraw
  change U ^ 2 ≤ C₀ * D ^ 4 * g ^ 2 * (1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ)) * L ^ 2 * D *
    ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A +
      B * (D * (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ)))) at hbound
  have hmass : 1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ) ≤ (1 + TN) * N / (q₀ : ℝ) := by
    have hf := Nat.floor_le (show 0 ≤ TN * N by positivity)
    calc
      _ ≤ N / (q₀ : ℝ) + (TN * N) / (q₀ : ℝ) :=
        (add_le_add) ((one_le_div hqpos).mpr hqN) (div_le_div_of_nonneg_right hf hqpos.le)
      _ = _ := by ring
  have hparts : (J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A ≤ (5 * H) ^ 2 * (C * V) ^ 2 * A :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hJcard 2)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hFcard 2) (sq_nonneg _) (sq_nonneg _)) hA0
  have hmean : (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ)) ≤
      (5 * H) * (C * V) * (2 * C * H * V + (r : ℝ)) := by gcongr
  have hbracket : (J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A +
      B * (D * (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ))) ≤
      D * ((5 * H) ^ 2 * (C * V) ^ 2 * A + B * (5 * H) * (C * V) *
        (2 * C * H * V + (r : ℝ))) := by
    have hfirst : (J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A ≤
        D * ((5 * H) ^ 2 * (C * V) ^ 2 * A) :=
      hparts.trans (le_mul_of_one_le_left (by positivity) hDone)
    have hsecond := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hmean hDpos.le) hB0
    nlinarith only [hfirst, hsecond]
  have hscale := sourceLowerTwo_scale_envelopes sieveOmega δ ε C x M N R Q H
    (q₀ : ℝ) γ V hω hδ hε hC hxone hM hN hR hQ hqone hV
      hMN hNγ hNR hRQ hH hγcritical hVlower
  have hnormalized := sourceHighGamma_split_normalized_envelope
    δ ε C x H N R Q V (r : ℝ) (q₀ : ℝ) P₀ (Y : ℝ) (C ^ 12 * x ^ (-5 * ε))
      hC hxone hHpos hN hR hQ hV hRr hqone hPpos
      (zero_lt_one.trans_le Y.property) hYx hPupper hVupper hscale.1 hscale.2.1 hscale.2.2
  change U ≤ K * g * N * V * x ^ (-2 * ε)
  exact sourceHighGamma_split_energy_finish C₀ C TN L x ε N V (q₀ : ℝ) U g
    (1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ))
    ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A +
      B * (D * (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ))))
    ((5 * H) ^ 2 * (C * V) ^ 2 * A + B * (5 * H) * (C * V) *
      (2 * C * H * V + (r : ℝ)))
    hC₀ hC hTN hxone hε hN hV hqpos hU hg hS0
    hbound hmass hbracket hnormalized

open Classical in
theorem sourceLowerTwo_uniform_band
    (sieveOmega δ σ ε C cM TM TN T A₀ A₁ LM : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hσ : 0 < σ) (hε : 0 < ε)
    (hworking : 56 * sieveOmega + 16 * δ + 4 * σ + 10000 * ε < 1)
    (hC : 1 ≤ C) (hcM : 0 < cM) (hMT : cM ≤ TM)
    (hTN : 1 ≤ TN) (hT : 1 ≤ T) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hLM : 0 ≤ LM) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M N R Q H U V γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q → 0 < U → 0 < V →
        x / C ≤ M * N → N = x ^ γ →
        N ≤ C * x ^ (δ + 4 * ε) * R →
        R ≤ C * x ^ (-2 * ε) * N →
        R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε) →
        1 / 2 - σ ≤ γ → γ ≤ 1 / 2 →
      ∀ q₀ a b₁ b₂ : ℕ, 0 < q₀ →
        H = x ^ ε * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
        U * V ≤ C * Q / (q₀ : ℝ) →
        x ^ (5 * ε) * H / (q₀ : ℝ) ≤ C * V →
        V ≤ C * x ^ (δ + 5 * ε) * H →
      ∀ (Y : Set.Ici (1 : ℝ)), (Y : ℝ) ≤ x ^ δ →
      ∀ (𝒜 : Finset (ℕ × ℕ × ℕ × ℕ)) (J : Finset ℤ),
        (∀ t ∈ 𝒜,
          0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
          Squarefree (t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2) ∧
          R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
          (t.2.1 : ℝ) ≤ C * U ∧ (t.2.2.1 : ℝ) ≤ C * V ∧
          Q ≤ (q₀ * t.2.1 * t.2.2.1 : ℕ) ∧
          Q ≤ (q₀ * t.2.2.2 : ℕ) ∧ (q₀ * t.2.2.2 : ℕ) ≤ C * Q) →
        (∀ t ∈ 𝒜,
          Nonempty (DenseDivisibilityWitness
            Y 1 (t.1 * q₀ * t.2.1 * t.2.2.1)) ∧
          Nonempty (DenseDivisibilityWitness
            Y 1 (t.1 * q₀ * t.2.2.2))) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        (∀ t ∈ 𝒜, Nat.Coprime a t.1) → Nat.Coprime b₁ q₀ →
      ∀ (ν : ℕ × ℕ → ℂ),
        (∀ t ∈ 𝒜,
          ‖ν (q₀ * t.2.1 * t.2.2.1, t.1)‖ ≤ 1 ∧
          ‖ν (q₀ * t.2.2.2, t.1)‖ ≤ 1) →
      ∀ (ℓ : ℤ) (t₀ : ℝ) (ψM ψN : ℝ → ℝ),
        Function.support ψM ⊆ Set.Icc cM TM → (∀ t : ℝ, |ψM t| ≤ LM) →
        ContDiff ℝ 1 ψN → Function.support ψN ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψN t) →
        (∀ t : ℝ, |ψN t| ≤ A₀ ∧ |deriv ψN t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 ⌊TN * N⌋₊ →
        (∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ε / 100)) →
        (∀ n ∈ β.support, 1 ≤ ψN (((n : ℝ) - t₀) / N)) →
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      let P : (ℕ × ℕ × ℕ × ℕ) → ℕ := fun t =>
        t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2
      (∑ t ∈ 𝒜,
        ‖ν (q₀ * t.2.1 * t.2.2.1, t.1) * star (ν (q₀ * t.2.2.2, t.1)) *
          ((M : ℂ) / (P t : ℂ)) *
            ∑ n ∈ βℤ.support.filter (fun n =>
              Int.gcd n ((t.1 * q₀ * t.2.1 * t.2.2.1 : ℕ) : ℤ) = 1 ∧
              Int.gcd (n + ℓ * (t.1 : ℤ)) ((q₀ * t.2.2.2 : ℕ) : ℤ) = 1),
              βℤ n * star (βℤ (n + ℓ * (t.1 : ℤ))) *
                (sourceCompatibility t.1 q₀ b₁ b₂ ℓ n : ℂ) *
                  ∑ h ∈ J, sourcePhi ψM M (P t) h *
                    sourceTheta t.1 q₀ t.2.1 t.2.2.1 t.2.2.2 a b₁ b₂ ℓ n h‖) ≤
        K * M * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) * x ^ (-ε / 4) := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hTM : 0 < TM := hcM.trans_le hMT
  let D : ℝ := 4 * C ^ 2
  have hCD : C ≤ D := by dsimp only [D]; nlinarith only [hC, sq_nonneg (C - 1)]
  have hC₂D : C ^ 2 ≤ D := by dsimp only [D]; nlinarith only [sq_nonneg C]
  have hD : 1 ≤ D := hC.trans hCD
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  obtain ⟨K, X, hK, hX, hsplit⟩ := sourceTheta_lowerTwo_uniform_power_saving
    sieveOmega δ σ ε D T TN A₀ A₁ (TM * LM) hω hδ hσ hε hworking hD hT hTN
      hA₀ hA₁ (mul_nonneg hTM.le hLM)
  refine ⟨2 * C ^ 3 * K, X, by positivity, hX, ?_⟩
  intro x hx M N R Q H U V γ hM hN hR hQ hU hV hMN hNγ hNR hRN hRQ hγlo hγhi
    q₀ a b₁ b₂ hq₀ hH hHone hUV hVlo hVhi Y hYx 𝒜 J h𝒜 h𝒜Y hJ ha hb₁
    ν hν ℓ t₀ ψM ψN hψMs hψMb hψN hψNs hψN0 hψNb β hβs hβ hψmajor βℤ P
  have hxone : 1 ≤ x := hX.trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hqpos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hMN' : x / D ≤ M * N :=
    (div_le_div_of_nonneg_left hxpos.le hCpos hCD).trans hMN
  have hNR' : N ≤ D * x ^ (δ + 4 * ε) * R := hNR.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hxpos.le _)) hR.le)
  have hRN' : R ≤ D * x ^ (-2 * ε) * N := hRN.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hxpos.le _)) hN.le)
  have hRQ' : R * Q ≤ D * x ^ (1 / 2 + 2 * sieveOmega + ε) := hRQ.trans
    (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hxpos.le _))
  have hVlo' : x ^ (5 * ε) * H / (q₀ : ℝ) ≤ D * V :=
    hVlo.trans (mul_le_mul_of_nonneg_right hCD hV.le)
  have hVhi' : V ≤ D * x ^ (δ + 5 * ε) * H := hVhi.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hxpos.le _))
      (zero_le_one.trans hHone))
  have hPhi (d : ℕ) (h : ℤ) : ‖sourcePhi ψM M d h‖ ≤ TM * LM := by
    have hh := sourcePhiRealFactor_sampling_and_norm cM TM M LM hcM hMT hM hLM
      ψM hψMs hψMb d h
    have heq := hh.2.1 1
    simp only [Nat.cast_one, Nat.one_mul] at heq
    simpa only [heq] using hh.2.2 (1 : ℝ)
  let π : (ℕ × ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ := fun t => (t.1, t.2.1, t.2.2.2)
  let I : Finset (ℕ × ℕ × ℕ) := 𝒜.image π
  let F : (ℕ × ℕ × ℕ) → Finset ℕ := fun i =>
    (𝒜.filter (fun t => π t = i)).image (fun t => t.2.2.1)
  let w : (ℕ × ℕ × ℕ) → ℕ → ℝ := fun i v =>
    ‖∑ n ∈ βℤ.support, βℤ n * star (βℤ (n + ℓ * (i.1 : ℤ))) *
      (sourceCompatibility i.1 q₀ b₁ b₂ ℓ n : ℂ) *
        ∑ h ∈ J, sourcePhi ψM M (i.1 * q₀ * (i.2.1 * v) * i.2.2) h *
          sourceTheta i.1 q₀ 1 (i.2.1 * v) i.2.2 a b₁ b₂ ℓ n h‖
  have hFmem (i : ℕ × ℕ × ℕ) (v : ℕ) (hv : v ∈ F i) :
      (i.1, i.2.1, v, i.2.2) ∈ 𝒜 := by
    obtain ⟨t, ht, htv⟩ := Finset.mem_image.mp hv
    obtain ⟨htA, hti⟩ := Finset.mem_filter.mp ht
    have hfirst : t.1 = i.1 := congrArg (fun p : ℕ × ℕ × ℕ => p.1) hti
    have hsecond : t.2.1 = i.2.1 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hti
    have hfourth : t.2.2.2 = i.2.2 := by
      simpa only [π] using congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hti
    have heq : t = (i.1, i.2.1, v, i.2.2) :=
      Prod.ext hfirst (Prod.ext hsecond (Prod.ext htv hfourth))
    exact heq ▸ htA
  have hTheta (r u v q₂ : ℕ) (n h : ℤ) :
      sourceTheta r q₀ u v q₂ a b₁ b₂ ℓ n h =
        sourceTheta r q₀ 1 (u * v) q₂ a b₁ b₂ ℓ n h := by
    let θ : ℕ → ℂ := fun z =>
      if hp : r ≠ 0 ∧ z ≠ 0 ∧ q₂ ≠ 0 then
        let _ : NeZero r := ⟨hp.1⟩
        let _ : NeZero z := ⟨hp.2.1⟩
        let _ : NeZero q₂ := ⟨hp.2.2⟩
        reciprocalUnitPhase r ((a : ZMod r) * (h : ZMod r))
          ((n : ZMod r) * ((z * q₂ : ℕ) : ZMod r)) *
        reciprocalUnitPhase z ((b₁ : ZMod z) * (h : ZMod z))
          ((n : ZMod z) * ((r * q₂ : ℕ) : ZMod z)) *
        reciprocalUnitPhase q₂ ((b₂ : ZMod q₂) * (h : ZMod q₂))
          (((n + ℓ * (r : ℤ) : ℤ) : ZMod q₂) * ((r * z : ℕ) : ZMod q₂))
      else 0
    have hf (u v : ℕ) : sourceTheta r q₀ u v q₂ a b₁ b₂ ℓ n h = θ (q₀ * u * v) := by
      unfold sourceTheta
      dsimp only [θ]
      split_ifs
      · congr 3
        push_cast
        ring
      · rfl
    rw [hf u v, hf 1 (u * v)]
    congr 1
    ring
  have hrow (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ 𝒜) :
      ‖ν (q₀ * t.2.1 * t.2.2.1, t.1) * star (ν (q₀ * t.2.2.2, t.1)) *
        ((M : ℂ) / (P t : ℂ)) *
          ∑ n ∈ βℤ.support.filter (fun n =>
            Int.gcd n ((t.1 * q₀ * t.2.1 * t.2.2.1 : ℕ) : ℤ) = 1 ∧
            Int.gcd (n + ℓ * (t.1 : ℤ)) ((q₀ * t.2.2.2 : ℕ) : ℤ) = 1),
            βℤ n * star (βℤ (n + ℓ * (t.1 : ℤ))) *
              (sourceCompatibility t.1 q₀ b₁ b₂ ℓ n : ℂ) *
                ∑ h ∈ J, sourcePhi ψM M (P t) h *
                  sourceTheta t.1 q₀ t.2.1 t.2.2.1 t.2.2.2 a b₁ b₂ ℓ n h‖ ≤
        (M * (q₀ : ℝ) / (R * Q ^ 2)) * w (π t) t.2.2.1 := by
    obtain ⟨hr, hu, hv, hq₂, _, hRr, _, _, _, hQ₁, hQ₂, _⟩ := h𝒜 t ht
    have hh := sourceHighGamma_weighted_row_norm t.1 q₀ t.2.1 t.2.2.1 t.2.2.2
      a b₁ b₂ ℓ M R Q hM hR hQ hr hq₀ hu hv hq₂ hRr hQ₁ hQ₂
      (ν (q₀ * t.2.1 * t.2.2.1, t.1)) (ν (q₀ * t.2.2.2, t.1))
      (hν t ht).1 (hν t ht).2 βℤ.support J βℤ (fun h => sourcePhi ψM M (P t) h)
    dsimp only at hh
    have hTh : sourceTheta t.1 q₀ t.2.1 t.2.2.1 t.2.2.2 a b₁ b₂ ℓ =
        sourceTheta t.1 q₀ 1 (t.2.1 * t.2.2.1) t.2.2.2 a b₁ b₂ ℓ :=
      funext fun n => funext fun h => hTheta _ _ _ _ n h
    conv_rhs at hh => rw [hTh]
    simpa only [P, w, π, Nat.mul_assoc] using hh
  have hlocal (i : ℕ × ℕ × ℕ) (hi : i ∈ I) :
      (∑ v ∈ F i, w i v) ≤
        K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * V * x ^ (-2 * ε) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨_, _, _, _, _, hRr, hrR, huU, _, _, _, hq₂Q⟩ := h𝒜 t ht
    have huV : (t.2.1 : ℝ) * V ≤ D * Q / (q₀ : ℝ) := by
      calc
        _ ≤ (C * U) * V := mul_le_mul_of_nonneg_right huU hV.le
        _ = C * (U * V) := by ring
        _ ≤ C * (C * Q / (q₀ : ℝ)) := mul_le_mul_of_nonneg_left hUV hCpos.le
        _ = C ^ 2 * Q / (q₀ : ℝ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC₂D hQ.le) hqpos.le
    have hq₂Q' : (q₀ : ℝ) * (t.2.2.2 : ℝ) ≤ D * Q := by
      have hh : (q₀ : ℝ) * (t.2.2.2 : ℝ) ≤ C * Q := by
        simpa only [Nat.cast_mul] using hq₂Q
      exact hh.trans (mul_le_mul_of_nonneg_right hCD hQ.le)
    have hFdata (v : ℕ) (hv : v ∈ F (π t)) :
        0 < v ∧ (v : ℝ) ≤ D * V ∧ Squarefree (t.1 * q₀ * (t.2.1 * v) * t.2.2.2) := by
      obtain ⟨_, _, hvpos, _, hsf, _, _, _, hvV, _, _, _⟩ :=
        h𝒜 _ (hFmem (π t) v hv)
      refine ⟨hvpos, hvV.trans (mul_le_mul_of_nonneg_right hCD hV.le), ?_⟩
      simpa only [π, Nat.mul_assoc] using hsf
    have hFdense (v : ℕ) (hv : v ∈ F (π t)) :
        Nonempty (DenseDivisibilityWitness
          Y 1 (t.1 * q₀ * (t.2.1 * v))) ∧
        Nonempty (DenseDivisibilityWitness
          Y 1 (t.1 * q₀ * t.2.2.2)) := by
      simpa only [π, Nat.mul_assoc] using h𝒜Y _ (hFmem (π t) v hv)
    exact hsplit x hx M N R Q H V γ hM hN hR hQ hV hMN' hNγ hNR' hRN' hRQ'
      hγlo hγhi t.1 q₀ t.2.1 t.2.2.2 a b₁ b₂ hRr hrR hH hHone huV hq₂Q'
      hVlo' hVhi' (F (π t)) J hFdata hJ (ha t ht) hb₁ ℓ t₀ Y hYx hFdense
      ψN hψN hψNs hψN0 hψNb β hβs hβ hψmajor
      (fun v h => sourcePhi ψM M (t.1 * q₀ * (t.2.1 * v) * t.2.2.2) h)
      (fun _ _ h _ => hPhi _ h)
  have hsumfiber (i : ℕ × ℕ × ℕ) :
      (∑ t ∈ 𝒜.filter (fun t => π t = i), w (π t) t.2.2.1) =
        ∑ v ∈ F i, w i v := by
    have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1)
        (𝒜.filter (fun t => π t = i) : Set _) := by
      intro t ht s hs hv
      have heq : π t = π s := (Finset.mem_filter.mp ht).2.trans
        (Finset.mem_filter.mp hs).2.symm
      have hfirst : t.1 = s.1 := congrArg (fun p : ℕ × ℕ × ℕ => p.1) heq
      have hsecond : t.2.1 = s.2.1 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) heq
      have hfourth : t.2.2.2 = s.2.2.2 := by
        simpa only [π] using congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) heq
      exact Prod.ext hfirst (Prod.ext hsecond (Prod.ext hv hfourth))
    calc
      _ = ∑ t ∈ 𝒜.filter (fun t => π t = i), w i t.2.2.1 := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [(Finset.mem_filter.mp ht).2]
      _ = _ := (Finset.sum_image hinj).symm
  have hIcard : (I.card : ℝ) ≤ 2 * C ^ 2 * R * U * Q / (q₀ : ℝ) := by
    let IR := Finset.Icc 1 ⌊2 * R⌋₊
    let IU := Finset.Icc 1 ⌊C * U⌋₊
    let IQ := Finset.Icc 1 ⌊C * Q / (q₀ : ℝ)⌋₊
    have hsub : I ⊆ IR ×ˢ (IU ×ˢ IQ) := by
      intro i hi
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hr, hu, _, hq₂, _, _, hrR, huU, _, _, _, hq₂Q⟩ := h𝒜 t ht
      have hq₂bound : (t.2.2.2 : ℝ) ≤ C * Q / (q₀ : ℝ) := by
        apply (le_div_iff₀ hqpos).mpr
        simpa only [Nat.cast_mul, mul_comm] using hq₂Q
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hr, Nat.le_floor hrR⟩,
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu, Nat.le_floor huU⟩,
            Finset.mem_Icc.mpr ⟨hq₂, Nat.le_floor hq₂bound⟩⟩⟩
    have hc : I.card ≤ ⌊2 * R⌋₊ * (⌊C * U⌋₊ * ⌊C * Q / (q₀ : ℝ)⌋₊) := by
      simpa only [Finset.card_product, IR, IU, IQ, Nat.card_Icc, Nat.add_sub_cancel] using
        Finset.card_le_card hsub
    calc
      (I.card : ℝ) ≤ (⌊2 * R⌋₊ : ℝ) *
          ((⌊C * U⌋₊ : ℝ) * (⌊C * Q / (q₀ : ℝ)⌋₊ : ℝ)) := by exact_mod_cast hc
      _ ≤ (2 * R) * ((C * U) * (C * Q / (q₀ : ℝ))) := by
        gcongr <;> exact Nat.floor_le (by positivity)
      _ = _ := by ring
  have hfamily : (∑ t ∈ 𝒜, w (π t) t.2.2.1) ≤
      (2 * C ^ 2 * R * U * Q / (q₀ : ℝ)) *
        (K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * V * x ^ (-2 * ε)) := by
    calc
      _ = ∑ i ∈ I, ∑ t ∈ 𝒜.filter (fun t => π t = i), w (π t) t.2.2.1 :=
        (Finset.sum_fiberwise_of_maps_to (s := 𝒜) (t := I) (g := π)
          (fun t ht => Finset.mem_image_of_mem π ht) _).symm
      _ = ∑ i ∈ I, ∑ v ∈ F i, w i v :=
        Finset.sum_congr rfl (fun i _ => hsumfiber i)
      _ ≤ ∑ _i ∈ I, K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * V * x ^ (-2 * ε) :=
        Finset.sum_le_sum hlocal
      _ = (I.card : ℝ) *
          (K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * V * x ^ (-2 * ε)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hIcard (by positivity)
  have hpow : x ^ (-2 * ε) ≤ x ^ (-ε / 4) :=
    Real.rpow_le_rpow_of_exponent_le hxone (by linarith only [hε])
  calc
    _ ≤ ∑ t ∈ 𝒜, (M * (q₀ : ℝ) / (R * Q ^ 2)) * w (π t) t.2.2.1 :=
      Finset.sum_le_sum hrow
    _ = (M * (q₀ : ℝ) / (R * Q ^ 2)) * ∑ t ∈ 𝒜, w (π t) t.2.2.1 :=
      (Finset.mul_sum ..).symm
    _ ≤ (M * (q₀ : ℝ) / (R * Q ^ 2)) *
        ((2 * C ^ 2 * R * U * Q / (q₀ : ℝ)) *
          (K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * V * x ^ (-2 * ε))) :=
      mul_le_mul_of_nonneg_left hfamily (by positivity)
    _ = (2 * C ^ 2 * K * M * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ)) *
        ((U * V) / Q) * x ^ (-2 * ε) := by
      field_simp [hR.ne', hQ.ne', hqpos.ne']
    _ ≤ (2 * C ^ 2 * K * M * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ)) *
        (C / (q₀ : ℝ)) * x ^ (-ε / 4) := by
      apply mul_le_mul _ hpow (Real.rpow_nonneg hxpos.le _) (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        (U * V) / Q ≤ (C * Q / (q₀ : ℝ)) / Q :=
          div_le_div_of_nonneg_right hUV hQ.le
        _ = C / (q₀ : ℝ) := by field_simp [hQ.ne', hqpos.ne']
    _ = _ := by ring

open Classical in
theorem sourceLowerLow_uniform_band
    (j : ℕ) (sieveOmega δ σ c₀ ε C cM TM TN T A₀ A₁ LM : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hσ : 0 < σ) (hε : 0 < ε)
    (hI : (j = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σ + 20000 * ε < 1) ∨
      (j = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σ + 20000 * ε < 1))
    (hc₀ : 100 * ε < c₀)
    (hC : 2 ≤ C) (hcM : 0 < cM) (hMT : cM ≤ TM)
    (hTN : 1 ≤ TN) (hT : 1 ≤ T) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hLM : 0 ≤ LM) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M N R Q H U V γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q → 0 < U → 0 < V →
        x / C ≤ M * N → N = x ^ γ →
        x ^ (-δ - 6 * ε) * N ≤ R → R ≤ x ^ (-4 * ε) * N →
        R * Q ≤ x ^ (1 / 2 + 2 * sieveOmega + ε) →
        1 / 2 - σ ≤ γ → γ ≤ 1 / 2 - 2 * sieveOmega - c₀ →
      ∀ q₀ a b₁ b₂ : ℕ, 0 < q₀ →
        H = x ^ ε * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
      ∀ (Y : Set.Ici (1 : ℝ)), (Y : ℝ) ≤ x ^ δ →
      ∀ (𝒜 : Finset (ℕ × ℕ × ℕ × ℕ)) (J : Finset ℤ),
        (∀ t ∈ 𝒜,
          0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
          Squarefree (t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2) ∧
          R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
          Q ≤ (q₀ * t.2.1 * t.2.2.1 : ℕ) ∧
          (q₀ * t.2.1 * t.2.2.1 : ℕ) ≤ 2 * Q ∧
          Q ≤ (q₀ * t.2.2.2 : ℕ) ∧ (q₀ * t.2.2.2 : ℕ) ≤ 2 * Q) →
        (j = 1 → ∀ t ∈ 𝒜, t.2.1 = 1) →
        (j = 2 →
          U * V ≤ C * Q / (q₀ : ℝ) ∧
          x ^ (5 * ε) * H / (q₀ : ℝ) ≤ C * V ∧
          V ≤ C * x ^ (δ + 5 * ε) * H ∧
          ∀ t ∈ 𝒜, (t.2.1 : ℝ) ≤ C * U ∧ (t.2.2.1 : ℝ) ≤ C * V) →
        (∀ t ∈ 𝒜,
          Nonempty (DenseDivisibilityWitness
            Y 1 (t.1 * q₀ * t.2.1 * t.2.2.1)) ∧
          Nonempty (DenseDivisibilityWitness
            Y 1 (t.1 * q₀ * t.2.2.2))) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        (∀ t ∈ 𝒜, Nat.Coprime a t.1) → Nat.Coprime b₁ q₀ →
      ∀ (ν : ℕ × ℕ → ℂ),
        (∀ t ∈ 𝒜,
          ‖ν (q₀ * t.2.1 * t.2.2.1, t.1)‖ ≤ 1 ∧
          ‖ν (q₀ * t.2.2.2, t.1)‖ ≤ 1) →
      ∀ (ℓ : ℤ) (t₀ : ℝ) (ψM ψN : ℝ → ℝ),
        Function.support ψM ⊆ Set.Icc cM TM → (∀ t : ℝ, |ψM t| ≤ LM) →
        ContDiff ℝ 1 ψN → Function.support ψN ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψN t) →
        (∀ t : ℝ, |ψN t| ≤ A₀ ∧ |deriv ψN t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 ⌊TN * N⌋₊ →
        (∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ε / 100)) →
        (∀ n ∈ β.support, 1 ≤ ψN (((n : ℝ) - t₀) / N)) →
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      let P : (ℕ × ℕ × ℕ × ℕ) → ℕ := fun t =>
        t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2
      (∑ t ∈ 𝒜,
        ‖ν (q₀ * t.2.1 * t.2.2.1, t.1) * star (ν (q₀ * t.2.2.2, t.1)) *
          ((M : ℂ) / (P t : ℂ)) *
            ∑ n ∈ βℤ.support.filter (fun n =>
              Int.gcd n ((t.1 * q₀ * t.2.1 * t.2.2.1 : ℕ) : ℤ) = 1 ∧
              Int.gcd (n + ℓ * (t.1 : ℤ)) ((q₀ * t.2.2.2 : ℕ) : ℤ) = 1),
              βℤ n * star (βℤ (n + ℓ * (t.1 : ℤ))) *
                (sourceCompatibility t.1 q₀ b₁ b₂ ℓ n : ℂ) *
                  ∑ h ∈ J, sourcePhi ψM M (P t) h *
                    sourceTheta t.1 q₀ t.2.1 t.2.2.1 t.2.2.2 a b₁ b₂ ℓ n h‖) ≤
        K * M * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) * x ^ (-ε / 4) := by
  have hC1 : 1 ≤ C := (by norm_num : (1 : ℝ) ≤ 2).trans hC
  rcases hI with ⟨rfl, hI⟩ | ⟨rfl, hI⟩
  · obtain ⟨K, X, hK, hX, hAt⟩ := sourceLowerOne_uniform_band
      sieveOmega δ σ c₀ ε C cM TM TN T A₀ A₁ LM
      hω hδ hσ.le hε (by linarith only [hI, hε]) hc₀
      hC1 hcM hMT hTN hT hA₀ hA₁ hLM
    refine ⟨K, X, hK, hX, ?_⟩
    intro x hx M N R Q H U V γ hM hN hR hQ _hU _hV hMN hNγ hNR hRN hRQ hγlo hγhi
      q₀ a b₁ b₂ hq₀ hH hHone Y hY 𝒜 J h𝒜 hUnit _hGeometry hDense hJ ha hb
      ν hν ℓ t₀ ψM ψN hψMs hψMb hψN hψNs hψN0 hψNb β hβs hβ hMajor βℤ P
    have hFamily : ∀ t ∈ 𝒜,
        t.2.1 = 1 ∧ 0 < t.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
        Squarefree (t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2) ∧
        R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
        Q ≤ (q₀ * t.2.2.1 : ℕ) ∧ (q₀ * t.2.2.1 : ℕ) ≤ 2 * Q ∧
        Q ≤ (q₀ * t.2.2.2 : ℕ) ∧ (q₀ * t.2.2.2 : ℕ) ≤ 2 * Q := by
      intro t ht
      obtain ⟨hr, _, hv, hq, hsf, hrlo, hrhi, hq₁lo, hq₁hi, hq₂lo, hq₂hi⟩ := h𝒜 t ht
      exact ⟨hUnit rfl t ht, hr, hv, hq, hsf, hrlo, hrhi,
        by simpa only [hUnit rfl t ht, Nat.mul_one] using hq₁lo,
        by simpa only [hUnit rfl t ht, Nat.mul_one] using hq₁hi, hq₂lo, hq₂hi⟩
    have hDense' : ∀ t ∈ 𝒜,
        Nonempty (DenseDivisibilityWitness
          Y 1 (t.1 * q₀ * t.2.2.1)) ∧
        Nonempty (DenseDivisibilityWitness
          Y 1 (t.1 * q₀ * t.2.2.2)) := by
      intro t ht
      simpa only [hUnit rfl t ht, Nat.mul_one] using hDense t ht
    have hraw := hAt x hx M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQ hγlo hγhi
      q₀ a b₁ b₂ hH hHone 𝒜 J hFamily hJ ha hb ν hν ℓ t₀ Y hY hDense'
      ψM ψN hψMs hψMb hψN hψNs hψN0 hψNb β hβs hβ hMajor
    refine hraw.trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (hX.trans hx) (by linarith only [hε]))
      (by positivity)
  · have hδ' : 0 < δ + 2 * ε := by positivity
    obtain ⟨K, X, hK, hX, hAt⟩ := sourceLowerTwo_uniform_band
      sieveOmega (δ + 2 * ε) σ ε C cM TM TN T A₀ A₁ LM
      hω hδ' hσ hε (by linarith only [hI, hε])
      hC1 hcM hMT hTN hT hA₀ hA₁ hLM
    refine ⟨K, X, hK, hX, ?_⟩
    intro x hx M N R Q H U V γ hM hN hR hQ hU hV hMN hNγ hNR hRN hRQ hγlo hγhi
      q₀ a b₁ b₂ hq₀ hH hHone Y hY 𝒜 J h𝒜 _hUnit hGeometry hDense hJ ha hb
      ν hν ℓ t₀ ψM ψN hψMs hψMb hψN hψNs hψN0 hψNb β hβs hβ hMajor βℤ P
    have hxone : 1 ≤ x := hX.trans hx
    have hxpos : 0 < x := zero_lt_one.trans_le hxone
    have hCpos : 0 < C := zero_lt_one.trans_le hC1
    have hNR' : N ≤ C * x ^ ((δ + 2 * ε) + 4 * ε) * R := by
      have hmul := mul_le_mul_of_nonneg_left hNR
        (Real.rpow_nonneg hxpos.le (δ + 6 * ε))
      have hcancel : x ^ (δ + 6 * ε) * (x ^ (-δ - 6 * ε) * N) = N := by
        rw [← mul_assoc, ← Real.rpow_add hxpos]
        simp only [show δ + 6 * ε + (-δ - 6 * ε) = 0 by ring, Real.rpow_zero, one_mul]
      rw [hcancel] at hmul
      calc
        N ≤ x ^ (δ + 6 * ε) * R := hmul
        _ ≤ C * (x ^ (δ + 6 * ε) * R) := le_mul_of_one_le_left (by positivity) hC1
        _ = C * x ^ ((δ + 2 * ε) + 4 * ε) * R := by
          rw [show (δ + 2 * ε) + 4 * ε = δ + 6 * ε by ring]
          ring
    have hRN' : R ≤ C * x ^ (-2 * ε) * N := hRN.trans (by
      calc
        x ^ (-4 * ε) * N ≤ x ^ (-2 * ε) * N := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hxone (by linarith only [hε])) hN.le
        _ ≤ C * (x ^ (-2 * ε) * N) := le_mul_of_one_le_left (by positivity) hC1
        _ = _ := by ring)
    have hRQ' : R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε) := hRQ.trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hxpos.le _) hC1)
    obtain ⟨hUV, hVlo, hVhi, hsize⟩ := hGeometry rfl
    have hVhi' : V ≤ C * x ^ ((δ + 2 * ε) + 5 * ε) * H := hVhi.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hxone (by linarith only [hε])) hCpos.le)
        (zero_lt_one.trans_le hHone).le)
    have hY' : (Y : ℝ) ≤ x ^ (δ + 2 * ε) := hY.trans
      (Real.rpow_le_rpow_of_exponent_le hxone (by linarith only [hε]))
    have hFamily : ∀ t ∈ 𝒜,
        0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
        Squarefree (t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2) ∧
        R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
        (t.2.1 : ℝ) ≤ C * U ∧ (t.2.2.1 : ℝ) ≤ C * V ∧
        Q ≤ (q₀ * t.2.1 * t.2.2.1 : ℕ) ∧
        Q ≤ (q₀ * t.2.2.2 : ℕ) ∧ (q₀ * t.2.2.2 : ℕ) ≤ C * Q := by
      intro t ht
      obtain ⟨hr, hu, hv, hq, hsf, hrlo, hrhi, hq₁lo, _, hq₂lo, hq₂hi⟩ := h𝒜 t ht
      have hq₂C : (q₀ * t.2.2.2 : ℕ) ≤ C * Q :=
        hq₂hi.trans (mul_le_mul_of_nonneg_right hC hQ.le)
      exact ⟨hr, hu, hv, hq, hsf, hrlo, hrhi, (hsize t ht).1,
        (hsize t ht).2, hq₁lo, hq₂lo, hq₂C⟩
    exact hAt x hx M N R Q H U V γ hM hN hR hQ hU hV hMN hNγ hNR' hRN' hRQ'
      hγlo (by linarith only [hγhi, hω, hc₀, hε]) q₀ a b₁ b₂ hq₀ hH hHone
      hUV hVlo hVhi' Y hY' 𝒜 J hFamily hDense hJ ha hb ν hν ℓ t₀
      ψM ψN hψMs hψMb hψN hψNs hψN0 hψNb β hβs hβ hMajor

theorem sourceDeltaZero_rough_dyadic_lowerOrder_uniform_log_saving
    (j₀ : ℕ) (sieveOmega δ σ ε c₀ C cM TM cN TN : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hσ : 0 < σ) (hε : 0 < ε)
    (hc₀ : 0 < c₀) (hcutmargin : 100 * ε < c₀)
    (hI : (j₀ = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σ + 20000 * ε < 1) ∨
      (j₀ = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σ + 20000 * ε < 1))
    (hII : 68 * sieveOmega + 14 * δ + 100 * c₀ + 20000 * ε < 1)
    (hC : 1 ≤ C) (hcM : 0 < cM) (hMT : cM ≤ TM)
    (hcN : 0 < cN) (hNT : cN ≤ TN)
    (dα dβ : ℕ) (Eα Eβ A η : ℝ) (hA : 0 < A) (hη : 0 < η) :
    ∃ X₀ : ℝ, Real.exp 1 ≤ X₀ ∧
      ∀ (x : ℝ), X₀ ≤ x →
      ∀ (M N R Q γ : ℝ),
      0 < M → 0 < N → 0 < R → 0 < Q →
      x / C ≤ M * N → M * N ≤ C * x → N = x ^ γ →
      1 / 2 - σ ≤ γ →
      γ ≤ 1 / 2 →
      x ^ (-δ - 6 * ε) * N ≤ R →
      R ≤ x ^ (-4 * ε) * N →
      x ^ (1 / 2 - ε) ≤ C * R * Q →
      R * Q ≤ x ^ (1 / 2 + 2 * sieveOmega + ε) →
      ∀ (α β : ℕ →₀ ℂ),
      (∀ n ∈ α.support,
        cM * M ≤ (n : ℝ) ∧ (n : ℝ) ≤ TM * M ∧
        ‖α n‖ ≤ C * (n.divisors.card : ℝ) ^ dα * (Real.log x) ^ Eα) →
      (∀ n ∈ β.support,
        cN * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ TN * N ∧
        ‖β n‖ ≤ C * (n.divisors.card : ℝ) ^ dβ * (Real.log x) ^ Eβ) →
      ∀ (S : Finset (ℕ × ℕ)),
      (∀ p ∈ S,
        0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) ∧
        Q ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * Q ∧
        R ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * R ∧
        Nonempty (DenseDivisibilityWitness
          ⟨max 1 (x ^ δ), show (1 : ℝ) ≤ max 1 (x ^ δ) from le_max_left _ _⟩ (j₀ - 1) p.1) ∧
        Nonempty (DenseDivisibilityWitness
          ⟨max 1 (x ^ δ), show (1 : ℝ) ≤ max 1 (x ^ δ) from le_max_left _ _⟩ 1 (p.1 * p.2)) ∧
        (∀ t ∈ p.1.primeFactors,
          Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (t : ℝ))) →
      ∀ (a b₁ b₂ : ℕ),
      (∀ p ∈ S, Nat.Coprime (a * b₁ * b₂) (p.1 * p.2)) →
      (∑ p ∈ S,
        ‖deltaZero (finiteConvolution α β) p.1 p.2 a b₁ b₂‖) ≤
          η * (M * N) * (Real.log x) ^ (-A)
:= by
  classical
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hTMpos : 0 < TM := hcM.trans_le hMT
  have hTNpos : 0 < TN := hcN.trans_le hNT
  have hεhalf : ε < 1 / 2 := by
    linarith only [hII, hω, hδ, hc₀, hε]
  have hεone : ε ≤ 1 := by linarith only [hεhalf]
  let δ₀ : ℝ := δ + 2 * ε
  have hδ₀ : 0 < δ₀ := by dsimp only [δ₀]; positivity
  obtain ⟨ψM, hψM, hsM, hMnonneg, hMmajor, hMderivatives⟩ := opening_majorant cM TM hcM hMT
  obtain ⟨ψN, hψN, hsN, hNnonneg, hNmajor, hNderivatives⟩ := opening_majorant cN TN hcN hNT
  choose CM hCM hCMbound using hMderivatives
  choose CN hCN hCNbound using hNderivatives
  let C₀ : ℝ := 4 * (C + TM + TN + 1)
  have hC₀four : 4 ≤ C₀ := by dsimp only [C₀]; nlinarith
  have hC₀ : 1 ≤ C₀ := by linarith
  have hC₀pos : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hCC₀ : C ≤ C₀ := by dsimp only [C₀]; nlinarith
  have hTN₀ : 2 * TN ≤ C₀ := by dsimp only [C₀]; nlinarith
  have hMinterval : cM / 2 ≤ 2 * TM := by linarith
  have hNinterval : cN / 2 ≤ 2 * TN := by linarith
  have hC₀two : 2 ≤ C₀ := (by norm_num : (2 : ℝ) ≤ 4).trans hC₀four
  obtain ⟨Knear, Xnear, hKnear, hXnear, hNearAt⟩ :=
    sourceLowerTypeII_uniform_band sieveOmega δ c₀ ε C₀ (cM / 2) (2 * TM)
      C₀ C₀ (CN 0) (CN 1) (CM 0)
      hω hδ hc₀ hε (by linarith only [hII, hε]) hC₀ (by positivity) hMinterval
      hC₀ hC₀ (hCN 0) (hCN 1) (hCM 0)
  obtain ⟨Ksplit, Xsplit, hKsplit, hXsplit, hSplitAt⟩ :=
    sourceLowerLow_uniform_band j₀ sieveOmega δ σ c₀ ε C₀ (cM / 2) (2 * TM)
      C₀ C₀ (CN 0) (CN 1) (CM 0)
      hω hδ hσ hε hI hcutmargin hC₀two (by positivity) hMinterval
      hC₀ hC₀ (hCN 0) (hCN 1) (hCM 0)
  let Kband : ℝ := max Knear Ksplit
  let Xband : ℝ := max Xnear Xsplit
  have hKband : 0 < Kband := hKnear.trans_le (le_max_left _ _)
  have hNearK : Knear ≤ Kband := le_max_left _ _
  have hSplitK : Ksplit ≤ Kband := le_max_right _ _
  have hψN1 : ContDiff ℝ 1 ψN := hψN.of_le (by simp)
  have hsNsym : Function.support ψN ⊆ Set.Icc (-C₀) C₀ :=
    hsN.trans (Set.Icc_subset_Icc (by linarith only [hcN, hC₀pos]) hTN₀)
  have hMbound : ∀ t : ℝ, |ψM t| ≤ CM 0 := by
    intro t
    simpa only [iteratedDeriv_zero, Real.norm_eq_abs] using hCMbound 0 t
  have hNbound : ∀ t : ℝ, |ψN t| ≤ CN 0 ∧ |deriv ψN t| ≤ CN 1 := by
    intro t
    exact ⟨by simpa only [iteratedDeriv_zero, Real.norm_eq_abs] using hCNbound 0 t,
      by simpa only [iteratedDeriv_one, Real.norm_eq_abs] using hCNbound 1 t⟩
  have hBetaAt := opening_high_beta_subpower dβ Eβ C TN ε hCpos.le hTNpos hε
  obtain ⟨Kα, Fα, hKα, hMomentAt⟩ := opening_moment dα Eα C TM hCpos.le hTMpos
  let D : ℝ := 2 * A + |Fα| + 2
  have hD : 0 < D := by dsimp only [D]; positivity
  let k : ℕ := Nat.ceil ((1 + ((2 * dβ + 5 : ℕ) : ℝ) * 2 + 2) / ε)
  let Ltail : ℝ := max (CM 0) (CM (k + 2))
  have hLtail : 0 ≤ Ltail := (hCM 0).trans (le_max_left _ _)
  have hTailAt := (opening_padded_truncation dβ Eβ 2 C ε 1
    (by norm_num) hCpos.le hε (by norm_num)).2
      (cM / 2) (2 * TM) Ltail 0 (by positivity) hMinterval hLtail
  let Lzero : ℝ := max (CM 0) (max (CM 1) (CM 2))
  have hLzero : 0 ≤ Lzero := (hCM 0).trans (le_max_left _ _)
  have hZeroAt := opening_zero_mode dβ Eβ C TN (2 * TM) Lzero ε D
    hCpos hTNpos (by positivity) hLzero hε ψM (hψM.of_le (by simp))
    (hsM.trans (Set.Icc_subset_Icc_left (by linarith))) (by
      intro t
      refine ⟨(by simpa only [iteratedDeriv_zero, Real.norm_eq_abs] using
        (hCMbound 0 t).trans (le_max_left _ _)), ?_, ?_⟩
      · simpa only [iteratedDeriv_one, Real.norm_eq_abs] using
          (hCMbound 1 t).trans ((le_max_left _ _).trans (le_max_right _ _))
      · simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero,
          Real.norm_eq_abs] using
          (hCMbound 2 t).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hDiagonalAt := opening_lower_diagonal dβ sieveOmega δ₀ ε C₀
    (2 * TM) C (CM 0) Eβ 0 D hω hδ₀ hε hC₀ (by positivity) hCpos.le (hCM 0) hD.le
  let Bcount : ℝ := 2 + 4 / Real.log 2
  have hBcount : 0 < Bcount := by
    dsimp only [Bcount]
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  let Koff : ℝ := 36 * Kband * Bcount ^ 2 * (2 * TN)
  have hKoff : 0 < Koff := by dsimp only [Koff]; positivity
  have hLogAbsorb (K E ρ : ℝ) (hρ : 0 < ρ) :
      ∀ᶠ x : ℝ in Filter.atTop, K * (Real.log x) ^ E ≤ x ^ ρ := by
    clear * - hρ
    filter_upwards [((isLittleO_log_rpow_rpow_atTop E hρ).const_mul_left K).eventuallyLE,
      Filter.eventually_ge_atTop (0 : ℝ)] with x hx hx0
    exact (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 ρ)] using hx)
  have hmain : ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (M N R Q γ : ℝ), 0 < M → 0 < N → 0 < R → 0 < Q →
      x / C ≤ M * N → M * N ≤ C * x → N = x ^ γ →
      1 / 2 - σ ≤ γ →
      γ ≤ 1 / 2 →
      x ^ (-δ - 6 * ε) * N ≤ R → R ≤ x ^ (-4 * ε) * N →
      x ^ (1 / 2 - ε) ≤ C * R * Q → R * Q ≤ x ^ (1 / 2 + 2 * sieveOmega + ε) →
      ∀ (α β : ℕ →₀ ℂ),
      (∀ n ∈ α.support, cM * M ≤ (n : ℝ) ∧ (n : ℝ) ≤ TM * M ∧
        ‖α n‖ ≤ C * (n.divisors.card : ℝ) ^ dα * (Real.log x) ^ Eα) →
      (∀ n ∈ β.support, cN * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ TN * N ∧
        ‖β n‖ ≤ C * (n.divisors.card : ℝ) ^ dβ * (Real.log x) ^ Eβ) →
      ∀ (S : Finset (ℕ × ℕ)),
      (∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) ∧
        Q ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * Q ∧
        R ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * R ∧
        Nonempty (DenseDivisibilityWitness
          ⟨max 1 (x ^ δ), show (1 : ℝ) ≤ max 1 (x ^ δ) from le_max_left _ _⟩ (j₀ - 1) p.1) ∧
        Nonempty (DenseDivisibilityWitness
          ⟨max 1 (x ^ δ), show (1 : ℝ) ≤ max 1 (x ^ δ) from le_max_left _ _⟩ 1 (p.1 * p.2)) ∧
        (∀ t ∈ p.1.primeFactors,
          Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (t : ℝ))) →
      ∀ (a b₁ b₂ : ℕ), (∀ p ∈ S, Nat.Coprime (a * b₁ * b₂) (p.1 * p.2)) →
      (∑ p ∈ S, ‖deltaZero (finiteConvolution α β) p.1 p.2 a b₁ b₂‖) ≤
        η * (M * N) * (Real.log x) ^ (-A) := by
    filter_upwards [opening_lower_scale_resources C₀ sieveOmega δ₀ ε c₀ hC₀ hω hδ₀ hε hεhalf
      (by linarith only [hcutmargin, hε]),
      hMomentAt, hBetaAt, hZeroAt, hDiagonalAt, hTailAt,
      hLogAbsorb Koff (4 + D) (ε / 4) (by positivity),
      hLogAbsorb 1 D 1 zero_lt_one,
      Filter.eventually_ge_atTop Xband,
      Filter.eventually_ge_atTop (max (C₀ ^ 2) (max (2 * TN)
        (Real.exp (max 1 (26 * Kα / η ^ 2)))))]
      with x hscales hmomentAt hbetaAt hzeroAt hdiagonalAt htailAt hoffAbsorb
        htailAbsorb hxband hxlarge
    obtain ⟨hxexp, hxtwo, htarget, hscaleAt⟩ := hscales
    have hx1 : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hxtwo
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxexp
    have hlog0 : 0 < Real.log x := zero_lt_one.trans_le hlog1
    have hC₀square : C₀ ^ 2 ≤ x := (le_max_left _ _).trans hxlarge
    have hTNx : 2 * TN ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hxlarge)
    intro M N R Q γ hM hN hR hQ hMNlo hMNhi hNγ hγlo hγhi hNR hRhi hRQlo hRQhi
      α β hα hβ S hS a b₁ b₂ hprim
    have hMNlo₀ : x / C₀ ≤ M * N :=
      (div_le_div_of_nonneg_left hx0.le hCpos hCC₀).trans hMNlo
    have hMNhi₀ : M * N ≤ C₀ * x := hMNhi.trans
      (mul_le_mul_of_nonneg_right hCC₀ hx0.le)
    have hNR₀ : N ≤ C₀ * x ^ (δ₀ + 4 * ε) * R := by
      have hmul := mul_le_mul_of_nonneg_left hNR
        (Real.rpow_nonneg hx0.le (δ + 6 * ε))
      have hcancel : x ^ (δ + 6 * ε) * (x ^ (-δ - 6 * ε) * N) = N := by
        rw [← mul_assoc, ← Real.rpow_add hx0]
        simp only [show δ + 6 * ε + (-δ - 6 * ε) = 0 by ring, Real.rpow_zero, one_mul]
      rw [hcancel] at hmul
      calc
        N ≤ x ^ (δ + 6 * ε) * R := hmul
        _ ≤ C₀ * (x ^ (δ + 6 * ε) * R) :=
          le_mul_of_one_le_left (by positivity) hC₀
        _ = C₀ * x ^ (δ₀ + 4 * ε) * R := by
          dsimp only [δ₀]
          rw [show δ + 2 * ε + 4 * ε = δ + 6 * ε by ring]
          ring
    have hRhi₀ : R ≤ C₀ * x ^ (-2 * ε) * N := hRhi.trans (by
      calc
        x ^ (-4 * ε) * N ≤ x ^ (-2 * ε) * N := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) hN.le
        _ ≤ C₀ * (x ^ (-2 * ε) * N) := le_mul_of_one_le_left (by positivity) hC₀
        _ = _ := by ring)
    have hRQlo₀ : x ^ (1 / 2 - ε) ≤ C₀ * R * Q := hRQlo.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC₀ hR.le) hQ.le)
    have hRQhi₀ : R * Q ≤ C₀ * x ^ (1 / 2 + 2 * sieveOmega + ε) := hRQhi.trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hx0.le _) hC₀)
    have hγresource : 1 / 4 + 2 * sieveOmega + δ₀ + 5 * ε ≤ γ := by
      dsimp only [δ₀]
      rcases hI with ⟨_, hI'⟩ | ⟨_, hI'⟩ <;>
        linarith only [hI', hγlo, hω, hδ, hε]
    have hγdiagonal : 4 * sieveOmega + δ₀ + 6 * ε ≤ γ := by
      dsimp only [δ₀]
      rcases hI with ⟨_, hI'⟩ | ⟨_, hI'⟩ <;>
        linarith only [hI', hγlo, hω, hδ, hε]
    obtain ⟨hNone, hNx, hMone, hMx, hRx, hQx, hMshort⟩ :=
      hscaleAt M N R Q γ hM hN hR hQ hMNlo₀ hMNhi₀ hNγ
        hγresource hγhi hNR₀ hRhi₀ hRQhi₀
    have hSsimple : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) := by
      intro p hp
      exact ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2.1⟩
    have hScoprime : ∀ p ∈ S, Nat.Coprime p.1 p.2 :=
      fun p hp => Nat.coprime_of_squarefree_mul (hSsimple p hp).2.2
    have hβpos (n : ℕ) (hn : n ∈ β.support) : 0 < n := by
      exact_mod_cast (mul_pos hcN hN).trans_le (hβ n hn).1
    have hαpos (n : ℕ) (hn : n ∈ α.support) : 0 < n := by
      exact_mod_cast (mul_pos hcM hM).trans_le (hα n hn).1
    let NI : ℕ := ⌊TN * N⌋₊
    have hβsupport : β.support ⊆ Finset.Icc 1 NI := fun n hn =>
      Finset.mem_Icc.mpr ⟨hβpos n hn, Nat.le_floor (hβ n hn).2.1⟩
    have hNI : (NI : ℝ) ≤ TN * N := Nat.floor_le (by positivity)
    have hNIx : (NI : ℝ) ≤ x ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      calc
        (NI : ℝ) ≤ TN * N := hNI
        _ ≤ x * x := mul_le_mul (by linarith only [hTNx, hTNpos]) hNx hN.le hx0.le
        _ = x ^ 2 := (pow_two x).symm
    have hNIscale : (NI : ℝ) ≤ C₀ * N := hNI.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hTN₀, hTNpos]) hN.le)
    let sm : Finset ℕ := Finset.Icc 1 ⌊(2 * TM) * M⌋₊
    let w : ℕ → ℝ := fun n => ψM ((n : ℝ) / M)
    have hsm : α.support ⊆ sm := by
      intro n hn
      refine Finset.mem_Icc.mpr ⟨hαpos n hn, Nat.le_floor ?_⟩
      exact (hα n hn).2.1.trans (by nlinarith only [hTMpos, hM])
    have hw0 : ∀ n ∈ sm, 0 ≤ w n := fun n _ => hMnonneg _
    have hw1 : ∀ n ∈ α.support, 1 ≤ w n := by
      intro n hn
      exact hMmajor _ ⟨(le_div_iff₀ hM).mpr (hα n hn).1,
        (div_le_iff₀ hM).mpr (hα n hn).2.1⟩
    have hψNmajor : ∀ n ∈ β.support, 1 ≤ ψN ((n : ℝ) / N) := by
      intro n hn
      exact hNmajor _ ⟨(le_div_iff₀ hN).mpr (hβ n hn).1,
        (div_le_iff₀ hN).mpr (hβ n hn).2.1⟩
    have hαmoment := hmomentAt M hM hMx α (fun n hn =>
      ⟨hαpos n hn, (hα n hn).2.1, (hα n hn).2.2⟩)
    let H : ℕ → ℝ := fun g => x ^ ε * R * Q ^ 2 / ((g : ℝ) * M)
    let X : ℕ → ℝ := fun g => x ^ (-5 * ε) * Q / H g
    let Y : Set.Ici (1 : ℝ) :=
      ⟨max 1 (x ^ δ), show (1 : ℝ) ≤ max 1 (x ^ δ) from le_max_left _ _⟩
    obtain ⟨u₀, hu₀⟩ := opening_coherent_dense_selector Y Q hQ X
    let u : ℕ → ℕ → ℕ := fun g q =>
      if j₀ = 2 ∧ γ ≤ 1 / 2 - 2 * sieveOmega - c₀ ∧ 1 ≤ H g then u₀ g (g * q) else 1
    let shells : ℕ → ℕ := fun g => if H g < 1 then 0 else Nat.log 2 ⌊H g⌋₊ + 1
    let J : ℕ → Finset ℤ := fun g =>
      (Finset.Ioo (-((2 : ℤ) ^ shells g)) ((2 : ℤ) ^ shells g)).erase 0
    have hXwindow (g : ℕ) (hg : 0 < g)
        (hcut : γ ≤ 1 / 2 - 2 * sieveOmega - c₀) (hH : 1 ≤ H g) :
        1 ≤ X g ∧ X g ≤ Q := by
      have hlower := opening_lower_selector_target_nat C₀ x M N R Q sieveOmega ε c₀ γ g
        hC₀ (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hxtwo)
        hM hN hR hQ hg hε.le hMNlo₀ hNγ hRQhi₀ hcut
      exact opening_selector_target_window C₀ x ε Q (H g) (c₀ - 7 * ε) 1
        hC₀ hx1 hε.le hQ hH (by norm_num) htarget (by
          simpa only [Nat.cast_one, H, one_mul] using hlower)
    have hu : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.2 = p₂.2 →
        let g := Nat.gcd p₁.1 p₂.1
        0 < u g (p₁.1 / g) ∧ u g (p₁.1 / g) ∣ p₁.1 / g := by
      intro p₁ hp₁ p₂ hp₂ _ g
      have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (hSsimple p₁ hp₁).1
      have hgq : g ∣ p₁.1 := Nat.gcd_dvd_left _ _
      by_cases huse : j₀ = 2 ∧ γ ≤ 1 / 2 - 2 * sieveOmega - c₀ ∧ 1 ≤ H g
      · have hrec : g * (p₁.1 / g) = p₁.1 := Nat.mul_div_cancel' hgq
        have hw := hXwindow g hg huse.2.1 huse.2.2
        obtain ⟨_, _, _, hlo, hhi, _, _, hdense, _, _⟩ := hS p₁ hp₁
        have hdense' : Nonempty (DenseDivisibilityWitness Y 1 p₁.1) := by
          simpa only [huse.1, Nat.reduceSub] using hdense
        have hs := hu₀ g p₁.1 hg hgq hlo hhi hdense' hw.1 hw.2
        simpa only [u, ite_eq_left huse, hrec] using ⟨hs.1, hs.2.2.1⟩
      · simp only [u, ite_eq_right huse, zero_lt_one, one_dvd, and_self]
    let Ω : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
      (S ×ˢ S).filter (fun p => p.1.2 = p.2.2)
    let G : Finset ℕ := Ω.image (fun p => Nat.gcd p.1.1 p.2.1)
    let 𝒜 : ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun g =>
      (Ω.filter (fun p => Nat.gcd p.1.1 p.2.1 = g)).image (fun p =>
        (p.1.2, u g (p.1.1 / g), (p.1.1 / g) / u g (p.1.1 / g), p.2.1 / g))
    let γβ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
    let L : ℕ → Finset ℤ := fun r =>
      ((γβ.support ×ˢ γβ.support).filter
        (fun p => p.1 ≠ p.2 ∧ Int.ModEq (r : ℤ) p.1 p.2)).image
          (fun p => (p.2 - p.1) / (r : ℤ))
    let LI : ℕ := ⌊(2 * TN) * N / R⌋₊
    let Lall : Finset ℤ := (Finset.Icc (-(LI : ℤ)) (LI : ℤ)).erase 0
    let bins : ℕ → Finset ℕ := fun g => (𝒜 g).image (fun t => Nat.log 2 t.2.1)
    let block : ℕ → ℤ → ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun g ℓ i =>
      (𝒜 g).filter (fun t => ℓ ∈ L t.1 ∧ Nat.log 2 t.2.1 = i)
    have hfactor := mixedFourier_offDiagonal_gcd_shift_factorization
      sm w S β (fun _ => 0) a b₁ b₂ J u hSsimple hprim hu
    have hGdata (g : ℕ) (hg : g ∈ G) :
        0 < g ∧ Squarefree g ∧ (g : ℝ) ≤ 2 * Q ∧
        Nat.Coprime (a * b₁ * b₂) g ∧
        ∀ p ∈ g.primeFactors,
          Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (p : ℝ) := by
      obtain ⟨p, hpΩ, hpg⟩ := Finset.mem_image.mp hg
      obtain ⟨hp₁, _⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hpΩ).1
      obtain ⟨hq, _, hsf, _, hqhi, _, _, _, _, hrough⟩ := hS p.1 hp₁
      have hgdvd : g ∣ p.1.1 := by
        rw [← hpg]
        exact Nat.gcd_dvd_left _ _
      have hgpos : 0 < g := by
        rw [← hpg]
        exact Nat.gcd_pos_of_pos_left _ hq
      have hgle : (g : ℝ) ≤ (p.1.1 : ℝ) := by
        exact_mod_cast Nat.le_of_dvd hq hgdvd
      refine ⟨hgpos, hsf.of_mul_left.squarefree_of_dvd hgdvd, hgle.trans hqhi,
        (hprim p.1 hp₁).of_dvd_right (dvd_mul_of_dvd_left hgdvd p.1.2), ?_⟩
      intro t ht
      exact hrough t (Nat.primeFactors_mono hgdvd hq.ne' ht)
    have hLall : ∀ r ∈ S.image Prod.snd, L r ⊆ Lall := by
      intro r hr ℓ hℓ
      have hℓne : ℓ ≠ 0 := (hfactor.2.1 r hr ℓ hℓ).1
      have hsupport0 : β.support ⊆ Finset.Icc 0 (0 + NI) := by
        intro n hn
        exact Finset.mem_Icc.mpr
          ⟨Nat.zero_le n, by simpa only [zero_add] using (Finset.mem_Icc.mp (hβsupport hn)).2⟩
      have hnat : ℓ.natAbs * r ≤ NI := hfactor.2.2.1 0 NI hsupport0 r hr ℓ hℓ
      have hRr : R ≤ (r : ℝ) := by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨_, _, _, _, _, hrlow, _, _, _, _⟩ := hS p hp
        exact hrlow
      have hreal : (ℓ.natAbs : ℝ) * (r : ℝ) ≤ (NI : ℝ) := by exact_mod_cast hnat
      have hratio : (ℓ.natAbs : ℝ) ≤ (2 * TN) * N / R := by
        apply (le_div_iff₀ hR).2
        calc
          (ℓ.natAbs : ℝ) * R ≤ (ℓ.natAbs : ℝ) * (r : ℝ) :=
            mul_le_mul_of_nonneg_left hRr (Nat.cast_nonneg _)
          _ ≤ (NI : ℝ) := hreal
          _ ≤ TN * N := hNI
          _ ≤ (2 * TN) * N :=
            mul_le_mul_of_nonneg_right (by linarith only [hTNpos]) hN.le
      have hℓLI : ℓ.natAbs ≤ LI := Nat.le_floor hratio
      have hℓabs : |ℓ| ≤ (LI : ℤ) := by
        have hh : (ℓ.natAbs : ℤ) ≤ (LI : ℤ) := by exact_mod_cast hℓLI
        simpa only [Int.natCast_natAbs] using hh
      exact Finset.mem_erase.mpr ⟨hℓne, Finset.mem_Icc.mpr (abs_le.mp hℓabs)⟩
    have hSelected (g : ℕ) (hg : g ∈ G) (hj₂ : j₀ = 2)
        (hcut : γ ≤ 1 / 2 - 2 * sieveOmega - c₀) (hH : 1 ≤ H g)
        (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ 𝒜 g) :
        X g / ((g : ℝ) * x ^ δ) ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ X g := by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
      have hpg := (Finset.mem_filter.mp hp).2
      have hpΩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      obtain ⟨hp₁, _⟩ := Finset.mem_product.mp hpΩ.1
      have hgpos := (hGdata g hg).1
      have hgq : g ∣ p.1.1 := by rw [← hpg]; exact Nat.gcd_dvd_left _ _
      have hrec' : g * (p.1.1 / g) = p.1.1 := Nat.mul_div_cancel' hgq
      obtain ⟨_, _, _, hqlo, hqhi, _, _, hdense, _, _⟩ := hS p.1 hp₁
      have hwindow := hXwindow g hgpos hcut hH
      have hdense' : Nonempty (DenseDivisibilityWitness Y 1 p.1.1) := by
        simpa only [hj₂, Nat.reduceSub] using hdense
      have hchoice := hu₀ g p.1.1 hgpos hgq hqlo hqhi hdense' hwindow.1 hwindow.2
      have hY : (Y : ℝ) = x ^ δ := max_eq_right (Real.one_le_rpow hx1 hδ.le)
      simpa only [u, ite_eq_left (And.intro hj₂ (And.intro hcut hH)), hrec', hY] using
        And.intro hchoice.2.2.2.2.1 hchoice.2.2.2.2.2.1
    have hBins (g : ℕ) (hg : g ∈ G) :
        ((bins g).card : ℝ) ≤ Bcount * Real.log x := by
      have hgpos := (hGdata g hg).1
      have hQsquare : 2 * Q ≤ x ^ 2 :=
        (opening_frequency_cutoff_power_bounds x ε M R Q g hxtwo hεone hMone
          hR.le hQ.le hRx hQx hgpos).2
      have hsubset : bins g ⊆ Finset.range (⌊2 * Real.log x / Real.log 2⌋₊ + 1) := by
        intro i hi
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨_, huPos, _, _, htS, _, _, _, _, _⟩ := (hfactor.1 g hg).2 t ht
        have hqPos : 0 < g * t.2.1 * t.2.2.1 := (hSsimple _ htS).1
        have huDvd : t.2.1 ∣ g * t.2.1 * t.2.2.1 :=
          dvd_mul_of_dvd_left (dvd_mul_left t.2.1 g) t.2.2.1
        have huUpper : (t.2.1 : ℝ) ≤ x ^ 2 := by
          calc
            (t.2.1 : ℝ) ≤ ((g * t.2.1 * t.2.2.1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_of_dvd hqPos huDvd
            _ ≤ 2 * Q := by
              obtain ⟨_, _, _, _, hqhi, _, _, _, _, _⟩ := hS _ htS
              exact hqhi
            _ ≤ x ^ 2 := hQsquare
        simpa only [Nat.log2_eq_log_two] using
          (opening_selected_dyadic_log_budget x hx1 t.2.1 huPos huUpper).1
      have hcard : ((bins g).card : ℝ) ≤
          ((Finset.range (⌊2 * Real.log x / Real.log 2⌋₊ + 1)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsubset
      have hbudget := (opening_selected_dyadic_log_budget x hx1 1 (by decide)
        (by simpa only [Nat.cast_one] using
          (show (1 : ℝ) ≤ x ^ 2 from by nlinarith only [hxtwo]))).2
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hnonneg : 0 ≤ (2 / Real.log 2) * Real.log x := by positivity
      calc
        ((bins g).card : ℝ) ≤ 2 * Real.log x / Real.log 2 + 1 := hcard.trans hbudget
        _ = (2 / Real.log 2) * Real.log x + 1 := by ring
        _ ≤ (2 / Real.log 2) * Real.log x + Real.log x := add_le_add_right hlog1 _
        _ ≤ 2 * ((2 / Real.log 2) * Real.log x + Real.log x) := by
          linarith only [hnonneg, hlog0.le]
        _ = Bcount * Real.log x := by dsimp only [Bcount]; ring
    have hShells (g : ℕ) (hg : g ∈ G) : (shells g : ℝ) ≤ Bcount * Real.log x := by
      have hupper := (opening_frequency_cutoff_power_bounds x ε M R Q g
        hxtwo hεone hMone hR.le hQ.le
        hRx hQx (hGdata g hg).1).1
      have hupperReal : H g ≤ x ^ (4 : ℝ) := by
        simpa only [H, Real.rpow_ofNat] using hupper
      simpa only [shells, Bcount] using opening_padded_count x (H g) hxexp hupperReal
    let Ebase : ℝ := M * N ^ 2 / R * (Real.log x) ^ (-D)
    have hEbase : 0 ≤ Ebase := by dsimp only [Ebase]; positivity
    have hSwitch (q : ℕ) (hq : Nat.Coprime (a * b₁ * b₂) q)
        (b : ℕ) (hb : b ∈ ({b₁, b₂} : Finset ℕ))
        (b' : ℕ) (hb' : b' ∈ ({b₁, b₂} : Finset ℕ)) :
        Nat.Coprime (a * b * b') q := by
      have ha : Nat.Coprime a q := hq.coprime_mul_right.coprime_mul_right
      have h₁ : Nat.Coprime b₁ q := hq.coprime_mul_right.coprime_mul_left
      have h₂ : Nat.Coprime b₂ q := hq.coprime_mul_left
      have hside (z : ℕ) (hz : z ∈ ({b₁, b₂} : Finset ℕ)) : Nat.Coprime z q := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact h₁
        · exact h₂
      exact (ha.mul_left (hside b hb)).mul_left (hside b' hb')
    have hOffDiagonalBound (c : ℕ × ℕ → ℂ)
        (hc : ∀ p ∈ S, ‖c p‖ ≤ 1)
        (b : ℕ) (hb : b ∈ ({b₁, b₂} : Finset ℕ))
        (b' : ℕ) (hb' : b' ∈ ({b₁, b₂} : Finset ℕ)) :
        ‖∑ r ∈ S.image Prod.snd,
          ∑ p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ p₂ ∈ S.filter (fun p => p.2 = r),
              c p₁ * star (c p₂) *
                ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                  if n₁ = n₂ then 0 else
                    β n₁ * star (β n₂) *
                      ∑ h ∈ J (Nat.gcd p₁.1 p₂.1),
                        mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a b b' n₁ n₂
                          ((h : ZMod (r * Nat.lcm p₁.1 p₂.1)).val)‖ ≤ Ebase := by
      clear htailAt hzeroAt hdiagonalAt hαmoment
      have hprimSides : ∀ p ∈ S, Nat.Coprime (a * b * b') (p.1 * p.2) :=
        fun p hp => hSwitch _ (hprim p hp) b hb b' hb'
      let F : ℕ → ℤ → Finset (ℕ × ℕ × ℕ × ℕ) → Finset ℤ → ℂ :=
        fun g ℓ B J' =>
          ∑ t ∈ B,
            c (g * t.2.1 * t.2.2.1, t.1) * star (c (g * t.2.2.2, t.1)) *
              ((M : ℂ) / ((t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2 : ℕ) : ℂ)) *
                ∑ n ∈ γβ.support.filter (fun n =>
                  Int.gcd n ((t.1 * g * t.2.1 * t.2.2.1 : ℕ) : ℤ) = 1 ∧
                  Int.gcd (n + ℓ * (t.1 : ℤ)) ((g * t.2.2.2 : ℕ) : ℤ) = 1),
                  γβ n * star (γβ (n + ℓ * (t.1 : ℤ))) *
                    (sourceCompatibility t.1 g b b' ℓ n : ℂ) *
                      ∑ h ∈ J', sourcePhi ψM M
                        (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2) h *
                          sourceTheta t.1 g t.2.1 t.2.2.1 t.2.2.2 a b b' ℓ n h
      let Jpos : ℕ → Finset ℤ := fun j =>
        Finset.Ico ((2 : ℤ) ^ j) ((2 : ℤ) ^ (j + 1))
      let Jneg : ℕ → Finset ℤ := fun j =>
        Finset.Ioc (-((2 : ℤ) ^ (j + 1))) (-((2 : ℤ) ^ j))
      let Fband : ℕ → ℤ → ℕ → ℕ → Bool → ℂ := fun g ℓ i j side =>
        F g ℓ (block g ℓ i) (if side then Jneg j else Jpos j)
      have hPoint : ∀ g ∈ G, ∀ ℓ ∈ (Finset.Icc (-(LI : ℤ)) (LI : ℤ)).erase 0,
          ∀ i ∈ bins g, ∀ j ∈ Finset.range (shells g), ∀ side : Bool,
            ‖Fband g ℓ i j side‖ ≤
              Kband * M * N * (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ) *
                x ^ (-ε / 4) := by
        intro g hg ℓ _hℓ i _hi j hj side
        have hgpos : 0 < g := (hGdata g hg).1
        by_cases hempty : block g ℓ i = ∅
        · simp only [Fband, F, hempty, Finset.sum_empty, norm_zero]
          positivity
        have hHone : 1 ≤ H g := by
          by_contra hbad
          have hsmallH : H g < 1 := lt_of_not_ge hbad
          simp [shells, hsmallH] at hj
        have hBlockGpos : 0 < (g : ℝ) := by exact_mod_cast hgpos
        have hBlockHpos : 0 < H g := zero_lt_one.trans_le hHone
        have hBlockTwo : (2 : ℝ) ≤ C₀ := (by norm_num : (2 : ℝ) ≤ 4).trans hC₀four
        have hPhase : ∀ t ∈ block g ℓ i,
            ‖c (g * t.2.1 * t.2.2.1, t.1)‖ ≤ 1 ∧
            ‖c (g * t.2.2.2, t.1)‖ ≤ 1 := by
          intro t ht
          obtain ⟨_, _, _, _, hp₁, hp₂, _, _, _, _⟩ :=
            (hfactor.1 g hg).2 t (Finset.mem_filter.mp ht).1
          exact ⟨hc _ hp₁, hc _ hp₂⟩
        have hPrimitive : ∀ t ∈ block g ℓ i, Nat.Coprime a t.1 := by
          intro t ht
          obtain ⟨_, _, _, _, hp₁, _, _, _, _, _⟩ :=
            (hfactor.1 g hg).2 t (Finset.mem_filter.mp ht).1
          have hp := hprimSides _ hp₁
          exact hp.coprime_mul_right.coprime_mul_right.of_dvd_right (dvd_mul_left _ _)
        have hbg : Nat.Coprime b g :=
          (hSwitch _ (hGdata g hg).2.2.2.1 b hb b' hb').coprime_mul_right.coprime_mul_left
        have hβCarrier : β.support ⊆ Finset.Icc 1 ⌊C₀ * N⌋₊ := by
          intro n hn
          refine Finset.mem_Icc.mpr ⟨hβpos n hn, Nat.le_floor ?_⟩
          exact (hβ n hn).2.1.trans (mul_le_mul_of_nonneg_right
            (by linarith only [hTN₀, hTNpos]) hN.le)
        have hβBound : ∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ε / 100) := by
          intro n hn
          exact (hβ n hn).2.2.trans (hbetaAt n (hβpos n hn)
            ((hβ n hn).2.1.trans (mul_le_mul_of_nonneg_left hNx hTNpos.le)))
        have hβMajor : ∀ n ∈ β.support, 1 ≤ ψN (((n : ℝ) - 0) / N) := by
          intro n hn
          simpa only [sub_zero] using hψNmajor n hn
        have hjShell : j ∈ Finset.range (Nat.log 2 ⌊H g⌋₊ + 1) := by
          simpa only [shells, ite_eq_right (not_lt_of_ge hHone)] using hj
        have hShellWindow : 1 ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ H g :=
          (padded_dyadic_cutoff_bounds (H g) hHone).2.2.2.2.2.2 j hjShell
        have hShellUpper : (2 : ℝ) ^ (j + 1) ≤ 2 * H g := by
          calc
            (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ, mul_comm]
            _ ≤ 2 * H g := mul_le_mul_of_nonneg_left hShellWindow.2 zero_le_two
        have hJband : ∀ h ∈ (if side then Jneg j else Jpos j),
            h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H g := by
          intro h hh
          cases side with
          | false =>
            change h ∈ Finset.Ico ((2 : ℤ) ^ j) ((2 : ℤ) ^ (j + 1)) at hh
            have hmem := Finset.mem_Ico.mp hh
            have hpos : 0 < h := (pow_pos (by norm_num : (0 : ℤ) < 2) j).trans_le hmem.1
            refine ⟨ne_of_gt hpos, ?_⟩
            have hreal : (h : ℝ) < (2 : ℝ) ^ (j + 1) := by exact_mod_cast hmem.2
            have hrealpos : 0 ≤ (h : ℝ) := by exact_mod_cast hpos.le
            rw [abs_of_nonneg hrealpos]
            exact hreal.le.trans hShellUpper
          | true =>
            change h ∈ Finset.Ioc (-((2 : ℤ) ^ (j + 1))) (-((2 : ℤ) ^ j)) at hh
            have hmem := Finset.mem_Ioc.mp hh
            have hneg : h < 0 := hmem.2.trans_lt
              (neg_lt_zero.mpr (pow_pos (by norm_num : (0 : ℤ) < 2) j))
            refine ⟨ne_of_lt hneg, ?_⟩
            have hreal : -((2 : ℝ) ^ (j + 1)) < (h : ℝ) := by exact_mod_cast hmem.1
            have hrealneg : (h : ℝ) ≤ 0 := by exact_mod_cast hneg.le
            rw [abs_of_nonpos hrealneg]
            exact (show -(h : ℝ) ≤ (2 : ℝ) ^ (j + 1) by linarith only [hreal]).trans
              hShellUpper
        have hKbound (K : ℝ) (hK : K ≤ Kband) :
            K * M * N * (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ) * x ^ (-ε / 4) ≤
              Kband * M * N * (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ) * x ^ (-ε / 4) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hM.le) hN.le)
                (Nat.cast_nonneg _)) hBlockGpos.le)
            (Real.rpow_nonneg hx0.le _)
        by_cases hcut : γ ≤ 1 / 2 - 2 * sieveOmega - c₀
        · let U : ℝ := (2 : ℝ) ^ i
          let V : ℝ := Q / ((g : ℝ) * U)
          have hU : 0 < U := by dsimp only [U]; positivity
          have hV : 0 < V := by dsimp only [V]; positivity
          have hFamily : ∀ t ∈ block g ℓ i,
              0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
              Squarefree (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2) ∧
              R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
              Q ≤ ((g * t.2.1 * t.2.2.1 : ℕ) : ℝ) ∧
              ((g * t.2.1 * t.2.2.1 : ℕ) : ℝ) ≤ 2 * Q ∧
              Q ≤ ((g * t.2.2.2 : ℕ) : ℝ) ∧
              ((g * t.2.2.2 : ℕ) : ℝ) ≤ 2 * Q := by
            intro t ht
            have htA : t ∈ 𝒜 g := (Finset.mem_filter.mp ht).1
            obtain ⟨hrt, htu, htv, htq, htS₁, htS₂, _, _, hsf, _⟩ :=
              (hfactor.1 g hg).2 t htA
            obtain ⟨_, _, _, hq₁lo, hq₁hi, hrlo, hrhi, _, _, _⟩ := hS _ htS₁
            obtain ⟨_, _, _, hq₂lo, hq₂hi, _, _, _, _, _⟩ := hS _ htS₂
            exact ⟨hrt, htu, htv, htq, hsf, hrlo, hrhi, hq₁lo, hq₁hi, hq₂lo, hq₂hi⟩
          have hUnit (hj₁ : j₀ = 1) (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ block g ℓ i) :
              t.2.1 = 1 := by
            have htA : t ∈ 𝒜 g := (Finset.mem_filter.mp ht).1
            obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp htA
            have huse : ¬ (j₀ = 2 ∧ γ ≤ 1 / 2 - 2 * sieveOmega - c₀ ∧ 1 ≤ H g) := by
              intro h
              omega
            simp only [u, ite_eq_right huse]
          have hGeometry (hj₂ : j₀ = 2) :
              U * V ≤ C₀ * Q / (g : ℝ) ∧
              x ^ (5 * ε) * H g / (g : ℝ) ≤ C₀ * V ∧
              V ≤ C₀ * x ^ (δ + 5 * ε) * H g ∧
              ∀ t ∈ block g ℓ i, (t.2.1 : ℝ) ≤ C₀ * U ∧
                (t.2.2.1 : ℝ) ≤ C₀ * V := by
            have hTupleGeometry (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ block g ℓ i) :
                0 < U ∧ 0 < V ∧ U * V = Q / (g : ℝ) ∧
                U ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ 2 * U ∧
                V / 2 ≤ (t.2.2.1 : ℝ) ∧ (t.2.2.1 : ℝ) ≤ 2 * V ∧
                x ^ (-δ - 5 * ε) * Q / ((g : ℝ) * H g) ≤ 2 * U ∧
                U ≤ x ^ (-5 * ε) * Q / H g ∧
                x ^ (5 * ε) * H g / (g : ℝ) ≤ V ∧
                V ≤ 2 * x ^ (δ + 5 * ε) * H g := by
              have htA : t ∈ 𝒜 g := (Finset.mem_filter.mp ht).1
              have htbin : Nat.log 2 t.2.1 = i := (Finset.mem_filter.mp ht).2.2
              obtain ⟨_, htu, _, _, htS, _, _, _, _, _⟩ := (hfactor.1 g hg).2 t htA
              have huLo : U ≤ (t.2.1 : ℝ) := by
                have hn : 2 ^ i ≤ t.2.1 := by
                  simpa only [htbin] using Nat.pow_log_le_self 2 htu.ne'
                dsimp only [U]
                exact_mod_cast hn
              have huHi : (t.2.1 : ℝ) < 2 * U := by
                have hn : t.2.1 < 2 ^ (i + 1) := by
                  simpa only [htbin] using
                    Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) t.2.1
                have hr : (t.2.1 : ℝ) < (2 : ℝ) ^ (i + 1) := by exact_mod_cast hn
                simpa only [U, pow_succ, mul_comm] using hr
              obtain ⟨_, _, _, hqLo, hqHi, _, _, _, _, _⟩ := hS _ htS
              have hselection := hSelected g hg hj₂ hcut hHone t htA
              exact opening_one_bin_geometry x δ ε Q (H g) U g t.2.1 t.2.2.1
                hx1 hQ hBlockHpos hU hgpos huLo huHi.le
                (by simpa only [Nat.cast_mul] using hqLo)
                (by simpa only [Nat.cast_mul] using hqHi) hselection.1 hselection.2
            obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
            obtain ⟨_, _, hUV, _, _, _, _, _, _, hVloOne, hVhiTwo⟩ :=
              hTupleGeometry t₀ ht₀
            refine ⟨?_, hVloOne.trans (le_mul_of_one_le_left hV.le hC₀), ?_, ?_⟩
            · rw [hUV]
              exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hQ.le hC₀)
                hBlockGpos.le
            · exact hVhiTwo.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hBlockTwo (Real.rpow_nonneg hx0.le _))
                hBlockHpos.le)
            · intro t ht
              obtain ⟨_, _, _, _, huHi, _, hvHi, _, _, _, _⟩ := hTupleGeometry t ht
              exact ⟨huHi.trans (mul_le_mul_of_nonneg_right hBlockTwo hU.le),
                hvHi.trans (mul_le_mul_of_nonneg_right hBlockTwo hV.le)⟩
          have hDense : ∀ t ∈ block g ℓ i,
              Nonempty (DenseDivisibilityWitness
                Y 1 (t.1 * g * t.2.1 * t.2.2.1)) ∧
              Nonempty (DenseDivisibilityWitness
                Y 1 (t.1 * g * t.2.2.2)) := by
            intro t ht
            obtain ⟨_, _, _, _, htS₁, htS₂, _, _, _, _⟩ :=
              (hfactor.1 g hg).2 t (Finset.mem_filter.mp ht).1
            obtain ⟨_, _, _, _, _, _, _, _, hd₁, _⟩ := hS _ htS₁
            obtain ⟨_, _, _, _, _, _, _, _, hd₂, _⟩ := hS _ htS₂
            have hprod₁ : (g * t.2.1 * t.2.2.1) * t.1 = t.1 * g * t.2.1 * t.2.2.1 := by ring
            have hprod₂ : (g * t.2.2.2) * t.1 = t.1 * g * t.2.2.2 := by ring
            exact ⟨by simpa only [hprod₁] using hd₁, by simpa only [hprod₂] using hd₂⟩
          have hYbound : (Y : ℝ) ≤ x ^ δ :=
            max_le (Real.one_le_rpow hx1 hδ.le) le_rfl
          have hraw := hSplitAt x ((le_max_right Xnear Xsplit).trans hxband)
            M N R Q (H g) U V γ hM hN hR hQ hU hV
            hMNlo₀ hNγ hNR hRhi hRQhi hγlo hcut
            g a b b' hgpos rfl hHone Y hYbound
            (block g ℓ i) (if side then Jneg j else Jpos j)
            hFamily hUnit hGeometry hDense hJband hPrimitive hbg c hPhase ℓ 0 ψM ψN
            hsM hMbound hψN1 hsNsym hNnonneg hNbound β hβCarrier hβBound hβMajor
          dsimp only at hraw
          dsimp only [Fband, F]
          exact (norm_sum_le _ _).trans (hraw.trans (hKbound Ksplit hSplitK))
        · have hunit (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ block g ℓ i) : t.2.1 = 1 := by
            have htA : t ∈ 𝒜 g := (Finset.mem_filter.mp ht).1
            obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp htA
            have huse : ¬ (j₀ = 2 ∧ γ ≤ 1 / 2 - 2 * sieveOmega - c₀ ∧ 1 ≤ H g) :=
              fun h => hcut h.2.1
            simp only [u, ite_eq_right huse]
          have hFamily : ∀ t ∈ block g ℓ i,
              t.2.1 = 1 ∧ 0 < t.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
              Squarefree (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2) ∧
              R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
              Q ≤ ((g * t.2.2.1 : ℕ) : ℝ) ∧
              ((g * t.2.2.1 : ℕ) : ℝ) ≤ 2 * Q ∧
              Q ≤ ((g * t.2.2.2 : ℕ) : ℝ) ∧
              ((g * t.2.2.2 : ℕ) : ℝ) ≤ 2 * Q := by
            intro t ht
            have htA : t ∈ 𝒜 g := (Finset.mem_filter.mp ht).1
            obtain ⟨hrt, _, htv, htq, htS₁, htS₂, _, _, hsf, _⟩ :=
              (hfactor.1 g hg).2 t htA
            obtain ⟨_, _, _, hq₁lo, hq₁hi, hrlo, hrhi, _, _, _⟩ := hS _ htS₁
            obtain ⟨_, _, _, hq₂lo, hq₂hi, _, _, _, _, _⟩ := hS _ htS₂
            refine ⟨hunit t ht, hrt, htv, htq, hsf, hrlo, hrhi, ?_, ?_, hq₂lo, hq₂hi⟩
            · simpa only [hunit t ht, Nat.mul_one] using hq₁lo
            · simpa only [hunit t ht, Nat.mul_one] using hq₁hi
          have hraw := hNearAt x ((le_max_left Xnear Xsplit).trans hxband)
            M N R Q (H g) γ hM hN hR hQ hMNlo₀ hNγ hNR hRhi hRQhi
            (le_of_not_ge hcut) hγhi g a b b' rfl hHone
            (block g ℓ i) (if side then Jneg j else Jpos j)
            hFamily hJband hPrimitive hbg c hPhase ℓ 0 ψM ψN
            hsM hMbound hψN1 hsNsym hNnonneg hNbound β hβCarrier hβBound hβMajor
          dsimp only at hraw
          dsimp only [Fband, F]
          have hweaken :
              Knear * M * N * (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ) * x ^ (-ε / 2) ≤
                Knear * M * N * (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ) * x ^ (-ε / 4) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε]))
              (by positivity)
          exact (norm_sum_le _ _).trans (hraw.trans (hweaken.trans (hKbound Knear hNearK)))
      have htwoQ : 2 * Q ≤ x ^ 2 := by
        calc
          2 * Q ≤ 2 * x := mul_le_mul_of_nonneg_left hQx (by norm_num)
          _ ≤ x * x := mul_le_mul_of_nonneg_right hxtwo hx0.le
          _ = x ^ 2 := (pow_two x).symm
      have hQI : (⌊2 * Q⌋₊ : ℝ) ≤ x ^ 2 :=
        (Nat.floor_le (by positivity : 0 ≤ 2 * Q)).trans htwoQ
      have hGI : ∀ g ∈ G, 0 < g ∧ g ≤ ⌊2 * Q⌋₊ :=
        fun g hg => ⟨(hGdata g hg).1, Nat.le_floor (hGdata g hg).2.2.1⟩
      have hLI : (LI : ℝ) ≤ (2 * TN) * N / R := Nat.floor_le (by positivity)
      have hsum := opening_summed_bands x (ε / 6) Kband Bcount (2 * TN) M N R
        hxexp hKband.le hBcount.le (by positivity) hM.le hN.le hR
        G ⌊2 * Q⌋₊ LI bins shells Fband hGI hQI hLI hBins hShells (by
          simpa only [show -3 * (ε / 6) / 2 = -ε / 4 by ring] using hPoint)
      have hsplit := opening_off_diagonal_split (cM / 2) (2 * TM) M
        (by positivity) hMinterval hM ψM hsM S β c a b b' shells u
        hSsimple hprimSides hu Lall hLall
      have hLogProduct :
          (Real.log x) ^ (4 + D) * (Real.log x) ^ (-D) = (Real.log x) ^ 4 := by
        rw [← Real.rpow_add hlog0, show (4 + D) + (-D) = (4 : ℝ) by ring]
        norm_num
      have hXProduct : x ^ (ε / 4) * x ^ (-ε / 4) = 1 := by
        rw [← Real.rpow_add hx0, show ε / 4 + (-ε / 4) = 0 by ring,
          Real.rpow_zero]
      have hOffScalar :
          Koff * (Real.log x) ^ 4 * x ^ (-ε / 4) ≤ (Real.log x) ^ (-D) := by
        calc
          _ = (Koff * (Real.log x) ^ (4 + D)) *
              ((Real.log x) ^ (-D) * x ^ (-ε / 4)) := by
            calc
              _ = Koff * ((Real.log x) ^ (4 + D) * (Real.log x) ^ (-D)) *
                  x ^ (-ε / 4) := by rw [hLogProduct]
              _ = _ := by ring
          _ ≤ x ^ (ε / 4) *
              ((Real.log x) ^ (-D) * x ^ (-ε / 4)) :=
            mul_le_mul_of_nonneg_right hoffAbsorb (by positivity)
          _ = (Real.log x) ^ (-D) := by
            calc
              _ = (Real.log x) ^ (-D) *
                  (x ^ (ε / 4) * x ^ (-ε / 4)) := by ring
              _ = _ := by rw [hXProduct, mul_one]
      calc
        _ ≤ ∑ g ∈ G, ∑ ℓ ∈ Lall, ∑ i ∈ bins g, ∑ j ∈ Finset.range (shells g),
            (‖F g ℓ (block g ℓ i) (Jpos j)‖ +
              ‖F g ℓ (block g ℓ i) (Jneg j)‖) := hsplit
        _ ≤ 36 * Kband * Bcount ^ 2 * (2 * TN) * (M * N ^ 2 / R) *
            (Real.log x) ^ 4 * x ^ (-ε / 4) := by
          simpa only [Fband, Bool.false_eq_true, ↓reduceIte,
            show -3 * (ε / 6) / 2 = -ε / 4 by ring] using hsum
        _ = (M * N ^ 2 / R) *
            (Koff * (Real.log x) ^ 4 * x ^ (-ε / 4)) := by
          dsimp only [Koff]
          ring
        _ ≤ (M * N ^ 2 / R) * (Real.log x) ^ (-D) :=
          mul_le_mul_of_nonneg_left hOffScalar (by positivity)
        _ = Ebase := rfl
    clear hNearAt hSplitAt hfactor hSelected hGdata hLall hBins hShells hu hu₀ hXwindow hψNmajor
    have hbaseOne : 1 ≤ M * N ^ 2 / R := by
      have hRsmall : R ≤ C₀ * N := hRhi₀.trans (by
        have hpow := Real.rpow_le_one_of_one_le_of_nonpos hx1
          (show -2 * ε ≤ 0 by linarith only [hε])
        simpa only [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow hC₀pos.le) hN.le)
      have hMNbig : C₀ ≤ M * N := by
        calc
          C₀ = C₀ ^ 2 / C₀ := by field_simp
          _ ≤ x / C₀ := div_le_div_of_nonneg_right hC₀square hC₀pos.le
          _ ≤ M * N := hMNlo₀
      apply (le_div_iff₀ hR).mpr
      calc
        1 * R = R := one_mul R
        _ ≤ C₀ * N := hRsmall
        _ ≤ (M * N) * N := mul_le_mul_of_nonneg_right hMNbig hN.le
        _ = M * N ^ 2 := by ring
    have hTailSmall : x ^ (-1 : ℝ) ≤ Ebase := by
      have hlogpower : (Real.log x) ^ D ≤ x := by
        simpa only [one_mul, Real.rpow_one] using htailAbsorb
      have hinv := inv_anti₀ (Real.rpow_pos_of_pos hlog0 D) hlogpower
      calc
        x ^ (-1 : ℝ) ≤ (Real.log x) ^ (-D) := by
          simpa only [Real.rpow_neg_one, Real.rpow_neg hlog0.le] using hinv
        _ ≤ M * N ^ 2 / R * (Real.log x) ^ (-D) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hlog0.le _) hbaseOne
    have hRlower : x ^ (-δ₀ - 4 * ε) * N / C₀ ≤ R := by
      calc
        x ^ (-δ₀ - 4 * ε) * N / C₀ = N / (C₀ * x ^ (δ₀ + 4 * ε)) := by
          rw [show -δ₀ - 4 * ε = -(δ₀ + 4 * ε) by ring, Real.rpow_neg hx0.le]
          ring_nf
        _ ≤ R := (div_le_iff₀ (mul_pos hC₀pos (Real.rpow_pos_of_pos hx0 _))).mpr
          (by simpa only [mul_comm, mul_left_comm, mul_assoc] using hNR₀)
    have hScales : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧
        Q ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * Q ∧
        R ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * R ∧
        (p.1 : ℝ) ≤ x ^ (2 : ℝ) ∧ (p.2 : ℝ) ≤ x ^ (2 : ℝ) := by
      intro p hp
      obtain ⟨hq, hr, _, hqlo, hqhi, hrlo, hrhi, _, _, _⟩ := hS p hp
      have hQ2 : 2 * Q ≤ x ^ 2 := by nlinarith only [hQx, hxtwo]
      have hR2 : 2 * R ≤ x ^ 2 := by nlinarith only [hRx, hxtwo]
      exact ⟨hq, hr, hScoprime p hp, hqlo, hqhi, hrlo, hrhi,
        by simpa only [Real.rpow_two] using hqhi.trans hQ2,
        by simpa only [Real.rpow_two] using hrhi.trans hR2⟩
    have hEnergy : ∀ c : ℕ × ℕ → ℂ, (∀ p ∈ S, ‖c p‖ = 1) →
        dispersionEnergy sm w S β c a b₁ b₂ ≤ 13 * Ebase := by
      intro c hc
      have hc' : ∀ p ∈ S, ‖c p‖ ≤ 1 := fun p hp => (hc p hp).le
      let Dcorr : ℕ → ℕ → ℂ := fun b b' =>
        ∑ r ∈ S.image Prod.snd,
          ∑ p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ p₂ ∈ S.filter (fun p => p.2 = r),
              c p₁ * star (c p₂) *
                ∑ n ∈ β.support, β n * star (β n) *
                  (mixedFiberMass sm w p₁.1 p₂.1 r a b b' n n : ℂ)
      let Ocorr : ℕ → ℕ → ℂ := fun b b' =>
        ∑ r ∈ S.image Prod.snd,
          ∑ p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ p₂ ∈ S.filter (fun p => p.2 = r),
              c p₁ * star (c p₂) *
                ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                  if n₁ = n₂ then 0 else β n₁ * star (β n₂) *
                    ∑ h ∈ J (Nat.gcd p₁.1 p₂.1),
                      mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a b b' n₁ n₂
                        ((h : ZMod (r * Nat.lcm p₁.1 p₂.1)).val)
      apply opening_four_energy sm w S β c a b₁ b₂ Ebase Dcorr Ocorr
      · intro b hb b' hb'
        have hprimitive : ∀ p ∈ S, Nat.Coprime (a * b * b') (p.1 * p.2) :=
          fun p hp => hSwitch _ (hprim p hp) b hb b' hb'
        have htail := htailAt S β c NI M Q R hM hQ hR hβsupport hNIx
          (fun n hn => (hβ n hn).2.2) hc' hScales a b b' hprimitive ψM hψM hsM
          (by
            intro t
            simp only [Real.rpow_zero, mul_one]
            exact ⟨by simpa only [iteratedDeriv_zero] using
              (hCMbound 0 t).trans (le_max_left _ _),
              (hCMbound (k + 2) t).trans (le_max_right _ _)⟩) hMshort
        let V : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun r q₁ q₂ n₁ n₂ =>
          if n₁ = n₂ then (mixedFiberMass sm w q₁ q₂ r a b b' n₁ n₂ : ℂ)
          else mixedFiberFourierCoefficient sm w q₁ q₂ r a b b' n₁ n₂ 0 +
            ∑ h ∈ J (Nat.gcd q₁ q₂),
              mixedFiberFourierCoefficient sm w q₁ q₂ r a b b' n₁ n₂
                ((h : ZMod (r * Nat.lcm q₁ q₂)).val)
        have htail' :
            ‖mixedCorrelation sm w S β c a b b' -
                (∑ r ∈ S.image Prod.snd,
                  ∑ p₁ ∈ S.filter (fun p => p.2 = r),
                    ∑ p₂ ∈ S.filter (fun p => p.2 = r),
                      c p₁ * star (c p₂) *
                        ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                          β n₁ * star (β n₂) * V r p₁.1 p₂.1 n₁ n₂)‖ ≤ x ^ (-1 : ℝ) := by
          clear * - htail
          simpa only [opening_padded_window, V, J, shells, H, sm, w] using htail
        have hidentity := opening_truncated_identity sm w S β c a b b' J
        change
          (∑ r ∈ S.image Prod.snd,
            ∑ p₁ ∈ S.filter (fun p => p.2 = r),
              ∑ p₂ ∈ S.filter (fun p => p.2 = r),
                c p₁ * star (c p₂) *
                  ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                    β n₁ * star (β n₂) * V r p₁.1 p₂.1 n₁ n₂) =
            Dcorr b b' + offDiagonalZeroMode sm w S β c a b b' + Ocorr b b' at hidentity
        rw [hidentity] at htail'
        refine ⟨htail'.trans hTailSmall, ?_, hOffDiagonalBound c hc' b hb b' hb'⟩
        have hdiag := hdiagonalAt γ M Q R NI hγdiagonal hγhi hM hQ hR
          (by simpa only [← hNγ] using hMNlo₀)
          (by simpa only [← hNγ] using hMNhi₀)
          (by simpa only [← hNγ] using hRlower)
          (by simpa only [← hNγ] using hRhi₀) hRQhi₀
          (by simpa only [← hNγ] using hNIscale) S β c hβsupport
          (fun n hn => (hβ n hn).2.2) hc'
          (fun p hp => by
            obtain ⟨hq, hr, hcp, hqlo, hqhi, hrlo, hrhi, _, _⟩ := hScales p hp
            exact ⟨hq, hr, hcp, hqlo, hqhi, hrlo, hrhi⟩)
          a b b' ψM (by
            intro t
            simpa only [Real.rpow_zero, mul_one, iteratedDeriv_zero, Real.norm_eq_abs]
              using hCMbound 0 t)
        calc
          ‖Dcorr b b'‖ ≤
              ∑ r ∈ S.image Prod.snd,
                ∑ p₁ ∈ S.filter (fun p => p.2 = r),
                  ∑ p₂ ∈ S.filter (fun p => p.2 = r),
                    ‖c p₁ * star (c p₂) *
                      (∑ n ∈ β.support, β n * star (β n) *
                        (mixedFiberMass sm w p₁.1 p₂.1 r a b b' n n : ℂ))‖ := by
            dsimp only [Dcorr]
            apply norm_sum_le_of_le
            intro r _
            apply norm_sum_le_of_le
            intro p₁ _
            exact norm_sum_le _ _
          _ ≤ Ebase := by simpa only [← hNγ, sm, w, Ebase] using hdiag
      · have hRhiC : R ≤ C * x ^ (-2 * ε) * N := hRhi.trans (by
          calc
            x ^ (-4 * ε) * N ≤ x ^ (-2 * ε) * N := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) hN.le
            _ ≤ C * (x ^ (-2 * ε) * N) := le_mul_of_one_le_left (by positivity) hC
            _ = _ := by ring)
        have hz := hzeroAt M N R Q hM hN hR hQ hMone hNx hQx hRhiC
          sm S β c a b₁ b₂
          (fun n hn => ⟨hβpos n hn, (hβ n hn).2.1, (hβ n hn).2.2⟩) hc'
          (fun p hp => by
            obtain ⟨hq, hr, hcp, _, hqhi, hrlo, hrhi, _, _⟩ := hScales p hp
            exact ⟨hq, hr, hcp, hrlo, hrhi, hqhi⟩)
          hprim (fun p hp => (hS p hp).2.2.2.2.2.2.2.2.2)
        exact hz
    clear hOffDiagonalBound htailAt hzeroAt hdiagonalAt
    have hCauchy := opening_final_cauchy α β S sm w a b₁ b₂ R (13 * Ebase) hR
      (mul_nonneg (by norm_num) hEbase)
      (fun p hp => by
        obtain ⟨hq, hr, _, _, _, _, hrhi, _, _, _⟩ := hS p hp
        exact ⟨hq, hr, hrhi⟩) hprim hsm hw0 hw1 hEnergy
    refine opening_cauchy_logarithmic_absorption
      hM hN hR hKα hη hlog1
      ((le_max_right _ _).trans ((le_max_right _ _).trans hxlarge))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) hαmoment ?_
    simpa only [Ebase, D] using hCauchy
  obtain ⟨X₀, hX₀⟩ := hmain.exists_forall_of_atTop
  refine ⟨max (Real.exp 1) X₀, le_max_left _ _, ?_⟩
  intro x hx
  exact hX₀ x ((le_max_right _ _).trans hx)

end

section
open scoped ContDiff

open scoped Classical in
theorem sourceTypeI_II_lowerOrder_dense_uniform_log_saving
    (j : ℕ) (sieveOmega δ σ : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hσ : 0 < σ)
    (hI : (j = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σ < 1) ∨
      (j = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σ < 1))
    (hII : 68 * sieveOmega + 14 * δ < 1)
    {ι : Type*} (M N : ℝ → ι → ℝ) (α β : ℝ → ι → ℕ →₀ ℂ)
    (c C W X₀ : ℝ) (k s : ℕ)
    (hc : 0 < c) (hCscale : 1 ≤ C) (hW : 0 ≤ W) (hX₀ : Real.exp 1 ≤ X₀)
    (hscale : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι,
      x / C ≤ M x i * N x i ∧ M x i * N x i ≤ C * x ∧
      x ^ (1 / 2 - σ) ≤ N x i ∧ N x i ≤ x ^ (1 / 2 : ℝ))
    (hsupport : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι,
      (∀ n ∈ (α x i).support,
        c * M x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ C * M x i) ∧
      (∀ n ∈ (β x i).support,
        c * N x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ C * N x i))
    (hcoeff : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι, ∀ n : ℕ,
      ‖α x i n‖ ≤ W * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ k ∧
      ‖β x i n‖ ≤ W * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ k)
    (hSW : ∀ A : ℝ, 0 < A →
      ∃ KSW XSW : ℝ, 0 < KSW ∧ X₀ ≤ XSW ∧
        ∀ x : ℝ, XSW ≤ x → ∀ i : ι,
        ∀ q r a : ℕ, 0 < q → 0 < r → Nat.Coprime a q →
          ‖fullDiscrepancy
              ((β x i).filter (fun n : ℕ => Nat.Coprime n r)) q a‖ ≤
            KSW * ((q * r).divisors.card : ℝ) ^ s * N x i /
              (Real.log x) ^ A) :
    ∀ A : ℝ, 0 < A →
      ∃ K X : ℝ, 0 < K ∧ X₀ ≤ X ∧
        ∀ x : ℝ, X ≤ x → ∀ i : ι,
        ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
        ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
          (∑ q ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
              q ∣ (∏ p ∈ I, p) ∧
                Nonempty (DenseDivisibilityWitness
                  ⟨max 1 (x ^ δ), show (1 : ℝ) ≤ max 1 (x ^ δ) from le_max_left _ _⟩
                  j q)),
            ‖fullDiscrepancy (finiteConvolution (α x i) (β x i)) q a‖) ≤
              K * x / (Real.log x) ^ A := by
  classical
  have hdyadic_bin_count (x θ : ℝ) (Q : ℕ) (hx : Real.exp 1 ≤ x)
      (hθ : 0 ≤ θ) (hQ : Q ≤ ⌊x ^ θ⌋₊) :
      ((Nat.log 2 Q + 1 : ℕ) : ℝ) ≤
        (1 + θ / Real.log 2) * Real.log x := by
    have hxpos : 0 < x := (Real.exp_pos 1).trans_le hx
    have hlogx : 1 ≤ Real.log x := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
    have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hQreal : (Q : ℝ) ≤ x ^ θ :=
      (show (Q : ℝ) ≤ (⌊x ^ θ⌋₊ : ℝ) by exact_mod_cast hQ).trans
        (Nat.floor_le (Real.rpow_nonneg hxpos.le θ))
    have hlogbound : (Nat.log 2 Q : ℝ) * Real.log 2 ≤ θ * Real.log x := by
      by_cases hQzero : Q = 0
      · simpa only [hQzero, Nat.log_zero_right, Nat.cast_zero, zero_mul] using
          mul_nonneg hθ (zero_le_one.trans hlogx)
      · have hpow : (2 : ℝ) ^ Nat.log 2 Q ≤ x ^ θ :=
          (show (2 : ℝ) ^ Nat.log 2 Q ≤ (Q : ℝ) by
            exact_mod_cast Nat.pow_log_le_self 2 hQzero).trans hQreal
        have h := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpow
        simpa only [Real.log_pow, Real.log_rpow hxpos] using h
    have hquot : (Nat.log 2 Q : ℝ) ≤ θ * Real.log x / Real.log 2 :=
      (le_div_iff₀ hlogtwo).2 hlogbound
    calc
      ((Nat.log 2 Q + 1 : ℕ) : ℝ) = (Nat.log 2 Q : ℝ) + 1 := by norm_num
      _ ≤ θ * Real.log x / Real.log 2 + Real.log x := add_le_add hquot hlogx
      _ = (1 + θ / Real.log 2) * Real.log x := by ring
  have hpair_dyadic_cover (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (U V : ℕ)
      (hS : ∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ U ∧ 0 < p.2 ∧ p.2 ≤ V)
      (hw : ∀ p ∈ S, 0 ≤ w p) :
      (∑ p ∈ S, w p) ≤
        ∑ j ∈ Finset.Icc 0 (Nat.log 2 U),
          ∑ k ∈ Finset.Icc 0 (Nat.log 2 V),
            ∑ p ∈ S.filter (fun p =>
              2 ^ j ≤ p.1 ∧ p.1 ≤ 2 * 2 ^ j ∧
              2 ^ k ≤ p.2 ∧ p.2 ≤ 2 * 2 ^ k), w p := by
    have hmap : ∀ p ∈ S, (Nat.log 2 p.1, Nat.log 2 p.2) ∈
        (Finset.Icc 0 (Nat.log 2 U)) ×ˢ (Finset.Icc 0 (Nat.log 2 V)) := by
      intro p hp
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.log_mono_right (b := 2) (hS p hp).2.1⟩,
          Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.log_mono_right (b := 2) (hS p hp).2.2.2⟩⟩
    calc
      (∑ p ∈ S, w p) = ∑ j ∈ Finset.Icc 0 (Nat.log 2 U),
          ∑ k ∈ Finset.Icc 0 (Nat.log 2 V),
            ∑ p ∈ S.filter (fun p => Nat.log 2 p.1 = j ∧ Nat.log 2 p.2 = k), w p := by
        simpa only [Finset.sum_product, Prod.mk.injEq] using
          (Finset.sum_fiberwise_of_maps_to hmap w).symm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro k _
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨hpS, hj, hk⟩ := Finset.mem_filter.mp hp
          refine Finset.mem_filter.mpr ⟨hpS, ?_, ?_, ?_, ?_⟩
          · simpa only [hj] using Nat.pow_log_le_self 2 (hS p hpS).1.ne'
          · simpa only [hj, pow_succ, Nat.mul_comm] using
              (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p.1).le
          · simpa only [hk] using Nat.pow_log_le_self 2 (hS p hpS).2.2.1.ne'
          · simpa only [hk, pow_succ, Nat.mul_comm] using
              (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p.2).le
        · intro p hp _
          exact hw p (Finset.mem_filter.mp hp).1
  have hprime_product_pos (P : Finset ℕ) (hP : ∀ t ∈ P, Nat.Prime t) :
      0 < ∏ t ∈ P, t :=
    Finset.prod_pos (fun t ht => (hP t ht).pos)
  have hprimitive_average_le (G : ℕ) (hG : 0 < G) (F : ℕ → ℝ) (E : ℝ)
      (hF : ∀ b ∈ primitiveResidues G, F b ≤ E) :
      (∑ b ∈ primitiveResidues G, F b) / (G.totient : ℝ) ≤ E := by
    have hcard : (primitiveResidues G).card = G.totient := by
      unfold primitiveResidues
      rw [Nat.totient_eq_card_coprime]
      congr 1
      ext b
      simp only [Finset.mem_filter, Nat.coprime_comm]
    have hphi : (G.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr hG).ne'
    calc
      (∑ b ∈ primitiveResidues G, F b) / (G.totient : ℝ) ≤
          (∑ b ∈ primitiveResidues G, E) / (G.totient : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum hF) (Nat.cast_nonneg _)
      _ = E := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        exact mul_div_cancel_left₀ E hphi
  have hj : j = 1 ∨ j = 2 := hI.imp And.left And.left
  obtain ⟨ω', δ', c₀, ρ, hωw, hδw, hc₀, hρ, hcutρ, hεδρ,
    hIρ, hIIρ, hσlt, _⟩ :=
    lower_order_parameter_retreat j sieveOmega δ σ hω hδ hI hII
  have hω' : 0 < ω' := hω.trans hωw
  have hδ' : 0 < δ' := hδ.trans hδw
  let ε : ℝ := ρ / 2
  have hε : 0 < ε := div_pos hρ (by norm_num)
  have hcut : 100 * ε < c₀ := by dsimp only [ε]; linarith only [hcutρ, hρ]
  have hεδ : δ + 100 * ε < δ' := by dsimp only [ε]; linarith only [hεδρ, hρ]
  have hIwork :
      (j = 1 ∧ 54 * ω' + 15 * δ' + 5 * σ + 20000 * ε < 1) ∨
      (j = 2 ∧ 56 * ω' + 16 * δ' + 4 * σ + 20000 * ε < 1) := by
    rcases hIρ with ⟨hd, hi⟩ | ⟨hd, hi⟩
    · exact Or.inl ⟨hd, by dsimp only [ε]; linarith only [hi]⟩
    · exact Or.inr ⟨hd, by dsimp only [ε]; linarith only [hi]⟩
  have hIIwork : 68 * ω' + 14 * δ' + 100 * c₀ + 20000 * ε < 1 := by
    dsimp only [ε]
    linarith only [hIIρ]
  have hεbound : ε < 1 / 24 := by
    linarith only [hIIwork, hω', hδ', hc₀]
  have hωsmall : ω' < 1 / 12 := by
    linarith only [hIIwork, hδ', hc₀, hε]
  have hσgap : 0 < 1 / 2 - σ := by linarith only [hσ, hσlt]
  let θ : ℝ := 1 / 2 + 2 * sieveOmega
  have hθpos : 0 < θ := by dsimp only [θ]; linarith only [hω]
  have hθlt : θ < 1 := by dsimp only [θ]; linarith only [hωw, hωsmall]
  have hCpos : 0 < C := zero_lt_one.trans_le hCscale
  let C' : ℝ := max 4 (max C W)
  let c' : ℝ := min c 1
  have hC'4 : 4 ≤ C' := le_max_left _ _
  have hC'C : C ≤ C' := (le_max_left C W).trans (le_max_right _ _)
  have hC'W : W ≤ C' := (le_max_right C W).trans (le_max_right _ _)
  have hC' : 1 ≤ C' := by linarith only [hC'4]
  have hc' : 0 < c' := lt_min hc zero_lt_one
  have hc'c : c' ≤ c := min_le_left _ _
  have hc'C' : c' ≤ C' := (min_le_right _ _).trans hC'
  have hCevent : ∀ᶠ x : ℝ in Filter.atTop, C ≤ x ^ (1 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually
      (Filter.eventually_ge_atTop C)
  obtain ⟨XC, hXC⟩ := Filter.eventually_atTop.mp hCevent
  let Xbase : ℝ := max X₀ XC
  have hXbase₀ : X₀ ≤ Xbase := le_max_left _ _
  have hXbase : Real.exp 1 ≤ Xbase := hX₀.trans hXbase₀
  have hbalanced : ∀ x : ℝ, Xbase ≤ x → ∀ i : ι,
      x / C ≤ M x i * N x i ∧ M x i * N x i ≤ C * x ∧
      x ^ (1 / 8 : ℝ) ≤ M x i ∧ x ^ (1 / 8 : ℝ) ≤ N x i := by
    intro x hx i
    have hx₀ : X₀ ≤ x := hXbase₀.trans hx
    have hxexp : Real.exp 1 ≤ x := hX₀.trans hx₀
    have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxexp
    have hx1 : 1 ≤ x :=
      (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)).trans hxexp
    obtain ⟨hMNlo, hMNhi, hNlo, hNhi⟩ := hscale x hx₀ i
    have hNpos : 0 < N x i := (Real.rpow_pos_of_pos hxpos _).trans_le hNlo
    have hMpos : 0 < M x i :=
      pos_of_mul_pos_left ((div_pos hxpos hCpos).trans_le hMNlo) hNpos.le
    have hCp : C ≤ x ^ (1 / 4 : ℝ) := hXC x ((le_max_right _ _).trans hx)
    have hMquarter : x ^ (1 / 4 : ℝ) ≤ M x i := by
      apply (mul_le_mul_iff_left₀ (mul_pos hCpos hNpos)).mp
      calc
        x ^ (1 / 4 : ℝ) * (C * N x i) ≤
            x ^ (1 / 4 : ℝ) * (x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hCp hNhi hNpos.le (Real.rpow_nonneg hxpos.le _))
            (Real.rpow_nonneg hxpos.le _)
        _ = x := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
          norm_num
        _ ≤ M x i * (C * N x i) := by
          have hm := (div_le_iff₀ hCpos).mp hMNlo
          nlinarith only [hm]
    refine ⟨hMNlo, hMNhi, ?_, ?_⟩
    · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans hMquarter
    · exact (Real.rpow_le_rpow_of_exponent_le hx1
        (by linarith only [hσlt] : (1 / 8 : ℝ) ≤ 1 / 2 - σ)).trans hNlo
  have hsupportBase := fun x (hx : Xbase ≤ x) => hsupport x (hXbase₀.trans hx)
  have hcoeffBase := fun x (hx : Xbase ≤ x) => hcoeff x (hXbase₀.trans hx)
  have hSWbase : ∀ A : ℝ, 0 < A →
      ∃ KSW XSW : ℝ, 0 < KSW ∧ Xbase ≤ XSW ∧
        ∀ x : ℝ, XSW ≤ x → ∀ i : ι,
        ∀ q r a : ℕ, 0 < q → 0 < r → Nat.Coprime a q →
          ‖fullDiscrepancy ((β x i).filter (fun n : ℕ => Nat.Coprime n r)) q a‖ ≤
            KSW * ((q * r).divisors.card : ℝ) ^ s * N x i / (Real.log x) ^ A := by
    intro A hA
    obtain ⟨KSW, XSW, hKSW, _, hSW'⟩ := hSW A hA
    exact ⟨KSW, max Xbase XSW, hKSW, le_max_left _ _,
      fun x hx => hSW' x ((le_max_right _ _).trans hx)⟩
  intro A hA
  obtain ⟨B, KBV, XBV, hBpos, hKBV, hXBV, hBV⟩ :=
    balanced_bv_masked_uniform_log_saving M N α β c C W (1 / 8) Xbase k s
      hc hCscale hW (by norm_num) hXbase hbalanced hsupportBase hcoeffBase hSWbase A hA
  obtain ⟨KM, XM, hKM, hXM, hMean⟩ :=
    balanced_bv_meanTerm_uniform_log_saving M N α β c C W (1 / 8) Xbase k s
      hc hCscale hW (by norm_num) hXbase hbalanced hsupportBase hcoeffBase hSWbase
      θ (1 / 2 - 4 * ε) hθpos.le (by linarith only [hε]) A hA
  obtain ⟨KE, XE, hKE, hXE, hExceptional⟩ :=
    exceptional_smallPrimePart_fullDiscrepancy_log_saving
      θ hθpos hθlt (2 * k + 1) 0 (2 * k : ℕ) (C ^ 3)
      (one_le_pow₀ hCscale) A hA
  obtain ⟨XD, hXD, hDelta⟩ :=
    sourceDeltaZero_rough_dyadic_lowerOrder_uniform_log_saving
      j ω' δ' σ ε c₀ C' c' C' c' C' hω' hδ' hσ hε hc₀ hcut hIwork hIIwork
      hC' hc' hc'C' hc' hc'C' k k k k (A + 2) 1 (by linarith only [hA]) zero_lt_one
  have hZevent : ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ x ^ ε := by
    simpa only [Real.rpow_zero, one_mul] using
      small_prime_density_scale_absorption 0 ε hε
  have hLogevent : ∀ᶠ x : ℝ in Filter.atTop,
      ‖(Real.log x) ^ B‖ ≤ ‖x ^ ε‖ := by
    simpa only [one_mul] using
      (isLittleO_log_rpow_rpow_atTop B hε).bound (by norm_num : (0 : ℝ) < 1)
  obtain ⟨XZ, hXZ⟩ := Filter.eventually_atTop.mp hZevent
  obtain ⟨XP, hXP⟩ := Filter.eventually_atTop.mp hLogevent
  let X : ℝ := max XBV (max XM (max XE (max XD (max XZ XP))))
  let Dθ : ℝ := 1 + θ / Real.log 2
  have hDθ : 0 < Dθ := by
    dsimp only [Dθ]
    exact add_pos zero_lt_one (div_pos hθpos (Real.log_pos (by norm_num)))
  let K : ℝ := KBV + KE * W ^ 2 + KM + C * Dθ ^ 2
  have hK : 0 < K := by
    dsimp only [K]
    positivity
  refine ⟨K, X, hK, hXbase₀.trans (hXBV.trans (le_max_left _ _)), ?_⟩
  intro x hx i I hI a ha
  have hxBV : XBV ≤ x := (le_max_left _ _).trans hx
  have hxM : XM ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxE : XE ≤ x := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hxD : XD ≤ x := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx)))
  have hxZ : XZ ≤ x := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hx))))
  have hxP : XP ≤ x := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hx))))
  have hxbase : Xbase ≤ x := hXBV.trans hxBV
  have hx₀ : X₀ ≤ x := hXbase₀.trans hxbase
  have hxexp : Real.exp 1 ≤ x := hX₀.trans hx₀
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxexp
  have hx1 : 1 ≤ x :=
    (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)).trans hxexp
  have hlog1 : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxexp
  have hlogpos : 0 < Real.log x := zero_lt_one.trans_le hlog1
  obtain ⟨hMNlo, hMNhi, hNlo, hNhi⟩ := hscale x hx₀ i
  have hNpos : 0 < N x i := (Real.rpow_pos_of_pos hxpos _).trans_le hNlo
  have hMpos : 0 < M x i :=
    pos_of_mul_pos_left ((div_pos hxpos hCpos).trans_le hMNlo) hNpos.le
  have hMNpos : 0 < M x i * N x i := mul_pos hMpos hNpos
  let f : ℕ →₀ ℂ := finiteConvolution (α x i) (β x i)
  let Y : Set.Ici (1 : ℝ) := ⟨max 1 (x ^ δ), by exact le_max_left (1 : ℝ) (x ^ δ)⟩
  let Z : Set.Ici (1 : ℝ) :=
    ⟨Real.exp ((Real.log x) ^ (2 / 3 : ℝ)),
      Real.one_le_exp_iff.mpr (Real.rpow_nonneg hlogpos.le _)⟩
  let cutoff : ℕ := ⌊x ^ θ⌋₊
  let cutoffSmall : ℕ := ⌊x ^ (1 / 2 - ε)⌋₊
  let Brough : ℕ := ⌊Real.exp ((Real.log x) ^ (1 / 3 : ℝ))⌋₊
  let S₀ : Finset ℕ := (Finset.Icc 1 cutoff).filter (fun q =>
    q ∣ ∏ p ∈ I, p ∧
      Nonempty (DenseDivisibilityWitness Y j q))
  let E : Finset ℕ := S₀.filter fun q =>
    cutoffSmall < q ∧ (smallPrimePart Brough q : ℝ) ≤ (Z : ℝ)
  let T : ℝ := x ^ (-5 * ε) * N x i
  have hY : (Y : ℝ) = x ^ δ := max_eq_right
    (Real.one_le_rpow hx1 hδ.le)
  have hZ : (Z : ℝ) ≤ x ^ ε := hXZ x hxZ
  have htwoPower : 2 ≤ x ^ ε := by
    calc
      (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      _ ≤ (Z : ℝ) := Real.exp_le_exp.mpr
        (Real.one_le_rpow hlog1 (by norm_num : (0 : ℝ) ≤ 2 / 3))
      _ ≤ x ^ ε := hZ
  have hYworking : (inflatedScale Y Z : ℝ) ≤ max 1 (x ^ δ') := by
    change (Y : ℝ) * (Z : ℝ) ≤ max 1 (x ^ δ')
    calc
      (Y : ℝ) * (Z : ℝ) ≤ x ^ δ * x ^ ε := by
        rw [hY]
        exact mul_le_mul_of_nonneg_left hZ (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (δ + ε) := (Real.rpow_add hxpos _ _).symm
      _ ≤ x ^ δ' := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hεδ, hε])
      _ ≤ max 1 (x ^ δ') := le_max_right _ _
  have hYoriginalWorking : (Y : ℝ) ≤ max 1 (x ^ δ') := by
    rw [hY]
    exact (Real.rpow_le_rpow_of_exponent_le hx1 hδw.le).trans (le_max_right _ _)
  have hT : 1 ≤ T := by
    calc
      1 ≤ x ^ (-5 * ε + (1 / 2 - σ)) :=
        Real.one_le_rpow hx1 (by linarith only [hεbound, hσlt])
      _ = x ^ (-5 * ε) * x ^ (1 / 2 - σ) := Real.rpow_add hxpos _ _
      _ ≤ T := mul_le_mul_of_nonneg_left hNlo (Real.rpow_nonneg hxpos.le _)
  have hTsmall : T ≤ x ^ (1 / 2 - ε) := by
    calc
      T ≤ x ^ (-5 * ε) * x ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hNhi (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (-5 * ε + 1 / 2) := (Real.rpow_add hxpos _ _).symm
      _ ≤ x ^ (1 / 2 - ε) := Real.rpow_le_rpow_of_exponent_le hx1
        (by linarith only [hε])
  have hTZ : T * (Z : ℝ) ≤ x ^ (-4 * ε) * N x i := by
    calc
      T * (Z : ℝ) ≤ (x ^ (-5 * ε) * N x i) * x ^ ε :=
        mul_le_mul_of_nonneg_left hZ (zero_le_one.trans hT)
      _ = x ^ (-4 * ε) * N x i := by
        rw [mul_right_comm, ← Real.rpow_add hxpos,
          show -5 * ε + ε = -4 * ε by ring]
  have hS₀data (q : ℕ) (hq : q ∈ S₀) :
      0 < q ∧ q ≤ cutoff ∧ q ∣ ∏ p ∈ I, p := by
    obtain ⟨hinterval, hdiv, _⟩ := Finset.mem_filter.mp hq
    exact ⟨(Finset.mem_Icc.mp hinterval).1,
      (Finset.mem_Icc.mp hinterval).2, hdiv⟩
  have hproductSquarefree : Squarefree (∏ p ∈ I, p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hI p hp) (hI q hq)).mpr hpq)
    · intro p hp
      exact (hI p hp).squarefree
  have hS₀subset : S₀ ⊆ Finset.Icc 1 ⌊x ^ θ⌋₊ := by
    intro q hq
    exact Finset.mem_Icc.mpr ⟨(hS₀data q hq).1, (hS₀data q hq).2.1⟩
  have hS₀primitive (q : ℕ) (hq : q ∈ S₀) : Nat.Coprime a q :=
    ha.of_dvd_right (hS₀data q hq).2.2
  have hlogB : (Real.log x) ^ B ≤ x ^ ε := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hlogpos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)] using hXP x hxP
  have hsmallcut : x ^ (1 / 2 - ε) ≤ Real.sqrt x / (Real.log x) ^ B := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogpos B)).mpr
    calc
      x ^ (1 / 2 - ε) * (Real.log x) ^ B ≤ x ^ (1 / 2 - ε) * x ^ ε :=
        mul_le_mul_of_nonneg_left hlogB (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hxpos]
        congr 1
        ring
      _ = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
  let U : ℕ := ⌊Real.sqrt x / (Real.log x) ^ B⌋₊
  have hsmallU : cutoffSmall ≤ U := Nat.floor_mono hsmallcut
  let F (q : ℕ) : ℝ := ⨆ b : (ZMod q)ˣ, ‖fullDiscrepancy f q (b : ZMod q).val‖
  have hFnonneg (q : ℕ) (hq : 0 < q) : 0 ≤ F q := by
    let : NeZero q := ⟨hq.ne'⟩
    have hb : BddAbove (Set.range fun b : (ZMod q)ˣ =>
        ‖fullDiscrepancy f q (b : ZMod q).val‖) := (Set.finite_range _).bddAbove
    exact (norm_nonneg _).trans (le_ciSup hb (1 : (ZMod q)ˣ))
  have hFbound (q : ℕ) (hq : q ∈ S₀) : ‖fullDiscrepancy f q a‖ ≤ F q := by
    let : NeZero q := ⟨(hS₀data q hq).1.ne'⟩
    have hb : BddAbove (Set.range fun b : (ZMod q)ˣ =>
        ‖fullDiscrepancy f q (b : ZMod q).val‖) := (Set.finite_range _).bddAbove
    have heq : ‖fullDiscrepancy f q
        (ZMod.unitOfCoprime a (hS₀primitive q hq) : ZMod q).val‖ =
          ‖fullDiscrepancy f q a‖ := by
      simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast, fullDiscrepancy,
        progressionMass, Nat.mod_mod]
    exact heq.symm.trans_le (le_ciSup hb (ZMod.unitOfCoprime a (hS₀primitive q hq)))
  have hfilterOne : f.filter (fun n : ℕ => Nat.Coprime n 1) = f := by
    ext n
    simp only [Finsupp.filter_apply]
    exact ite_eq_left (Nat.coprime_one_right n)
  have hBVone : (∑ q ∈ Finset.Ioc 0 U, F q) ≤ KBV * x / (Real.log x) ^ A := by
    have hb := hBV x hxBV i 1 zero_lt_one
    change (∑ q ∈ Finset.Ioc 0 U,
      ⨆ b : (ZMod q)ˣ, ‖fullDiscrepancy
        (f.filter (fun n : ℕ => Nat.Coprime n 1)) q (b : ZMod q).val‖) ≤ _ at hb
    rw [hfilterOne] at hb
    simpa only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one,
      one_pow, mul_one, F] using hb
  have hsmallBound :
      (∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), ‖fullDiscrepancy f q a‖) ≤
        KBV * x / (Real.log x) ^ A := by
    calc
      (∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), ‖fullDiscrepancy f q a‖) ≤
          ∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), F q :=
        Finset.sum_le_sum fun q hq => hFbound q (Finset.mem_filter.mp hq).1
      _ ≤ ∑ q ∈ Finset.Ioc 0 U, F q := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          obtain ⟨hqS, hqcut⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_Ioc.mpr ⟨(hS₀data q hqS).1, hqcut.trans hsmallU⟩
        · intro q hq _
          exact hFnonneg q (Finset.mem_Ioc.mp hq).1
      _ ≤ KBV * x / (Real.log x) ^ A := hBVone
  obtain ⟨hfSupport, hfCoeff⟩ := finiteConvolution_support_and_divisor_bound
    (α x i) (β x i) x (M x i) (N x i) c C W k
      hx1 hMpos hNpos hc hCscale hW hMNhi
      (hsupport x hx₀ i).1 (hsupport x hx₀ i).2
      (fun n _ => (hcoeff x hx₀ i n).1) (fun n _ => (hcoeff x hx₀ i n).2)
  have hExceptionalBound :
      (∑ q ∈ S₀.filter (fun q => (Z : ℝ) < (smallPrimePart Brough q : ℝ)),
        ‖fullDiscrepancy f q a‖) ≤ KE * W ^ 2 * x / (Real.log x) ^ A := by
    have hcoefE : ∀ n ∈ f.support,
        ‖f n‖ ≤ W ^ 2 * (n.divisors.card : ℝ) ^ (2 * k + 1) *
          (Real.log x) ^ ((2 * k : ℕ) : ℝ) := by
      intro n _
      simpa only [Real.rpow_natCast, f] using hfCoeff n
    have he := hExceptional x hxE (W ^ 2) (sq_nonneg W) S₀ hS₀subset
      (fun _ => a) hS₀primitive f hfSupport hcoefE
    simpa only [pow_zero, one_mul, Brough, Z] using he
  have hEdata (n : ℕ) (hn : n ∈ E) :
      Squarefree n ∧ T ≤ (n : ℝ) ∧
        Nonempty (DenseDivisibilityWitness Y j n) ∧
        (smallPrimePart Brough n : ℝ) ≤ (Z : ℝ) := by
    obtain ⟨hnS, hnlarge, hnsmall⟩ := Finset.mem_filter.mp hn
    exact ⟨hproductSquarefree.squarefree_of_dvd (hS₀data n hnS).2.2,
      hTsmall.trans (Nat.lt_of_floor_lt hnlarge).le,
      (Finset.mem_filter.mp hnS).2.2, hnsmall⟩
  obtain ⟨S, hSsum, _hSinj, hSraw⟩ :=
    select_rough_lower_order_factor_family j hj Y Z Brough T hT E hEdata
  have hS (p : ℕ × ℕ) (hp : p ∈ S) :
      0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) ∧
        p.1 * p.2 ∈ E ∧ p.1 * p.2 ∣ (∏ t ∈ I, t) ∧
        T / (Y : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ T * (Z : ℝ) ∧
        Nonempty (DenseDivisibilityWitness
          (inflatedScale Y Z) (j - 1) p.1) ∧
        Nonempty (DenseDivisibilityWitness Y 1 (p.1 * p.2)) ∧
        (∀ t ∈ p.1.primeFactors, Brough < t) := by
    obtain ⟨hpE, hq, hr, _hcop, hlo, hhi, hrough, hdq, hdfull⟩ := hSraw p hp
    have hpSource : p.1 * p.2 ∈ S₀ := (Finset.mem_filter.mp hpE).1
    have hdiv := (hS₀data _ hpSource).2.2
    exact ⟨hq, hr, hproductSquarefree.squarefree_of_dvd hdiv, hpE, hdiv,
      hlo, hhi, hdq, hdfull, hrough⟩
  have hSpair (p : ℕ × ℕ) (hp : p ∈ S) :
      0 < p.1 ∧ 0 < p.2 ∧ p.1 ≤ cutoff ∧ p.2 ≤ cutoff ∧
        Nat.Coprime p.1 p.2 ∧ Nat.Coprime a (p.1 * p.2) := by
    obtain ⟨hq, hr, hsf, hpE, _, _, _, _, _, _⟩ := hS p hp
    have hpS : p.1 * p.2 ∈ S₀ := (Finset.mem_filter.mp hpE).1
    have hcut := (hS₀data _ hpS).2.1
    exact ⟨hq, hr, (Nat.le_mul_of_pos_right _ hr).trans hcut,
      (Nat.le_mul_of_pos_left _ hq).trans hcut,
      Nat.coprime_of_squarefree_mul hsf, hS₀primitive _ hpS⟩
  have hSmean (p : ℕ × ℕ) (hp : p ∈ S) :
      0 < p.1 ∧ p.1 ≤ ⌊x ^ θ⌋₊ ∧
        0 < p.2 ∧ p.2 ≤ ⌊x ^ (1 / 2 - 4 * ε)⌋₊ ∧ Nat.Coprime p.1 p.2 := by
    obtain ⟨hq, hr, hqcut, _, hcop, _⟩ := hSpair p hp
    refine ⟨hq, hqcut, hr, ?_, hcop⟩
    apply (Nat.le_floor_iff (Real.rpow_nonneg hxpos.le _)).mpr
    calc
      (p.2 : ℝ) ≤ T * (Z : ℝ) := (hS p hp).2.2.2.2.2.2.1
      _ ≤ x ^ (-4 * ε) * N x i := hTZ
      _ ≤ x ^ (-4 * ε) * x ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hNhi (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (1 / 2 - 4 * ε) := by
        rw [← Real.rpow_add hxpos]
        congr 1
        ring
  have hMeanBound : (∑ p ∈ S, ‖meanTerm f p.1 p.2 a‖) ≤
      KM * x / (Real.log x) ^ A :=
    hMean x hxM i S hSmean a (fun p hp => (hSpair p hp).2.2.2.2.2)
  let γ : ℝ := Real.log (N x i) / Real.log x
  have hNγ : N x i = x ^ γ := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr hNpos)
      (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos hxpos γ))
    rw [Real.log_rpow hxpos]
    dsimp only [γ]
    field_simp
  have hγlo : 1 / 2 - σ ≤ γ := by
    apply (le_div_iff₀ hlogpos).mpr
    have hn := Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hNlo
    rwa [Real.log_rpow hxpos] at hn
  have hγhi : γ ≤ 1 / 2 := by
    apply (div_le_iff₀ hlogpos).mpr
    have hn := Real.log_le_log hNpos hNhi
    rwa [Real.log_rpow hxpos] at hn
  have hMNlo' : x / C' ≤ M x i * N x i :=
    (div_le_div_of_nonneg_left hxpos.le hCpos hC'C).trans hMNlo
  have hMNhi' : M x i * N x i ≤ C' * x :=
    hMNhi.trans (mul_le_mul_of_nonneg_right hC'C hxpos.le)
  have hαOpen : ∀ n ∈ (α x i).support,
      c' * M x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ C' * M x i ∧
      ‖α x i n‖ ≤ C' * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ (k : ℝ) := by
    intro n hn
    obtain ⟨hnlo, hnhi⟩ := (hsupport x hx₀ i).1 n hn
    refine ⟨(mul_le_mul_of_nonneg_right hc'c hMpos.le).trans hnlo,
      hnhi.trans (mul_le_mul_of_nonneg_right hC'C hMpos.le), ?_⟩
    rw [Real.rpow_natCast]
    exact (hcoeff x hx₀ i n).1.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC'W (pow_nonneg (Nat.cast_nonneg _) _))
        (pow_nonneg hlogpos.le _))
  have hβOpen : ∀ n ∈ (β x i).support,
      c' * N x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ C' * N x i ∧
      ‖β x i n‖ ≤ C' * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ (k : ℝ) := by
    intro n hn
    obtain ⟨hnlo, hnhi⟩ := (hsupport x hx₀ i).2 n hn
    refine ⟨(mul_le_mul_of_nonneg_right hc'c hNpos.le).trans hnlo,
      hnhi.trans (mul_le_mul_of_nonneg_right hC'C hNpos.le), ?_⟩
    rw [Real.rpow_natCast]
    exact (hcoeff x hx₀ i n).2.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC'W (pow_nonneg (Nat.cast_nonneg _) _))
        (pow_nonneg hlogpos.le _))
  let G : ℕ := ∏ p ∈ I, p
  have hG : 0 < G := hprime_product_pos I hI
  have hDeltaBound (b : ℕ) (hb : b ∈ primitiveResidues G) :
      (∑ p ∈ S, ‖deltaZero f p.1 p.2 a a b‖) ≤
        C * Dθ ^ 2 * x / (Real.log x) ^ A := by
    have hbG : Nat.Coprime b G := (Finset.mem_filter.mp hb).2
    have habG : Nat.Coprime (a * a * b) G := (ha.mul_left ha).mul_left hbG
    let J : Finset ℕ := Finset.Icc 0 (Nat.log 2 cutoff)
    let E₀ : ℝ := (M x i * N x i) * (Real.log x) ^ (-(A + 2))
    have hE₀ : 0 ≤ E₀ := mul_nonneg hMNpos.le (Real.rpow_nonneg hlogpos.le _)
    have hBand (jq k' : ℕ) :
        (∑ p ∈ S.filter (fun p =>
            2 ^ jq ≤ p.1 ∧ p.1 ≤ 2 * 2 ^ jq ∧
            2 ^ k' ≤ p.2 ∧ p.2 ≤ 2 * 2 ^ k'),
          ‖deltaZero f p.1 p.2 a a b‖) ≤ E₀ := by
      let Q : ℝ := (2 ^ jq : ℕ)
      let R : ℝ := (2 ^ k' : ℕ)
      let S' : Finset (ℕ × ℕ) := S.filter fun p =>
        2 ^ jq ≤ p.1 ∧ p.1 ≤ 2 * 2 ^ jq ∧
        2 ^ k' ≤ p.2 ∧ p.2 ≤ 2 * 2 ^ k'
      have hQ : 0 < Q := Nat.cast_pos.mpr (pow_pos (by norm_num) _)
      have hR : 0 < R := Nat.cast_pos.mpr (pow_pos (by norm_num) _)
      by_cases hS' : S' = ∅
      · change (∑ p ∈ S', ‖deltaZero f p.1 p.2 a a b‖) ≤ E₀
        simpa only [hS', Finset.sum_empty] using hE₀
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hS'
      obtain ⟨hpS, hqloN, hqhiN, hrloN, hrhiN⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqpos, hrpos, hsf, hpE, hpdiv, hrloT, hrhiT, hdq, hdr, hrough⟩ :=
        hS p hpS
      have hqlo : Q ≤ (p.1 : ℝ) := by dsimp only [Q]; exact_mod_cast hqloN
      have hqhi : (p.1 : ℝ) ≤ 2 * Q := by dsimp only [Q]; exact_mod_cast hqhiN
      have hrlo : R ≤ (p.2 : ℝ) := by dsimp only [R]; exact_mod_cast hrloN
      have hrhi : (p.2 : ℝ) ≤ 2 * R := by dsimp only [R]; exact_mod_cast hrhiN
      have hqp : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
      have hrp : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
      have hprodlo : R * Q ≤ (p.1 : ℝ) * p.2 := by
        simpa only [mul_comm] using mul_le_mul hqlo hrlo hR.le hqp
      have hprodhi : (p.1 : ℝ) * p.2 ≤ 4 * (R * Q) := by
        have hm := mul_le_mul hqhi hrhi hrp (by positivity : 0 ≤ 2 * Q)
        nlinarith only [hm]
      obtain ⟨hpSource, hpLarge, _⟩ := Finset.mem_filter.mp hpE
      have hlarge : x ^ (1 / 2 - ε) < (p.1 : ℝ) * p.2 := by
        exact_mod_cast Nat.lt_of_floor_lt hpLarge
      have hupper : (p.1 : ℝ) * p.2 ≤ x ^ θ := by
        have hh : ((p.1 * p.2 : ℕ) : ℝ) ≤ (cutoff : ℝ) :=
          Nat.cast_le.mpr (hS₀data _ hpSource).2.1
        have hpcast : (p.1 : ℝ) * p.2 ≤ (cutoff : ℝ) := by
          simpa only [Nat.cast_mul] using hh
        exact hpcast.trans (Nat.floor_le (Real.rpow_nonneg hxpos.le _))
      have hRQlo : x ^ (1 / 2 - ε) ≤ C' * R * Q := by
        have hc := mul_le_mul_of_nonneg_right hC'4 (mul_nonneg hR.le hQ.le)
        nlinarith only [hlarge, hprodhi, hc]
      have hRQhi : R * Q ≤ x ^ (1 / 2 + 2 * ω' + ε) := by
        exact (hprodlo.trans hupper).trans
          (Real.rpow_le_rpow_of_exponent_le hx1
            (by dsimp only [θ]; linarith only [hωw, hε]))
      have hRhi : R ≤ x ^ (-4 * ε) * N x i :=
        (hrlo.trans hrhiT).trans hTZ
      have hNfromR : N x i ≤ x ^ (δ' + 6 * ε) * R := by
        have hYpos : 0 < (Y : ℝ) := zero_lt_one.trans_le Y.property
        have ht := (div_le_iff₀ hYpos).mp hrloT
        have hNr : N x i ≤ x ^ (δ + 5 * ε) * (p.2 : ℝ) := by
          calc
            N x i = x ^ (5 * ε) * T := by
              dsimp only [T]
              rw [← mul_assoc, ← Real.rpow_add hxpos]
              rw [show 5 * ε + -5 * ε = 0 by ring, Real.rpow_zero, one_mul]
            _ ≤ x ^ (5 * ε) * ((p.2 : ℝ) * (Y : ℝ)) :=
              mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hxpos.le _)
            _ = x ^ (δ + 5 * ε) * (p.2 : ℝ) := by
              rw [hY]
              calc
                x ^ (5 * ε) * ((p.2 : ℝ) * x ^ δ) =
                    (x ^ (5 * ε) * x ^ δ) * (p.2 : ℝ) := by ring
                _ = x ^ (δ + 5 * ε) * (p.2 : ℝ) := by
                  rw [← Real.rpow_add hxpos,
                    show 5 * ε + δ = δ + 5 * ε by ring]
        calc
          N x i ≤ x ^ (δ + 5 * ε) * (p.2 : ℝ) := hNr
          _ ≤ x ^ (δ + 5 * ε) * (2 * R) :=
            mul_le_mul_of_nonneg_left hrhi (Real.rpow_nonneg hxpos.le _)
          _ = (2 * x ^ (δ + 5 * ε)) * R := by ring
          _ ≤ (x ^ ε * x ^ (δ + 5 * ε)) * R :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right htwoPower (Real.rpow_nonneg hxpos.le _)) hR.le
          _ = x ^ (δ + 6 * ε) * R := by
            rw [← Real.rpow_add hxpos]
            congr 1
            ring_nf
          _ ≤ x ^ (δ' + 6 * ε) * R :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hδw])) hR.le
      have hRlo : x ^ (-δ' - 6 * ε) * N x i ≤ R := by
        calc
          _ ≤ x ^ (-δ' - 6 * ε) * (x ^ (δ' + 6 * ε) * R) :=
            mul_le_mul_of_nonneg_left hNfromR (Real.rpow_nonneg hxpos.le _)
          _ = R := by
            rw [← mul_assoc, ← Real.rpow_add hxpos,
              show -δ' - 6 * ε + (δ' + 6 * ε) = 0 by ring, Real.rpow_zero, one_mul]
      have hSource : ∀ t ∈ S',
          0 < t.1 ∧ 0 < t.2 ∧ Squarefree (t.1 * t.2) ∧
          Q ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * Q ∧
          R ≤ (t.2 : ℝ) ∧ (t.2 : ℝ) ≤ 2 * R ∧
          Nonempty (DenseDivisibilityWitness
            ⟨max 1 (x ^ δ'), by exact le_max_left (1 : ℝ) (x ^ δ')⟩ (j - 1) t.1) ∧
          Nonempty (DenseDivisibilityWitness
            ⟨max 1 (x ^ δ'), by exact le_max_left (1 : ℝ) (x ^ δ')⟩ 1 (t.1 * t.2)) ∧
          (∀ u ∈ t.1.primeFactors,
            Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (u : ℝ)) := by
        intro t ht
        obtain ⟨htS, htqlo, htqhi, htrlo, htrhi⟩ := Finset.mem_filter.mp ht
        obtain ⟨htq, htr, htsf, _, _, _, _, htdq, htdfull, htrough⟩ := hS t htS
        refine ⟨htq, htr, htsf, ?_, ?_, ?_, ?_,
          denseDivisibility_mono_scale hYworking htdq,
          denseDivisibility_mono_scale
            hYoriginalWorking htdfull, ?_⟩
        · dsimp only [Q]
          exact_mod_cast htqlo
        · dsimp only [Q]
          exact_mod_cast htqhi
        · dsimp only [R]
          exact_mod_cast htrlo
        · dsimp only [R]
          exact_mod_cast htrhi
        · intro u hu
          exact Nat.lt_of_floor_lt (htrough u hu)
      have hPrimitive : ∀ t ∈ S', Nat.Coprime (a * a * b) (t.1 * t.2) := by
        intro t ht
        exact habG.of_dvd_right (hS t (Finset.mem_filter.mp ht).1).2.2.2.2.1
      simpa only [one_mul, f, S', E₀] using
        hDelta x hxD (M x i) (N x i) R Q γ hMpos hNpos hR hQ
          hMNlo' hMNhi' hNγ hγlo hγhi hRlo hRhi hRQlo hRQhi
          (α x i) (β x i) hαOpen hβOpen S' hSource a a b hPrimitive
    have hcover := hpair_dyadic_cover S
      (fun p => ‖deltaZero f p.1 p.2 a a b‖) cutoff cutoff
      (fun p hp => ⟨(hSpair p hp).1, (hSpair p hp).2.2.1,
        (hSpair p hp).2.1, (hSpair p hp).2.2.2.1⟩)
      (fun _ _ => norm_nonneg _)
    have hcard : (J.card : ℝ) ≤ Dθ * Real.log x :=
      by simpa only [J, Nat.card_Icc, Nat.sub_zero, Dθ] using
        hdyadic_bin_count x θ cutoff hxexp hθpos.le le_rfl
    calc
      (∑ p ∈ S, ‖deltaZero f p.1 p.2 a a b‖) ≤
          ∑ j ∈ J, ∑ k' ∈ J,
            ∑ p ∈ S.filter (fun p =>
              2 ^ j ≤ p.1 ∧ p.1 ≤ 2 * 2 ^ j ∧
              2 ^ k' ≤ p.2 ∧ p.2 ≤ 2 * 2 ^ k'),
              ‖deltaZero f p.1 p.2 a a b‖ := hcover
      _ ≤ ∑ _j ∈ J, ∑ _k ∈ J, E₀ :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k' _ => hBand j k'
      _ = (J.card : ℝ) ^ 2 * E₀ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ (Dθ * Real.log x) ^ 2 * E₀ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hE₀
      _ ≤ (Dθ * Real.log x) ^ 2 * ((C * x) * (Real.log x) ^ (-(A + 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hMNhi (Real.rpow_nonneg hlogpos.le _))
          (sq_nonneg _)
      _ = C * Dθ ^ 2 * x / (Real.log x) ^ A := by
        rw [Real.rpow_neg hlogpos.le, Real.rpow_add hlogpos, Real.rpow_two]
        field_simp
  have hDispersionBound : (∑ p ∈ S, ‖dispersionTerm f p.1 p.2 a‖) ≤
      C * Dθ ^ 2 * x / (Real.log x) ^ A := by
    apply (sum_norm_dispersion_le_global_average f hG S ?_ a).trans
      (hprimitive_average_le G hG
        (fun b => ∑ p ∈ S, ‖deltaZero f p.1 p.2 a a b‖)
        (C * Dθ ^ 2 * x / (Real.log x) ^ A) hDeltaBound)
    intro p hp
    exact ⟨(hSpair p hp).2.2.2.2.1,
      (dvd_mul_right p.1 p.2).trans (hS p hp).2.2.2.2.1⟩
  have hGoodBound : (∑ q ∈ E, ‖fullDiscrepancy f q a‖) ≤
      (C * Dθ ^ 2 + KM) * x / (Real.log x) ^ A := by
    rw [hSsum]
    calc
      (∑ p ∈ S, ‖fullDiscrepancy f (p.1 * p.2) a‖) ≤
          ∑ p ∈ S, (‖dispersionTerm f p.1 p.2 a‖ + ‖meanTerm f p.1 p.2 a‖) := by
        apply Finset.sum_le_sum
        intro p _
        rw [fullDiscrepancy_eq_dispersion_add_mean]
        exact norm_add_le _ _
      _ = (∑ p ∈ S, ‖dispersionTerm f p.1 p.2 a‖) +
          ∑ p ∈ S, ‖meanTerm f p.1 p.2 a‖ := Finset.sum_add_distrib
      _ ≤ C * Dθ ^ 2 * x / (Real.log x) ^ A + KM * x / (Real.log x) ^ A :=
        (add_le_add) hDispersionBound hMeanBound
      _ = (C * Dθ ^ 2 + KM) * x / (Real.log x) ^ A := by ring
  have hSplit : (∑ q ∈ S₀, ‖fullDiscrepancy f q a‖) ≤
      (∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), ‖fullDiscrepancy f q a‖) +
      (∑ q ∈ S₀.filter (fun q => (Z : ℝ) < (smallPrimePart Brough q : ℝ)),
        ‖fullDiscrepancy f q a‖) +
      ∑ q ∈ E, ‖fullDiscrepancy f q a‖ := by
    dsimp only [E]
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro q _
    by_cases hsmall : q ≤ cutoffSmall
    · by_cases hbad : (Z : ℝ) < (smallPrimePart Brough q : ℝ)
      · simp only [hsmall, hbad, not_lt_of_ge hsmall, false_and,
          ite_true, ite_false, add_zero]
        exact le_add_of_nonneg_right (norm_nonneg _)
      · simp only [hsmall, hbad, not_lt_of_ge hsmall, false_and,
          ite_true, ite_false, add_zero, le_refl]
    · have hlarge : cutoffSmall < q := lt_of_not_ge hsmall
      by_cases hbad : (Z : ℝ) < (smallPrimePart Brough q : ℝ)
      · simp only [hsmall, hbad, hlarge, not_le_of_gt hbad, and_false,
          ite_true, ite_false, zero_add, add_zero, le_refl]
      · have hgood : (smallPrimePart Brough q : ℝ) ≤ (Z : ℝ) := le_of_not_gt hbad
        simp only [hsmall, hbad, hlarge, hgood, and_self,
          ite_true, ite_false, zero_add, le_refl]
  change (∑ q ∈ S₀, ‖fullDiscrepancy f q a‖) ≤ K * x / (Real.log x) ^ A
  calc
    (∑ q ∈ S₀, ‖fullDiscrepancy f q a‖) ≤
        (∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), ‖fullDiscrepancy f q a‖) +
        (∑ q ∈ S₀.filter (fun q => (Z : ℝ) < (smallPrimePart Brough q : ℝ)),
          ‖fullDiscrepancy f q a‖) +
        ∑ q ∈ E, ‖fullDiscrepancy f q a‖ := hSplit
    _ ≤ KBV * x / (Real.log x) ^ A + KE * W ^ 2 * x / (Real.log x) ^ A +
        (C * Dθ ^ 2 + KM) * x / (Real.log x) ^ A :=
      (add_le_add) (add_le_add hsmallBound hExceptionalBound) hGoodBound
    _ = K * x / (Real.log x) ^ A := by dsimp only [K]; ring

end

section
open scoped ContDiff

open Classical in
theorem heathBrown_split_boxes_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (density j D : ℕ) (hj : 1 ≤ j) (hj20 : j ≤ 20) (hD : 1 ≤ D)
    (sieveOmega δ σclass σdist C0 : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hσclass : 0 < σclass)
    (hσclassHalf : σclass < 1 / 2) (hσσ : σclass < σdist)
    (hσdistHalf : σdist < 1 / 2) (hC0 : 1 ≤ C0)
    (hdist :
      (density = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σdist < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (density = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σdist < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (density = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * σdist < 1 ∧ 64 * sieveOmega + 20 * δ + 2 * σdist < 1)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ Real.exp 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
        let Θ : ℝ := 1 + (Real.log x) ^ (-(D : ℝ))
        let U : ℝ := (2 * x) ^ (1 / 20 : ℝ)
        let η : ℝ → ℝ := fun u =>
          if 0 < u then
            Real.smoothTransition (Real.log u / Real.log Θ + 1) -
              Real.smoothTransition (Real.log u / Real.log Θ)
          else 0
        let μU := arithmeticFunctionLowCutoff U
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
        let f : Fin (2 * j) → ArithmeticFunction ℝ := fun i =>
          if i.val < j then μU else if i.val + 1 = 2 * j then
            ArithmeticFunction.log else ArithmeticFunction.zeta
        ∀ ν : Fin (2 * j) → ℕ,
          let Ni : Fin (2 * j) → ℝ := fun i => Θ ^ ν i
          let β : Fin (2 * j) → MonoidAlgebra ℂ ℕ := fun i =>
            ∑ n ∈ Finset.Icc 1 ⌊Θ * Ni i⌋₊,
              MonoidAlgebra.single n
                (((η ((n : ℝ) / Ni i) * f i n : ℝ) : ℂ))
          x / C0 ≤ (∏ i, Ni i) → (∏ i, Ni i) ≤ C0 * x →
          ∀ S T : Finset (Fin (2 * j)),
            Disjoint S T → S ∪ T = Finset.univ → S.Nonempty → T.Nonempty →
            x ^ (1 / 2 - σclass) / C0 < (∏ i ∈ S, Ni i) →
            (∏ i ∈ S, Ni i) ≤ (∏ i ∈ T, Ni i) →
          ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
          ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
            (∑ q ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
                q ∣ (∏ p ∈ I, p) ∧
                  Nonempty (DenseDivisibilityWitness
                    ⟨max 1 (x ^ δ), by exact le_max_left (1 : ℝ) (x ^ δ)⟩ density q)),
              ‖fullDiscrepancy (∏ i, β i).coeff q a‖) ≤
                K * x / (Real.log x) ^ A := by
  have hjrange : 1 ≤ j ∧ j ≤ 20 := ⟨hj, hj20⟩
  have hσdist : 0 < σdist ∧ σdist < 1 / 2 :=
    ⟨hσclass.trans hσσ, hσdistHalf⟩
  have hC0pos : 0 < C0 := zero_lt_one.trans_le hC0
  let d : ℝ := (1 / 2 - σclass) / 2
  have hd : 0 < d := by dsimp only [d]; linarith only [hσclassHalf]
  have hgap : 0 < σdist - σclass := sub_pos.mpr hσσ
  have hlarge : ∀ᶠ x : ℝ in Filter.atTop,
      C0 ≤ x ^ (σdist - σclass) ∧ C0 ≤ x ^ d :=
    ((tendsto_rpow_atTop hgap).eventually_ge_atTop C0).and
      ((tendsto_rpow_atTop hd).eventually_ge_atTop C0)
  obtain ⟨Xbase, hXbase⟩ := Filter.eventually_atTop.1 hlarge
  let X0 : ℝ := max (Real.exp 1) (max C0 Xbase)
  have hX0 : Real.exp 1 ≤ X0 := le_max_left _ _
  have hC0X0 : C0 ≤ X0 := (le_max_left _ _).trans (le_max_right _ _)
  have hbaseX0 : Xbase ≤ X0 := (le_max_right _ _).trans (le_max_right _ _)
  have hxpos (x : ℝ) (hx : X0 ≤ x) : 0 < x :=
    (Real.exp_pos 1).trans_le (hX0.trans hx)
  have hxone (x : ℝ) (hx : X0 ≤ x) : 1 ≤ x :=
    (Real.one_le_exp zero_le_one).trans (hX0.trans hx)
  have hlog (x : ℝ) (hx : X0 ≤ x) : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (hX0.trans hx)
  have hlargeX (x : ℝ) (hx : X0 ≤ x) :
      C0 ≤ x ^ (σdist - σclass) ∧ C0 ≤ x ^ d :=
    hXbase x (hbaseX0.trans hx)
  let Θ : ℝ → ℝ := fun x => 1 + (Real.log x) ^ (-(D : ℝ))
  let U : ℝ → ℝ := fun x => (2 * x) ^ (1 / 20 : ℝ)
  let η : ℝ → ℝ → ℝ := fun x u =>
    if 0 < u then
      Real.smoothTransition (Real.log u / Real.log (Θ x) + 1) -
        Real.smoothTransition (Real.log u / Real.log (Θ x))
    else 0
  let μU : ℝ → ArithmeticFunction ℝ := fun x =>
    arithmeticFunctionLowCutoff (U x)
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  let f : ℝ → Fin (2 * j) → ArithmeticFunction ℝ := fun x i =>
    if i.val < j then μU x else if i.val + 1 = 2 * j then
      ArithmeticFunction.log else ArithmeticFunction.zeta
  let scale : ℝ → (Fin (2 * j) → ℕ) → Fin (2 * j) → ℝ :=
    fun x ν i => Θ x ^ ν i
  let slot : ℝ → (Fin (2 * j) → ℕ) → Fin (2 * j) → MonoidAlgebra ℂ ℕ :=
    fun x ν i => ∑ n ∈ Finset.Icc 1 ⌊Θ x * scale x ν i⌋₊,
      MonoidAlgebra.single n
        (((η x ((n : ℝ) / scale x ν i) * f x i n : ℝ) : ℂ))
  let P : ℝ → (Fin (2 * j) → ℕ) → ℝ := fun x ν => ∏ i, scale x ν i
  let Q : ℝ → (Fin (2 * j) → ℕ) → Finset (Fin (2 * j)) → ℝ :=
    fun x ν G => ∏ i ∈ G, scale x ν i
  let coeff : ℝ → (Fin (2 * j) → ℕ) → Finset (Fin (2 * j)) → ℕ →₀ ℂ :=
    fun x ν G => (∏ i ∈ G, slot x ν i).coeff
  have hΘ (x : ℝ) (hx : X0 ≤ x) : 1 < Θ x ∧ Θ x ≤ 2 := by
    have hℓpos : 0 < Real.log x := zero_lt_one.trans_le (hlog x hx)
    have hsmall : (Real.log x) ^ (-(D : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hlog x hx) (neg_nonpos.mpr (Nat.cast_nonneg D))
    dsimp only [Θ]
    exact ⟨lt_add_of_pos_right 1 (Real.rpow_pos_of_pos hℓpos _), by linarith⟩
  have hscaleone (x : ℝ) (hx : X0 ≤ x) (ν : Fin (2 * j) → ℕ)
      (i : Fin (2 * j)) : 1 ≤ scale x ν i :=
    one_le_pow₀ (hΘ x hx).1.le
  have hQone (x : ℝ) (hx : X0 ≤ x) (ν : Fin (2 * j) → ℕ)
      (G : Finset (Fin (2 * j))) : 1 ≤ Q x ν G :=
    Finset.one_le_prod₀ fun i _hi => hscaleone x hx ν i
  have hcard40 (G : Finset (Fin (2 * j))) : G.card ≤ 40 := by
    have hG := card_finset_fin_le G
    have hj' := hjrange.2
    omega
  let B2 : ℝ := (2 : ℝ) ^ 40
  let c : ℝ := 1 / B2
  let Cf : ℝ := B2 * C0 ^ 2
  let W : ℝ := (3 : ℝ) ^ 40
  have hB2pos : 0 < B2 := by positivity
  have hB2one : 1 ≤ B2 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hc : 0 < c := div_pos zero_lt_one hB2pos
  have hC0sq : C0 ≤ C0 ^ 2 := le_self_pow₀ hC0 (by decide)
  have hC0Cf : C0 ≤ Cf :=
    hC0sq.trans (le_mul_of_one_le_left (sq_nonneg C0) hB2one)
  have hCf : 1 ≤ Cf := hC0.trans hC0Cf
  have hW : 0 ≤ W := by positivity
  have hgeometry (x P' PS PT : ℝ) (hx : X0 ≤ x)
      (hPSone : 1 ≤ PS) (hPTone : 1 ≤ PT) (hprod : PS * PT = P')
      (hPlower : x / C0 ≤ P') (hPupper : P' ≤ C0 * x)
      (hPSlower : x ^ (1 / 2 - σclass) / C0 < PS) (hST : PS ≤ PT) :
      (x / Cf ≤ PT * min PS (Real.sqrt x) ∧
        PT * min PS (Real.sqrt x) ≤ Cf * x ∧
        x ^ (1 / 2 - σdist) ≤ min PS (Real.sqrt x) ∧
        min PS (Real.sqrt x) ≤ x ^ (1 / 2 : ℝ)) ∧
      PS ≤ C0 * min PS (Real.sqrt x) ∧ x ^ d ≤ PS ∧ PS ≤ x ^ (2 : ℝ) := by
    have hPSpos : 0 < PS := zero_lt_one.trans_le hPSone
    have hPTpos : 0 < PT := zero_lt_one.trans_le hPTone
    have hPSsq : PS ^ 2 ≤ C0 * x := by
      calc
        PS ^ 2 = PS * PS := pow_two PS
        _ ≤ PS * PT := mul_le_mul_of_nonneg_left hST hPSpos.le
        _ = P' := hprod
        _ ≤ C0 * x := hPupper
    have hPSroot : PS ≤ C0 * Real.sqrt x := by
      calc
        PS ≤ Real.sqrt (C0 * x) := Real.le_sqrt_of_sq_le hPSsq
        _ = Real.sqrt C0 * Real.sqrt x := Real.sqrt_mul hC0pos.le x
        _ ≤ C0 * Real.sqrt x :=
          mul_le_mul_of_nonneg_right
            (Real.sqrt_le_self_iff.mpr (Or.inr hC0)) (Real.sqrt_nonneg x)
    have hPSN : PS ≤ C0 * min PS (Real.sqrt x) := by
      rw [mul_min_of_nonneg _ _ hC0pos.le]
      exact le_min (le_mul_of_one_le_left hPSpos.le hC0) hPSroot
    have hpolyLower : x ^ d ≤ PS := by
      have hh : x ^ d * C0 ≤ x ^ (1 / 2 - σclass) := by
        calc
          x ^ d * C0 ≤ x ^ d * x ^ d :=
            mul_le_mul_of_nonneg_left (hlargeX x hx).2
              (Real.rpow_nonneg (hxpos x hx).le d)
          _ = x ^ (1 / 2 - σclass) := by
            rw [← Real.rpow_add (hxpos x hx)]
            congr 1
            dsimp only [d]
            ring
      exact ((le_div_iff₀ hC0pos).2 hh).trans hPSlower.le
    have hpolyUpper : PS ≤ x ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      calc
        PS ≤ PS * PT := le_mul_of_one_le_right hPSpos.le hPTone
        _ = P' := hprod
        _ ≤ C0 * x := hPupper
        _ ≤ x * x := mul_le_mul_of_nonneg_right (hC0X0.trans hx) (hxpos x hx).le
        _ = x ^ 2 := (pow_two x).symm
    have hNlower : x ^ (1 / 2 - σdist) ≤ min PS (Real.sqrt x) := by
      apply le_min
      · have hh : x ^ (1 / 2 - σdist) * C0 ≤ x ^ (1 / 2 - σclass) := by
          calc
            x ^ (1 / 2 - σdist) * C0 ≤
                x ^ (1 / 2 - σdist) * x ^ (σdist - σclass) :=
              mul_le_mul_of_nonneg_left (hlargeX x hx).1
                (Real.rpow_nonneg (hxpos x hx).le _)
            _ = x ^ (1 / 2 - σclass) := by
              rw [← Real.rpow_add (hxpos x hx)]
              congr 1
              ring
        exact ((le_div_iff₀ hC0pos).2 hh).trans hPSlower.le
      · rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (hxone x hx)
          (sub_le_self _ hσdist.1.le)
    have hMNlower : x / C0 ≤ PT * min PS (Real.sqrt x) := by
      by_cases hh : PS ≤ Real.sqrt x
      · calc
          x / C0 ≤ P' := hPlower
          _ = PT * min PS (Real.sqrt x) := by
            rw [min_eq_left hh, mul_comm, hprod]
      · have hh' : Real.sqrt x ≤ PS := (lt_of_not_ge hh).le
        calc
          x / C0 ≤ x := div_le_self (hxpos x hx).le hC0
          _ = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt (hxpos x hx).le).symm
          _ ≤ PT * Real.sqrt x :=
            mul_le_mul_of_nonneg_right (hh'.trans hST) (Real.sqrt_nonneg x)
          _ = PT * min PS (Real.sqrt x) := by rw [min_eq_right hh']
    have hMNupper : PT * min PS (Real.sqrt x) ≤ C0 * x := by
      calc
        PT * min PS (Real.sqrt x) ≤ PT * PS :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hPTpos.le
        _ = P' := (mul_comm PT PS).trans hprod
        _ ≤ C0 * x := hPupper
    refine ⟨⟨?_, ?_, hNlower, ?_⟩, hPSN, hpolyLower, hpolyUpper⟩
    · exact (div_le_div_of_nonneg_left (hxpos x hx).le hC0pos hC0Cf).trans hMNlower
    · exact hMNupper.trans (mul_le_mul_of_nonneg_right hC0Cf (hxpos x hx).le)
    · simpa only [Real.sqrt_eq_rpow] using min_le_right PS (Real.sqrt x)
  have hbox (x : ℝ) (hx : X0 ≤ x) (ν : Fin (2 * j) → ℕ)
      (hPupper : P x ν ≤ C0 * x) (G : Finset (Fin (2 * j))) (hG : G.Nonempty) :
      (∀ n ∈ (coeff x ν G).support,
        Q x ν G / (2 : ℝ) ^ G.card ≤ (n : ℝ) ∧
          (n : ℝ) ≤ (2 : ℝ) ^ G.card * Q x ν G) ∧
      ∀ n : ℕ, ‖coeff x ν G n‖ ≤
        W * (n.divisors.card : ℝ) ^ 40 * (Real.log x) ^ 40 := by
    have hslots := heathBrown_geometric_slots_support_norm
      j (Θ x) (U x) x C0 (scale x ν) (hΘ x hx).1 (hΘ x hx).2
        (hX0.trans hx) (hC0X0.trans hx) (hscaleone x hx ν) hPupper
    have hℓ : 1 ≤ Real.log x := hlog x hx
    have hbase : 1 ≤ 3 * Real.log x := by linarith
    have hraw := heathBrown_box_product_support_norm_bound G hG
      (slot x ν) (scale x ν) (3 * Real.log x) (zero_le_one.trans hbase)
      (fun i _hi => hscaleone x hx ν i)
      (fun i _hi => hslots.1 i) (fun i _hi => hslots.2.1 i)
    change (∀ n ∈ (coeff x ν G).support,
      Q x ν G / (2 : ℝ) ^ G.card ≤ (n : ℝ) ∧
        (n : ℝ) ≤ (2 : ℝ) ^ G.card * Q x ν G) ∧
      (∀ n : ℕ, ‖coeff x ν G n‖ ≤
        (3 * Real.log x) ^ G.card * (n.divisors.card : ℝ) ^ (G.card - 1)) at hraw
    have hzero : coeff x ν G 0 = 0 := by
      apply Finsupp.notMem_support_iff.mp
      intro hn
      have hh := (hraw.1 0 hn).1
      have hpos : 0 < Q x ν G / (2 : ℝ) ^ G.card :=
        div_pos (zero_lt_one.trans_le (hQone x hx ν G)) (pow_pos zero_lt_two _)
      exact hpos.not_ge (by simpa only [Nat.cast_zero] using hh)
    refine ⟨hraw.1, ?_⟩
    intro n
    by_cases hn : n = 0
    · subst n
      simp [hzero]
    · have hdv : 1 ≤ (n.divisors.card : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr (Nat.nonempty_divisors.mpr hn)
      calc
        ‖coeff x ν G n‖ ≤ (3 * Real.log x) ^ G.card *
            (n.divisors.card : ℝ) ^ (G.card - 1) := hraw.2 n
        _ ≤ (3 * Real.log x) ^ 40 * (n.divisors.card : ℝ) ^ 40 :=
          mul_le_mul (pow_le_pow_right₀ hbase (hcard40 G))
            (pow_le_pow_right₀ hdv ((Nat.sub_le _ _).trans (hcard40 G)))
            (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (zero_le_one.trans hbase) _)
        _ = W * (n.divisors.card : ℝ) ^ 40 * (Real.log x) ^ 40 := by
          dsimp only [W]
          rw [mul_pow]
          ring
  have hsupportTransfer (x : ℝ) (hx : X0 ≤ x) (ν : Fin (2 * j) → ℕ)
      (G : Finset (Fin (2 * j))) (L : ℝ) (hL : 0 ≤ L)
      (hLQ : L ≤ Q x ν G) (hQL : Q x ν G ≤ C0 * L)
      (hs : ∀ n ∈ (coeff x ν G).support,
        Q x ν G / (2 : ℝ) ^ G.card ≤ (n : ℝ) ∧
          (n : ℝ) ≤ (2 : ℝ) ^ G.card * Q x ν G) :
      ∀ n ∈ (coeff x ν G).support, c * L ≤ (n : ℝ) ∧ (n : ℝ) ≤ Cf * L := by
    have hQ : 0 ≤ Q x ν G := zero_le_one.trans (hQone x hx ν G)
    have hpow : (2 : ℝ) ^ G.card ≤ B2 :=
      pow_le_pow_right₀ (by norm_num) (hcard40 G)
    intro n hn
    constructor
    · calc
        c * L = L / B2 := by dsimp only [c]; ring
        _ ≤ Q x ν G / B2 := div_le_div_of_nonneg_right hLQ hB2pos.le
        _ ≤ Q x ν G / (2 : ℝ) ^ G.card :=
          div_le_div_of_nonneg_left hQ (pow_pos zero_lt_two _) hpow
        _ ≤ (n : ℝ) := (hs n hn).1
    · calc
        (n : ℝ) ≤ (2 : ℝ) ^ G.card * Q x ν G := (hs n hn).2
        _ ≤ B2 * Q x ν G := mul_le_mul_of_nonneg_right hpow hQ
        _ ≤ B2 * (C0 * L) := mul_le_mul_of_nonneg_left hQL hB2pos.le
        _ ≤ B2 * (C0 ^ 2 * L) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hC0sq hL) hB2pos.le
        _ = Cf * L := by dsimp only [Cf]; ring
  let Index : Type := (Fin (2 * j) → ℕ) ×
    (Finset (Fin (2 * j)) × Finset (Fin (2 * j)))
  let Active : ℝ → Index → Prop := fun x z =>
    x / C0 ≤ P x z.1 ∧ P x z.1 ≤ C0 * x ∧
      Disjoint z.2.1 z.2.2 ∧ z.2.1 ∪ z.2.2 = Finset.univ ∧
      z.2.1.Nonempty ∧ z.2.2.Nonempty ∧
      x ^ (1 / 2 - σclass) / C0 < Q x z.1 z.2.1 ∧
      Q x z.1 z.2.1 ≤ Q x z.1 z.2.2
  let MFamily : ℝ → Index → ℝ := fun x z =>
    if Active x z then Q x z.1 z.2.2 else Real.sqrt x
  let NFamily : ℝ → Index → ℝ := fun x z =>
    if Active x z then min (Q x z.1 z.2.1) (Real.sqrt x) else Real.sqrt x
  let αFamily : ℝ → Index → ℕ →₀ ℂ := fun x z =>
    if Active x z then coeff x z.1 z.2.2 else 0
  let βFamily : ℝ → Index → ℕ →₀ ℂ := fun x z =>
    if Active x z then coeff x z.1 z.2.1 else 0
  have hgeom (x : ℝ) (hx : X0 ≤ x) (z : Index) (hz : Active x z) :
      (x / Cf ≤ MFamily x z * NFamily x z ∧
        MFamily x z * NFamily x z ≤ Cf * x ∧
        x ^ (1 / 2 - σdist) ≤ NFamily x z ∧
        NFamily x z ≤ x ^ (1 / 2 : ℝ)) ∧
      Q x z.1 z.2.1 ≤ C0 * NFamily x z ∧
        x ^ d ≤ Q x z.1 z.2.1 ∧ Q x z.1 z.2.1 ≤ x ^ (2 : ℝ) := by
    have hact := hz
    rcases hact with ⟨hPlower, hPupper, hdisj, hunion, _, _, hPSlower, hST⟩
    have hprod : Q x z.1 z.2.1 * Q x z.1 z.2.2 = P x z.1 := by
      dsimp only [Q, P]
      rw [← Finset.prod_union hdisj, hunion]
    simpa only [MFamily, NFamily, ite_eq_left hz] using
      hgeometry x (P x z.1) (Q x z.1 z.2.1) (Q x z.1 z.2.2) hx
        (hQone x hx z.1 z.2.1) (hQone x hx z.1 z.2.2)
        hprod hPlower hPupper hPSlower hST
  have hscaleFamily : ∀ x : ℝ, X0 ≤ x → ∀ z : Index,
      x / Cf ≤ MFamily x z * NFamily x z ∧
        MFamily x z * NFamily x z ≤ Cf * x ∧
        x ^ (1 / 2 - σdist) ≤ NFamily x z ∧
        NFamily x z ≤ x ^ (1 / 2 : ℝ) := by
    intro x hx z
    by_cases hz : Active x z
    · exact (hgeom x hx z hz).1
    · simp only [MFamily, NFamily, ite_eq_right hz]
      simp only [Real.mul_self_sqrt (hxpos x hx).le]
      refine ⟨div_le_self (hxpos x hx).le hCf,
        le_mul_of_one_le_left (hxpos x hx).le hCf, ?_, ?_⟩
      · rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (hxone x hx)
          (sub_le_self _ hσdist.1.le)
      · exact (Real.sqrt_eq_rpow x).le
  have hsupportFamily : ∀ x : ℝ, X0 ≤ x → ∀ z : Index,
      (∀ n ∈ (αFamily x z).support,
        c * MFamily x z ≤ (n : ℝ) ∧ (n : ℝ) ≤ Cf * MFamily x z) ∧
      (∀ n ∈ (βFamily x z).support,
        c * NFamily x z ≤ (n : ℝ) ∧ (n : ℝ) ≤ Cf * NFamily x z) := by
    intro x hx z
    by_cases hz : Active x z
    · have hact := hz
      rcases hact with ⟨_, hPupper, _, _, hSne, hTne, _, _⟩
      have hs := (hbox x hx z.1 hPupper z.2.1 hSne).1
      have ht := (hbox x hx z.1 hPupper z.2.2 hTne).1
      have hgg := hgeom x hx z hz
      have hTnonneg : 0 ≤ Q x z.1 z.2.2 := zero_le_one.trans (hQone x hx z.1 z.2.2)
      have hNnonneg : 0 ≤ NFamily x z :=
        (Real.rpow_nonneg (hxpos x hx).le _).trans hgg.1.2.2.1
      constructor
      · simpa only [αFamily, MFamily, ite_eq_left hz] using
          hsupportTransfer x hx z.1 z.2.2 (Q x z.1 z.2.2) hTnonneg le_rfl
            (le_mul_of_one_le_left hTnonneg hC0) ht
      · have hNQ : NFamily x z ≤ Q x z.1 z.2.1 := by
          simp only [NFamily, ite_eq_left hz]
          exact min_le_left _ _
        simpa only [βFamily, ite_eq_left hz] using
          hsupportTransfer x hx z.1 z.2.1 (NFamily x z) hNnonneg hNQ hgg.2.1 hs
    · have hαzero : αFamily x z = 0 := ite_eq_right hz
      have hβzero : βFamily x z = 0 := ite_eq_right hz
      rw [hαzero, hβzero, Finsupp.support_zero]
      exact ⟨fun n hn => (Finset.notMem_empty n hn).elim,
        fun n hn => (Finset.notMem_empty n hn).elim⟩
  have hcoeffFamily : ∀ x : ℝ, X0 ≤ x → ∀ z : Index, ∀ n : ℕ,
      ‖αFamily x z n‖ ≤ W * (n.divisors.card : ℝ) ^ 40 * (Real.log x) ^ 40 ∧
      ‖βFamily x z n‖ ≤ W * (n.divisors.card : ℝ) ^ 40 * (Real.log x) ^ 40 := by
    intro x hx z n
    by_cases hz : Active x z
    · have hact := hz
      rcases hact with ⟨_, hPupper, _, _, hSne, hTne, _, _⟩
      simpa only [αFamily, βFamily, ite_eq_left hz] using
        And.intro ((hbox x hx z.1 hPupper z.2.2 hTne).2 n)
          ((hbox x hx z.1 hPupper z.2.1 hSne).2 n)
    · have hℓ : 0 ≤ Real.log x := zero_le_one.trans (hlog x hx)
      have hαzero : αFamily x z = 0 := ite_eq_right hz
      have hβzero : βFamily x z = 0 := ite_eq_right hz
      rw [hαzero, hβzero, Finsupp.zero_apply, norm_zero]
      have hbound : 0 ≤ W * (n.divisors.card : ℝ) ^ 40 * (Real.log x) ^ 40 :=
        mul_nonneg (mul_nonneg hW (pow_nonneg (Nat.cast_nonneg _) _))
          (pow_nonneg hℓ _)
      exact ⟨hbound, hbound⟩
  have hSWFamily : ∀ Asw : ℝ, 0 < Asw →
      ∃ KSW XSW : ℝ, 0 < KSW ∧ X0 ≤ XSW ∧
        ∀ x : ℝ, XSW ≤ x → ∀ z : Index,
        ∀ q r a : ℕ, 0 < q → 0 < r → Nat.Coprime a q →
          ‖fullDiscrepancy
              ((βFamily x z).filter (fun n : ℕ => Nat.Coprime n r)) q a‖ ≤
            KSW * ((q * r).divisors.card : ℝ) ^ 2 * NFamily x z /
              (Real.log x) ^ Asw := by
    intro Asw hAsw
    have hDpos : (0 : ℝ) < (D : ℝ) := by
      exact_mod_cast (show 0 < D by omega)
    obtain ⟨Csw, Xsw, hCsw, _, hsw⟩ :=
      heathBrown_localized_products_fixedPower_siegelWalfisz
        40 (by norm_num) d 2 hd (by norm_num) (D : ℝ) hDpos Asw hAsw
    refine ⟨Csw * C0, max X0 Xsw, mul_pos hCsw hC0pos, le_max_left _ _, ?_⟩
    intro x hx z q r a hq hr ha
    have hx0 : X0 ≤ x := (le_max_left _ _).trans hx
    have hxsw : Xsw ≤ x := (le_max_right _ _).trans hx
    have hℓpos : 0 < Real.log x := zero_lt_one.trans_le (hlog x hx0)
    by_cases hz : Active x z
    · have hact := hz
      rcases hact with ⟨_, _, _, _, hSne, _, _, _⟩
      let S : Finset (Fin (2 * j)) := z.2.1
      let ν : Fin (2 * j) → ℕ := z.1
      let G : ℕ →₀ ℂ := coeff x ν S
      let e : Fin S.card ≃ S := S.equivFin.symm
      have hNprod :
          (∏ b : Fin S.card, scale x ν (e b)) = Q x ν S :=
        (e.prod_comp (fun i : S => scale x ν i)).trans
          (Finset.prod_coe_sort S (scale x ν))
      let role : Fin S.card → Fin 4 := fun b =>
        if (e b).1.val < j then 0
        else if (e b).1.val + 1 = 2 * j then 3 else 2
      let fsw : Fin S.card → ℕ → ℝ := fun b n =>
        if role b = 0 then μU x n else if role b = 1 then |μU x n|
        else if role b = 2 then (ArithmeticFunction.zeta : ArithmeticFunction ℝ) n
        else ArithmeticFunction.log n
      have hfsw (b : Fin S.card) (n : ℕ) : fsw b n = f x (e b) n := by
        by_cases hμ : (e b).1.val < j
        · simp [fsw, role, f, hμ]
        · by_cases hln : (e b).1.val + 1 = 2 * j
          · simp [fsw, role, f, hμ, hln]
          · simp [fsw, role, f, hμ, hln]
      let βsw : Fin S.card → MonoidAlgebra ℂ ℕ := fun b =>
        ∑ n ∈ Finset.Icc (max 1 (1 : ℕ)) ⌊Θ x * scale x ν (e b)⌋₊,
          MonoidAlgebra.single n
            (((η x ((n : ℝ) / scale x ν (e b)) *
              Real.rpow (n : ℝ) (-(0 : ℝ)) * fsw b n : ℝ) : ℂ))
      have hβsw (b : Fin S.card) : βsw b = slot x ν (e b) := by
        simp only [βsw, slot, max_self, neg_zero, Real.rpow_eq_pow, Real.rpow_zero, mul_one, hfsw]
      have hβprod : (∏ b : Fin S.card, βsw b) = ∏ i ∈ S, slot x ν i := by
        calc
          _ = ∏ b : Fin S.card, slot x ν (e b) :=
            Finset.prod_congr rfl fun b _hb => hβsw b
          _ = _ := (e.prod_comp (fun i : S => slot x ν i)).trans
            (Finset.prod_coe_sort S (slot x ν))
      have hR (b : Fin S.card) :
          (⌊Θ x * scale x ν (e b)⌋₊ : ℝ) ≤ 2 * scale x ν (e b) :=
        (Nat.floor_le
          (mul_nonneg (zero_lt_one.trans (hΘ x hx0).1).le
            (zero_le_one.trans (hscaleone x hx0 ν (e b))))).trans
          (mul_le_mul_of_nonneg_right (hΘ x hx0).2
            (zero_le_one.trans (hscaleone x hx0 ν (e b))))
      have hfilter :
          G.filter (fun n : ℕ => 0 ≤ n ∧ n ≤ G.support.sup id) = G := by
        apply (Finsupp.filter_eq_self_iff _ _).2
        intro n hn
        exact ⟨Nat.zero_le n,
          Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hn)⟩
      have hgg := hgeom x hx0 z hz
      have hraw := hsw x hxsw S.card hSne.card_pos (hcard40 S)
        (fun b => scale x ν (e b)) (fun _ => U x) (fun _ => 0)
        (fun b => hscaleone x hx0 ν (e b))
        (by simpa only [hNprod] using hgg.2.2.1)
        (by simpa only [hNprod] using hgg.2.2.2)
        (fun _ => by norm_num) role (fun _ => 1)
        (fun b => ⌊Θ x * scale x ν (e b)⌋₊) hR 0 (G.support.sup id)
      have hh := hraw.2.2 q r a hq hr ha
      change
        ‖fullDiscrepancy
          (((∏ b : Fin S.card, βsw b).coeff.filter
            (fun n : ℕ => 0 ≤ n ∧ n ≤ G.support.sup id)).filter
              (fun n => Nat.Coprime n r)) q a‖ ≤
          Csw * ((q * r).divisors.card : ℝ) ^ 2 *
            (∏ b : Fin S.card, scale x ν (e b)) / (Real.log x) ^ Asw at hh
      rw [hNprod, hβprod] at hh
      change ‖fullDiscrepancy
          ((G.filter (fun n : ℕ => 0 ≤ n ∧ n ≤ G.support.sup id)).filter
            (fun n => Nat.Coprime n r)) q a‖ ≤
          Csw * ((q * r).divisors.card : ℝ) ^ 2 * Q x ν S /
            (Real.log x) ^ Asw at hh
      rw [hfilter] at hh
      have hmain : ‖fullDiscrepancy (G.filter (fun n => Nat.Coprime n r)) q a‖ ≤
          (Csw * C0) * ((q * r).divisors.card : ℝ) ^ 2 * NFamily x z /
            (Real.log x) ^ Asw := by
        calc
          _ ≤ Csw * ((q * r).divisors.card : ℝ) ^ 2 * Q x ν S /
              (Real.log x) ^ Asw := hh
          _ ≤ Csw * ((q * r).divisors.card : ℝ) ^ 2 * (C0 * NFamily x z) /
              (Real.log x) ^ Asw :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hgg.2.1
                (mul_nonneg hCsw.le (sq_nonneg _)))
              (Real.rpow_pos_of_pos hℓpos Asw).le
          _ = (Csw * C0) * ((q * r).divisors.card : ℝ) ^ 2 * NFamily x z /
              (Real.log x) ^ Asw := by ring
      simpa only [βFamily, ite_eq_left hz] using hmain
    · have hNinactive : NFamily x z = Real.sqrt x := ite_eq_right hz
      have hNnonneg : 0 ≤ NFamily x z := hNinactive.symm ▸ Real.sqrt_nonneg x
      have hβzero : βFamily x z = 0 := ite_eq_right hz
      have hzero : fullDiscrepancy
          ((βFamily x z).filter (fun n : ℕ => Nat.Coprime n r)) q a = 0 := by
        rw [hβzero, Finsupp.filter_zero]
        simp only [fullDiscrepancy, progressionMass, reducedMass,
          Finsupp.support_zero, Finset.sum_empty, zero_div, sub_self]
      rw [hzero, norm_zero]
      exact div_nonneg
        (mul_nonneg
          (mul_nonneg (mul_nonneg hCsw.le hC0pos.le)
            (sq_nonneg (((q * r).divisors.card : ℝ)))) hNnonneg)
        (Real.rpow_pos_of_pos hℓpos Asw).le
  intro A hAsave
  have hinput : ∃ K X : ℝ, 0 < K ∧ X0 ≤ X ∧
      ∀ x : ℝ, X ≤ x → ∀ z : Index,
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        (∑ q ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
            q ∣ (∏ p ∈ I, p) ∧
              Nonempty (DenseDivisibilityWitness
                ⟨max 1 (x ^ δ), by exact le_max_left (1 : ℝ) (x ^ δ)⟩ density q)),
          ‖fullDiscrepancy (finiteConvolution (αFamily x z) (βFamily x z)) q a‖) ≤
            K * x / (Real.log x) ^ A := by
    rcases hdist with ⟨rfl, hI, hII⟩ | ⟨rfl, hI, hII⟩ | ⟨rfl, hI, hII, hIII⟩
    · exact sourceTypeI_II_lowerOrder_dense_uniform_log_saving
        1 sieveOmega δ σdist hω hδ hσdist.1 (Or.inl ⟨rfl, hI⟩) hII
        MFamily NFamily αFamily βFamily c Cf W X0 40 2
        hc hCf hW hX0 hscaleFamily hsupportFamily hcoeffFamily hSWFamily A hAsave
    · exact sourceTypeI_II_lowerOrder_dense_uniform_log_saving
        2 sieveOmega δ σdist hω hδ hσdist.1 (Or.inr ⟨rfl, hI⟩) hII
        MFamily NFamily αFamily βFamily c Cf W X0 40 2
        hc hCf hW hX0 hscaleFamily hsupportFamily hcoeffFamily hSWFamily A hAsave
    · exact sourceTypeI_II_triply_dense_uniform_log_saving_of_deligne hDeligne
        sieveOmega δ σdist hω hδ hσdist.1 hI hII hIII
        MFamily NFamily αFamily βFamily c Cf W X0 40 2
        hc hCf hW hX0 hscaleFamily hsupportFamily hcoeffFamily hSWFamily A hAsave
  obtain ⟨K, X, hK, hXX0, hbound⟩ := hinput
  refine ⟨K, X, hK, hX0.trans hXX0, ?_⟩
  intro x hx Θ' U' η' μU' f' ν Ni' β' hPlower hPupper
    S T hdisj hunion hSne hTne hPSlower hST I hI a ha
  let z : Index := (ν, S, T)
  have hz : Active x z := ⟨hPlower, hPupper, hdisj, hunion, hSne, hTne, hPSlower, hST⟩
  have hfactor : finiteConvolution (αFamily x z) (βFamily x z) =
      (∏ i, slot x ν i).coeff := by
    simp only [αFamily, βFamily, ite_eq_left hz]
    change ((∏ i ∈ T, slot x ν i) * (∏ i ∈ S, slot x ν i)).coeff =
      (∏ i, slot x ν i).coeff
    apply congrArg (fun v : MonoidAlgebra ℂ ℕ => v.coeff)
    rw [← Finset.prod_union hdisj.symm, Finset.union_comm, hunion]
  simpa only [hfactor] using hbound x hx z I hI a ha

open Classical in
theorem heathBrown_term_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (density : ℕ) (hdensity : 1 ≤ density)
    (sieveOmega δ σ σdist : ℝ) (hω : 0 < sieveOmega) (hωupper : sieveOmega < 1 / 12) (hδ : 0 < δ)
    (hσ0 : 1 / 10 < σ) (hσhalf : σ < 1 / 2) (hσgap : 2 * sieveOmega < σ)
    (hσσ : σ < σdist) (hσdistHalf : σdist < 1 / 2)
    (hphysical : 1 / 18 + 28 / 9 * sieveOmega + 2 / 9 * δ < σ)
    (hdist :
      (density = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σdist < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (density = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σdist < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (density = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * σdist < 1 ∧ 64 * sieveOmega + 20 * δ + 2 * σdist < 1))
    (j : ℕ) (hj : 1 ≤ j) (hj20 : j ≤ 20) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ Real.exp 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
        let U : ℝ := (2 * x) ^ (1 / 20 : ℝ)
        let μU := arithmeticFunctionLowCutoff U
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
        let H : ArithmeticFunction ℝ :=
          μU ^ j * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
            ArithmeticFunction.log
        let target : ℕ →₀ ℂ := ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
          Finsupp.single n ((H n : ℝ) : ℂ)
        ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
        ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
          (∑ q ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
                q ∣ (∏ p ∈ I, p) ∧
                  Nonempty (DenseDivisibilityWitness
                    ⟨max 1 (x ^ δ), by exact le_max_left (1 : ℝ) (x ^ δ)⟩ density q)),
            ‖fullDiscrepancy target q a‖) ≤
              K * x / (Real.log x) ^ A := by
  have hθ0 : 0 < (1 / 2 : ℝ) + 2 * sieveOmega := by linarith
  have hθ1 : (1 / 2 : ℝ) + 2 * sieveOmega < 1 := by linarith
  let C0 : ℝ := (2 : ℝ) ^ (41 : ℕ)
  have hC0 : 1 ≤ C0 := one_le_pow₀ one_le_two
  have hC0pos : 0 < C0 := zero_lt_one.trans_le hC0
  intro A hA
  obtain ⟨D, hD, Kb, Xb, hKb, hXb, hboundary⟩ :=
    heathBrown_finite_smooth_box_closedCutoff_discrepancy
      j hj 0 (1 / 2 + 2 * sieveOmega) 2 hθ0 hθ1 (by norm_num) A hA
  let loss : ℕ := 2 * j * (D + 1)
  let Abox : ℝ := A + (loss : ℝ)
  have hAbox : 0 < Abox := add_pos_of_pos_of_nonneg hA (Nat.cast_nonneg loss)
  obtain ⟨K0, X0, hK0, hX0, hzero⟩ :=
    heathBrown_zero_boxes_log_saving density j D hj hj20 sieveOmega δ σ C0 hC0 hσgap hσhalf
      Abox hAbox
  obtain ⟨Ks, Xs, hKs, hXs, hsplit⟩ :=
    heathBrown_split_boxes_log_saving_of_deligne hDeligne density j D hj hj20 hD
      sieveOmega δ σ σdist C0 hω hδ (by linarith) hσhalf hσσ hσdistHalf hC0
      hdist Abox hAbox
  obtain ⟨K3, X3, hK3, hX3, hthree⟩ :=
    heathBrown_three_boxes_log_saving_of_deligne hDeligne density hdensity j D hj hj20 hD
      sieveOmega δ σ C0 hω hωupper hδ hσhalf hC0 hphysical Abox hAbox
  let Kbox : ℝ := K0 + Ks + K3
  have hKbox : 0 < Kbox := add_pos (add_pos hK0 hKs) hK3
  have hgap : 0 < 2 * σ - 1 / 20 := by linarith
  obtain ⟨Xcut, hXcut⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hgap).eventually_gt_atTop
      (2 * (2 : ℝ) ^ (1 / 20 : ℝ) * C0))
  let X : ℝ := max (max (max Xb X0) (max Xs X3)) (max (C0 + 1) Xcut)
  have hXbX : Xb ≤ X :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hX0X : X0 ≤ X :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hXsX : Xs ≤ X :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hX3X : X3 ≤ X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hCX : C0 + 1 ≤ X := (le_max_left _ _).trans (le_max_right _ _)
  have hcutX : Xcut ≤ X := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Kb + (8 : ℝ) ^ (2 * j) * Kbox, X, by positivity,
    ((le_max_left _ _).trans hXb).trans hXbX, ?_⟩
  intro x hx U μU H target I hIprime a ha
  have hxexp : Real.exp 1 ≤ x := ((le_max_left _ _).trans hXb).trans (hXbX.trans hx)
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxexp
  have hxone : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hxexp
  have hlog : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxexp
  have hlogpos : 0 < Real.log x := zero_lt_one.trans_le hlog
  have hC0x : C0 < x := by linarith [hCX.trans hx]
  let Θ : ℝ := 1 + (Real.log x) ^ (-(D : ℝ))
  let η : ℝ → ℝ := fun z =>
    if 0 < z then
      Real.smoothTransition (Real.log z / Real.log Θ + 1) -
        Real.smoothTransition (Real.log z / Real.log Θ)
    else 0
  let M : ℕ := ⌈Real.log (2 * x) / Real.log Θ⌉₊
  let grid : Finset (Fin (2 * j) → ℕ) :=
    Fintype.piFinset (fun _ : Fin (2 * j) => Finset.range (M + 1))
  let scale : (Fin (2 * j) → ℕ) → Fin (2 * j) → ℝ := fun ν i => Θ ^ ν i
  let boxes : Finset (Fin (2 * j) → ℕ) := grid.filter (fun ν =>
    x / Θ ^ (2 * j) ≤ (∏ i, scale ν i) ∧
      (∏ i, scale ν i) ≤ (2 * x) * Θ ^ (2 * j))
  let f : Fin (2 * j) → ArithmeticFunction ℝ := fun i =>
    if i.val < j then μU else if i.val + 1 = 2 * j then
      ArithmeticFunction.log else ArithmeticFunction.zeta
  let β : (Fin (2 * j) → ℕ) → Fin (2 * j) → MonoidAlgebra ℂ ℕ := fun ν i =>
    ∑ n ∈ Finset.Icc 1 ⌊Θ * scale ν i⌋₊,
      MonoidAlgebra.single n (((η ((n : ℝ) / scale ν i) * f i n : ℝ) : ℂ))
  let S := (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
                q ∣ (∏ p ∈ I, p) ∧
                  Nonempty (DenseDivisibilityWitness
                    ⟨max 1 (x ^ δ), by exact le_max_left (1 : ℝ) (x ^ δ)⟩ density q))
  have hS : S ⊆ Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊ := Finset.filter_subset _ _
  have hprimitive (q : ℕ) (hq : q ∈ S) : Nat.Coprime a q :=
    ha.of_dvd_right (Finset.mem_filter.mp hq).2.1
  have hboundary' : (∑ q ∈ S,
      ‖fullDiscrepancy target q a -
        ∑ ν ∈ boxes, fullDiscrepancy (∏ i, β ν i).coeff q a‖) ≤
        Kb * x / (Real.log x) ^ A := by
    have hh := hboundary x (hXbX.trans hx) x (2 * x) U 0
      (by linarith) (by linarith) le_rfl (by norm_num) (by norm_num)
      S hS (fun _ => a) hprimitive
    simpa only [neg_zero, Real.rpow_eq_pow, Real.rpow_zero, mul_one, one_mul, pow_zero] using hh
  have hΘ : 1 < Θ := lt_add_of_pos_right 1 (Real.rpow_pos_of_pos hlogpos _)
  have hΘtwo : Θ ≤ 2 := by
    have hh := Real.rpow_le_one_of_one_le_of_nonpos hlog
      (neg_nonpos.mpr (Nat.cast_nonneg D))
    change 1 + (Real.log x) ^ (-(D : ℝ)) ≤ 2
    linarith
  have hΘpow : Θ ^ (2 * j) ≤ (2 : ℝ) ^ (40 : ℕ) :=
    (pow_le_pow_left₀ (zero_lt_one.trans hΘ).le hΘtwo (2 * j)).trans
      (pow_le_pow_right₀ one_le_two (by omega))
  have hΘpowC : Θ ^ (2 * j) ≤ C0 := hΘpow.trans (by norm_num [C0])
  have hscale (ν : Fin (2 * j) → ℕ) (i : Fin (2 * j)) : 1 ≤ scale ν i :=
    one_le_pow₀ hΘ.le
  have hcutlarge : 2 * U < x ^ (2 * σ) / C0 := by
    apply (lt_div_iff₀ hC0pos).2
    calc
      2 * U * C0 = (2 * (2 : ℝ) ^ (1 / 20 : ℝ) * C0) * x ^ (1 / 20 : ℝ) := by
        dsimp only [U]
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hxpos.le]
        ring
      _ < x ^ (2 * σ - 1 / 20) * x ^ (1 / 20 : ℝ) :=
        mul_lt_mul_of_pos_right (hXcut x (hcutX.trans hx))
          (Real.rpow_pos_of_pos hxpos _)
      _ = x ^ (2 * σ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
  have hboxes (ν : Fin (2 * j) → ℕ) (hν : ν ∈ boxes) :
      (∑ q ∈ S, ‖fullDiscrepancy (∏ i, β ν i).coeff q a‖) ≤
        Kbox * x / (Real.log x) ^ Abox := by
    obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hν
    have hboxlo : x / C0 ≤ ∏ i, scale ν i :=
      (div_le_div_of_nonneg_left hxpos.le (pow_pos (zero_lt_one.trans hΘ) _)
        hΘpowC).trans hlo
    have hboxhi : (∏ i, scale ν i) ≤ C0 * x := by
      calc
        (∏ i, scale ν i) ≤ (2 * x) * Θ ^ (2 * j) := hhi
        _ ≤ (2 * x) * (2 : ℝ) ^ (40 : ℕ) :=
          mul_le_mul_of_nonneg_left hΘpow (by positivity)
        _ = C0 * x := by norm_num [C0]; ring
    by_cases hprod : (∏ i, β ν i) = 0
    · simp only [hprod, MonoidAlgebra.coeff_zero, fullDiscrepancy,
        progressionMass, reducedMass, Finsupp.support_zero, Finset.sum_empty,
        zero_div, sub_zero, norm_zero, Finset.sum_const_zero]
      positivity
    have hβ (i : Fin (2 * j)) : β ν i ≠ 0 := fun hi =>
      hprod (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    obtain ⟨_, _, hμ⟩ := heathBrown_geometric_slots_support_norm j Θ U x C0
      (scale ν) hΘ hΘtwo hxexp hC0x.le (hscale ν) hboxhi
    have hsmooth (i : Fin (2 * j))
        (hi : x ^ (2 * σ) / C0 ≤ scale ν i) : j ≤ i.val := by
      by_contra hn
      exact (not_le_of_gt hcutlarge) (hi.trans (hμ i (lt_of_not_ge hn) (hβ i)))
    have hconstant {K : ℝ} (hK : K ≤ Kbox) :
        K * x / (Real.log x) ^ Abox ≤ Kbox * x / (Real.log x) ^ Abox :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK hxpos.le)
        (Real.rpow_nonneg hlogpos.le _)
    rcases heathBrown_scale_trichotomy σ C0 x hσ0 hσhalf hC0 hC0x
        (scale ν) (hscale ν) hboxlo hboxhi with hlarge | hsplitCase | hthreeCase
    · obtain ⟨i, hi⟩ := hlarge
      have hismooth : j ≤ i.val := hsmooth i
        ((div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hxone (by linarith : 2 * σ ≤ 1 / 2 + σ))
          hC0pos.le).trans hi)
      exact (hzero x (hX0X.trans hx) ν hboxhi i hismooth hi I a ha).trans
        (hconstant (by dsimp only [Kbox]; linarith))
    · obtain ⟨G, T, hGT, hcover, hG, hT, hGlo, hGTscale, _⟩ := hsplitCase
      exact (hsplit x (hXsX.trans hx) ν hboxlo hboxhi G T hGT hcover hG hT
        hGlo hGTscale I hIprime a ha).trans
          (hconstant (by dsimp only [Kbox]; linarith))
    · obtain ⟨i₁, i₂, i₃, h12, h13, h23, hlower, hscale12, hscale23,
        hupper, hpair12, hpair13, hpair23⟩ := hthreeCase
      exact (hthree x (hX3X.trans hx) ν hboxlo hboxhi i₁ i₂ i₃ h12 h13 h23
        (hsmooth i₁ hlower) (hsmooth i₂ (hlower.trans hscale12))
        (hsmooth i₃ (hlower.trans (hscale12.trans hscale23)))
        hpair12 hpair13 hpair23 (hscale12.trans (hscale23.trans hupper))
        (hscale23.trans hupper) hupper I hIprime a ha).trans
          (hconstant (by dsimp only [Kbox]; linarith))
  have hcard : (boxes.card : ℝ) ≤
      (8 : ℝ) ^ (2 * j) * (Real.log x) ^ loss :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans
      (heathBrown_geometric_grid_card_bound (2 * j) D x hxexp)
  have hlogcancel : (Real.log x) ^ loss / (Real.log x) ^ Abox =
      1 / (Real.log x) ^ A := by
    dsimp only [Abox]
    rw [Real.rpow_add hlogpos, Real.rpow_natCast]
    simpa only [one_mul] using mul_div_mul_right (1 : ℝ)
      ((Real.log x) ^ A) (pow_ne_zero loss hlogpos.ne')
  have hsumBoxes : (∑ ν ∈ boxes, ∑ q ∈ S,
      ‖fullDiscrepancy (∏ i, β ν i).coeff q a‖) ≤
        (8 : ℝ) ^ (2 * j) * Kbox * x / (Real.log x) ^ A := by
    calc
      (∑ ν ∈ boxes, ∑ q ∈ S, ‖fullDiscrepancy (∏ i, β ν i).coeff q a‖) ≤
          (boxes.card : ℝ) * (Kbox * x / (Real.log x) ^ Abox) := by
        simpa only [nsmul_eq_mul] using
          Finset.sum_le_card_nsmul boxes
            (fun ν => ∑ q ∈ S, ‖fullDiscrepancy (∏ i, β ν i).coeff q a‖)
            (Kbox * x / (Real.log x) ^ Abox) hboxes
      _ ≤ ((8 : ℝ) ^ (2 * j) * (Real.log x) ^ loss) *
          (Kbox * x / (Real.log x) ^ Abox) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((8 : ℝ) ^ (2 * j) * Kbox * x) *
          ((Real.log x) ^ loss / (Real.log x) ^ Abox) := by ring
      _ = (8 : ℝ) ^ (2 * j) * Kbox * x / (Real.log x) ^ A := by
        rw [hlogcancel]
        ring
  calc
    (∑ q ∈ S, ‖fullDiscrepancy target q a‖) ≤
        ∑ q ∈ S, (‖fullDiscrepancy target q a -
          ∑ ν ∈ boxes, fullDiscrepancy (∏ i, β ν i).coeff q a‖ +
          ∑ ν ∈ boxes, ‖fullDiscrepancy (∏ i, β ν i).coeff q a‖) := by
      apply Finset.sum_le_sum
      intro q _
      calc
        ‖fullDiscrepancy target q a‖ =
            ‖(fullDiscrepancy target q a -
              ∑ ν ∈ boxes, fullDiscrepancy (∏ i, β ν i).coeff q a) +
              ∑ ν ∈ boxes, fullDiscrepancy (∏ i, β ν i).coeff q a‖ := by
          rw [sub_add_cancel]
        _ ≤ ‖fullDiscrepancy target q a -
              ∑ ν ∈ boxes, fullDiscrepancy (∏ i, β ν i).coeff q a‖ +
              ‖∑ ν ∈ boxes, fullDiscrepancy (∏ i, β ν i).coeff q a‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_sum_le _ _
    _ = (∑ q ∈ S, ‖fullDiscrepancy target q a -
          ∑ ν ∈ boxes, fullDiscrepancy (∏ i, β ν i).coeff q a‖) +
          ∑ ν ∈ boxes, ∑ q ∈ S, ‖fullDiscrepancy (∏ i, β ν i).coeff q a‖ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ ≤ Kb * x / (Real.log x) ^ A +
        (8 : ℝ) ^ (2 * j) * Kbox * x / (Real.log x) ^ A :=
      (add_le_add) hboundary' hsumBoxes
    _ = (Kb + (8 : ℝ) ^ (2 * j) * Kbox) * x / (Real.log x) ^ A := by ring

open Classical in
theorem heathBrown_pure_power_dense_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (density : ℕ) (hdensity : 1 ≤ density)
    (sieveOmega δ σ σdist : ℝ) (hω : 0 < sieveOmega) (hωupper : sieveOmega < 1 / 12) (hδ : 0 < δ)
    (hσ0 : 1 / 10 < σ) (hσhalf : σ < 1 / 2) (hσgap : 2 * sieveOmega < σ)
    (hσσ : σ < σdist) (hσdistHalf : σdist < 1 / 2)
    (hphysical : 1 / 18 + 28 / 9 * sieveOmega + 2 / 9 * δ < σ)
    (hdist :
      (density = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σdist < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (density = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σdist < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (density = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * σdist < 1 ∧ 64 * sieveOmega + 20 * δ + 2 * σdist < 1)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ Real.exp 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let Λx : ℕ →₀ ℂ :=
          ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            Finsupp.single n ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
        (∑ q ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
                q ∣ (∏ p ∈ I, p) ∧
                  Nonempty (DenseDivisibilityWitness
                    ⟨max 1 (x ^ δ), by exact le_max_left (1 : ℝ) (x ^ δ)⟩ density q)),
          ‖fullDiscrepancy Λx q a‖) ≤ K * x / (Real.log x) ^ A := by
  intro A hAsave
  have hterms (i : Fin 20) :=
    heathBrown_term_log_saving_of_deligne hDeligne density hdensity
      sieveOmega δ σ σdist hω hωupper hδ hσ0 hσhalf hσgap hσσ hσdistHalf hphysical hdist
      (i.val + 1) (Nat.succ_pos i.val) (Nat.succ_le_of_lt i.isLt) A hAsave
  choose K X hK hX hterm using hterms
  let C : ℝ := ∑ i : Fin 20, (Nat.choose 20 (i.val + 1) : ℝ) * K i
  let Xmax : ℝ := (Finset.univ : Finset (Fin 20)).sup' Finset.univ_nonempty X
  have hC : 0 < C := by
    dsimp only [C]
    apply Finset.sum_pos
    · intro i _hi
      exact mul_pos
        (Nat.cast_pos.mpr (Nat.choose_pos (Nat.succ_le_of_lt i.isLt))) (hK i)
    · exact Finset.univ_nonempty
  have hXi (i : Fin 20) : X i ≤ Xmax :=
    Finset.le_sup' X (Finset.mem_univ i)
  have hXmax : Real.exp 1 ≤ Xmax := (hX (0 : Fin 20)).trans (hXi 0)
  refine ⟨C, Xmax, hC, hXmax, ?_⟩
  intro x hx I hI a ha Λx
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le (hXmax.trans hx)
  have htwo : 0 ≤ 2 * x := mul_nonneg zero_le_two hxpos.le
  let U : ℝ := (2 * x) ^ (1 / 20 : ℝ)
  let μU := arithmeticFunctionLowCutoff U
    (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  let H : ℕ → ArithmeticFunction ℝ := fun j =>
    μU ^ (j + 1) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ j *
      ArithmeticFunction.log
  let T : ℕ → ℕ →₀ ℂ := fun j =>
    ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊, Finsupp.single n ((H j n : ℝ) : ℂ)
  let Q : Finset ℕ := (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
                q ∣ (∏ p ∈ I, p) ∧
                  Nonempty (DenseDivisibilityWitness
                    ⟨max 1 (x ^ δ), by exact le_max_left (1 : ℝ) (x ^ δ)⟩ density q))
  have hU : 0 ≤ U := Real.rpow_nonneg htwo _
  have hUpow : U ^ 20 = 2 * x := by
    dsimp only [U]
    rw [← Real.rpow_mul_natCast htwo (1 / 20 : ℝ) 20]
    norm_num
  have hHB := sum_norm_closed_heathBrown_discrepancy_le
    20 (by norm_num) U x hU hxpos.le hUpow.symm.le Q (fun _ => a)
  change (∑ q ∈ Q, ‖fullDiscrepancy Λx q a‖) ≤
    ∑ j ∈ Finset.range 20, (Nat.choose 20 (j + 1) : ℝ) *
      ∑ q ∈ Q, ‖fullDiscrepancy (T j) q a‖ at hHB
  rw [← Fin.sum_univ_eq_sum_range] at hHB
  have hT (i : Fin 20) :
      (∑ q ∈ Q, ‖fullDiscrepancy (T i.val) q a‖) ≤
        K i * x / (Real.log x) ^ A := by
    simpa only [Q, T, H, μU, U, Nat.add_sub_cancel] using
      hterm i x ((hXi i).trans hx) I hI a ha
  change (∑ q ∈ Q, ‖fullDiscrepancy Λx q a‖) ≤ C * x / (Real.log x) ^ A
  calc
    (∑ q ∈ Q, ‖fullDiscrepancy Λx q a‖) ≤
        ∑ i : Fin 20, (Nat.choose 20 (i.val + 1) : ℝ) *
          ∑ q ∈ Q, ‖fullDiscrepancy (T i.val) q a‖ := hHB
    _ ≤ ∑ i : Fin 20, (Nat.choose 20 (i.val + 1) : ℝ) *
        (K i * x / (Real.log x) ^ A) := by
      apply Finset.sum_le_sum
      intro i _hi
      exact mul_le_mul_of_nonneg_left (hT i) (Nat.cast_nonneg _)
    _ = C * x / (Real.log x) ^ A := by
      simp only [C, Finset.sum_mul, Finset.sum_div, mul_div_assoc, mul_assoc]

open Classical in
theorem heathBrown_pure_power_mpz3_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (sieveOmega δ : ℝ) (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hrange : 240 * sieveOmega + 80 * δ < 3) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ Real.exp 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let Λx : ℕ →₀ ℂ :=
          ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            Finsupp.single n ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
        (∑ q ∈ tripleSourceModuli
            ⟨max 1 (x ^ δ), by exact le_max_left (1 : ℝ) (x ^ δ)⟩
            ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊ I,
          ‖fullDiscrepancy Λx q a‖) ≤ K * x / (Real.log x) ^ A := by
  let u : ℝ := 3 - 240 * sieveOmega - 80 * δ
  let σ : ℝ := 1 / 10 + u / 40
  obtain ⟨hu0, hu3, hmarginI, hmarginII, hmarginIII,
    hI, hII, hIII, hσidentity, hσlower, hσgap, hσ0, hσhalf,
    hω80, hω12, hδ80, hδlevel, hσdifference, hσ2ω, _⟩ :=
    source_mpz3_parameter_choice sieveOmega δ hω hδ hrange
  change 0 < u at hu0
  change u < 3 at hu3
  change 1 - 48 * sieveOmega - 16 * δ - 4 * σ = u / 10 at hmarginII
  change 1 - 64 * sieveOmega - 20 * δ - 2 * σ = 13 * u / 60 + 4 * δ / 3 at hmarginIII
  change (1 / 10 : ℝ) < σ at hσ0
  change σ < 1 / 2 at hσhalf
  change 2 * sieveOmega < σ at hσ2ω
  let σdist : ℝ := σ + u / 100
  have hσσ : σ < σdist := lt_add_of_pos_right _ (div_pos hu0 (by norm_num))
  have hσdistHalf : σdist < 1 / 2 := by
    dsimp only [σdist, σ]
    linarith
  have hII' : 48 * sieveOmega + 16 * δ + 4 * σdist < 1 := by
    dsimp only [σdist]
    linarith
  have hIII' : 64 * sieveOmega + 20 * δ + 2 * σdist < 1 := by
    dsimp only [σdist]
    linarith
  have hphysical : 1 / 18 + 28 / 9 * sieveOmega + 2 / 9 * δ < σ := by linarith
  exact heathBrown_pure_power_dense_log_saving_of_deligne hDeligne 3 (by norm_num)
    sieveOmega δ σ σdist hω hω12 hδ hσ0 hσhalf hσ2ω hσσ hσdistHalf hphysical
    (Or.inr (Or.inr ⟨rfl, hI, hII', hIII'⟩))

open Classical in
theorem source_mpz3_coherent_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (sieveOmega δ : ℝ) (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hrange : 240 * sieveOmega + 80 * δ < 3)
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Filter.Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x)
      Filter.atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ 1 < X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ),
        (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let Λx : ℕ →₀ ℂ :=
          ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            Finsupp.single n ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
        let Q : Finset ℕ :=
          (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter
            (fun q => q ∣ ∏ p ∈ I, p ∧
              Nonempty (DenseDivisibilityWitness Y 3 q))
        (∑ q ∈ Q, ‖fullDiscrepancy Λx q a‖) ≤
          K * x / (Real.log x) ^ A := by
  have hparameters := source_mpz3_parameter_choice sieveOmega δ hω hδ hrange
  dsimp only at hparameters
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ω', δ', hωretreat, hδretreat, hretreat⟩ := hparameters
  have hω' : 0 < ω' := hω.trans hωretreat
  have hδ' : 0 < δ' := hδ.trans hδretreat
  exact heathBrown_subpower_log_saving_of_retreat
    3 sieveOmega δ ω' δ' hωretreat hδretreat.le
    (heathBrown_pure_power_mpz3_log_saving_of_deligne
      hDeligne ω' δ' hω' hδ' hretreat) L0 hL0 hL0sub

open Classical in
theorem source_mpz_lowerOrder_coherent_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (density : ℕ)
    (sieveOmega δ σ : ℝ) (hω : 0 < sieveOmega) (hωupper : sieveOmega < 1 / 4)
    (hδ : 0 < δ) (hδupper : δ < 1 / 4 + sieveOmega)
    (hσ0 : 1 / 10 < σ) (hσhalf : σ < 1 / 2) (hσgap : 2 * sieveOmega < σ)
    (hI : (density = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σ < 1) ∨
      (density = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σ < 1))
    (hII : 68 * sieveOmega + 14 * δ < 1)
    (hIII : 1 / 18 + 28 / 9 * sieveOmega + 2 / 9 * δ < σ)
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Filter.Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x)
      Filter.atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ 1 < X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ),
        (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let Λx : ℕ →₀ ℂ :=
          ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            Finsupp.single n ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
        let Q : Finset ℕ :=
          (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter
            (fun q => q ∣ ∏ p ∈ I, p ∧
              Nonempty (DenseDivisibilityWitness Y density q))
        (∑ q ∈ Q, ‖fullDiscrepancy Λx q a‖) ≤
          K * x / (Real.log x) ^ A := by
  have hdensity : 1 ≤ density := by
    rcases hI with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  obtain ⟨ω', δ', σdist, hωretreat, hδretreat, hω', hδ', hωupper', _hδupper',
    hσσ, hσdistHalf, hσgap', hI', hII', hIII'⟩ :=
      lowerOrder_mpz_parameter_retreat density sieveOmega δ σ hω hδ hωupper hδupper
        hσhalf hσgap hI hII hIII
  have hdist :
      (density = 1 ∧ 54 * ω' + 15 * δ' + 5 * σdist < 1 ∧ 68 * ω' + 14 * δ' < 1) ∨
      (density = 2 ∧ 56 * ω' + 16 * δ' + 4 * σdist < 1 ∧ 68 * ω' + 14 * δ' < 1) ∨
      (density = 3 ∧ 72 * ω' + 24 * δ' < 1 ∧
        48 * ω' + 16 * δ' + 4 * σdist < 1 ∧ 64 * ω' + 20 * δ' + 2 * σdist < 1) := by
    rcases hI' with ⟨hd, hi⟩ | ⟨hd, hi⟩
    · exact Or.inl ⟨hd, hi, hII'⟩
    · exact Or.inr (Or.inl ⟨hd, hi, hII'⟩)
  exact heathBrown_subpower_log_saving_of_retreat
    density sieveOmega δ ω' δ' hωretreat hδretreat.le
    (heathBrown_pure_power_dense_log_saving_of_deligne hDeligne density hdensity
      ω' δ' σ σdist hω' hωupper' hδ' hσ0 hσhalf hσgap' hσσ hσdistHalf hIII' hdist)
    L0 hL0 hL0sub

open Classical in
theorem source_mpz1_coherent_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (sieveOmega δ σ : ℝ) (hω : 0 < sieveOmega) (hωupper : sieveOmega < 1 / 4)
    (hδ : 0 < δ) (hδupper : δ < 1 / 4 + sieveOmega)
    (hσ0 : 1 / 10 < σ) (hσhalf : σ < 1 / 2) (hσgap : 2 * sieveOmega < σ)
    (hI : 54 * sieveOmega + 15 * δ + 5 * σ < 1)
    (hII : 68 * sieveOmega + 14 * δ < 1)
    (hIII : 1 / 18 + 28 / 9 * sieveOmega + 2 / 9 * δ < σ)
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Filter.Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x)
      Filter.atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ 1 < X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ),
        (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let Λx : ℕ →₀ ℂ :=
          ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            Finsupp.single n ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
        let Q : Finset ℕ :=
          (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter
            (fun q => q ∣ ∏ p ∈ I, p ∧
              Nonempty (DenseDivisibilityWitness Y 1 q))
        (∑ q ∈ Q, ‖fullDiscrepancy Λx q a‖) ≤
          K * x / (Real.log x) ^ A :=
  source_mpz_lowerOrder_coherent_log_saving_of_deligne hDeligne 1
    sieveOmega δ σ hω hωupper hδ hδupper hσ0 hσhalf hσgap
    (Or.inl ⟨rfl, hI⟩) hII hIII L0 hL0 hL0sub

open Classical in
theorem source_mpz2_coherent_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (sieveOmega δ σ : ℝ) (hω : 0 < sieveOmega) (hωupper : sieveOmega < 1 / 4)
    (hδ : 0 < δ) (hδupper : δ < 1 / 4 + sieveOmega)
    (hσ0 : 1 / 10 < σ) (hσhalf : σ < 1 / 2) (hσgap : 2 * sieveOmega < σ)
    (hI : 56 * sieveOmega + 16 * δ + 4 * σ < 1)
    (hII : 68 * sieveOmega + 14 * δ < 1)
    (hIII : 1 / 18 + 28 / 9 * sieveOmega + 2 / 9 * δ < σ)
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Filter.Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x)
      Filter.atTop (nhds 0)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ 1 < X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ),
        (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let Λx : ℕ →₀ ℂ :=
          ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            Finsupp.single n ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
        let Q : Finset ℕ :=
          (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter
            (fun q => q ∣ ∏ p ∈ I, p ∧
              Nonempty (DenseDivisibilityWitness Y 2 q))
        (∑ q ∈ Q, ‖fullDiscrepancy Λx q a‖) ≤
          K * x / (Real.log x) ^ A :=
  source_mpz_lowerOrder_coherent_log_saving_of_deligne hDeligne 2
    sieveOmega δ σ hω hωupper hδ hδupper hσ0 hσhalf hσgap
    (Or.inr ⟨rfl, hI⟩) hII hIII L0 hL0 hL0sub

open Classical in
theorem source_mpz3_coherent_divisor_weight_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (sieveOmega δ : ℝ) (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hrange : 240 * sieveOmega + 80 * δ < 3)
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Filter.Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x)
      Filter.atTop (nhds 0)) (J : ℕ) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ 1 < X ∧
      ∀ x : ℝ, X ≤ x → ∀ Y : Set.Ici (1 : ℝ),
        (Y : ℝ) = x ^ δ →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        let Λx : ℕ →₀ ℂ :=
          ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            Finsupp.single n ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
        let Q : Finset ℕ :=
          (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter
            (fun q => q ∣ ∏ p ∈ I, p ∧
              Nonempty (DenseDivisibilityWitness Y 3 q))
        (∑ q ∈ Q, (q.divisors.card : ℝ) ^ J * ‖fullDiscrepancy Λx q a‖) ≤
          K * x / (Real.log x) ^ A := by
  intro A hA
  let θ : ℝ := 3 / 4 + sieveOmega
  let γ : ℝ := θ - (1 / 2 + 2 * sieveOmega)
  let Lamp : ℝ := 1 + Real.log 2
  have hωbound : sieveOmega < (1 / 80 : ℝ) := by linarith only [hrange, hδ]
  have hθ0 : 0 < θ := by dsimp only [θ]; linarith
  have hθ1 : θ < 1 := by dsimp only [θ]; linarith
  have hγ : 0 < γ := by dsimp only [γ, θ]; linarith
  have hLamp : 0 < Lamp := by
    dsimp only [Lamp]
    linarith only [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  obtain ⟨P, Kg, hKg, hgrowth⟩ :=
    weighted_fullDiscrepancy_positiveSupport_log_growth
      θ hθ0 hθ1 0 (2 * J) 1 2 (by norm_num)
  have hrequested : 0 < 2 * A + (P : ℝ) := by positivity
  obtain ⟨Ks, Xs, hKs, hXs, hsmall⟩ :=
    source_mpz3_coherent_log_saving_of_deligne hDeligne sieveOmega δ hω hδ hrange
      L0 hL0 hL0sub (2 * A + (P : ℝ)) hrequested
  have hsubpower : ∀ᶠ x : ℝ in Filter.atTop, L0 x ≤ x ^ γ := by
    have hsmallL := (tendsto_order.mp hL0sub).2 γ hγ
    filter_upwards [hsmallL, Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hx0 : 0 < x := zero_lt_one.trans hx1
    apply (Real.log_le_log_iff (hL0 x) (Real.rpow_pos_of_pos hx0 γ)).mp
    rw [Real.log_rpow hx0]
    exact ((div_lt_iff₀ (Real.log_pos hx1)).mp hx).le
  obtain ⟨Xr, hXr⟩ := Filter.eventually_atTop.mp hsubpower
  let X : ℝ := max Xs (max (Real.exp 1) Xr)
  refine ⟨Ks + Kg * Lamp, X, by positivity,
    hXs.trans_le (le_max_left _ _), ?_⟩
  intro x hx Y hY I hI a ha Λx Q
  have hxxs : Xs ≤ x := (le_max_left _ _).trans hx
  have hxexp : Real.exp 1 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxxr : Xr ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxexp
  have hlog : 0 < Real.log x :=
    zero_lt_one.trans_le ((Real.le_log_iff_exp_le hxpos).mpr hxexp)
  have hcutoff : x ^ (1 / 2 + 2 * sieveOmega) * L0 x ≤ x ^ θ := by
    calc
      _ ≤ x ^ (1 / 2 + 2 * sieveOmega) * x ^ γ :=
        mul_le_mul_of_nonneg_left (hXr x hxxr) (Real.rpow_nonneg hxpos.le _)
      _ = x ^ ((1 / 2 + 2 * sieveOmega) + γ) := (Real.rpow_add hxpos _ _).symm
      _ = x ^ θ := by congr 1; dsimp only [γ]; ring
  have hQ : Q ⊆ Finset.Icc 1 ⌊x ^ θ⌋₊ := by
    intro q hq
    have hmem := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    exact Finset.mem_Icc.mpr ⟨hmem.1, hmem.2.trans (Nat.floor_mono hcutoff)⟩
  have hcoherent : ∀ q ∈ Q, Nat.Coprime a q := by
    intro q hq
    exact ha.of_dvd_right (Finset.mem_filter.mp hq).2.1
  have hΛ := vonMangoldt_closedInterval_support_and_envelope x hxexp
  change (∀ n ∈ Λx.support, 0 < n ∧ (n : ℝ) ≤ 2 * x) ∧
      (∀ n ∈ Λx.support, ‖Λx n‖ ≤ Lamp * Real.log x) at hΛ
  have hcrude :
      (∑ q ∈ Q, (q.divisors.card : ℝ) ^ (2 * J) * ‖fullDiscrepancy Λx q a‖) ≤
        (Kg * Lamp) * x * (Real.log x) ^ P := by
    have hg := hgrowth x hxexp Lamp hLamp.le Q hQ (fun _ => a)
      hcoherent Λx hΛ.1 (fun n hn => by
        simpa only [pow_zero, mul_one, Real.rpow_one] using hΛ.2 n hn)
    simpa only [mul_assoc] using hg
  have hraw :
      (∑ q ∈ Q, ‖fullDiscrepancy Λx q a‖) ≤
        Ks * x / (Real.log x) ^ (2 * A + (P : ℝ)) :=
    hsmall x hxxs Y hY I hI a ha
  exact sum_divisor_weighted_log_saving_of_two_bounds
    Q J (fun q => ‖fullDiscrepancy Λx q a‖) (fun q _ => norm_nonneg _)
    x (Real.log x) A Ks (Kg * Lamp) P hxpos.le hlog hKs (mul_pos hKg hLamp)
    hraw hcrude

open Classical in
theorem source_mpz3_primeIndicator_coherent_divisor_weight_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (sieveOmega δ : ℝ) (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hrange : 240 * sieveOmega + 80 * δ < 3)
    (θ₀ δ₀ : ℝ) (hθ₀ : 0 < θ₀) (hθ : θ₀ < 1 / 2 + 2 * sieveOmega)
    (hδ₀ : 0 < δ₀) (hδgap : δ₀ < δ)
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Filter.Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x)
      Filter.atTop (nhds 0)) (J : ℕ) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ,
      0 < K ∧ Real.exp 1 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      ∀ u v : ℝ, x ≤ u → u ≤ v → v ≤ 2 * x →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        (∑ q ∈ (Finset.Icc 1 ⌊x ^ θ₀ * L0 x⌋₊).filter (fun q =>
          q ∣ ∏ p ∈ I, p ∧
          Nonempty (DenseDivisibilityWitness
            ⟨max 1 (x ^ δ₀), le_max_left (1 : ℝ) (x ^ δ₀)⟩ 3 q)),
          (q.divisors.card : ℝ) ^ J *
            ‖fullDiscrepancy
              (∑ n ∈ Finset.Icc ⌈u⌉₊ ⌊v⌋₊,
                Finsupp.single n (if n.Prime then (1 : ℂ) else 0)) q a‖) ≤
            K * x / (Real.log x) ^ A := by
  let θ₁ : ℝ := 1 / 2 + 2 * sieveOmega
  have hωsmall : sieveOmega < (1 / 80 : ℝ) := by linarith only [hrange, hδ]
  have hθsmall : θ₀ < 2 / 3 := by linarith only [hθ, hωsmall]
  have hDyadic : ∀ A : ℝ, 0 < A → ∃ K X : ℝ,
      0 < K ∧ Real.exp 1 ≤ X ∧ ∀ y : ℝ, X ≤ y →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        (∑ q ∈ (Finset.Icc 1 ⌊y ^ θ₁⌋₊).filter (fun q =>
          q ∣ ∏ p ∈ I, p ∧
          Nonempty (DenseDivisibilityWitness
            ⟨max 1 (y ^ δ), le_max_left (1 : ℝ) (y ^ δ)⟩ 3 q)),
          ‖fullDiscrepancy
            (∑ n ∈ Finset.Icc ⌈y⌉₊ ⌊2 * y⌋₊,
              Finsupp.single n ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) q a‖) ≤
            K * y / (Real.log y) ^ A := by
    intro A hA
    obtain ⟨K, X, hK, hX, hs⟩ := source_mpz3_coherent_log_saving_of_deligne
      hDeligne sieveOmega δ hω hδ hrange (fun _ => 1) (fun _ => zero_lt_one)
      (by simpa only [Real.log_one, zero_div] using
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (0 : ℝ))
          Filter.atTop (nhds 0))) A hA
    refine ⟨K, max X (Real.exp 1), hK, le_max_right _ _, ?_⟩
    intro y hy I hI a ha
    have hys : X ≤ y := (le_max_left _ _).trans hy
    have hyexp : Real.exp 1 ≤ y := (le_max_right _ _).trans hy
    have hyone : 1 ≤ y :=
      (Real.one_le_exp_iff.mpr zero_le_one).trans hyexp
    have hyδ : 1 ≤ y ^ δ := Real.one_le_rpow hyone hδ.le
    let Y : Set.Ici (1 : ℝ) :=
      ⟨max 1 (y ^ δ), le_max_left (1 : ℝ) (y ^ δ)⟩
    have hY : (Y : ℝ) = y ^ δ := max_eq_right hyδ
    have h := hs y hys Y hY I hI a ha
    simpa only [Y, θ₁, mul_one] using h
  have h := primeIndicator_subpower_shifted_log_saving_of_dyadic
    3 θ₀ θ₁ δ₀ δ hθ₀ hθ hδ₀ hδgap hθsmall hDyadic L0 hL0 hL0sub J 0
  simpa only [Nat.cast_zero, add_zero] using h

open Classical in
theorem source_mpz_lowerOrder_primeIndicator_coherent_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (density : ℕ)
    (sieveOmega δ σ : ℝ) (hω : 0 < sieveOmega) (hωupper : sieveOmega < 1 / 4)
    (hδ : 0 < δ) (hδupper : δ < 1 / 4 + sieveOmega)
    (hσ0 : 1 / 10 < σ) (hσhalf : σ < 1 / 2) (hσgap : 2 * sieveOmega < σ)
    (hI : (density = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σ < 1) ∨
      (density = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σ < 1))
    (hII : 68 * sieveOmega + 14 * δ < 1)
    (hIII : 1 / 18 + 28 / 9 * sieveOmega + 2 / 9 * δ < σ)
    (θ₀ δ₀ : ℝ) (hθ₀ : 0 < θ₀) (hθ : θ₀ < 1 / 2 + 2 * sieveOmega)
    (hδ₀ : 0 < δ₀) (hδgap : δ₀ < δ)
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Filter.Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x)
      Filter.atTop (nhds 0)) (J h : ℕ) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ,
      0 < K ∧ Real.exp 1 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      ∀ u v : ℝ, x ≤ u → u ≤ v → v ≤ 2 * x →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        (∑ q ∈ (Finset.Icc 1 ⌊x ^ θ₀ * L0 x⌋₊).filter (fun q =>
          q ∣ ∏ p ∈ I, p ∧
          Nonempty (DenseDivisibilityWitness
            ⟨max 1 (x ^ δ₀), le_max_left (1 : ℝ) (x ^ δ₀)⟩ density q)),
          (q.divisors.card : ℝ) ^ J *
            ‖fullDiscrepancy
              (∑ n ∈ Finset.Icc ⌈u + (h : ℝ)⌉₊ ⌊v + (h : ℝ)⌋₊,
                Finsupp.single n (if n.Prime then (1 : ℂ) else 0)) q a‖) ≤
            K * x / (Real.log x) ^ A := by
  let θ₁ : ℝ := 1 / 2 + 2 * sieveOmega
  have hωsmall : sieveOmega < (1 / 12 : ℝ) := by linarith only [hII, hδ]
  have hθsmall : θ₀ < 2 / 3 := by linarith only [hθ, hωsmall]
  have hDyadic : ∀ A : ℝ, 0 < A → ∃ K X : ℝ,
      0 < K ∧ Real.exp 1 ≤ X ∧ ∀ y : ℝ, X ≤ y →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        (∑ q ∈ (Finset.Icc 1 ⌊y ^ θ₁⌋₊).filter (fun q =>
          q ∣ ∏ p ∈ I, p ∧
          Nonempty (DenseDivisibilityWitness
            ⟨max 1 (y ^ δ), le_max_left (1 : ℝ) (y ^ δ)⟩ density q)),
          ‖fullDiscrepancy
            (∑ n ∈ Finset.Icc ⌈y⌉₊ ⌊2 * y⌋₊,
              Finsupp.single n ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) q a‖) ≤
            K * y / (Real.log y) ^ A := by
    intro A hA
    obtain ⟨K, X, hK, _hX, hs⟩ :=
      source_mpz_lowerOrder_coherent_log_saving_of_deligne
        hDeligne density sieveOmega δ σ hω hωupper hδ hδupper hσ0 hσhalf hσgap hI hII hIII
        (fun _ => 1) (fun _ => zero_lt_one)
        (by simpa only [Real.log_one, zero_div] using
          (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (0 : ℝ))
            Filter.atTop (nhds 0))) A hA
    refine ⟨K, max X (Real.exp 1), hK, le_max_right _ _, ?_⟩
    intro y hy I hI a ha
    have hys : X ≤ y := (le_max_left _ _).trans hy
    have hyexp : Real.exp 1 ≤ y := (le_max_right _ _).trans hy
    have hyone : 1 ≤ y :=
      (Real.one_le_exp_iff.mpr zero_le_one).trans hyexp
    have hyδ : 1 ≤ y ^ δ := Real.one_le_rpow hyone hδ.le
    let Y : Set.Ici (1 : ℝ) :=
      ⟨max 1 (y ^ δ), le_max_left (1 : ℝ) (y ^ δ)⟩
    have hY : (Y : ℝ) = y ^ δ := max_eq_right hyδ
    have hb := hs y hys Y hY I hI a ha
    simpa only [Y, θ₁, mul_one] using hb
  exact primeIndicator_subpower_shifted_log_saving_of_dyadic
    density θ₀ θ₁ δ₀ δ hθ₀ hθ hδ₀ hδgap hθsmall hDyadic L0 hL0 hL0sub J h

open Classical in
theorem source_mpz1_primeIndicator_coherent_divisor_weight_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (sieveOmega δ σ : ℝ) (hω : 0 < sieveOmega) (hωupper : sieveOmega < 1 / 4)
    (hδ : 0 < δ) (hδupper : δ < 1 / 4 + sieveOmega)
    (hσ0 : 1 / 10 < σ) (hσhalf : σ < 1 / 2) (hσgap : 2 * sieveOmega < σ)
    (hI : 54 * sieveOmega + 15 * δ + 5 * σ < 1)
    (hII : 68 * sieveOmega + 14 * δ < 1)
    (hIII : 1 / 18 + 28 / 9 * sieveOmega + 2 / 9 * δ < σ)
    (θ₀ δ₀ : ℝ) (hθ₀ : 0 < θ₀) (hθ : θ₀ < 1 / 2 + 2 * sieveOmega)
    (hδ₀ : 0 < δ₀) (hδgap : δ₀ < δ)
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Filter.Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x)
      Filter.atTop (nhds 0)) (J h : ℕ) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ,
      0 < K ∧ Real.exp 1 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      ∀ u v : ℝ, x ≤ u → u ≤ v → v ≤ 2 * x →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        (∑ q ∈ (Finset.Icc 1 ⌊x ^ θ₀ * L0 x⌋₊).filter (fun q =>
          q ∣ ∏ p ∈ I, p ∧
          Nonempty (DenseDivisibilityWitness
            ⟨max 1 (x ^ δ₀), le_max_left (1 : ℝ) (x ^ δ₀)⟩ 1 q)),
          (q.divisors.card : ℝ) ^ J *
            ‖fullDiscrepancy
              (∑ n ∈ Finset.Icc ⌈u + (h : ℝ)⌉₊ ⌊v + (h : ℝ)⌋₊,
                Finsupp.single n (if n.Prime then (1 : ℂ) else 0)) q a‖) ≤
            K * x / (Real.log x) ^ A :=
  source_mpz_lowerOrder_primeIndicator_coherent_log_saving_of_deligne hDeligne 1
    sieveOmega δ σ hω hωupper hδ hδupper hσ0 hσhalf hσgap
    (Or.inl ⟨rfl, hI⟩) hII hIII θ₀ δ₀ hθ₀ hθ hδ₀ hδgap L0 hL0 hL0sub J h

open Classical in
theorem source_mpz2_primeIndicator_coherent_divisor_weight_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (sieveOmega δ σ : ℝ) (hω : 0 < sieveOmega) (hωupper : sieveOmega < 1 / 4)
    (hδ : 0 < δ) (hδupper : δ < 1 / 4 + sieveOmega)
    (hσ0 : 1 / 10 < σ) (hσhalf : σ < 1 / 2) (hσgap : 2 * sieveOmega < σ)
    (hI : 56 * sieveOmega + 16 * δ + 4 * σ < 1)
    (hII : 68 * sieveOmega + 14 * δ < 1)
    (hIII : 1 / 18 + 28 / 9 * sieveOmega + 2 / 9 * δ < σ)
    (θ₀ δ₀ : ℝ) (hθ₀ : 0 < θ₀) (hθ : θ₀ < 1 / 2 + 2 * sieveOmega)
    (hδ₀ : 0 < δ₀) (hδgap : δ₀ < δ)
    (L0 : ℝ → ℝ) (hL0 : ∀ x : ℝ, 0 < L0 x)
    (hL0sub : Filter.Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x)
      Filter.atTop (nhds 0)) (J h : ℕ) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ,
      0 < K ∧ Real.exp 1 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      ∀ u v : ℝ, x ≤ u → u ≤ v → v ≤ 2 * x →
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        (∑ q ∈ (Finset.Icc 1 ⌊x ^ θ₀ * L0 x⌋₊).filter (fun q =>
          q ∣ ∏ p ∈ I, p ∧
          Nonempty (DenseDivisibilityWitness
            ⟨max 1 (x ^ δ₀), le_max_left (1 : ℝ) (x ^ δ₀)⟩ 2 q)),
          (q.divisors.card : ℝ) ^ J *
            ‖fullDiscrepancy
              (∑ n ∈ Finset.Icc ⌈u + (h : ℝ)⌉₊ ⌊v + (h : ℝ)⌋₊,
                Finsupp.single n (if n.Prime then (1 : ℂ) else 0)) q a‖) ≤
            K * x / (Real.log x) ^ A :=
  source_mpz_lowerOrder_primeIndicator_coherent_log_saving_of_deligne hDeligne 2
    sieveOmega δ σ hω hωupper hδ hδupper hσ0 hσhalf hσgap
    (Or.inr ⟨rfl, hI⟩) hII hIII θ₀ δ₀ hθ₀ hθ hδ₀ hδgap L0 hL0 hL0sub J h

end

section

open scoped ContDiff
set_option maxRecDepth 8192 in
open Classical in
theorem sourceSmoothFactor_dense_uniform_log_saving
    (sieveOmega δ γ₀ : ℝ) (hω : 0 < sieveOmega) (hδ : 0 < δ) (hγ₀ : 0 < γ₀)
    (hgap : 1 / 4 + 7 * sieveOmega + 2 * δ < γ₀) (hγ₀hi : γ₀ ≤ 1 / 2)
    {ι : Type*} (M N : ℝ → ι → ℝ) (α : ℝ → ι → ℕ →₀ ℂ)
    (ψ : ℝ → ι → ℝ → ℂ) (L₀ LN : ℝ → ℝ)
    (c C Wα X₀ : ℝ) (dα : ℕ)
    (hc : 0 < c) (hcC : c ≤ C) (hCscale : 1 ≤ C)
    (hWα : 0 ≤ Wα) (hX₀ : Real.exp 1 ≤ X₀)
    (hLpos : ∀ x : ℝ, X₀ ≤ x → 0 < L₀ x ∧ 0 < LN x)
    (hLsubpower : ∀ η : ℝ, 0 < η →
      ∀ᶠ x : ℝ in Filter.atTop, L₀ x ≤ x ^ η ∧ LN x ≤ x ^ η)
    (hscaleSource : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι,
      x / C ≤ M x i * N x i ∧ M x i * N x i ≤ C * x ∧
      x ^ γ₀ ≤ N x i ∧ N x i ≤ Real.sqrt x * LN x)
    (hαsupport : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι,
      ∀ n ∈ (α x i).support,
        c * M x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ C * M x i)
    (hαcoeff : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι, ∀ n : ℕ,
      ‖α x i n‖ ≤ Wα * (n.divisors.card : ℝ) ^ dα * (Real.log x) ^ dα)
    (hψ : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι, ContDiff ℝ ∞ (ψ x i))
    (hψsupport : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι,
      Function.support (ψ x i) ⊆ Set.Icc c C)
    (hψbounds : ∀ J : ℕ, ∃ L E : ℝ, 0 ≤ L ∧
      ∀ x : ℝ, X₀ ≤ x → ∀ i : ι, ∀ j : ℕ, j ≤ J → ∀ t : ℝ,
        ‖iteratedDeriv j (ψ x i) t‖ ≤ L * (Real.log x) ^ E) :
    let β : ℝ → ι → ℕ →₀ ℂ := fun x i => positiveCompactProfileSequence (ψ x i) C (N x i) 0
    ∀ A : ℝ, 0 < A →
      ∃ K X : ℝ, 0 < K ∧ X₀ ≤ X ∧
        ∀ x : ℝ, X ≤ x → ∀ i : ι,
        ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
        ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
          (∑ q ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L₀ x⌋₊).filter (fun q =>
              q ∣ (∏ p ∈ I, p) ∧
                Nonempty (DenseDivisibilityWitness
                  ⟨max 1 (x ^ δ), show (1 : ℝ) ≤ max 1 (x ^ δ) from le_max_left _ _⟩
                  1 q)),
            ‖fullDiscrepancy (finiteConvolution (α x i) (β x i)) q a‖) ≤
              K * x / (Real.log x) ^ A := by
  intro β
  obtain ⟨ω', δ', ε, hωw, hδw, hε, hεsmall, hsmall, hωε, hεδ, hγworking⟩ :=
    smooth_factor_parameter_retreat sieveOmega δ γ₀ hω hδ hgap hγ₀hi
  norm_num at hsmall
  have hω' : 0 < ω' := hω.trans hωw
  have hδ' : 0 < δ' := hδ.trans hδw
  have hεbound : ε < 1 / 24 := hεsmall.trans_lt (by norm_num)
  have hωsmall : ω' < 1 / 28 := by
    linarith only [hγworking, hγ₀hi, hδ', hε]
  let θ : ℝ := 1 / 2 + sieveOmega + ω'
  have hθpos : 0 < θ := by dsimp only [θ]; positivity
  have hθlt : θ < 1 := by dsimp only [θ]; linarith only [hωw, hωsmall]
  have hCpos : 0 < C := zero_lt_one.trans_le hCscale
  obtain ⟨L, Eψ, hL, hψuniform⟩ := hψbounds 2
  let W : ℝ := max 1 (max Wα L)
  let k : ℕ := dα + Nat.ceil Eψ
  have hW : 0 ≤ W := hWα.trans ((le_max_left Wα L).trans (le_max_right _ _))
  have hWαW : Wα ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have hLW : L ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  have hdk : dα ≤ k := Nat.le_add_right _ _
  have hEk : Eψ ≤ (k : ℝ) := by
    have he := Nat.le_ceil Eψ
    dsimp only [k]
    push_cast
    linarith only [he, show (0 : ℝ) ≤ (dα : ℝ) from Nat.cast_nonneg dα]
  have hprofileBound : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι, ∀ j : ℕ, j ≤ 2 → ∀ t : ℝ,
      ‖iteratedDeriv j (ψ x i) t‖ ≤ W * (Real.log x) ^ (k : ℝ) := by
    intro x hx i j hj t
    have hx0 : 0 < x := (Real.exp_pos 1).trans_le (hX₀.trans hx)
    have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr (hX₀.trans hx)
    exact (hψuniform x hx i j hj t).trans
      (mul_le_mul hLW (Real.rpow_le_rpow_of_exponent_le hlog1 hEk)
        (Real.rpow_nonneg (zero_le_one.trans hlog1) _) hW)
  have hsupport : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι,
      (∀ n ∈ (α x i).support,
        c * M x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ C * M x i) ∧
      (∀ n ∈ (β x i).support,
        c * N x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ C * N x i) := by
    intro x hx i
    have hx0 : 0 < x := (Real.exp_pos 1).trans_le (hX₀.trans hx)
    have hN : 0 < N x i := (Real.rpow_pos_of_pos hx0 γ₀).trans_le
      (hscaleSource x hx i).2.2.1
    refine ⟨hαsupport x hx i, ?_⟩
    intro n hn
    have hnψ : ψ x i ((n : ℝ) / N x i) ≠ 0 := by
      simpa only [β, positiveCompactProfileSequence_apply c C (N x i) hc hN
        (ψ x i) (hψsupport x hx i)] using Finsupp.mem_support_iff.mp hn
    obtain ⟨hnlo, hnhi⟩ := hψsupport x hx i hnψ
    exact ⟨(le_div_iff₀ hN).mp hnlo, (div_le_iff₀ hN).mp hnhi⟩
  have hcoeff : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι, ∀ n : ℕ,
      ‖α x i n‖ ≤ W * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ k ∧
      ‖β x i n‖ ≤ W * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ k := by
    intro x hx i n
    have hx0 : 0 < x := (Real.exp_pos 1).trans_le (hX₀.trans hx)
    have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr (hX₀.trans hx)
    have hlog0 : 0 ≤ Real.log x := zero_le_one.trans hlog1
    have hN : 0 < N x i := (Real.rpow_pos_of_pos hx0 γ₀).trans_le
      (hscaleSource x hx i).2.2.1
    have hM : 0 < M x i := pos_of_mul_pos_left
      ((div_pos hx0 hCpos).trans_le (hscaleSource x hx i).1) hN.le
    constructor
    · by_cases hn : α x i n = 0
      · rw [hn, norm_zero]
        positivity
      have hnpos : 0 < n := by
        exact_mod_cast (mul_pos hc hM).trans_le
          ((hsupport x hx i).1 n (Finsupp.mem_support_iff.mpr hn)).1
      have hτ : (1 : ℝ) ≤ n.divisors.card := by
        exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hnpos.ne'⟩
      calc
        ‖α x i n‖ ≤ Wα * (n.divisors.card : ℝ) ^ dα * (Real.log x) ^ dα :=
          hαcoeff x hx i n
        _ ≤ W * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ k :=
          mul_le_mul (mul_le_mul hWαW (pow_le_pow_right₀ hτ hdk)
            (pow_nonneg (Nat.cast_nonneg _) _) hW)
            (pow_le_pow_right₀ hlog1 hdk) (pow_nonneg hlog0 _) (by positivity)
    · by_cases hn : β x i n = 0
      · rw [hn, norm_zero]
        positivity
      have hnpos : 0 < n := by
        exact_mod_cast (mul_pos hc hN).trans_le
          ((hsupport x hx i).2 n (Finsupp.mem_support_iff.mpr hn)).1
      have hτ : (1 : ℝ) ≤ n.divisors.card := by
        exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hnpos.ne'⟩
      have hb : ‖β x i n‖ ≤ W * (Real.log x) ^ k := by
        simpa only [β, positiveCompactProfileSequence_apply c C (N x i) hc hN
          (ψ x i) (hψsupport x hx i), iteratedDeriv_zero, Real.rpow_natCast] using
          hprofileBound x hx i 0 (by norm_num) ((n : ℝ) / N x i)
      exact hb.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hW (one_le_pow₀ hτ)) (pow_nonneg hlog0 _))
  let C' : ℝ := max 4 (max C W)
  let c' : ℝ := min c 1
  have hC'4 : 4 ≤ C' := le_max_left _ _
  have hC'C : C ≤ C' := (le_max_left C W).trans (le_max_right _ _)
  have hC'W : W ≤ C' := (le_max_right C W).trans (le_max_right _ _)
  have hC' : 1 ≤ C' := by linarith only [hC'4]
  have hc' : 0 < c' := lt_min hc zero_lt_one
  have hc'c : c' ≤ c := min_le_left _ _
  have hc'C' : c' ≤ C' := (min_le_right _ _).trans hC'
  have hCevent : ∀ᶠ x : ℝ in Filter.atTop, C ≤ x ^ (1 / 4 - ε) :=
    (tendsto_rpow_atTop (by linarith only [hεbound] : (0 : ℝ) < 1 / 4 - ε)).eventually
      (Filter.eventually_ge_atTop C)
  obtain ⟨XC, hXC⟩ := Filter.eventually_atTop.mp hCevent
  obtain ⟨XL, hXL⟩ := Filter.eventually_atTop.mp (hLsubpower ε hε)
  let Xbase : ℝ := max X₀ (max XC XL)
  have hXbase₀ : X₀ ≤ Xbase := le_max_left _ _
  have hXbase : Real.exp 1 ≤ Xbase := hX₀.trans hXbase₀
  have hscale : ∀ x : ℝ, Xbase ≤ x → ∀ i : ι,
      x / C ≤ M x i * N x i ∧ M x i * N x i ≤ C * x ∧
      x ^ γ₀ ≤ N x i ∧ N x i ≤ x ^ (1 / 2 + ε) := by
    intro x hx i
    have hx₀ : X₀ ≤ x := hXbase₀.trans hx
    have hx0 : 0 < x := (Real.exp_pos 1).trans_le (hX₀.trans hx₀)
    obtain ⟨hmnlo, hmnhi, hnlo, hnhi⟩ := hscaleSource x hx₀ i
    refine ⟨hmnlo, hmnhi, hnlo, hnhi.trans ?_⟩
    calc
      Real.sqrt x * LN x ≤ x ^ (1 / 2 : ℝ) * x ^ ε := by
        rw [Real.sqrt_eq_rpow]
        exact mul_le_mul le_rfl
          (hXL x ((le_max_right _ _).trans ((le_max_right _ _).trans hx))).2
          (hLpos x hx₀).2.le (Real.rpow_nonneg hx0.le _)
      _ = _ := (Real.rpow_add hx0 _ _).symm
  have hSWbase : ∀ A : ℝ, 0 < A →
      ∃ KSW XSW : ℝ, 0 < KSW ∧ Xbase ≤ XSW ∧
        ∀ x : ℝ, XSW ≤ x → ∀ i : ι,
        ∀ q r a : ℕ, 0 < q → 0 < r → Nat.Coprime a q →
          ‖fullDiscrepancy ((β x i).filter (fun n : ℕ => Nat.Coprime n r)) q a‖ ≤
            KSW * ((q * r).divisors.card : ℝ) ^ 1 * N x i / (Real.log x) ^ A := by
    intro A hA
    obtain ⟨KSW, XSW, hKSW, _, hSW⟩ :=
      positiveCompactProfile_fixedMask_uniform_log_saving A γ₀ c C L Eψ hA hγ₀ hc hcC hL
    refine ⟨KSW, max Xbase XSW, hKSW, le_max_left _ _, ?_⟩
    intro x hx i q r a hq hr ha
    have hx₀ : X₀ ≤ x := hXbase₀.trans ((le_max_left _ _).trans hx)
    have hbound : ∀ t : ℝ, ‖ψ x i t‖ ≤ L * (Real.log x) ^ Eψ ∧
        ‖iteratedDeriv 2 (ψ x i) t‖ ≤ L * (Real.log x) ^ Eψ := by
      intro t
      exact ⟨by simpa only [iteratedDeriv_zero] using
        hψuniform x hx₀ i 0 (by norm_num) t, hψuniform x hx₀ i 2 le_rfl t⟩
    simpa only [pow_one, β] using hSW x ((le_max_right _ _).trans hx)
      (N x i) (hscaleSource x hx₀ i).2.2.1 (ψ x i) (hψ x hx₀ i)
      (hψsupport x hx₀ i) hbound q hq r hr a ha
  have hdyadic_bin_count (x θ : ℝ) (Q : ℕ) (hx : Real.exp 1 ≤ x)
      (hθ : 0 ≤ θ) (hQ : Q ≤ ⌊x ^ θ⌋₊) :
      ((Nat.log 2 Q + 1 : ℕ) : ℝ) ≤
        (1 + θ / Real.log 2) * Real.log x := by
    have hxpos : 0 < x := (Real.exp_pos 1).trans_le hx
    have hlogx : 1 ≤ Real.log x := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
    have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hQreal : (Q : ℝ) ≤ x ^ θ :=
      (show (Q : ℝ) ≤ (⌊x ^ θ⌋₊ : ℝ) by exact_mod_cast hQ).trans
        (Nat.floor_le (Real.rpow_nonneg hxpos.le θ))
    have hlogbound : (Nat.log 2 Q : ℝ) * Real.log 2 ≤ θ * Real.log x := by
      by_cases hQzero : Q = 0
      · simpa only [hQzero, Nat.log_zero_right, Nat.cast_zero, zero_mul] using
          mul_nonneg hθ (zero_le_one.trans hlogx)
      · have hpow : (2 : ℝ) ^ Nat.log 2 Q ≤ x ^ θ :=
          (show (2 : ℝ) ^ Nat.log 2 Q ≤ (Q : ℝ) by
            exact_mod_cast Nat.pow_log_le_self 2 hQzero).trans hQreal
        have h := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpow
        simpa only [Real.log_pow, Real.log_rpow hxpos] using h
    have hquot : (Nat.log 2 Q : ℝ) ≤ θ * Real.log x / Real.log 2 :=
      (le_div_iff₀ hlogtwo).2 hlogbound
    calc
      ((Nat.log 2 Q + 1 : ℕ) : ℝ) = (Nat.log 2 Q : ℝ) + 1 := by norm_num
      _ ≤ θ * Real.log x / Real.log 2 + Real.log x := add_le_add hquot hlogx
      _ = (1 + θ / Real.log 2) * Real.log x := by ring
  have hpair_dyadic_cover (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (U V : ℕ)
      (hS : ∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ U ∧ 0 < p.2 ∧ p.2 ≤ V)
      (hw : ∀ p ∈ S, 0 ≤ w p) :
      (∑ p ∈ S, w p) ≤
        ∑ j ∈ Finset.Icc 0 (Nat.log 2 U),
          ∑ k ∈ Finset.Icc 0 (Nat.log 2 V),
            ∑ p ∈ S.filter (fun p =>
              2 ^ j ≤ p.1 ∧ p.1 ≤ 2 * 2 ^ j ∧
              2 ^ k ≤ p.2 ∧ p.2 ≤ 2 * 2 ^ k), w p := by
    have hmap : ∀ p ∈ S, (Nat.log 2 p.1, Nat.log 2 p.2) ∈
        (Finset.Icc 0 (Nat.log 2 U)) ×ˢ (Finset.Icc 0 (Nat.log 2 V)) := by
      intro p hp
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.log_mono_right (b := 2) (hS p hp).2.1⟩,
          Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.log_mono_right (b := 2) (hS p hp).2.2.2⟩⟩
    calc
      (∑ p ∈ S, w p) = ∑ j ∈ Finset.Icc 0 (Nat.log 2 U),
          ∑ k ∈ Finset.Icc 0 (Nat.log 2 V),
            ∑ p ∈ S.filter (fun p => Nat.log 2 p.1 = j ∧ Nat.log 2 p.2 = k), w p := by
        simpa only [Finset.sum_product, Prod.mk.injEq] using
          (Finset.sum_fiberwise_of_maps_to hmap w).symm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro k _
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨hpS, hj, hk⟩ := Finset.mem_filter.mp hp
          refine Finset.mem_filter.mpr ⟨hpS, ?_, ?_, ?_, ?_⟩
          · simpa only [hj] using Nat.pow_log_le_self 2 (hS p hpS).1.ne'
          · simpa only [hj, pow_succ, Nat.mul_comm] using
              (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p.1).le
          · simpa only [hk] using Nat.pow_log_le_self 2 (hS p hpS).2.2.1.ne'
          · simpa only [hk, pow_succ, Nat.mul_comm] using
              (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p.2).le
        · intro p hp _
          exact hw p (Finset.mem_filter.mp hp).1
  have hprime_product_pos (P : Finset ℕ) (hP : ∀ t ∈ P, Nat.Prime t) :
      0 < ∏ t ∈ P, t :=
    Finset.prod_pos (fun t ht => (hP t ht).pos)
  have hprimitive_average_le (G : ℕ) (hG : 0 < G) (F : ℕ → ℝ) (E : ℝ)
      (hF : ∀ b ∈ primitiveResidues G, F b ≤ E) :
      (∑ b ∈ primitiveResidues G, F b) / (G.totient : ℝ) ≤ E := by
    have hcard : (primitiveResidues G).card = G.totient := by
      unfold primitiveResidues
      rw [Nat.totient_eq_card_coprime]
      congr 1
      ext b
      simp only [Finset.mem_filter, Nat.coprime_comm]
    have hphi : (G.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr hG).ne'
    calc
      (∑ b ∈ primitiveResidues G, F b) / (G.totient : ℝ) ≤
          (∑ b ∈ primitiveResidues G, E) / (G.totient : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum hF) (Nat.cast_nonneg _)
      _ = E := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        exact mul_div_cancel_left₀ E hphi
  have hbalanced : ∀ x : ℝ, Xbase ≤ x → ∀ i : ι,
      x / C ≤ M x i * N x i ∧ M x i * N x i ≤ C * x ∧
      x ^ (1 / 8 : ℝ) ≤ M x i ∧ x ^ (1 / 8 : ℝ) ≤ N x i := by
    intro x hx i
    have hx₀ : X₀ ≤ x := hXbase₀.trans hx
    have hxexp : Real.exp 1 ≤ x := hX₀.trans hx₀
    have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxexp
    have hx1 : 1 ≤ x :=
      (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)).trans hxexp
    obtain ⟨hMNlo, hMNhi, hNlo, hNhi⟩ := hscale x hx i
    have hNpos : 0 < N x i := (Real.rpow_pos_of_pos hxpos _).trans_le hNlo
    have hMpos : 0 < M x i :=
      pos_of_mul_pos_left ((div_pos hxpos hCpos).trans_le hMNlo) hNpos.le
    have hCp : C ≤ x ^ (1 / 4 - ε) :=
      hXC x ((le_max_left _ _).trans ((le_max_right _ _).trans hx))
    have hMquarter : x ^ (1 / 4 : ℝ) ≤ M x i := by
      apply (mul_le_mul_iff_left₀ (mul_pos hCpos hNpos)).mp
      calc
        x ^ (1 / 4 : ℝ) * (C * N x i) ≤
            x ^ (1 / 4 : ℝ) * (x ^ (1 / 4 - ε) * x ^ (1 / 2 + ε)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hCp hNhi hNpos.le (Real.rpow_nonneg hxpos.le _))
            (Real.rpow_nonneg hxpos.le _)
        _ = x := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos,
            show (1 / 4 : ℝ) + (1 / 4 - ε + (1 / 2 + ε)) = 1 by ring,
            Real.rpow_one]
        _ ≤ M x i * (C * N x i) := by
          have hm := (div_le_iff₀ hCpos).mp hMNlo
          nlinarith only [hm]
    refine ⟨hMNlo, hMNhi, ?_, ?_⟩
    · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans hMquarter
    · exact (Real.rpow_le_rpow_of_exponent_le hx1
        (by linarith only [hgap, hω, hδ] : (1 / 8 : ℝ) ≤ γ₀)).trans hNlo
  have hsupportBase := fun x (hx : Xbase ≤ x) => hsupport x (hXbase₀.trans hx)
  have hcoeffBase := fun x (hx : Xbase ≤ x) => hcoeff x (hXbase₀.trans hx)
  intro A hA
  obtain ⟨B, KBV, XBV, hBpos, hKBV, hXBV, hBV⟩ :=
    balanced_bv_masked_uniform_log_saving M N α β c C W (1 / 8) Xbase k 1
      hc hCscale hW (by norm_num) hXbase hbalanced hsupportBase hcoeffBase hSWbase A hA
  obtain ⟨KM, XM, hKM, hXM, hMean⟩ :=
    balanced_bv_meanTerm_uniform_log_saving M N α β c C W (1 / 8) Xbase k 1
      hc hCscale hW (by norm_num) hXbase hbalanced hsupportBase hcoeffBase hSWbase
      θ (1 / 2 - 3 * ε) hθpos.le (by linarith only [hε]) A hA
  obtain ⟨KE, XE, hKE, hXE, hExceptional⟩ :=
    exceptional_smallPrimePart_fullDiscrepancy_log_saving
      θ hθpos hθlt (2 * k + 1) 0 (2 * k : ℕ) (C ^ 3)
      (one_le_pow₀ hCscale) A hA
  obtain ⟨XD, hXD, hDelta⟩ :=
    sourceDeltaZero_rough_dyadic_smoothFactor_uniform_log_saving
      ω' δ' ε C' c' C' c C hω' hδ' hε hεsmall (by norm_num at ⊢; exact hsmall)
      hC' hc' hc'C' hc hcC k k k (A + 2) 1 (by linarith only [hA]) zero_lt_one
  have hZevent : ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ x ^ ε := by
    simpa only [Real.rpow_zero, one_mul] using
      small_prime_density_scale_absorption 0 ε hε
  have hLogevent : ∀ᶠ x : ℝ in Filter.atTop,
      ‖(Real.log x) ^ B‖ ≤ ‖x ^ ε‖ := by
    simpa only [one_mul] using
      (isLittleO_log_rpow_rpow_atTop B hε).bound (by norm_num : (0 : ℝ) < 1)
  obtain ⟨XZ, hXZ⟩ := Filter.eventually_atTop.mp hZevent
  obtain ⟨XP, hXP⟩ := Filter.eventually_atTop.mp hLogevent
  let X : ℝ := max XBV (max XM (max XE (max XD (max XZ XP))))
  let Dθ : ℝ := 1 + θ / Real.log 2
  have hDθ : 0 < Dθ := by
    dsimp only [Dθ]
    exact add_pos zero_lt_one (div_pos hθpos (Real.log_pos (by norm_num)))
  let K : ℝ := KBV + KE * W ^ 2 + KM + C * Dθ ^ 2
  have hK : 0 < K := by
    dsimp only [K]
    positivity
  refine ⟨K, X, hK, hXbase₀.trans (hXBV.trans (le_max_left _ _)), ?_⟩
  intro x hx i I hI a ha
  have hxBV : XBV ≤ x := (le_max_left _ _).trans hx
  have hxM : XM ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxE : XE ≤ x := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hxD : XD ≤ x := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx)))
  have hxZ : XZ ≤ x := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hx))))
  have hxP : XP ≤ x := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hx))))
  have hxbase : Xbase ≤ x := hXBV.trans hxBV
  have hx₀ : X₀ ≤ x := hXbase₀.trans hxbase
  have hxexp : Real.exp 1 ≤ x := hX₀.trans hx₀
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxexp
  have hx1 : 1 ≤ x :=
    (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)).trans hxexp
  have hlog1 : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxexp
  have hlogpos : 0 < Real.log x := zero_lt_one.trans_le hlog1
  obtain ⟨hMNlo, hMNhi, hNlo, hNhi⟩ := hscale x hxbase i
  have hNpos : 0 < N x i := (Real.rpow_pos_of_pos hxpos _).trans_le hNlo
  have hMpos : 0 < M x i :=
    pos_of_mul_pos_left ((div_pos hxpos hCpos).trans_le hMNlo) hNpos.le
  have hMNpos : 0 < M x i * N x i := mul_pos hMpos hNpos
  let f : ℕ →₀ ℂ := finiteConvolution (α x i) (β x i)
  let Y : Set.Ici (1 : ℝ) := ⟨max 1 (x ^ δ), by exact le_max_left (1 : ℝ) (x ^ δ)⟩
  let Z : Set.Ici (1 : ℝ) :=
    ⟨Real.exp ((Real.log x) ^ (2 / 3 : ℝ)),
      Real.one_le_exp_iff.mpr (Real.rpow_nonneg hlogpos.le _)⟩
  let cutoff : ℕ := ⌊x ^ θ⌋₊
  let cutoffSmall : ℕ := ⌊x ^ (1 / 2 - ε)⌋₊
  let Brough : ℕ := ⌊Real.exp ((Real.log x) ^ (1 / 3 : ℝ))⌋₊
  let S₀ : Finset ℕ := (Finset.Icc 1 cutoff).filter (fun q =>
    q ∣ ∏ p ∈ I, p ∧
      Nonempty (DenseDivisibilityWitness Y 1 q))
  let E : Finset ℕ := S₀.filter fun q =>
    cutoffSmall < q ∧ (smallPrimePart Brough q : ℝ) ≤ (Z : ℝ)
  let T : ℝ := x ^ (-5 * ε) * N x i
  have hY : (Y : ℝ) = x ^ δ := max_eq_right
    (Real.one_le_rpow hx1 hδ.le)
  have hZ : (Z : ℝ) ≤ x ^ ε := hXZ x hxZ
  have htwoPower : 2 ≤ x ^ ε := by
    calc
      (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      _ ≤ (Z : ℝ) := Real.exp_le_exp.mpr
        (Real.one_le_rpow hlog1 (by norm_num : (0 : ℝ) ≤ 2 / 3))
      _ ≤ x ^ ε := hZ
  have hYoriginalWorking : (Y : ℝ) ≤ max 1 (x ^ δ') := by
    rw [hY]
    exact (Real.rpow_le_rpow_of_exponent_le hx1 hδw.le).trans (le_max_right _ _)
  have hT : 1 ≤ T := by
    calc
      1 ≤ x ^ (-5 * ε + γ₀) :=
        Real.one_le_rpow hx1 (by linarith only [hεbound, hgap, hω, hδ])
      _ = x ^ (-5 * ε) * x ^ γ₀ := Real.rpow_add hxpos _ _
      _ ≤ T := mul_le_mul_of_nonneg_left hNlo (Real.rpow_nonneg hxpos.le _)
  have hTsmall : T ≤ x ^ (1 / 2 - ε) := by
    calc
      T ≤ x ^ (-5 * ε) * x ^ (1 / 2 + ε) :=
        mul_le_mul_of_nonneg_left hNhi (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (-5 * ε + (1 / 2 + ε)) := (Real.rpow_add hxpos _ _).symm
      _ ≤ x ^ (1 / 2 - ε) := Real.rpow_le_rpow_of_exponent_le hx1
        (by linarith only [hε])
  have hTZ : T * (Z : ℝ) ≤ x ^ (-4 * ε) * N x i := by
    calc
      T * (Z : ℝ) ≤ (x ^ (-5 * ε) * N x i) * x ^ ε :=
        mul_le_mul_of_nonneg_left hZ (zero_le_one.trans hT)
      _ = x ^ (-4 * ε) * N x i := by
        rw [mul_right_comm, ← Real.rpow_add hxpos,
          show -5 * ε + ε = -4 * ε by ring]
  have hS₀data (q : ℕ) (hq : q ∈ S₀) :
      0 < q ∧ q ≤ cutoff ∧ q ∣ ∏ p ∈ I, p := by
    obtain ⟨hinterval, hdiv, _⟩ := Finset.mem_filter.mp hq
    exact ⟨(Finset.mem_Icc.mp hinterval).1,
      (Finset.mem_Icc.mp hinterval).2, hdiv⟩
  have hproductSquarefree : Squarefree (∏ p ∈ I, p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hI p hp) (hI q hq)).mpr hpq)
    · intro p hp
      exact (hI p hp).squarefree
  have hS₀subset : S₀ ⊆ Finset.Icc 1 ⌊x ^ θ⌋₊ := by
    intro q hq
    exact Finset.mem_Icc.mpr ⟨(hS₀data q hq).1, (hS₀data q hq).2.1⟩
  have hS₀primitive (q : ℕ) (hq : q ∈ S₀) : Nat.Coprime a q :=
    ha.of_dvd_right (hS₀data q hq).2.2
  have hlogB : (Real.log x) ^ B ≤ x ^ ε := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hlogpos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)] using hXP x hxP
  have hsmallcut : x ^ (1 / 2 - ε) ≤ Real.sqrt x / (Real.log x) ^ B := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogpos B)).mpr
    calc
      x ^ (1 / 2 - ε) * (Real.log x) ^ B ≤ x ^ (1 / 2 - ε) * x ^ ε :=
        mul_le_mul_of_nonneg_left hlogB (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hxpos]
        congr 1
        ring
      _ = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
  let U : ℕ := ⌊Real.sqrt x / (Real.log x) ^ B⌋₊
  have hsmallU : cutoffSmall ≤ U := Nat.floor_mono hsmallcut
  let F (q : ℕ) : ℝ := ⨆ b : (ZMod q)ˣ, ‖fullDiscrepancy f q (b : ZMod q).val‖
  have hFnonneg (q : ℕ) (hq : 0 < q) : 0 ≤ F q := by
    let : NeZero q := ⟨hq.ne'⟩
    have hb : BddAbove (Set.range fun b : (ZMod q)ˣ =>
        ‖fullDiscrepancy f q (b : ZMod q).val‖) := (Set.finite_range _).bddAbove
    exact (norm_nonneg _).trans (le_ciSup hb (1 : (ZMod q)ˣ))
  have hFbound (q : ℕ) (hq : q ∈ S₀) : ‖fullDiscrepancy f q a‖ ≤ F q := by
    let : NeZero q := ⟨(hS₀data q hq).1.ne'⟩
    have hb : BddAbove (Set.range fun b : (ZMod q)ˣ =>
        ‖fullDiscrepancy f q (b : ZMod q).val‖) := (Set.finite_range _).bddAbove
    have heq : ‖fullDiscrepancy f q
        (ZMod.unitOfCoprime a (hS₀primitive q hq) : ZMod q).val‖ =
          ‖fullDiscrepancy f q a‖ := by
      simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast, fullDiscrepancy,
        progressionMass, Nat.mod_mod]
    exact heq.symm.trans_le (le_ciSup hb (ZMod.unitOfCoprime a (hS₀primitive q hq)))
  have hfilterOne : f.filter (fun n : ℕ => Nat.Coprime n 1) = f := by
    ext n
    simp only [Finsupp.filter_apply]
    exact ite_eq_left (Nat.coprime_one_right n)
  have hBVone : (∑ q ∈ Finset.Ioc 0 U, F q) ≤ KBV * x / (Real.log x) ^ A := by
    have hb := hBV x hxBV i 1 zero_lt_one
    change (∑ q ∈ Finset.Ioc 0 U,
      ⨆ b : (ZMod q)ˣ, ‖fullDiscrepancy
        (f.filter (fun n : ℕ => Nat.Coprime n 1)) q (b : ZMod q).val‖) ≤ _ at hb
    rw [hfilterOne] at hb
    simpa only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one,
      one_pow, mul_one, F] using hb
  have hsmallBound :
      (∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), ‖fullDiscrepancy f q a‖) ≤
        KBV * x / (Real.log x) ^ A := by
    calc
      (∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), ‖fullDiscrepancy f q a‖) ≤
          ∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), F q :=
        Finset.sum_le_sum fun q hq => hFbound q (Finset.mem_filter.mp hq).1
      _ ≤ ∑ q ∈ Finset.Ioc 0 U, F q := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          obtain ⟨hqS, hqcut⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_Ioc.mpr ⟨(hS₀data q hqS).1, hqcut.trans hsmallU⟩
        · intro q hq _
          exact hFnonneg q (Finset.mem_Ioc.mp hq).1
      _ ≤ KBV * x / (Real.log x) ^ A := hBVone
  obtain ⟨hfSupport, hfCoeff⟩ := finiteConvolution_support_and_divisor_bound
    (α x i) (β x i) x (M x i) (N x i) c C W k
      hx1 hMpos hNpos hc hCscale hW hMNhi
      (hsupport x hx₀ i).1 (hsupport x hx₀ i).2
      (fun n _ => (hcoeff x hx₀ i n).1) (fun n _ => (hcoeff x hx₀ i n).2)
  have hExceptionalBound :
      (∑ q ∈ S₀.filter (fun q => (Z : ℝ) < (smallPrimePart Brough q : ℝ)),
        ‖fullDiscrepancy f q a‖) ≤ KE * W ^ 2 * x / (Real.log x) ^ A := by
    have hcoefE : ∀ n ∈ f.support,
        ‖f n‖ ≤ W ^ 2 * (n.divisors.card : ℝ) ^ (2 * k + 1) *
          (Real.log x) ^ ((2 * k : ℕ) : ℝ) := by
      intro n _
      simpa only [Real.rpow_natCast, f] using hfCoeff n
    have he := hExceptional x hxE (W ^ 2) (sq_nonneg W) S₀ hS₀subset
      (fun _ => a) hS₀primitive f hfSupport hcoefE
    simpa only [pow_zero, one_mul, Brough, Z] using he
  have hEdata (n : ℕ) (hn : n ∈ E) :
      Squarefree n ∧ T ≤ (n : ℝ) ∧
        Nonempty (DenseDivisibilityWitness Y 1 n) ∧
        (smallPrimePart Brough n : ℝ) ≤ (Z : ℝ) := by
    obtain ⟨hnS, hnlarge, hnsmall⟩ := Finset.mem_filter.mp hn
    exact ⟨hproductSquarefree.squarefree_of_dvd (hS₀data n hnS).2.2,
      hTsmall.trans (Nat.lt_of_floor_lt hnlarge).le,
      (Finset.mem_filter.mp hnS).2.2, hnsmall⟩
  obtain ⟨S, hSsum, _hSinj, hSraw⟩ :=
    select_rough_lower_order_factor_family 1 (Or.inl rfl) Y Z Brough T hT E hEdata
  have hS (p : ℕ × ℕ) (hp : p ∈ S) :
      0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) ∧
        p.1 * p.2 ∈ E ∧ p.1 * p.2 ∣ (∏ t ∈ I, t) ∧
        T / (Y : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ T * (Z : ℝ) ∧
        Nonempty (DenseDivisibilityWitness
          (inflatedScale Y Z) (1 - 1) p.1) ∧
        Nonempty (DenseDivisibilityWitness Y 1 (p.1 * p.2)) ∧
        (∀ t ∈ p.1.primeFactors, Brough < t) := by
    obtain ⟨hpE, hq, hr, _hcop, hlo, hhi, hrough, hdq, hdfull⟩ := hSraw p hp
    have hpSource : p.1 * p.2 ∈ S₀ := (Finset.mem_filter.mp hpE).1
    have hdiv := (hS₀data _ hpSource).2.2
    exact ⟨hq, hr, hproductSquarefree.squarefree_of_dvd hdiv, hpE, hdiv,
      hlo, hhi, hdq, hdfull, hrough⟩
  have hSpair (p : ℕ × ℕ) (hp : p ∈ S) :
      0 < p.1 ∧ 0 < p.2 ∧ p.1 ≤ cutoff ∧ p.2 ≤ cutoff ∧
        Nat.Coprime p.1 p.2 ∧ Nat.Coprime a (p.1 * p.2) := by
    obtain ⟨hq, hr, hsf, hpE, _, _, _, _, _, _⟩ := hS p hp
    have hpS : p.1 * p.2 ∈ S₀ := (Finset.mem_filter.mp hpE).1
    have hcut := (hS₀data _ hpS).2.1
    exact ⟨hq, hr, (Nat.le_mul_of_pos_right _ hr).trans hcut,
      (Nat.le_mul_of_pos_left _ hq).trans hcut,
      Nat.coprime_of_squarefree_mul hsf, hS₀primitive _ hpS⟩
  have hSmean (p : ℕ × ℕ) (hp : p ∈ S) :
      0 < p.1 ∧ p.1 ≤ ⌊x ^ θ⌋₊ ∧
        0 < p.2 ∧ p.2 ≤ ⌊x ^ (1 / 2 - 3 * ε)⌋₊ ∧ Nat.Coprime p.1 p.2 := by
    obtain ⟨hq, hr, hqcut, _, hcop, _⟩ := hSpair p hp
    refine ⟨hq, hqcut, hr, ?_, hcop⟩
    apply (Nat.le_floor_iff (Real.rpow_nonneg hxpos.le _)).mpr
    calc
      (p.2 : ℝ) ≤ T * (Z : ℝ) := (hS p hp).2.2.2.2.2.2.1
      _ ≤ x ^ (-4 * ε) * N x i := hTZ
      _ ≤ x ^ (-4 * ε) * x ^ (1 / 2 + ε) :=
        mul_le_mul_of_nonneg_left hNhi (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (1 / 2 - 3 * ε) := by
        rw [← Real.rpow_add hxpos]
        congr 1
        ring
  have hMeanBound : (∑ p ∈ S, ‖meanTerm f p.1 p.2 a‖) ≤
      KM * x / (Real.log x) ^ A :=
    hMean x hxM i S hSmean a (fun p hp => (hSpair p hp).2.2.2.2.2)
  let γ : ℝ := Real.log (N x i) / Real.log x
  have hNγ : N x i = x ^ γ := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr hNpos)
      (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos hxpos γ))
    rw [Real.log_rpow hxpos]
    dsimp only [γ]
    field_simp
  have hγlo : γ₀ ≤ γ := by
    apply (le_div_iff₀ hlogpos).mpr
    have hn := Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hNlo
    rwa [Real.log_rpow hxpos] at hn
  have hγhi : γ ≤ 1 / 2 + ε := by
    apply (div_le_iff₀ hlogpos).mpr
    have hn := Real.log_le_log hNpos hNhi
    rwa [Real.log_rpow hxpos] at hn
  have hMNlo' : x / C' ≤ M x i * N x i :=
    (div_le_div_of_nonneg_left hxpos.le hCpos hC'C).trans hMNlo
  have hMNhi' : M x i * N x i ≤ C' * x :=
    hMNhi.trans (mul_le_mul_of_nonneg_right hC'C hxpos.le)
  have hαOpen : ∀ n ∈ (α x i).support,
      c' * M x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ C' * M x i ∧
      ‖α x i n‖ ≤ C' * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ (k : ℝ) := by
    intro n hn
    obtain ⟨hnlo, hnhi⟩ := (hsupport x hx₀ i).1 n hn
    refine ⟨(mul_le_mul_of_nonneg_right hc'c hMpos.le).trans hnlo,
      hnhi.trans (mul_le_mul_of_nonneg_right hC'C hMpos.le), ?_⟩
    rw [Real.rpow_natCast]
    exact (hcoeff x hx₀ i n).1.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC'W (pow_nonneg (Nat.cast_nonneg _) _))
        (pow_nonneg hlogpos.le _))
  have hψOpen : ∀ t : ℝ,
      ‖ψ x i t‖ ≤ C' * (Real.log x) ^ (k : ℝ) ∧
      ‖deriv (ψ x i) t‖ ≤ C' * (Real.log x) ^ (k : ℝ) := by
    intro t
    have hnorm := hprofileBound x hx₀ i 0 (by norm_num) t
    have hderiv := hprofileBound x hx₀ i 1 (by norm_num) t
    have hweight : W * (Real.log x) ^ (k : ℝ) ≤ C' * (Real.log x) ^ (k : ℝ) :=
      mul_le_mul_of_nonneg_right hC'W (Real.rpow_nonneg hlogpos.le _)
    exact ⟨by simpa only [iteratedDeriv_zero] using hnorm.trans hweight,
      by simpa only [iteratedDeriv_one] using hderiv.trans hweight⟩
  let G : ℕ := ∏ p ∈ I, p
  have hG : 0 < G := hprime_product_pos I hI
  have hDeltaBound (b : ℕ) (hb : b ∈ primitiveResidues G) :
      (∑ p ∈ S, ‖deltaZero f p.1 p.2 a a b‖) ≤
        C * Dθ ^ 2 * x / (Real.log x) ^ A := by
    have hbG : Nat.Coprime b G := (Finset.mem_filter.mp hb).2
    have habG : Nat.Coprime (a * a * b) G := (ha.mul_left ha).mul_left hbG
    let J : Finset ℕ := Finset.Icc 0 (Nat.log 2 cutoff)
    let E₀ : ℝ := (M x i * N x i) * (Real.log x) ^ (-(A + 2))
    have hE₀ : 0 ≤ E₀ := mul_nonneg hMNpos.le (Real.rpow_nonneg hlogpos.le _)
    have hBand (jq k' : ℕ) :
        (∑ p ∈ S.filter (fun p =>
            2 ^ jq ≤ p.1 ∧ p.1 ≤ 2 * 2 ^ jq ∧
            2 ^ k' ≤ p.2 ∧ p.2 ≤ 2 * 2 ^ k'),
          ‖deltaZero f p.1 p.2 a a b‖) ≤ E₀ := by
      let Q : ℝ := (2 ^ jq : ℕ)
      let R : ℝ := (2 ^ k' : ℕ)
      let S' : Finset (ℕ × ℕ) := S.filter fun p =>
        2 ^ jq ≤ p.1 ∧ p.1 ≤ 2 * 2 ^ jq ∧
        2 ^ k' ≤ p.2 ∧ p.2 ≤ 2 * 2 ^ k'
      have hQ : 0 < Q := Nat.cast_pos.mpr (pow_pos (by norm_num) _)
      have hR : 0 < R := Nat.cast_pos.mpr (pow_pos (by norm_num) _)
      by_cases hS' : S' = ∅
      · change (∑ p ∈ S', ‖deltaZero f p.1 p.2 a a b‖) ≤ E₀
        simpa only [hS', Finset.sum_empty] using hE₀
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hS'
      obtain ⟨hpS, hqloN, hqhiN, hrloN, hrhiN⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqpos, hrpos, hsf, hpE, hpdiv, hrloT, hrhiT, hdq, hdr, hrough⟩ :=
        hS p hpS
      have hqlo : Q ≤ (p.1 : ℝ) := by dsimp only [Q]; exact_mod_cast hqloN
      have hqhi : (p.1 : ℝ) ≤ 2 * Q := by dsimp only [Q]; exact_mod_cast hqhiN
      have hrlo : R ≤ (p.2 : ℝ) := by dsimp only [R]; exact_mod_cast hrloN
      have hrhi : (p.2 : ℝ) ≤ 2 * R := by dsimp only [R]; exact_mod_cast hrhiN
      have hqp : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
      have hrp : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
      have hprodlo : R * Q ≤ (p.1 : ℝ) * p.2 := by
        simpa only [mul_comm] using mul_le_mul hqlo hrlo hR.le hqp
      have hprodhi : (p.1 : ℝ) * p.2 ≤ 4 * (R * Q) := by
        have hm := mul_le_mul hqhi hrhi hrp (by positivity : 0 ≤ 2 * Q)
        nlinarith only [hm]
      obtain ⟨hpSource, hpLarge, _⟩ := Finset.mem_filter.mp hpE
      have hlarge : x ^ (1 / 2 - ε) < (p.1 : ℝ) * p.2 := by
        exact_mod_cast Nat.lt_of_floor_lt hpLarge
      have hupper : (p.1 : ℝ) * p.2 ≤ x ^ θ := by
        have hh : ((p.1 * p.2 : ℕ) : ℝ) ≤ (cutoff : ℝ) :=
          Nat.cast_le.mpr (hS₀data _ hpSource).2.1
        have hpcast : (p.1 : ℝ) * p.2 ≤ (cutoff : ℝ) := by
          simpa only [Nat.cast_mul] using hh
        exact hpcast.trans (Nat.floor_le (Real.rpow_nonneg hxpos.le _))
      have hRQlo : x ^ (1 / 2 - ε) ≤ C' * R * Q := by
        have hc := mul_le_mul_of_nonneg_right hC'4 (mul_nonneg hR.le hQ.le)
        nlinarith only [hlarge, hprodhi, hc]
      have hRQhi : R * Q ≤ x ^ (1 / 2 + 2 * ω' + ε) := by
        exact (hprodlo.trans hupper).trans
          (Real.rpow_le_rpow_of_exponent_le hx1
            (by dsimp only [θ]; linarith only [hωw, hε]))
      have hRhi : R ≤ x ^ (-4 * ε) * N x i :=
        (hrlo.trans hrhiT).trans hTZ
      have hNfromR : N x i ≤ x ^ (δ' + 4 * ε) * R := by
        have hYpos : 0 < (Y : ℝ) := zero_lt_one.trans_le Y.property
        have ht := (div_le_iff₀ hYpos).mp hrloT
        have hNr : N x i ≤ x ^ (δ + 5 * ε) * (p.2 : ℝ) := by
          calc
            N x i = x ^ (5 * ε) * T := by
              dsimp only [T]
              rw [← mul_assoc, ← Real.rpow_add hxpos]
              rw [show 5 * ε + -5 * ε = 0 by ring, Real.rpow_zero, one_mul]
            _ ≤ x ^ (5 * ε) * ((p.2 : ℝ) * (Y : ℝ)) :=
              mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hxpos.le _)
            _ = x ^ (δ + 5 * ε) * (p.2 : ℝ) := by
              rw [hY]
              calc
                x ^ (5 * ε) * ((p.2 : ℝ) * x ^ δ) =
                    (x ^ (5 * ε) * x ^ δ) * (p.2 : ℝ) := by ring
                _ = x ^ (δ + 5 * ε) * (p.2 : ℝ) := by
                  rw [← Real.rpow_add hxpos,
                    show 5 * ε + δ = δ + 5 * ε by ring]
        calc
          N x i ≤ x ^ (δ + 5 * ε) * (p.2 : ℝ) := hNr
          _ ≤ x ^ (δ + 5 * ε) * (2 * R) :=
            mul_le_mul_of_nonneg_left hrhi (Real.rpow_nonneg hxpos.le _)
          _ = (2 * x ^ (δ + 5 * ε)) * R := by ring
          _ ≤ (x ^ ε * x ^ (δ + 5 * ε)) * R :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right htwoPower (Real.rpow_nonneg hxpos.le _)) hR.le
          _ = x ^ (δ + 6 * ε) * R := by
            rw [← Real.rpow_add hxpos]
            congr 1
            ring_nf
          _ ≤ x ^ (δ' + 4 * ε) * R :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hεδ, hε])) hR.le
      have hNR : N x i ≤ C' * x ^ (δ' + 4 * ε) * R := by
        calc
          N x i ≤ x ^ (δ' + 4 * ε) * R := hNfromR
          _ ≤ C' * (x ^ (δ' + 4 * ε) * R) :=
            le_mul_of_one_le_left (by positivity) hC'
          _ = _ := by ring
      have hRhi' : R ≤ C' * x ^ (-2 * ε) * N x i := by
        calc
          R ≤ x ^ (-4 * ε) * N x i := hRhi
          _ ≤ x ^ (-2 * ε) * N x i := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) hNpos.le
          _ ≤ C' * (x ^ (-2 * ε) * N x i) :=
            le_mul_of_one_le_left (by positivity) hC'
          _ = _ := by ring
      have hRQhi' : R * Q ≤ C' * x ^ (1 / 2 + 2 * ω' + ε) :=
        hRQhi.trans (le_mul_of_one_le_left (by positivity) hC')
      have hSource : ∀ t ∈ S',
          0 < t.1 ∧ 0 < t.2 ∧ Squarefree (t.1 * t.2) ∧
          Q ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * Q ∧
          R ≤ (t.2 : ℝ) ∧ (t.2 : ℝ) ≤ 2 * R ∧
          Nonempty (DenseDivisibilityWitness
            ⟨max 1 (x ^ δ'), by exact le_max_left (1 : ℝ) (x ^ δ')⟩ 1 (t.1 * t.2)) ∧
          (∀ u ∈ t.1.primeFactors,
            Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (u : ℝ)) := by
        intro t ht
        obtain ⟨htS, htqlo, htqhi, htrlo, htrhi⟩ := Finset.mem_filter.mp ht
        obtain ⟨htq, htr, htsf, _, _, _, _, _, htdfull, htrough⟩ := hS t htS
        refine ⟨htq, htr, htsf, ?_, ?_, ?_, ?_,
          denseDivisibility_mono_scale
            hYoriginalWorking htdfull, ?_⟩
        · dsimp only [Q]
          exact_mod_cast htqlo
        · dsimp only [Q]
          exact_mod_cast htqhi
        · dsimp only [R]
          exact_mod_cast htrlo
        · dsimp only [R]
          exact_mod_cast htrhi
        · intro u hu
          exact Nat.lt_of_floor_lt (htrough u hu)
      have hPrimitive : ∀ t ∈ S', Nat.Coprime (a * a * b) (t.1 * t.2) := by
        intro t ht
        exact habG.of_dvd_right (hS t (Finset.mem_filter.mp ht).1).2.2.2.2.1
      simpa only [one_mul, f, S', E₀, β] using
        hDelta x hxD (M x i) (N x i) R Q γ hMpos hNpos hR hQ
          hMNlo' hMNhi' hNγ (hγworking.trans hγlo) hγhi hNR hRhi' hRQlo hRQhi'
          (α x i) hαOpen (ψ x i) ((hψ x hx₀ i).of_le (by simp))
          (hψsupport x hx₀ i) hψOpen S' hSource a a b hPrimitive
    have hcover := hpair_dyadic_cover S
      (fun p => ‖deltaZero f p.1 p.2 a a b‖) cutoff cutoff
      (fun p hp => ⟨(hSpair p hp).1, (hSpair p hp).2.2.1,
        (hSpair p hp).2.1, (hSpair p hp).2.2.2.1⟩)
      (fun _ _ => norm_nonneg _)
    have hcard : (J.card : ℝ) ≤ Dθ * Real.log x :=
      by simpa only [J, Nat.card_Icc, Nat.sub_zero, Dθ] using
        hdyadic_bin_count x θ cutoff hxexp hθpos.le le_rfl
    calc
      (∑ p ∈ S, ‖deltaZero f p.1 p.2 a a b‖) ≤
          ∑ j ∈ J, ∑ k' ∈ J,
            ∑ p ∈ S.filter (fun p =>
              2 ^ j ≤ p.1 ∧ p.1 ≤ 2 * 2 ^ j ∧
              2 ^ k' ≤ p.2 ∧ p.2 ≤ 2 * 2 ^ k'),
              ‖deltaZero f p.1 p.2 a a b‖ := hcover
      _ ≤ ∑ _j ∈ J, ∑ _k ∈ J, E₀ :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k' _ => hBand j k'
      _ = (J.card : ℝ) ^ 2 * E₀ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ (Dθ * Real.log x) ^ 2 * E₀ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hE₀
      _ ≤ (Dθ * Real.log x) ^ 2 * ((C * x) * (Real.log x) ^ (-(A + 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hMNhi (Real.rpow_nonneg hlogpos.le _))
          (sq_nonneg _)
      _ = C * Dθ ^ 2 * x / (Real.log x) ^ A := by
        rw [Real.rpow_neg hlogpos.le, Real.rpow_add hlogpos, Real.rpow_two]
        field_simp
  have hDispersionBound : (∑ p ∈ S, ‖dispersionTerm f p.1 p.2 a‖) ≤
      C * Dθ ^ 2 * x / (Real.log x) ^ A := by
    apply (sum_norm_dispersion_le_global_average f hG S ?_ a).trans
      (hprimitive_average_le G hG
        (fun b => ∑ p ∈ S, ‖deltaZero f p.1 p.2 a a b‖)
        (C * Dθ ^ 2 * x / (Real.log x) ^ A) hDeltaBound)
    intro p hp
    exact ⟨(hSpair p hp).2.2.2.2.1,
      (dvd_mul_right p.1 p.2).trans (hS p hp).2.2.2.2.1⟩
  have hGoodBound : (∑ q ∈ E, ‖fullDiscrepancy f q a‖) ≤
      (C * Dθ ^ 2 + KM) * x / (Real.log x) ^ A := by
    rw [hSsum]
    calc
      (∑ p ∈ S, ‖fullDiscrepancy f (p.1 * p.2) a‖) ≤
          ∑ p ∈ S, (‖dispersionTerm f p.1 p.2 a‖ + ‖meanTerm f p.1 p.2 a‖) := by
        apply Finset.sum_le_sum
        intro p _
        rw [fullDiscrepancy_eq_dispersion_add_mean]
        exact norm_add_le _ _
      _ = (∑ p ∈ S, ‖dispersionTerm f p.1 p.2 a‖) +
          ∑ p ∈ S, ‖meanTerm f p.1 p.2 a‖ := Finset.sum_add_distrib
      _ ≤ C * Dθ ^ 2 * x / (Real.log x) ^ A + KM * x / (Real.log x) ^ A :=
        (add_le_add) hDispersionBound hMeanBound
      _ = (C * Dθ ^ 2 + KM) * x / (Real.log x) ^ A := by ring
  have hSplit : (∑ q ∈ S₀, ‖fullDiscrepancy f q a‖) ≤
      (∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), ‖fullDiscrepancy f q a‖) +
      (∑ q ∈ S₀.filter (fun q => (Z : ℝ) < (smallPrimePart Brough q : ℝ)),
        ‖fullDiscrepancy f q a‖) +
      ∑ q ∈ E, ‖fullDiscrepancy f q a‖ := by
    dsimp only [E]
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro q _
    by_cases hsmall : q ≤ cutoffSmall
    · by_cases hbad : (Z : ℝ) < (smallPrimePart Brough q : ℝ)
      · simp only [hsmall, hbad, not_lt_of_ge hsmall, false_and,
          ite_true, ite_false, add_zero]
        exact le_add_of_nonneg_right (norm_nonneg _)
      · simp only [hsmall, hbad, not_lt_of_ge hsmall, false_and,
          ite_true, ite_false, add_zero, le_refl]
    · have hlarge : cutoffSmall < q := lt_of_not_ge hsmall
      by_cases hbad : (Z : ℝ) < (smallPrimePart Brough q : ℝ)
      · simp only [hsmall, hbad, hlarge, not_le_of_gt hbad, and_false,
          ite_true, ite_false, zero_add, add_zero, le_refl]
      · have hgood : (smallPrimePart Brough q : ℝ) ≤ (Z : ℝ) := le_of_not_gt hbad
        simp only [hsmall, hbad, hlarge, hgood, and_self,
          ite_true, ite_false, zero_add, le_refl]
  have hcutOriginal : ⌊x ^ (1 / 2 + 2 * sieveOmega) * L₀ x⌋₊ ≤ cutoff := by
    apply Nat.floor_mono
    calc
      x ^ (1 / 2 + 2 * sieveOmega) * L₀ x ≤
          x ^ (1 / 2 + 2 * sieveOmega) * x ^ ε :=
        mul_le_mul le_rfl
          (hXL x ((le_max_right _ _).trans ((le_max_right _ _).trans hxbase))).1
          (hLpos x hx₀).1.le (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (1 / 2 + 2 * sieveOmega + ε) := (Real.rpow_add hxpos _ _).symm
      _ ≤ x ^ θ := Real.rpow_le_rpow_of_exponent_le hx1
        (by dsimp only [θ]; linarith only [hωε, hε])
  let Ssource : Finset ℕ :=
    (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L₀ x⌋₊).filter (fun q =>
      q ∣ (∏ p ∈ I, p) ∧
        Nonempty (DenseDivisibilityWitness Y 1 q))
  have hsourceSubset : Ssource ⊆ S₀ := by
    intro q hq
    obtain ⟨hqI, hqD, hqDense⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1, hqCut⟩ := Finset.mem_Icc.mp hqI
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hq1, hqCut.trans hcutOriginal⟩, hqD, hqDense⟩
  change (∑ q ∈ Ssource, ‖fullDiscrepancy f q a‖) ≤ K * x / (Real.log x) ^ A
  apply (Finset.sum_le_sum_of_subset_of_nonneg hsourceSubset
    (fun q _ _ => norm_nonneg (fullDiscrepancy f q a))).trans
  calc
    (∑ q ∈ S₀, ‖fullDiscrepancy f q a‖) ≤
        (∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), ‖fullDiscrepancy f q a‖) +
        (∑ q ∈ S₀.filter (fun q => (Z : ℝ) < (smallPrimePart Brough q : ℝ)),
          ‖fullDiscrepancy f q a‖) +
        ∑ q ∈ E, ‖fullDiscrepancy f q a‖ := hSplit
    _ ≤ KBV * x / (Real.log x) ^ A + KE * W ^ 2 * x / (Real.log x) ^ A +
        (C * Dθ ^ 2 + KM) * x / (Real.log x) ^ A :=
      (add_le_add) (add_le_add hsmallBound hExceptionalBound) hGoodBound
    _ = K * x / (Real.log x) ^ A := by dsimp only [K]; ring

end

noncomputable def minorantHBProfile (Θ u : ℝ) : ℝ :=
  if 0 < u then
    Real.smoothTransition (Real.log u / Real.log Θ + 1) -
      Real.smoothTransition (Real.log u / Real.log Θ)
  else 0

noncomputable def minorantHBSlot (j : ℕ) (U : ℝ) (i : Fin (2 * j)) : ArithmeticFunction ℝ :=
  if i.val < j then
    arithmeticFunctionLowCutoff U
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  else if i.val + 1 = 2 * j then ArithmeticFunction.log
  else (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

open Classical in

noncomputable def minorantHBBoxes (j : ℕ) (A B Θ : ℝ) : Finset (Fin (2 * j) → ℕ) :=
  (Fintype.piFinset (fun _ : Fin (2 * j) =>
    Finset.range (⌈Real.log B / Real.log Θ⌉₊ + 1))).filter (fun ν =>
      A / Θ ^ (2 * j) ≤ (∏ i, Θ ^ (ν i)) ∧
        (∏ i, Θ ^ (ν i)) ≤ B * Θ ^ (2 * j))

open Classical in

noncomputable def minorantHBLocalizedSlot (j : ℕ) (U Θ t : ℝ)
    (ν : Fin (2 * j) → ℕ) (i : Fin (2 * j)) : MonoidAlgebra ℂ ℕ :=
  ∑ n ∈ Finset.Icc 1 ⌊Θ * Θ ^ (ν i)⌋₊,
    MonoidAlgebra.single n
      ((minorantHBProfile Θ ((n : ℝ) / Θ ^ (ν i)) *
        Real.rpow (n : ℝ) (-t) * minorantHBSlot j U i n : ℝ) : ℂ)

open Classical in
theorem minorantHBLocalizedSlot_coefficient
    (j : ℕ) (U Θ t : ℝ) (ν : Fin (2 * j) → ℕ) (i : Fin (2 * j)) (n : ℕ) :
    (minorantHBLocalizedSlot j U Θ t ν i).coeff n =
      if n ∈ Finset.Icc 1 ⌊Θ * Θ ^ (ν i)⌋₊ then
        ((minorantHBProfile Θ ((n : ℝ) / Θ ^ (ν i)) *
          Real.rpow (n : ℝ) (-t) * minorantHBSlot j U i n : ℝ) : ℂ)
      else 0 := by
  simp only [minorantHBLocalizedSlot, MonoidAlgebra.coeff_sum,
    MonoidAlgebra.coeff_single, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq']

open Classical in
theorem minorantHBLocalizedSlot_moebius_support
    (j : ℕ) (U Θ t : ℝ) (ν : Fin (2 * j) → ℕ) (i : Fin (2 * j))
    (hi : i.val < j) (n : ℕ)
    (hn : n ∈ (minorantHBLocalizedSlot j U Θ t ν i).coeff.support) :
    0 < n ∧ (n : ℝ) ≤ U := by
  have hnz := Finsupp.mem_support_iff.mp hn
  rw [minorantHBLocalizedSlot_coefficient] at hnz
  split_ifs at hnz with hmem
  · refine ⟨(Finset.mem_Icc.mp hmem).1, ?_⟩
    by_contra hU
    have hslot : minorantHBSlot j U i n = 0 := by
      simp [minorantHBSlot, hi,
        arithmeticFunctionLowCutoff, hU]
    simp only [hslot, mul_zero, Complex.ofReal_zero, ne_eq, not_true_eq_false] at hnz
  · exact False.elim (hnz rfl)

open Classical in
theorem minorantHB_box_localization
    (j : ℕ) (hj : 0 < j) (A B U Θ t : ℝ)
    (hA : 1 ≤ A) (hAB : A ≤ B) (hΘ : 1 < Θ) (hΘtwo : Θ ≤ 2)
    (ht : 0 ≤ t) (htten : t ≤ 10) :
    (minorantHBBoxes j A B Θ).card ≤
        (⌈Real.log B / Real.log Θ⌉₊ + 1) ^ (2 * j) ∧
    (∀ n : ℕ,
      (if A ≤ (n : ℝ) ∧ (n : ℝ) ≤ B then
        ((Real.rpow (n : ℝ) (-t) *
          ((arithmeticFunctionLowCutoff U
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) ^ j *
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
              ArithmeticFunction.log) n : ℝ) : ℂ)
      else 0) =
      if A ≤ (n : ℝ) ∧ (n : ℝ) ≤ B then
        ∑ ν ∈ minorantHBBoxes j A B Θ,
          (∏ i, minorantHBLocalizedSlot j U Θ t ν i).coeff n
      else 0) ∧
    (∀ ν ∈ minorantHBBoxes j A B Θ, ∀ i : Fin (2 * j),
      ∀ n ∈ (minorantHBLocalizedSlot j U Θ t ν i).coeff.support,
        Θ ^ (ν i) / Θ ≤ (n : ℝ) ∧ (n : ℝ) ≤ Θ * Θ ^ (ν i) ∧
          ‖(minorantHBLocalizedSlot j U Θ t ν i).coeff n‖ ≤ 1 + Real.log (n : ℝ)) := by
  have h := heathBrown_finite_smooth_box_boundary
    j hj A B U Θ t hA hAB hΘ hΘtwo ht htten
  dsimp only at h
  refine ⟨h.1, ?_, h.2.2.1⟩
  intro n
  have he := congrArg (fun f : ℕ →₀ ℂ => f n) h.2.1
  have hB : 0 ≤ B := zero_le_one.trans (hA.trans hAB)
  have hmem : n ∈ Finset.Icc ⌈A⌉₊ ⌊B⌋₊ ↔ A ≤ (n : ℝ) ∧ (n : ℝ) ≤ B := by
    rw [Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hB]
  simpa only [Finsupp.finsetSum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq', hmem, Finsupp.filter_apply, minorantHBBoxes,
    minorantHBLocalizedSlot, minorantHBProfile, minorantHBSlot] using he

open Classical in
theorem minorantHB_product_coefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → MonoidAlgebra ℂ ℕ) (n : ℕ) :
    (∏ i, β i).coeff n =
      ∑ d ∈ Fintype.piFinset (fun i => (β i).coeff.support),
        if (∏ i, d i) = n then ∏ i, (β i).coeff (d i) else 0 := by
  rw [← Finset.prod_congr rfl (fun i _ => MonoidAlgebra.sum_coeff_single (β i))]
  simp only [Finsupp.sum, Finset.prod_univ_sum, MonoidAlgebra.prod_single,
    MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single,
    Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem exists_subset_sum_between_of_le_sum {ι : Type*}
    (s : Finset ι) (w : ι → ℝ) (D y : ℝ) (hy : 0 < y)
    (hs : y ≤ ∑ i ∈ s, w i) (hw : ∀ i ∈ s, w i ≤ D) :
    ∃ t ⊆ s, y ≤ ∑ i ∈ t, w i ∧ ∑ i ∈ t, w i ≤ y + D := by
  classical
  induction s using Finset.induction_on generalizing y with
  | empty =>
      simp only [Finset.sum_empty] at hs
      linarith
  | @insert i s hi ih =>
      by_cases hiy : y ≤ w i
      · refine ⟨{i}, by simp, ?_, ?_⟩
        · simpa only [Finset.sum_singleton] using hiy
        · simpa only [Finset.sum_singleton] using (hw i (by simp)).trans (by linarith)
      · have hy' : 0 < y - w i := by linarith
        have hs' : y - w i ≤ ∑ j ∈ s, w j := by
          rw [Finset.sum_insert hi] at hs
          linarith
        obtain ⟨t, hts, htlo, hthi⟩ := ih (y - w i) hy' hs'
          (fun j hj => hw j (Finset.mem_insert_of_mem hj))
        have hit : i ∉ t := fun hit => hi (hts hit)
        refine ⟨insert i t, Finset.insert_subset_insert i hts, ?_, ?_⟩
        · rw [Finset.sum_insert hit]
          linarith
        · rw [Finset.sum_insert hit]
          linarith

theorem sum_add_sum_lt_of_no_subset_sum_in_Icc {ι : Type*}
    (w : ι → ℝ) (A B : ℝ)
    (havoid : ∀ s : Finset ι, ¬ (A ≤ ∑ i ∈ s, w i ∧ ∑ i ∈ s, w i ≤ B))
    (s t : Finset ι) (hst : Disjoint s t) (hs : ∑ i ∈ s, w i < A)
    (ht : ∀ i ∈ t, w i ≤ B - A) :
    (∑ i ∈ s, w i) + ∑ i ∈ t, w i < A := by
  classical
  by_contra hcross
  have hy : 0 < A - ∑ i ∈ s, w i := by linarith
  obtain ⟨u, hut, hulo, huhi⟩ := exists_subset_sum_between_of_le_sum t w (B - A)
    (A - ∑ i ∈ s, w i) hy (by linarith) ht
  have hsu : Disjoint s u := hst.mono_right hut
  apply havoid (s ∪ u)
  rw [Finset.sum_union hsu]
  constructor <;> linarith

theorem sum_lt_of_card_le_two {ι : Type*}
    (w : ι → ℝ) (A : ℝ) (hA : 0 < A) (hw : ∀ i, w i < A)
    (hpair : ∀ i j, i ≠ j → w i + w j < A)
    (s : Finset ι) (hs : s.card ≤ 2) : ∑ i ∈ s, w i < A := by
  classical
  by_cases he : s = ∅
  · simpa only [he, Finset.sum_empty] using hA
  have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  by_cases hone : s.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hone
    simpa only [Finset.sum_singleton] using hw i
  · have htwo : s.card = 2 := by omega
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp htwo
    simpa [Finset.sum_insert, hij] using hpair i j hij

open Classical in
theorem three_color_five_singletons {ι : Type*}
    (s : Finset ι) (color : ι → Fin 3) (hs : s.card = 5) :
    ∃ c : Fin 3, 4 ≤ (s.filter (fun i => color i ≠ c)).card := by
  obtain ⟨c, _, hc⟩ := Finset.exists_card_fiber_lt_of_card_lt_mul
    (s := s) (t := (Finset.univ : Finset (Fin 3))) (f := color) (n := 2) (by simp [hs])
  refine ⟨c, ?_⟩
  have he := Finset.card_filter_add_card_filter_not (s := s) (fun i => color i = c)
  simp only [← ne_eq] at he
  omega

open Classical in
theorem minorant_three_prime_heathBrown_trichotomy
    (τ : ℝ) (hτ : 0 < τ) (hτsmall : τ ≤ 1 / 10 ^ 10)
    {n : ℕ} (α : Fin n → ℝ) (color : Fin n → Fin 3)
    (hα : ∀ i, 0 ≤ α i)
    (htotal : |(∑ i, α i) - 1| ≤ τ / 1000)
    (hcolor : ∀ c : Fin 3,
      1 - 1058 / 3125 - 40481 / 100000 - τ / 5 ≤
        ∑ i ∈ (Finset.univ.filter (fun i => color i = c)), α i) :
    (∃ i, 1058 / 3125 - τ ≤ α i) ∨
    (∃ s : Finset (Fin n),
      40481 / 100000 - τ ≤ ∑ i ∈ s, α i ∧
        ∑ i ∈ s, α i ≤ 59519 / 100000 + τ) ∨
    (∃ i j k : Fin n,
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (19 / 100 - τ ≤ α i ∧ α i ≤ 81 / 200 + τ) ∧
      (19 / 100 - τ ≤ α j ∧ α j ≤ 81 / 200 + τ) ∧
      (19 / 100 - τ ≤ α k ∧ α k ≤ 81 / 200 + τ) ∧
      119 / 200 - τ ≤ α i + α j ∧
      119 / 200 - τ ≤ α i + α k ∧
      119 / 200 - τ ≤ α j + α k) := by
  let A : ℝ := 40481 / 100000 - τ
  let B : ℝ := 59519 / 100000 + τ
  let C : ℝ := 1058 / 3125 - τ
  let D : ℝ := B - A
  let T : ℝ := ∑ i, α i
  change |T - 1| ≤ τ / 1000 at htotal
  obtain ⟨htotalLo, htotalHi⟩ := abs_le.mp htotal
  have hTlo : 1 - τ / 1000 ≤ T := by linarith
  have hThi : T ≤ 1 + τ / 1000 := by linarith
  have hA : 0 < A := by dsimp [A]; linarith only [hτsmall]
  have hD : 0 < D := by dsimp [D, B, A]; linarith only [hτ]
  have hCA : C < A := by dsimp [C, A]; linarith only []
  have hAC : A + C < 1 - τ / 1000 := by dsimp [A, C]; linarith only [hτ]
  have htwoA : 2 * A < 1 - τ / 1000 := by dsimp [A]; linarith only [hτ]
  have hcross : A < B - C + D := by dsimp [A, B, C, D]; linarith only [hτ]
  have hBClo : 19 / 100 - τ < B - C := by dsimp [B, C]; linarith only [hτ]
  have hDlo : 19 / 100 - τ < D := by dsimp [D, B, A]; linarith only [hτ]
  have hCup : C < 81 / 200 + τ := by dsimp [C]; linarith only [hτ]
  have hBlo : 119 / 200 - τ < B := by dsimp [B]; linarith only [hτ]
  have hsix : 1 + τ / 1000 < 6 * D := by dsimp [D, B, A]; linarith only [hτ]
  have hcolorGap : 1 + τ / 1000 - 4 * D <
      1 - 1058 / 3125 - 40481 / 100000 - τ / 5 := by dsimp [D, B, A]; linarith only [hτ]
  by_cases hI : ∃ i, C ≤ α i
  · exact Or.inl hI
  right
  by_cases hII : ∃ s : Finset (Fin n), A ≤ ∑ i ∈ s, α i ∧ ∑ i ∈ s, α i ≤ B
  · exact Or.inl hII
  right
  by_contra hIII
  have hupper (i : Fin n) : α i < C := lt_of_not_ge (fun hi => hI ⟨i, hi⟩)
  have hsmall (i : Fin n) : α i < A := (hupper i).trans hCA
  have havoid (s : Finset (Fin n)) :
      ¬ (A ≤ ∑ i ∈ s, α i ∧ ∑ i ∈ s, α i ≤ B) := fun hs => hII ⟨s, hs⟩
  have habove (s : Finset (Fin n)) (hs : A ≤ ∑ i ∈ s, α i) :
      B < ∑ i ∈ s, α i := lt_of_not_ge (fun ht => havoid s ⟨hs, ht⟩)
  have hpair (i j : Fin n) (hij : i ≠ j) : α i + α j < A := by
    by_contra hijLow
    have hijHigh : B < α i + α j := by
      have hh := habove {i, j} (by simpa [Finset.sum_insert, hij] using le_of_not_gt hijLow)
      simpa [Finset.sum_insert, hij] using hh
    let V : Finset (Fin n) := ({i, j} : Finset (Fin n))ᶜ
    have hTsplit : α i + α j + (∑ k ∈ V, α k) = T := by
      simpa [V, T, Finset.sum_insert, hij] using
        Finset.sum_add_sum_compl ({i, j} : Finset (Fin n)) α
    have hk : ∃ k ∈ V, D < α k := by
      by_contra hk
      push Not at hk
      have hdisjoint : Disjoint ({i} : Finset (Fin n)) V := by
        apply Finset.disjoint_left.mpr
        intro k hki hkV
        have hki' : k = i := Finset.mem_singleton.mp hki
        subst k
        simp [V] at hkV
      have hh := sum_add_sum_lt_of_no_subset_sum_in_Icc α A B havoid {i} V hdisjoint
        (by simpa only [Finset.sum_singleton] using hsmall i) hk
      simp only [Finset.sum_singleton] at hh
      have hTu : T < A + C := by
        calc
          T = (α i + ∑ k ∈ V, α k) + α j := by rw [← hTsplit]; ring
          _ < A + C := add_lt_add hh (hupper j)
      exact (not_lt_of_ge hTlo) (hTu.trans hAC)
    obtain ⟨k, hkV, hkD⟩ := hk
    have hki : k ≠ i ∧ k ≠ j := by simpa [V] using hkV
    have hik : i ≠ k := hki.1.symm
    have hjk : j ≠ k := hki.2.symm
    have hiBC : B - C < α i := by
      simpa only [add_sub_cancel_right] using sub_lt_sub hijHigh (hupper j)
    have hjBC : B - C < α j := by
      have hh := sub_lt_sub hijHigh (hupper i)
      simpa only [add_sub_cancel_left] using hh
    have hikHigh : B < α i + α k := by
      have hh := habove {i, k} (by
        have hbase : A ≤ α i + α k := by
          linarith only [hijHigh, hupper j, hkD, hcross]
        simpa [Finset.sum_insert, hik] using hbase)
      simpa [Finset.sum_insert, hik] using hh
    have hjkHigh : B < α j + α k := by
      have hh := habove {j, k} (by
        have hbase : A ≤ α j + α k := by
          linarith only [hijHigh, hupper i, hkD, hcross]
        simpa [Finset.sum_insert, hjk] using hbase)
      simpa [Finset.sum_insert, hjk] using hh
    apply hIII
    refine ⟨i, j, k, hij, hik, hjk, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · exact hBClo.le.trans hiBC.le
    · exact (hupper i).le.trans hCup.le
    · exact hBClo.le.trans hjBC.le
    · exact (hupper j).le.trans hCup.le
    · exact hDlo.le.trans hkD.le
    · exact (hupper k).le.trans hCup.le
    · exact hBlo.le.trans hijHigh.le
    · exact hBlo.le.trans hikHigh.le
    · exact hBlo.le.trans hjkHigh.le
  let H : Finset (Fin n) := Finset.univ.filter (fun i => D < α i)
  let S : Finset (Fin n) := Hᶜ
  have hSupper (i : Fin n) (hi : i ∈ S) : α i ≤ D := by
    have hiH : i ∉ H := Finset.mem_compl.mp hi
    by_contra hnot
    exact hiH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hnot⟩)
  have hHfive : 5 ≤ H.card := by
    by_contra hnot
    have hHfour : H.card ≤ 4 := by omega
    obtain ⟨U, hUH, hUcard⟩ := Finset.exists_subset_card_eq (s := H) (n := min 2 H.card)
      (min_le_right _ _)
    have hUtwo : U.card ≤ 2 := hUcard.trans_le (min_le_left _ _)
    have hVtwo : (H \ U).card ≤ 2 := by
      rw [Finset.card_sdiff_of_subset hUH]
      omega
    have hUsmall := sum_lt_of_card_le_two α A hA hsmall hpair U hUtwo
    have hVsmall := sum_lt_of_card_le_two α A hA hsmall hpair (H \ U) hVtwo
    have hUS : Disjoint U S := by
      apply Finset.disjoint_left.mpr
      intro i hiU hiS
      exact (Finset.mem_compl.mp hiS) (hUH hiU)
    have hUScross := sum_add_sum_lt_of_no_subset_sum_in_Icc α A B havoid U S hUS hUsmall hSupper
    have hsplitH : (∑ i ∈ H \ U, α i) + ∑ i ∈ U, α i = ∑ i ∈ H, α i :=
      Finset.sum_sdiff hUH
    have hsplitAll : (∑ i ∈ H, α i) + ∑ i ∈ S, α i = T :=
      Finset.sum_add_sum_compl H α
    have hTu : T < 2 * A := by
      calc
        T = ((∑ i ∈ U, α i) + ∑ i ∈ S, α i) + ∑ i ∈ H \ U, α i := by
          rw [← hsplitAll, ← hsplitH]
          ring
        _ < A + A := add_lt_add hUScross hVsmall
        _ = 2 * A := by ring
    exact (not_lt_of_ge hTlo) (hTu.trans htwoA)
  have hHlefive : H.card ≤ 5 := by
    by_contra hnot
    have hHsix : 6 ≤ H.card := by omega
    have hcast : (6 : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hHsix
    have hHlo : 6 * D ≤ ∑ i ∈ H, α i := by
      calc
        6 * D ≤ (H.card : ℝ) * D := mul_le_mul_of_nonneg_right hcast hD.le
        _ = ∑ _i ∈ H, D := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2.le)
    have hHup : (∑ i ∈ H, α i) ≤ T :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => hα i)
    exact (not_lt_of_ge (hHlo.trans hHup)) (hThi.trans_lt hsix)
  have hHcard : H.card = 5 := le_antisymm hHlefive hHfive
  obtain ⟨c, hc⟩ := three_color_five_singletons H color hHcard
  let K : Finset (Fin n) := H.filter (fun i => color i ≠ c)
  let I : Finset (Fin n) := Finset.univ.filter (fun i => color i = c)
  have hKcast : (4 : ℝ) ≤ (K.card : ℝ) := by exact_mod_cast hc
  have hKlo : 4 * D ≤ ∑ i ∈ K, α i := by
    calc
      4 * D ≤ (K.card : ℝ) * D := mul_le_mul_of_nonneg_right hKcast hD.le
      _ = ∑ _i ∈ K, D := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun i hi =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.le)
  have hIK : Disjoint I K := by
    apply Finset.disjoint_left.mpr
    intro i hiI hiK
    exact (Finset.mem_filter.mp hiK).2 (Finset.mem_filter.mp hiI).2
  have hIKsum : (∑ i ∈ I, α i) + ∑ i ∈ K, α i ≤ T := by
    rw [← Finset.sum_union hIK]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => hα i)
  have hcolorc := hcolor c
  change 1 - 1058 / 3125 - 40481 / 100000 - τ / 5 ≤ ∑ i ∈ I, α i at hcolorc
  have hcolorUp : (∑ i ∈ I, α i) ≤ 1 + τ / 1000 - 4 * D := by
    apply (le_sub_iff_add_le).mpr
    exact (add_le_add (le_refl (∑ i ∈ I, α i)) hKlo).trans (hIKsum.trans hThi)
  exact (not_lt_of_ge hcolorc) (hcolorUp.trans_lt hcolorGap)

theorem minorant_three_prime_colored_slot_trichotomy
    (τ : ℝ) (hτ : 0 < τ) (hτsmall : τ ≤ 1 / 10 ^ 10)
    (r : Fin 3 → Fin 5)
    (α : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℝ)
    (hα : ∀ c i, 0 ≤ α c i)
    (hcolor : ∀ c : Fin 3,
      1 - 1058 / 3125 - 40481 / 100000 - τ / 5 ≤ ∑ i, α c i)
    (htotal : |(∑ c, ∑ i, α c i) - 1| ≤ τ / 1000)
    (hmu : ∀ (c : Fin 3) (i : Fin (2 * ((r c).val + 1))),
      i.val < (r c).val + 1 → α c i ≤ 1 / 10) :
    let I := Σ c : Fin 3, Fin (2 * ((r c).val + 1))
    (∃ s : I,
      (r s.1).val + 1 ≤ s.2.val ∧ 1058 / 3125 - τ ≤ α s.1 s.2) ∨
    (∃ S : Finset I,
      40481 / 100000 - τ ≤ ∑ s ∈ S, α s.1 s.2 ∧
        (∑ s ∈ S, α s.1 s.2) ≤ 59519 / 100000 + τ) ∨
    (∃ s t u : I,
      s ≠ t ∧ s ≠ u ∧ t ≠ u ∧
      (r s.1).val + 1 ≤ s.2.val ∧ (r t.1).val + 1 ≤ t.2.val ∧
      (r u.1).val + 1 ≤ u.2.val ∧
      (19 / 100 - τ ≤ α s.1 s.2 ∧
        α s.1 s.2 ≤ 81 / 200 + τ) ∧
      (19 / 100 - τ ≤ α t.1 t.2 ∧
        α t.1 t.2 ≤ 81 / 200 + τ) ∧
      (19 / 100 - τ ≤ α u.1 u.2 ∧
        α u.1 u.2 ≤ 81 / 200 + τ) ∧
      119 / 200 - τ ≤ α s.1 s.2 + α t.1 t.2 ∧
      119 / 200 - τ ≤ α s.1 s.2 + α u.1 u.2 ∧
      119 / 200 - τ ≤ α t.1 t.2 + α u.1 u.2) := by
  classical
  intro I
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  have htotalEq :
      (∑ i : Fin (Fintype.card I), α (e.symm i).1 (e.symm i).2) =
        ∑ c, ∑ i, α c i :=
    (e.symm.sum_comp (fun s : I => α s.1 s.2)).trans (Fintype.sum_sigma _)
  have hcolorEq (c : Fin 3) :
      (∑ i ∈ (Finset.univ.filter (fun i : Fin (Fintype.card I) => (e.symm i).1 = c)),
        α (e.symm i).1 (e.symm i).2) = ∑ j, α c j := by
    calc
      _ = ∑ i : Fin (Fintype.card I),
          if (e.symm i).1 = c then α (e.symm i).1 (e.symm i).2 else 0 := by
        rw [Finset.sum_filter]
      _ = ∑ s : I, if s.1 = c then α s.1 s.2 else 0 :=
        e.symm.sum_comp (fun s : I => if s.1 = c then α s.1 s.2 else 0)
      _ = ∑ j, α c j := by rw [Fintype.sum_sigma]; simp
  have hcases := minorant_three_prime_heathBrown_trichotomy τ hτ hτsmall
    (fun i : Fin (Fintype.card I) => α (e.symm i).1 (e.symm i).2)
    (fun i => (e.symm i).1)
    (fun i => hα (e.symm i).1 (e.symm i).2)
    (by simpa only [htotalEq] using htotal)
    (fun c => by simpa only [hcolorEq c] using hcolor c)
  have hNonMu (s : I) (hs : 19 / 100 - τ ≤ α s.1 s.2) :
      (r s.1).val + 1 ≤ s.2.val := by
    by_contra hbad
    have hsmall := hmu s.1 s.2 (by omega)
    have hlt : (1 / 10 : ℝ) < α s.1 s.2 :=
      (by linarith only [hτsmall] : (1 / 10 : ℝ) < 19 / 100 - τ).trans_le hs
    exact (not_lt_of_ge hsmall) hlt
  rcases hcases with ⟨i, hi⟩ | ⟨S, hSlo, hShi⟩ |
    ⟨i, j, k, hij, hik, hjk, hi, hj, hk, hijLo, hikLo, hjkLo⟩
  · refine Or.inl ⟨e.symm i, hNonMu _ ?_, hi⟩
    exact (by linarith only [] :
      19 / 100 - τ ≤ 1058 / 3125 - τ).trans hi
  · have hsum :
        (∑ s ∈ S.image e.symm, α s.1 s.2) =
          ∑ i ∈ S, α (e.symm i).1 (e.symm i).2 :=
      Finset.sum_image (fun i _ j _ h => e.symm.injective h)
    exact Or.inr (Or.inl ⟨S.image e.symm,
      by simpa only [hsum] using hSlo, by simpa only [hsum] using hShi⟩)
  · refine Or.inr (Or.inr ⟨e.symm i, e.symm j, e.symm k,
      ?_, ?_, ?_, hNonMu _ hi.1, hNonMu _ hj.1, hNonMu _ hk.1,
      hi, hj, hk, hijLo, hikLo, hjkLo⟩)
    · exact fun h => hij (e.symm.injective h)
    · exact fun h => hik (e.symm.injective h)
    · exact fun h => hjk (e.symm.injective h)

open Classical in
theorem minorantHB_three_box_radial_support
    (A B t : Fin 3 → ℝ) (U Θ : ℝ)
    (hA : ∀ c, 1 ≤ A c) (hAB : ∀ c, A c ≤ B c)
    (hΘ : 1 < Θ) (hΘtwo : Θ ≤ 2)
    (ht : ∀ c, 0 ≤ t c) (htten : ∀ c, t c ≤ 10)
    (r : Fin 3 → Fin 5)
    (ν : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℕ)
    (hν : ν ∈ Fintype.piFinset (fun c : Fin 3 =>
      minorantHBBoxes ((r c).val + 1) (A c) (B c) Θ)) :
    let I := Σ c : Fin 3, Fin (2 * ((r c).val + 1))
    let β : I → MonoidAlgebra ℂ ℕ := fun s =>
      minorantHBLocalizedSlot ((r s.1).val + 1) U Θ (t s.1) (ν s.1) s.2
    let P : ℝ := ∏ s : I, Θ ^ (ν s.1 s.2)
    ∀ n ∈ (∏ s : I, β s).coeff.support,
      P / Θ ^ 30 ≤ (n : ℝ) ∧ (n : ℝ) ≤ P * Θ ^ 30 := by
  intro I β P n hn
  have hΘpos : 0 < Θ := zero_lt_one.trans hΘ
  have hcard : Fintype.card I ≤ 30 := by
    change Fintype.card (Σ c : Fin 3, Fin (2 * ((r c).val + 1))) ≤ 30
    rw [Fintype.card_sigma]
    calc
      (∑ c : Fin 3, Fintype.card (Fin (2 * ((r c).val + 1)))) ≤
          ∑ _c : Fin 3, (10 : ℕ) := by
        apply Finset.sum_le_sum
        intro c _hc
        simp only [Fintype.card_fin]
        have hc := (r c).isLt
        omega
      _ = 30 := by norm_num
  have hnz := Finsupp.mem_support_iff.mp hn
  rw [minorantHB_product_coefficient β n] at hnz
  obtain ⟨d, hd, hdz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  have hprod : (∏ s : I, d s) = n := (ite_ne_right_iff.mp hdz).1
  have hslot (s : I) :
      Θ ^ (ν s.1 s.2) / Θ ≤ (d s : ℝ) ∧
        (d s : ℝ) ≤ Θ * Θ ^ (ν s.1 s.2) := by
    have h := (minorantHB_box_localization ((r s.1).val + 1)
      (Nat.succ_pos _) (A s.1) (B s.1) U Θ (t s.1)
      (hA s.1) (hAB s.1) hΘ hΘtwo (ht s.1) (htten s.1)).2.2
        (ν s.1) (Fintype.mem_piFinset.mp hν s.1) s.2 (d s)
        (Fintype.mem_piFinset.mp hd s)
    exact ⟨h.1, h.2.1⟩
  have hP : 0 ≤ P := Finset.prod_nonneg fun s _ => pow_nonneg hΘpos.le _
  have hpowers : Θ ^ Fintype.card I ≤ Θ ^ 30 := pow_le_pow_right₀ hΘ.le hcard
  have hcast : (∏ s : I, (d s : ℝ)) = (n : ℝ) := by exact_mod_cast hprod
  constructor
  · calc
      P / Θ ^ 30 ≤ P / Θ ^ Fintype.card I :=
        div_le_div_of_nonneg_left hP (pow_pos hΘpos _) hpowers
      _ = ∏ s : I, Θ ^ (ν s.1 s.2) / Θ := by
        simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, P]
      _ ≤ ∏ s : I, (d s : ℝ) :=
        Finset.prod_le_prod₀
          (fun s _ => div_nonneg (pow_nonneg hΘpos.le _) hΘpos.le)
          (fun s _ => (hslot s).1)
      _ = (n : ℝ) := hcast
  · calc
      (n : ℝ) = ∏ s : I, (d s : ℝ) := hcast.symm
      _ ≤ ∏ s : I, Θ * Θ ^ (ν s.1 s.2) :=
        Finset.prod_le_prod₀ (fun s _ => Nat.cast_nonneg (d s))
          (fun s _ => (hslot s).2)
      _ = Θ ^ Fintype.card I * P := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, P]
      _ ≤ Θ ^ 30 * P := mul_le_mul_of_nonneg_right hpowers hP
      _ = P * Θ ^ 30 := mul_comm _ _

open Classical in
theorem minorantHB_three_radial_selected_support
    (A B t : Fin 3 → ℝ) (U Θ x : ℝ)
    (hA : ∀ c, 1 ≤ A c) (hAB : ∀ c, A c ≤ B c)
    (hΘ : 1 < Θ) (hΘtwo : Θ ≤ 2)
    (ht : ∀ c, 0 ≤ t c) (htten : ∀ c, t c ≤ 10)
    (r : Fin 3 → Fin 5)
    (ν : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℕ)
    (hν : ν ∈ Fintype.piFinset (fun c : Fin 3 =>
      minorantHBBoxes ((r c).val + 1) (A c) (B c) Θ)) :
    let I := Σ c : Fin 3, Fin (2 * ((r c).val + 1))
    let β : I → MonoidAlgebra ℂ ℕ := fun s =>
      minorantHBLocalizedSlot ((r s.1).val + 1) U Θ (t s.1) (ν s.1) s.2
    let P : ℝ := ∏ s : I, Θ ^ (ν s.1 s.2)
    x * Θ ^ 30 ≤ P → P * Θ ^ 30 ≤ 2 * x →
      ∀ n ∈ (∏ s : I, β s).coeff.support, x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x := by
  intro I β P hlo hhi n hn
  have hpow : 0 < Θ ^ 30 := pow_pos (zero_lt_one.trans hΘ) _
  have hrad := minorantHB_three_box_radial_support A B t U Θ
    hA hAB hΘ hΘtwo ht htten r ν hν n hn
  exact ⟨((le_div_iff₀ hpow).mpr hlo).trans hrad.1, hrad.2.trans hhi⟩

section

open scoped ContDiff
open Classical in
theorem minorantHBLocalizedSlot_smooth_profiles :
    ∃ C : ℕ → ℝ, (∀ k : ℕ, 0 < C k) ∧
      ∀ Θ : ℝ, 1 < Θ → Θ ≤ 2 →
      ∀ (j : ℕ) (U t : ℝ) (ν : Fin (2 * j) → ℕ) (i : Fin (2 * j)),
        j ≤ i.val → 0 ≤ t → t ≤ 10 →
        let N : ℝ := Θ ^ ν i
        let φ : ℝ → ℝ := fun u =>
          minorantHBProfile Θ u * Real.rpow (N * u) (-t) *
            (if i.val + 1 = 2 * j then Real.log (N * u) else 1)
        1 ≤ N ∧ ContDiff ℝ ∞ φ ∧
          Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 2 ∧
          (∀ k u, ‖iteratedDeriv k φ u‖ ≤ C k * (1 + Real.log N) / (Θ - 1) ^ k) ∧
          ∀ n : ℕ,
            (minorantHBLocalizedSlot j U Θ t ν i).coeff n = (φ ((n : ℝ) / N) : ℂ) := by
  obtain ⟨C, hC, hprofiles⟩ :=
    heathBrown_geometric_profiles_uniform
  refine ⟨C, hC, ?_⟩
  intro Θ hΘ hΘtwo j U t ν i hi ht htten N φ
  have hΘpos : 0 < Θ := zero_lt_one.trans hΘ
  have hN : 1 ≤ N := one_le_pow₀ hΘ.le
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hη := (hprofiles Θ hΘ hΘtwo).2.1
  change Function.support (minorantHBProfile Θ) = Set.Ioo Θ⁻¹ Θ at hη
  have hp := (hprofiles Θ hΘ hΘtwo).2.2.2.1
    N t (decide (i.val + 1 = 2 * j)) hN ht htten
  have hp' : ContDiff ℝ ∞ φ ∧ Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 2 ∧
      ∀ k u, ‖iteratedDeriv k φ u‖ ≤ C k * (1 + Real.log N) / (Θ - 1) ^ k := by
    simpa [φ, minorantHBProfile] using hp
  refine ⟨hN, hp'.1, hp'.2.1, hp'.2.2, ?_⟩
  intro n
  have hcancel : N * ((n : ℝ) / N) = (n : ℝ) := mul_div_cancel₀ _ hNpos.ne'
  by_cases hn : n = 0
  · subst n
    simp [minorantHBLocalizedSlot_coefficient, φ, minorantHBProfile]
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hslot : minorantHBSlot j U i n =
      if i.val + 1 = 2 * j then Real.log (n : ℝ) else 1 := by
    rw [minorantHBSlot, ite_eq_right (not_lt.mpr hi)]
    split_ifs <;> simp [hn]
  rw [minorantHBLocalizedSlot_coefficient]
  by_cases hmem : n ∈ Finset.Icc 1 ⌊Θ * Θ ^ ν i⌋₊
  · rw [ite_eq_left hmem]
    change ((minorantHBProfile Θ ((n : ℝ) / N) *
      Real.rpow (n : ℝ) (-t) * minorantHBSlot j U i n : ℝ) : ℂ) = _
    simp only [φ, hcancel, hslot]
  · have hηzero : minorantHBProfile Θ ((n : ℝ) / N) = 0 := by
      by_contra hz
      have hzmem : (n : ℝ) / N ∈ Function.support (minorantHBProfile Θ) := hz
      rw [hη] at hzmem
      have hnupper : (n : ℝ) ≤ Θ * Θ ^ ν i :=
        ((div_lt_iff₀ hNpos).mp hzmem.2).le
      apply hmem
      exact Finset.mem_Icc.mpr ⟨hnpos,
        (Nat.le_floor_iff (mul_nonneg hΘpos.le (pow_nonneg hΘpos.le _))).mpr hnupper⟩
    rw [ite_eq_right hmem]
    simp only [φ, hηzero, zero_mul, Complex.ofReal_zero]

open Classical in
theorem minorantHB_three_unmasked_term_geometry
    (τ : ℝ) (hτ : 0 < τ) (hτsmall : τ ≤ 1 / 10 ^ 10) :
    let a : ℝ := 40481 / 100000
    let ζ : ℝ := 1 - 1058 / 3125 - a
    ∃ X : ℝ, 2 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ Θ : ℝ, 1 < Θ → Θ ≤ 2 →
      ∀ (r : Fin 3 → Fin 5) (t : Fin 3 → ℝ),
        (∀ c, 0 ≤ t c) → (∀ c, t c ≤ 10) →
      ∀ ν d : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℕ,
        ν ∈ Fintype.piFinset (fun c : Fin 3 =>
          minorantHBBoxes ((r c).val + 1) (x ^ (ζ - τ / 10)) (x ^ (a + τ / 10)) Θ) →
        (x ≤ ((∏ c, ∏ i, d c i : ℕ) : ℝ) ∧
          ((∏ c, ∏ i, d c i : ℕ) : ℝ) ≤ 3 * x) →
        (∏ c : Fin 3, ∏ i,
          (minorantHBLocalizedSlot ((r c).val + 1) (x ^ (9 / 100 : ℝ))
            Θ (t c) (ν c) i).coeff (d c i)) ≠ 0 →
        let α : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℝ :=
          fun c i => Real.logb x (Θ ^ ν c i)
        Fintype.card (Σ c : Fin 3, Fin (2 * ((r c).val + 1))) ≤ 30 ∧
          (∀ c i, 0 ≤ α c i) ∧
          (∀ c : Fin 3, ζ - τ / 5 ≤ ∑ i, α c i) ∧
          |(∑ c, ∑ i, α c i) - 1| ≤ τ / 1000 ∧
          ∀ (c : Fin 3) (i : Fin (2 * ((r c).val + 1))),
            i.val < (r c).val + 1 → α c i ≤ 1 / 10 := by
  intro a ζ
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  let X : ℝ := max 2 (Real.exp (100000 * (Real.log 2 + Real.log 3) / τ))
  refine ⟨X, le_max_left _ _, ?_⟩
  intro x hx Θ hΘ hΘtwo r t ht htten ν d hν htotal hterm α
  have hxTwo : 2 ≤ x := (le_max_left _ _).trans hx
  have hxOne : 1 < x := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hxTwo
  have hxPos : 0 < x := zero_lt_one.trans hxOne
  have hlogx : 0 < Real.log x := Real.log_pos hxOne
  have hΘpos : 0 < Θ := zero_lt_one.trans hΘ
  have hlarge : 100000 * (Real.log 2 + Real.log 3) / τ ≤ Real.log x :=
    (Real.le_log_iff_exp_le hxPos).mpr ((le_max_right _ _).trans hx)
  have hsmall : (Real.log 2 + Real.log 3) / Real.log x ≤ τ / 100000 := by
    apply (div_le_iff₀ hlogx).mpr
    have hh := (div_le_iff₀ hτ).mp hlarge
    calc
      Real.log 2 + Real.log 3 ≤ (Real.log x * τ) / 100000 :=
        (le_div_iff₀ (by norm_num : (0 : ℝ) < 100000)).mpr
          (by simpa only [mul_comm] using hh)
      _ = τ / 100000 * Real.log x := by ring
  let e : ℝ := Real.logb x Θ
  have he : 0 ≤ e := Real.logb_nonneg hxOne hΘ.le
  have heSmall : e ≤ τ / 100000 :=
    (div_le_div_of_nonneg_right
      ((Real.log_le_log hΘpos hΘtwo).trans (le_add_of_nonneg_right hlog3)) hlogx.le).trans
      hsmall
  have hthreeSmall : Real.logb x 3 ≤ τ / 100000 :=
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left hlog2) hlogx.le).trans hsmall
  have hA : 1 ≤ x ^ (ζ - τ / 10) :=
    Real.one_le_rpow hxOne.le (by dsimp [ζ, a]; linarith only [hτsmall])
  have hAB : x ^ (ζ - τ / 10) ≤ x ^ (a + τ / 10) :=
    Real.rpow_le_rpow_of_exponent_le hxOne.le (by dsimp [ζ, a]; linarith only [hτ])
  have hs (c : Fin 3) (i : Fin (2 * ((r c).val + 1))) :
      d c i ∈ (minorantHBLocalizedSlot ((r c).val + 1) (x ^ (9 / 100 : ℝ))
        Θ (t c) (ν c) i).coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    exact (Finset.prod_ne_zero_iff.mp
      ((Finset.prod_ne_zero_iff.mp hterm) c (Finset.mem_univ c))) i (Finset.mem_univ i)
  have hslot (c : Fin 3) (i : Fin (2 * ((r c).val + 1))) :
      Θ ^ ν c i / Θ ≤ (d c i : ℝ) ∧ (d c i : ℝ) ≤ Θ * Θ ^ ν c i := by
    have hw := (minorantHB_box_localization ((r c).val + 1) (by omega)
      (x ^ (ζ - τ / 10)) (x ^ (a + τ / 10)) (x ^ (9 / 100 : ℝ))
      Θ (t c) hA hAB hΘ hΘtwo (ht c) (htten c)).2.2
        (ν c) (Fintype.mem_piFinset.mp hν c) i (d c i) (hs c i)
    exact ⟨hw.1, hw.2.1⟩
  have hslots (c : Fin 3) : 2 * ((r c).val + 1) ≤ 10 := by
    have hr := (r c).isLt
    omega
  have hdPos (c : Fin 3) (i : Fin (2 * ((r c).val + 1))) : 0 < (d c i : ℝ) :=
    (div_pos (pow_pos hΘpos _) hΘpos).trans_le (hslot c i).1
  have hlogSlot (c : Fin 3) (i : Fin (2 * ((r c).val + 1))) :
      α c i - e ≤ Real.logb x (d c i : ℝ) ∧
        Real.logb x (d c i : ℝ) ≤ α c i + e := by
    have hlo := Real.logb_le_logb_of_le hxOne
      (div_pos (pow_pos hΘpos _) hΘpos) (hslot c i).1
    rw [Real.logb_div (pow_ne_zero _ hΘpos.ne') hΘpos.ne'] at hlo
    have hhi := Real.logb_le_logb_of_le hxOne (hdPos c i) (hslot c i).2
    rw [Real.logb_mul hΘpos.ne' (pow_ne_zero _ hΘpos.ne')] at hhi
    exact ⟨hlo, by simpa only [add_comm] using hhi⟩
  have hlogProd : Real.logb x ((∏ c, ∏ i, d c i : ℕ) : ℝ) =
      ∑ c, ∑ i, Real.logb x (d c i : ℝ) := by
    rw [Nat.cast_prod, Real.logb_prod Finset.univ _ (fun c _ => by
      rw [Nat.cast_prod]
      exact (Finset.prod_pos (fun i _ => hdPos c i)).ne')]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Nat.cast_prod]
    exact Real.logb_prod Finset.univ _ (fun i _ => (hdPos c i).ne')
  have htotalBounds :
      1 ≤ ∑ c, ∑ i, Real.logb x (d c i : ℝ) ∧
        (∑ c, ∑ i, Real.logb x (d c i : ℝ)) ≤ 1 + Real.logb x 3 := by
    have hlo := Real.logb_le_logb_of_le hxOne hxPos htotal.1
    have hhi := Real.logb_le_logb_of_le hxOne (hxPos.trans_le htotal.1) htotal.2
    rw [Real.logb_self_eq_one hxOne, hlogProd] at hlo
    rw [hlogProd, Real.logb_mul (by norm_num : (3 : ℝ) ≠ 0) hxPos.ne',
      Real.logb_self_eq_one hxOne] at hhi
    exact ⟨hlo, by simpa only [add_comm] using hhi⟩
  have herror (c : Fin 3) :
      (∑ i, α c i) - 10 * e ≤ ∑ i, Real.logb x (d c i : ℝ) ∧
        (∑ i, Real.logb x (d c i : ℝ)) ≤ (∑ i, α c i) + 10 * e := by
    have hlo := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hlogSlot c i).1)
    have hhi := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hlogSlot c i).2)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlo hhi
    have hc : ((2 * ((r c).val + 1) : ℕ) : ℝ) ≤ 10 := by exact_mod_cast hslots c
    have herr := mul_le_mul_of_nonneg_right hc he
    constructor <;> linarith only [hlo, hhi, herr]
  have hall :
      (∑ c, ∑ i, α c i) - 30 * e ≤ ∑ c, ∑ i, Real.logb x (d c i : ℝ) ∧
        (∑ c, ∑ i, Real.logb x (d c i : ℝ)) ≤ (∑ c, ∑ i, α c i) + 30 * e := by
    have hlo := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => (herror c).1)
    have hhi := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => (herror c).2)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hlo hhi
    constructor <;> linarith only [hlo, hhi]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sigma]
    calc
      (∑ c : Fin 3, Fintype.card (Fin (2 * ((r c).val + 1)))) ≤
          ∑ _c : Fin 3, (10 : ℕ) := by
        exact Finset.sum_le_sum (fun c _ => by
          simpa only [Fintype.card_fin] using hslots c)
      _ = 30 := by norm_num
  · exact fun c i => Real.logb_nonneg hxOne (one_le_pow₀ hΘ.le)
  · intro c
    have hνc := Fintype.mem_piFinset.mp hν c
    dsimp only [minorantHBBoxes] at hνc
    have hlo := (Finset.mem_filter.mp hνc).2.1
    have hl := Real.logb_le_logb_of_le hxOne
      (div_pos (Real.rpow_pos_of_pos hxPos _) (pow_pos hΘpos _)) hlo
    rw [Real.logb_div (Real.rpow_pos_of_pos hxPos _).ne' (pow_pos hΘpos _).ne',
      Real.logb_rpow hxPos hxOne.ne', Real.logb_pow,
      Real.logb_prod Finset.univ _ (fun i _ => pow_ne_zero _ hΘpos.ne')] at hl
    change ζ - τ / 10 - ((2 * ((r c).val + 1) : ℕ) : ℝ) * e ≤ ∑ i, α c i at hl
    have hc : ((2 * ((r c).val + 1) : ℕ) : ℝ) ≤ 10 := by exact_mod_cast hslots c
    have herr := mul_le_mul_of_nonneg_right hc he
    linarith only [hl, herr, heSmall, hτ]
  · apply abs_le.mpr
    constructor <;> linarith only [hall.1, hall.2, htotalBounds.1,
      htotalBounds.2, heSmall, hthreeSmall, hτ]
  · intro c i hi
    have hm := (minorantHBLocalizedSlot_moebius_support ((r c).val + 1)
      (x ^ (9 / 100 : ℝ)) Θ (t c) (ν c) i hi (d c i) (hs c i)).2
    have hdHi : Real.logb x (d c i : ℝ) ≤ 9 / 100 :=
      (Real.logb_le_iff_le_rpow hxOne (hdPos c i)).mpr hm
    have hsl := (hlogSlot c i).1
    linarith only [hdHi, hsl, heSmall, hτsmall]

open Classical in
theorem minorantHB_three_unmasked_term_cases
    (τ : ℝ) (hτ : 0 < τ) (hτsmall : τ ≤ 1 / 10 ^ 10) :
    let a : ℝ := 40481 / 100000
    let ζ : ℝ := 1 - 1058 / 3125 - a
    ∃ X : ℝ, 2 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ Θ : ℝ, 1 < Θ → Θ ≤ 2 →
      ∀ (r : Fin 3 → Fin 5) (t : Fin 3 → ℝ),
        (∀ c, 0 ≤ t c) → (∀ c, t c ≤ 10) →
      ∀ ν d : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℕ,
        ν ∈ Fintype.piFinset (fun c : Fin 3 =>
          minorantHBBoxes ((r c).val + 1) (x ^ (ζ - τ / 10)) (x ^ (a + τ / 10)) Θ) →
        (x ≤ ((∏ c, ∏ i, d c i : ℕ) : ℝ) ∧ ((∏ c, ∏ i, d c i : ℕ) : ℝ) ≤ 3 * x) →
        (∏ c : Fin 3, ∏ i,
          (minorantHBLocalizedSlot ((r c).val + 1) (x ^ (9 / 100 : ℝ))
            Θ (t c) (ν c) i).coeff (d c i)) ≠ 0 →
        let α : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℝ :=
          fun c i => Real.logb x (Θ ^ ν c i)
        let I := Σ c : Fin 3, Fin (2 * ((r c).val + 1))
        Fintype.card I ≤ 30 ∧
          ((∃ s : I,
            (r s.1).val + 1 ≤ s.2.val ∧ 1058 / 3125 - τ ≤ α s.1 s.2) ∨
          (∃ S : Finset I,
            a - τ ≤ ∑ s ∈ S, α s.1 s.2 ∧
              (∑ s ∈ S, α s.1 s.2) ≤ 59519 / 100000 + τ) ∨
          (∃ s t u : I,
            s ≠ t ∧ s ≠ u ∧ t ≠ u ∧
            (r s.1).val + 1 ≤ s.2.val ∧ (r t.1).val + 1 ≤ t.2.val ∧
            (r u.1).val + 1 ≤ u.2.val ∧
            (19 / 100 - τ ≤ α s.1 s.2 ∧ α s.1 s.2 ≤ 81 / 200 + τ) ∧
            (19 / 100 - τ ≤ α t.1 t.2 ∧ α t.1 t.2 ≤ 81 / 200 + τ) ∧
            (19 / 100 - τ ≤ α u.1 u.2 ∧ α u.1 u.2 ≤ 81 / 200 + τ) ∧
            119 / 200 - τ ≤ α s.1 s.2 + α t.1 t.2 ∧
            119 / 200 - τ ≤ α s.1 s.2 + α u.1 u.2 ∧
            119 / 200 - τ ≤ α t.1 t.2 + α u.1 u.2)) := by
  intro a ζ
  obtain ⟨X, hX, hgeometry⟩ := minorantHB_three_unmasked_term_geometry τ hτ hτsmall
  refine ⟨X, hX, ?_⟩
  intro x hx Θ hΘ hΘtwo r t ht htten ν d hν htotal hterm α I
  have hg := hgeometry x hx Θ hΘ hΘtwo r t ht htten ν d hν htotal hterm
  refine ⟨hg.1, ?_⟩
  exact minorant_three_prime_colored_slot_trichotomy τ hτ hτsmall r α hg.2.1 hg.2.2.1
    hg.2.2.2.1 hg.2.2.2.2

open Classical in
theorem minorantHB_three_box_count (A B Θ : ℝ) :
    (∑ r : Fin 3 → Fin 5,
      (Fintype.piFinset (fun c : Fin 3 =>
        minorantHBBoxes ((r c).val + 1) A B Θ)).card) ≤
      125 * (⌈Real.log B / Real.log Θ⌉₊ + 1) ^ 30 := by
  let M : ℕ := ⌈Real.log B / Real.log Θ⌉₊ + 1
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hj (j : ℕ) : (minorantHBBoxes j A B Θ).card ≤ M ^ (2 * j) := by
    calc
      _ ≤ (Fintype.piFinset (fun _ : Fin (2 * j) => Finset.range M)).card :=
        Finset.card_filter_le _ _
      _ = M ^ (2 * j) := by simp only [Fintype.card_piFinset, Finset.card_range,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hr (r : Fin 3 → Fin 5) :
      (Fintype.piFinset (fun c : Fin 3 => minorantHBBoxes ((r c).val + 1) A B Θ)).card ≤
        M ^ 30 := by
    rw [Fintype.card_piFinset]
    calc
      _ ≤ ∏ _c : Fin 3, M ^ 10 := by
        apply Finset.prod_le_prod
        intro c _
        exact (hj ((r c).val + 1)).trans
          (pow_le_pow_right₀ hM (by have := (r c).isLt; omega))
      _ = M ^ 30 := by simp only [Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← pow_mul]
  calc
    _ ≤ ∑ _r : Fin 3 → Fin 5, M ^ 30 := Finset.sum_le_sum (fun r _ => hr r)
    _ = 125 * M ^ 30 := by simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]; norm_num

open Classical in
theorem minorantHB_three_unmasked_coefficient_cases
    (τ : ℝ) (hτ : 0 < τ) (hτsmall : τ ≤ 1 / 10 ^ 10) :
    let a : ℝ := 40481 / 100000
    let ζ : ℝ := 1 - 1058 / 3125 - a
    ∃ X : ℝ, 2 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ Θ : ℝ, 1 < Θ → Θ ≤ 2 →
      ∀ (r : Fin 3 → Fin 5) (t : Fin 3 → ℝ),
        (∀ c, 0 ≤ t c) → (∀ c, t c ≤ 10) →
      ∀ ν : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℕ,
        ν ∈ Fintype.piFinset (fun c : Fin 3 =>
          minorantHBBoxes ((r c).val + 1) (x ^ (ζ - τ / 10)) (x ^ (a + τ / 10)) Θ) →
      ∀ n : ℕ, x ≤ (n : ℝ) → (n : ℝ) ≤ 3 * x →
        (∏ s : Σ c : Fin 3, Fin (2 * ((r c).val + 1)),
          minorantHBLocalizedSlot ((r s.1).val + 1) (x ^ (9 / 100 : ℝ))
            Θ (t s.1) (ν s.1) s.2).coeff n ≠ 0 →
        let α : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℝ :=
          fun c i => Real.logb x (Θ ^ ν c i)
        let I := Σ c : Fin 3, Fin (2 * ((r c).val + 1))
        Fintype.card I ≤ 30 ∧
          ((∃ s : I,
            (r s.1).val + 1 ≤ s.2.val ∧ 1058 / 3125 - τ ≤ α s.1 s.2) ∨
          (∃ S : Finset I,
            a - τ ≤ ∑ s ∈ S, α s.1 s.2 ∧
              (∑ s ∈ S, α s.1 s.2) ≤ 59519 / 100000 + τ) ∨
          (∃ s t u : I,
            s ≠ t ∧ s ≠ u ∧ t ≠ u ∧
            (r s.1).val + 1 ≤ s.2.val ∧ (r t.1).val + 1 ≤ t.2.val ∧
            (r u.1).val + 1 ≤ u.2.val ∧
            (19 / 100 - τ ≤ α s.1 s.2 ∧ α s.1 s.2 ≤ 81 / 200 + τ) ∧
            (19 / 100 - τ ≤ α t.1 t.2 ∧ α t.1 t.2 ≤ 81 / 200 + τ) ∧
            (19 / 100 - τ ≤ α u.1 u.2 ∧ α u.1 u.2 ≤ 81 / 200 + τ) ∧
            119 / 200 - τ ≤ α s.1 s.2 + α t.1 t.2 ∧
            119 / 200 - τ ≤ α s.1 s.2 + α u.1 u.2 ∧
            119 / 200 - τ ≤ α t.1 t.2 + α u.1 u.2)) := by
  intro a ζ
  obtain ⟨X, hX, hcases⟩ := minorantHB_three_unmasked_term_cases τ hτ hτsmall
  refine ⟨X, hX, ?_⟩
  intro x hx Θ hΘ hΘtwo r t ht htten ν hν n hnlo hnhi hcoef α I
  let β : I → MonoidAlgebra ℂ ℕ := fun s =>
    minorantHBLocalizedSlot ((r s.1).val + 1) (x ^ (9 / 100 : ℝ))
      Θ (t s.1) (ν s.1) s.2
  change (∏ s : I, β s).coeff n ≠ 0 at hcoef
  rw [minorantHB_product_coefficient] at hcoef
  obtain ⟨d, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoef
  have hprod : (∏ s : I, d s) = n := by
    by_contra hbad
    exact hterm (ite_eq_right hbad)
  have hnonzero : (∏ s : I, (β s).coeff (d s)) ≠ 0 := by
    simpa only [ite_eq_left hprod] using hterm
  have hprod' : (∏ c : Fin 3, ∏ i, d ⟨c, i⟩) = n :=
    (Fintype.prod_sigma d).symm.trans hprod
  have hnonzero' : (∏ c : Fin 3, ∏ i,
      (minorantHBLocalizedSlot ((r c).val + 1) (x ^ (9 / 100 : ℝ))
        Θ (t c) (ν c) i).coeff (d ⟨c, i⟩)) ≠ 0 :=
    (congrArg (fun z : ℂ => z ≠ 0)
      (Fintype.prod_sigma (fun s : I => (β s).coeff (d s)))).mp hnonzero
  exact hcases x hx Θ hΘ hΘtwo r t ht htten ν (fun c i => d ⟨c, i⟩) hν
    (by simpa only [hprod'] using And.intro hnlo hnhi) hnonzero'

open Classical in
theorem sourceT3_localized_slot_support_norm
    (j : ℕ) (U Θ t : ℝ) (ν : Fin (2 * j) → ℕ) (i : Fin (2 * j))
    (hΘ : 1 < Θ) (hΘtwo : Θ ≤ 2) (ht : 0 ≤ t) :
    let N : ℝ := Θ ^ ν i
    (∀ n ∈ (minorantHBLocalizedSlot j U Θ t ν i).coeff.support,
      N / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) ∧
      ∀ n : ℕ, ‖(minorantHBLocalizedSlot j U Θ t ν i).coeff n‖ ≤
        1 + Real.log (n : ℝ) := by
  intro N
  have hΘpos : 0 < Θ := zero_lt_one.trans hΘ
  have hNpos : 0 < N := pow_pos hΘpos _
  obtain ⟨_, _, hprofiles⟩ :=
    heathBrown_geometric_profiles_uniform
  have hηsupport := (hprofiles Θ hΘ hΘtwo).2.1
  have hηrange := (hprofiles Θ hΘ hΘtwo).2.2.1
  change Function.support (minorantHBProfile Θ) = Set.Ioo Θ⁻¹ Θ at hηsupport
  change ∀ u : ℝ, 0 ≤ minorantHBProfile Θ u ∧ minorantHBProfile Θ u ≤ 1 at hηrange
  have hmem (n : ℕ)
      (hn : n ∈ (minorantHBLocalizedSlot j U Θ t ν i).coeff.support) :
      n ∈ Finset.Icc 1 ⌊Θ * N⌋₊ := by
    have hnz := Finsupp.mem_support_iff.mp hn
    rw [minorantHBLocalizedSlot_coefficient] at hnz
    by_contra hout
    exact hnz (ite_eq_right hout)
  have hslot (n : ℕ) (hn : n ∈ Finset.Icc 1 ⌊Θ * N⌋₊) :
      |minorantHBSlot j U i n| ≤ 1 + Real.log (n : ℝ) := by
    have hn0 : n ≠ 0 := Nat.ne_zero_of_lt (Finset.mem_Icc.mp hn).1
    have hlog := Real.log_natCast_nonneg n
    dsimp only [minorantHBSlot]
    split_ifs
    · have hμ :
          |arithmeticFunctionLowCutoff U
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) n| ≤ 1 := by
        change |if (n : ℝ) ≤ U then (ArithmeticFunction.moebius n : ℝ) else 0| ≤ 1
        rw [abs_ite, abs_zero]
        exact ite_le_one (mod_cast ArithmeticFunction.abs_moebius_le_one) zero_le_one
      exact hμ.trans (le_add_of_nonneg_right hlog)
    · change |Real.log (n : ℝ)| ≤ 1 + Real.log (n : ℝ)
      rw [abs_of_nonneg hlog]
      linarith
    · simpa only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hn0,
        Nat.cast_one, abs_one] using le_add_of_nonneg_right hlog
  refine ⟨?_, ?_⟩
  · intro n hn
    have hnz := Finsupp.mem_support_iff.mp hn
    rw [minorantHBLocalizedSlot_coefficient, ite_eq_left (hmem n hn)] at hnz
    have hηne : minorantHBProfile Θ ((n : ℝ) / N) ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul (Complex.ofReal_ne_zero.mp hnz))
    have hu := hηsupport.subset hηne
    have hhalf : (1 / 2 : ℝ) ≤ Θ⁻¹ := by
      simpa only [one_div] using inv_anti₀ hΘpos hΘtwo
    refine ⟨?_, ?_⟩
    · have hh := (le_div_iff₀ hNpos).mp (hhalf.trans hu.1.le)
      simpa only [div_eq_mul_inv, one_mul, mul_comm] using hh
    · exact (div_le_iff₀ hNpos).mp (hu.2.le.trans hΘtwo)
  · intro n
    rw [minorantHBLocalizedSlot_coefficient]
    by_cases hn : n ∈ Finset.Icc 1 ⌊Θ * N⌋₊
    · rw [ite_eq_left hn, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (hηrange _).1]
      have htwistNonneg : 0 ≤ Real.rpow (n : ℝ) (-t) :=
        Real.rpow_nonneg (Nat.cast_nonneg n) (-t)
      rw [abs_of_nonneg htwistNonneg]
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hn).1
      have htwist : (n : ℝ) ^ (-t) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr ht)
      have hweight : minorantHBProfile Θ ((n : ℝ) / N) * (n : ℝ) ^ (-t) ≤ 1 := by
        calc
          _ ≤ 1 * 1 := mul_le_mul (hηrange _).2 htwist
            (Real.rpow_nonneg (Nat.cast_nonneg n) _) zero_le_one
          _ = 1 := one_mul 1
      exact (mul_le_mul_of_nonneg_right hweight (abs_nonneg _)).trans
        (by simpa only [one_mul] using hslot n hn)
    · rw [ite_eq_right hn, norm_zero]
      exact add_nonneg zero_le_one (Real.log_natCast_nonneg n)

open Classical in
theorem sourceT3_smooth_slot_profiles :
    ∃ Cder : ℕ → ℝ, (∀ k, 0 < Cder k) ∧
      ∀ Θ : ℝ, 1 < Θ → Θ ≤ 2 →
      ∀ (j : ℕ) (U t : ℝ) (ν : Fin (2 * j) → ℕ) (i : Fin (2 * j)),
        j ≤ i.val → 0 ≤ t → t ≤ 10 →
      ∀ C : ℝ, 2 ≤ C →
        let N : ℝ := Θ ^ ν i
        ∃ ψ : ℝ → ℂ,
          ContDiff ℝ ∞ ψ ∧
          Function.support ψ ⊆ Set.Icc (1 / C) C ∧
          (minorantHBLocalizedSlot j U Θ t ν i).coeff =
            positiveCompactProfileSequence ψ C N 0 ∧
          ∀ k u, ‖iteratedDeriv k ψ u‖ ≤
            Cder k * (1 + Real.log N) / (Θ - 1) ^ k := by
  obtain ⟨Cder, hCder, hprofiles⟩ := minorantHBLocalizedSlot_smooth_profiles
  refine ⟨Cder, hCder, ?_⟩
  intro Θ hΘ hΘtwo j U t ν i hi ht htten C hC N
  let φ : ℝ → ℝ := fun u =>
    minorantHBProfile Θ u * Real.rpow (N * u) (-t) *
      (if i.val + 1 = 2 * j then Real.log (N * u) else 1)
  have hp := hprofiles Θ hΘ hΘtwo j U t ν i hi ht htten
  change 1 ≤ N ∧ ContDiff ℝ ∞ φ ∧
    Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 2 ∧
    (∀ k u, ‖iteratedDeriv k φ u‖ ≤
      Cder k * (1 + Real.log N) / (Θ - 1) ^ k) ∧
    ∀ n : ℕ, (minorantHBLocalizedSlot j U Θ t ν i).coeff n =
      (φ ((n : ℝ) / N) : ℂ) at hp
  obtain ⟨hN, hφ, hφsupport, hφbound, hcoeff⟩ := hp
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hCpos : 0 < C := zero_lt_two.trans_le hC
  let ψ : ℝ → ℂ := fun u => (φ u : ℂ)
  have hsupport : Function.support ψ ⊆ Set.Icc (1 / C) C := by
    intro u hu
    have hφu : u ∈ Function.support φ := Complex.ofReal_ne_zero.mp hu
    obtain ⟨hul, huur⟩ := hφsupport hφu
    exact ⟨(one_div_le_one_div_of_le zero_lt_two hC).trans hul, huur.trans hC⟩
  refine ⟨ψ, Complex.ofRealCLM.contDiff.comp hφ, hsupport, ?_, ?_⟩
  · ext n
    rw [hcoeff]
    change ψ ((n : ℝ) / N) = _
    simp only [positiveCompactProfileSequence, zero_add, sub_zero,
      Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases hn : n ∈ Finset.Icc 1 ⌊C * N⌋₊
    · exact (ite_eq_left hn).symm
    · rw [ite_eq_right hn]
      by_contra hψ
      have hs := hsupport hψ
      have hnr : 0 < (n : ℝ) :=
        (mul_pos (one_div_pos.mpr hCpos) hNpos).trans_le
          ((le_div_iff₀ hNpos).mp hs.1)
      have hnupper : (n : ℝ) ≤ C * N := (div_le_iff₀ hNpos).mp hs.2
      exact hn (Finset.mem_Icc.mpr ⟨Nat.cast_pos.mp hnr, Nat.le_floor hnupper⟩)
  · intro k u
    have hnorm : ‖iteratedDeriv k ψ u‖ = ‖iteratedDeriv k φ u‖ := by
      have hψ : ψ = Complex.ofRealLI ∘ φ := rfl
      rw [hψ]
      simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
        (Complex.ofRealLI.norm_iteratedFDeriv_comp_left
          (hφ.contDiffAt (x := u)) (i := k) (by simp))
    exact hnorm.le.trans (hφbound k u)

open Classical in
theorem sourceT3_one_smooth_slot_log_saving
    (density : ℕ) (hdensity : 1 ≤ density)
    (orders : Fin 3 → Fin 5) (D : ℕ) (hD : 1 ≤ D)
    (sieveOmega δ γ₀ C0 : ℝ) (hω : 0 < sieveOmega) (hδ : 0 < δ)
    (hγ₀ : 0 < γ₀) (hγ₀hi : γ₀ ≤ 1 / 2) (hC0 : 1 ≤ C0)
    (hgap : 1 / 4 + 7 * sieveOmega + 2 * δ < γ₀) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ Real.exp 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
        let Θ : ℝ := 1 + (Real.log x) ^ (-(D : ℝ))
        ∀ t : Fin 3 → ℝ, (∀ c, 0 ≤ t c) → (∀ c, t c ≤ 10) →
        ∀ ν : (c : Fin 3) → Fin (2 * ((orders c).val + 1)) → ℕ,
          let ιr := Σ c : Fin 3, Fin (2 * ((orders c).val + 1))
          let Ni : ιr → ℝ := fun s => Θ ^ ν s.1 s.2
          let β : ιr → MonoidAlgebra ℂ ℕ := fun s =>
            minorantHBLocalizedSlot ((orders s.1).val + 1) (x ^ (9 / 100 : ℝ))
              Θ (t s.1) (ν s.1) s.2
          x / C0 ≤ (∏ s, Ni s) → (∏ s, Ni s) ≤ C0 * x →
          ∀ s : ιr, (orders s.1).val + 1 ≤ s.2.val →
            x ^ γ₀ ≤ Ni s → Ni s ≤ C0 * Real.sqrt x →
          ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
          ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
            (∑ q ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
                q ∣ (∏ p ∈ I, p) ∧
                  Nonempty (DenseDivisibilityWitness
                    ⟨max 1 (x ^ δ), by exact le_max_left (1 : ℝ) (x ^ δ)⟩ density q)),
              ‖fullDiscrepancy (∏ s, β s).coeff q a‖) ≤
                K * x / (Real.log x) ^ A := by
  let ιr := Σ c : Fin 3, Fin (2 * ((orders c).val + 1))
  let Params : Type := (Fin 3 → ℝ) × ((c : Fin 3) → Fin (2 * ((orders c).val + 1)) → ℕ)
  let tclip : Params → Fin 3 → ℝ := fun v c => max 0 (min (v.1 c) 10)
  have htclip (v : Params) (c : Fin 3) : 0 ≤ tclip v c ∧ tclip v c ≤ 10 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hcard30 : Fintype.card ιr ≤ 30 := by
    rw [Fintype.card_sigma]
    calc
      (∑ c : Fin 3, Fintype.card (Fin (2 * ((orders c).val + 1)))) ≤
          ∑ _c : Fin 3, (10 : ℕ) :=
        Finset.sum_le_sum fun c _ => by
          simp only [Fintype.card_fin]
          have hc := (orders c).isLt
          omega
      _ = 30 := by norm_num
  have hcard6 : 6 ≤ Fintype.card ιr := by
    rw [Fintype.card_sigma]
    calc
      6 = ∑ _c : Fin 3, (2 : ℕ) := by norm_num
      _ ≤ ∑ c : Fin 3, Fintype.card (Fin (2 * ((orders c).val + 1))) :=
        Finset.sum_le_sum fun c _ => by simp only [Fintype.card_fin]; omega
  have hC0pos : 0 < C0 := zero_lt_one.trans_le hC0
  let X0 : ℝ := max (Real.exp 1) C0
  have hX0 : Real.exp 1 ≤ X0 := le_max_left _ _
  have hC0X0 : C0 ≤ X0 := le_max_right _ _
  have hxpos (x : ℝ) (hx : X0 ≤ x) : 0 < x :=
    (Real.exp_pos 1).trans_le (hX0.trans hx)
  have hxone (x : ℝ) (hx : X0 ≤ x) : 1 ≤ x :=
    (Real.one_le_exp zero_le_one).trans (hX0.trans hx)
  have hlog (x : ℝ) (hx : X0 ≤ x) : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (hX0.trans hx)
  let Θ : ℝ → ℝ := fun x => 1 + (Real.log x) ^ (-(D : ℝ))
  let U : ℝ → ℝ := fun x => x ^ (9 / 100 : ℝ)
  let scale : ℝ → Params → ιr → ℝ := fun x v s => Θ x ^ v.2 s.1 s.2
  let slot : ℝ → Params → ιr → MonoidAlgebra ℂ ℕ := fun x v s =>
    minorantHBLocalizedSlot ((orders s.1).val + 1) (U x)
      (Θ x) (tclip v s.1) (v.2 s.1) s.2
  let P : ℝ → Params → ℝ := fun x v => ∏ s, scale x v s
  let Q : ℝ → Params → Finset ιr → ℝ := fun x v G => ∏ s ∈ G, scale x v s
  let coeff : ℝ → Params → Finset ιr → ℕ →₀ ℂ :=
    fun x v G => (∏ s ∈ G, slot x v s).coeff
  have hΘ (x : ℝ) (hx : X0 ≤ x) : 1 < Θ x ∧ Θ x ≤ 2 := by
    have hℓpos : 0 < Real.log x := zero_lt_one.trans_le (hlog x hx)
    have hD0 : 0 ≤ (D : ℝ) := by exact_mod_cast (Nat.zero_le 1).trans hD
    have hsmall : (Real.log x) ^ (-(D : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hlog x hx) (neg_nonpos.mpr hD0)
    dsimp only [Θ]
    exact ⟨lt_add_of_pos_right 1 (Real.rpow_pos_of_pos hℓpos _), by linarith⟩
  have hscaleone (x : ℝ) (hx : X0 ≤ x) (v : Params) (s : ιr) :
      1 ≤ scale x v s := one_le_pow₀ (hΘ x hx).1.le
  have hQone (x : ℝ) (hx : X0 ≤ x) (v : Params) (G : Finset ιr) :
      1 ≤ Q x v G := Finset.one_le_prod₀ fun s _ => hscaleone x hx v s
  have hcard40 (G : Finset ιr) : G.card ≤ 40 :=
    (Finset.card_le_univ G).trans (hcard30.trans (by norm_num))
  let B2 : ℝ := (2 : ℝ) ^ 40
  let Cf : ℝ := B2 * C0 ^ 2
  let c : ℝ := 1 / Cf
  let W : ℝ := (4 : ℝ) ^ 40
  have hB2pos : 0 < B2 := by positivity
  have hB2one : 1 ≤ B2 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hC0sq : C0 ≤ C0 ^ 2 := le_self_pow₀ hC0 (by decide)
  have hB2Cf : B2 ≤ Cf :=
    le_mul_of_one_le_right hB2pos.le (hC0.trans hC0sq)
  have hC0Cf : C0 ≤ Cf :=
    hC0sq.trans (le_mul_of_one_le_left (sq_nonneg C0) hB2one)
  have hCf : 1 ≤ Cf := hC0.trans hC0Cf
  have hCftwo : 2 ≤ Cf := (by norm_num : (2 : ℝ) ≤ 2 ^ 40).trans hB2Cf
  have hCfpos : 0 < Cf := zero_lt_one.trans_le hCf
  have hc : 0 < c := div_pos zero_lt_one hCfpos
  have hcCf : c ≤ Cf := ((div_le_one hCfpos).2 hCf).trans hCf
  have hW : 0 ≤ W := by positivity
  have hbox (x : ℝ) (hx : X0 ≤ x) (ν : Params)
      (hPupper : P x ν ≤ C0 * x) (G : Finset (ιr)) (hG : G.Nonempty) :
      (∀ n ∈ (coeff x ν G).support,
        Q x ν G / (2 : ℝ) ^ G.card ≤ (n : ℝ) ∧
          (n : ℝ) ≤ (2 : ℝ) ^ G.card * Q x ν G) ∧
      ∀ n : ℕ, ‖coeff x ν G n‖ ≤
        W * (n.divisors.card : ℝ) ^ 40 * (Real.log x) ^ 40 := by
    have hslotData (s : ιr) :
        (∀ n ∈ (slot x ν s).coeff.support,
          scale x ν s / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * scale x ν s) ∧
        ∀ n : ℕ, ‖(slot x ν s).coeff n‖ ≤ 1 + Real.log (n : ℝ) :=
      sourceT3_localized_slot_support_norm ((orders s.1).val + 1) (U x)
        (Θ x) (tclip ν s.1) (ν.2 s.1) s.2 (hΘ x hx).1 (hΘ x hx).2 (htclip ν s.1).1
    have hslotNorm (s : ιr) (n : ℕ) : ‖(slot x ν s).coeff n‖ ≤ 4 * Real.log x := by
      by_cases hn : n ∈ (slot x ν s).coeff.support
      · have hNi : scale x ν s ≤ x ^ (2 : ℕ) := by
          calc
            scale x ν s ≤ ∏ u, scale x ν u :=
              Multiset.mem_le_prod_of_one_le (s := Finset.univ.val)
                (hscaleone x hx ν) (Finset.mem_univ s)
            _ ≤ C0 * x := hPupper
            _ ≤ x * x := mul_le_mul_of_nonneg_right (hC0X0.trans hx) (hxpos x hx).le
            _ = x ^ 2 := (pow_two x).symm
        have hns := (hslotData s).1 n hn
        have hnpos : 0 < (n : ℝ) :=
          (div_pos (zero_lt_one.trans_le (hscaleone x hx ν s)) zero_lt_two).trans_le hns.1
        have hnup : (n : ℝ) ≤ 2 * x ^ (2 : ℕ) :=
          hns.2.trans (mul_le_mul_of_nonneg_left hNi zero_le_two)
        have hln := Real.log_le_log hnpos hnup
        rw [Real.log_mul two_ne_zero (pow_ne_zero 2 (hxpos x hx).ne'), Real.log_pow] at hln
        norm_num only [Nat.cast_ofNat] at hln
        have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        exact ((hslotData s).2 n).trans (by linarith [hlog x hx])
      · rw [Finsupp.notMem_support_iff.mp hn, norm_zero]
        exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (zero_le_one.trans (hlog x hx))
    have hℓ : 1 ≤ Real.log x := hlog x hx
    have hbase : 1 ≤ 4 * Real.log x := by linarith
    have hraw := heathBrown_box_product_support_norm_bound G hG
      (slot x ν) (scale x ν) (4 * Real.log x) (zero_le_one.trans hbase)
      (fun i _hi => hscaleone x hx ν i)
      (fun i _hi => (hslotData i).1) (fun i _hi => hslotNorm i)
    change (∀ n ∈ (coeff x ν G).support,
      Q x ν G / (2 : ℝ) ^ G.card ≤ (n : ℝ) ∧
        (n : ℝ) ≤ (2 : ℝ) ^ G.card * Q x ν G) ∧
      (∀ n : ℕ, ‖coeff x ν G n‖ ≤
        (4 * Real.log x) ^ G.card * (n.divisors.card : ℝ) ^ (G.card - 1)) at hraw
    have hzero : coeff x ν G 0 = 0 := by
      apply Finsupp.notMem_support_iff.mp
      intro hn
      have hh := (hraw.1 0 hn).1
      have hpos : 0 < Q x ν G / (2 : ℝ) ^ G.card :=
        div_pos (zero_lt_one.trans_le (hQone x hx ν G)) (pow_pos zero_lt_two _)
      exact hpos.not_ge (by simpa only [Nat.cast_zero] using hh)
    refine ⟨hraw.1, ?_⟩
    intro n
    by_cases hn : n = 0
    · subst n
      simp [hzero]
    · have hdv : 1 ≤ (n.divisors.card : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr (Nat.nonempty_divisors.mpr hn)
      calc
        ‖coeff x ν G n‖ ≤ (4 * Real.log x) ^ G.card *
            (n.divisors.card : ℝ) ^ (G.card - 1) := hraw.2 n
        _ ≤ (4 * Real.log x) ^ 40 * (n.divisors.card : ℝ) ^ 40 :=
          mul_le_mul (pow_le_pow_right₀ hbase (hcard40 G))
            (pow_le_pow_right₀ hdv ((Nat.sub_le _ _).trans (hcard40 G)))
            (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (zero_le_one.trans hbase) _)
        _ = W * (n.divisors.card : ℝ) ^ 40 * (Real.log x) ^ 40 := by
          dsimp only [W]
          rw [mul_pow]
          ring
  let Index : Type := Params × ιr
  let G : ιr → Finset ιr := fun s => Finset.univ.erase s
  have hG (s : ιr) : (G s).Nonempty := by
    apply Finset.card_pos.mp
    dsimp only [G]
    rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
    omega
  let Active : ℝ → Index → Prop := fun x z =>
    X0 ≤ x ∧ x / C0 ≤ P x z.1 ∧ P x z.1 ≤ C0 * x ∧
      (orders z.2.1).val + 1 ≤ z.2.2.val ∧
      x ^ γ₀ ≤ scale x z.1 z.2 ∧ scale x z.1 z.2 ≤ C0 * Real.sqrt x
  let MFamily : ℝ → Index → ℝ := fun x z =>
    if Active x z then Q x z.1 (G z.2) else Real.sqrt x
  let NFamily : ℝ → Index → ℝ := fun x z =>
    if Active x z then scale x z.1 z.2 else Real.sqrt x
  let αFamily : ℝ → Index → ℕ →₀ ℂ := fun x z =>
    if Active x z then coeff x z.1 (G z.2) else 0
  obtain ⟨Cder, hCder, hprofiles⟩ := sourceT3_smooth_slot_profiles
  have hprofile (x : ℝ) (z : Index) (hz : Active x z) :
      ∃ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ ∧
        Function.support ψ ⊆ Set.Icc c Cf ∧
        (slot x z.1 z.2).coeff =
          positiveCompactProfileSequence ψ Cf (scale x z.1 z.2) 0 ∧
        ∀ k u, ‖iteratedDeriv k ψ u‖ ≤
          Cder k * (1 + Real.log (scale x z.1 z.2)) / (Θ x - 1) ^ k :=
    hprofiles (Θ x) (hΘ x hz.1).1 (hΘ x hz.1).2
      ((orders z.2.1).val + 1) (U x) (tclip z.1 z.2.1) (z.1.2 z.2.1) z.2.2
      hz.2.2.2.1 (htclip z.1 z.2.1).1 (htclip z.1 z.2.1).2 Cf hCftwo
  let ψFamily : ℝ → Index → ℝ → ℂ := fun x z =>
    if hz : Active x z then Classical.choose (hprofile x z hz) else 0
  have hψdata (x : ℝ) (z : Index) (hz : Active x z) :
      ContDiff ℝ ∞ (ψFamily x z) ∧
        Function.support (ψFamily x z) ⊆ Set.Icc c Cf ∧
        (slot x z.1 z.2).coeff =
          positiveCompactProfileSequence (ψFamily x z) Cf (scale x z.1 z.2) 0 ∧
        ∀ k u, ‖iteratedDeriv k (ψFamily x z) u‖ ≤
          Cder k * (1 + Real.log (scale x z.1 z.2)) / (Θ x - 1) ^ k := by
    simpa only [ψFamily, dite_eq_left hz] using Classical.choose_spec (hprofile x z hz)
  have hscaleFamily (x : ℝ) (hx : X0 ≤ x) (z : Index) :
      x / Cf ≤ MFamily x z * NFamily x z ∧
      MFamily x z * NFamily x z ≤ Cf * x ∧
      x ^ γ₀ ≤ NFamily x z ∧ NFamily x z ≤ Real.sqrt x * C0 := by
    by_cases hz : Active x z
    · have hprod : Q x z.1 (G z.2) * scale x z.1 z.2 = P x z.1 :=
        Finset.prod_erase_mul Finset.univ (scale x z.1) (Finset.mem_univ z.2)
      simp only [MFamily, NFamily, ite_eq_left hz, hprod]
      exact ⟨(div_le_div_of_nonneg_left (hxpos x hx).le hC0pos hC0Cf).trans hz.2.1,
        hz.2.2.1.trans (mul_le_mul_of_nonneg_right hC0Cf (hxpos x hx).le),
        hz.2.2.2.2.1, by simpa only [mul_comm] using hz.2.2.2.2.2⟩
    · simp only [MFamily, NFamily, ite_eq_right hz, Real.mul_self_sqrt (hxpos x hx).le]
      refine ⟨div_le_self (hxpos x hx).le hCf,
        le_mul_of_one_le_left (hxpos x hx).le hCf, ?_,
        le_mul_of_one_le_right (Real.sqrt_nonneg x) hC0⟩
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (hxone x hx) hγ₀hi
  have hαsupport (x : ℝ) (hx : X0 ≤ x) (z : Index) :
      ∀ n ∈ (αFamily x z).support,
        c * MFamily x z ≤ (n : ℝ) ∧ (n : ℝ) ≤ Cf * MFamily x z := by
    by_cases hz : Active x z
    · simp only [αFamily, MFamily, ite_eq_left hz]
      have hb := (hbox x hx z.1 hz.2.2.1 (G z.2) (hG z.2)).1
      have hpow : (2 : ℝ) ^ (G z.2).card ≤ Cf :=
        (pow_le_pow_right₀ (by norm_num) (hcard40 (G z.2))).trans hB2Cf
      have hQnonneg : 0 ≤ Q x z.1 (G z.2) := zero_le_one.trans (hQone x hx z.1 _)
      intro n hn
      constructor
      · calc
          c * Q x z.1 (G z.2) = Q x z.1 (G z.2) / Cf := by dsimp only [c]; ring
          _ ≤ Q x z.1 (G z.2) / (2 : ℝ) ^ (G z.2).card :=
            div_le_div_of_nonneg_left hQnonneg (pow_pos zero_lt_two _) hpow
          _ ≤ (n : ℝ) := (hb n hn).1
      · exact (hb n hn).2.trans (mul_le_mul_of_nonneg_right hpow hQnonneg)
    · simp only [αFamily, ite_eq_right hz, Finsupp.support_zero, Finset.notMem_empty,
        false_implies, forall_const]
  have hαcoeff (x : ℝ) (hx : X0 ≤ x) (z : Index) (n : ℕ) :
      ‖αFamily x z n‖ ≤ W * (n.divisors.card : ℝ) ^ 40 * (Real.log x) ^ 40 := by
    by_cases hz : Active x z
    · simpa only [αFamily, ite_eq_left hz] using
        (hbox x hx z.1 hz.2.2.1 (G z.2) (hG z.2)).2 n
    · simp only [αFamily, ite_eq_right hz, Finsupp.zero_apply, norm_zero]
      exact mul_nonneg (mul_nonneg hW (pow_nonneg (Nat.cast_nonneg _) _))
        (pow_nonneg (zero_le_one.trans (hlog x hx)) _)
  have hψ (x : ℝ) (_hx : X0 ≤ x) (z : Index) : ContDiff ℝ ∞ (ψFamily x z) := by
    by_cases hz : Active x z
    · exact (hψdata x z hz).1
    · simpa only [ψFamily, dite_eq_right hz, Pi.zero_def] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℂ)))
  have hψsupport (x : ℝ) (_hx : X0 ≤ x) (z : Index) :
      Function.support (ψFamily x z) ⊆ Set.Icc c Cf := by
    by_cases hz : Active x z
    · exact (hψdata x z hz).2.1
    · simp only [ψFamily, dite_eq_right hz, Function.support_zero, Set.empty_subset]
  have hψbounds : ∀ J : ℕ, ∃ L E : ℝ, 0 ≤ L ∧
      ∀ x : ℝ, X0 ≤ x → ∀ z : Index, ∀ j : ℕ, j ≤ J → ∀ u : ℝ,
        ‖iteratedDeriv j (ψFamily x z) u‖ ≤ L * (Real.log x) ^ E := by
    intro J
    let L : ℝ := 3 * (1 + ∑ k ∈ Finset.range (J + 1), Cder k)
    have hL : 0 ≤ L :=
      mul_nonneg zero_le_three
        (add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => (hCder k).le))
    refine ⟨L, ((D * J + 1 : ℕ) : ℝ), hL, ?_⟩
    intro x hx z j hj u
    by_cases hz : Active x z
    · have hNupper : scale x z.1 z.2 ≤ x ^ 2 := by
        calc
          scale x z.1 z.2 ≤ ∏ s, scale x z.1 s :=
            Multiset.mem_le_prod_of_one_le (s := Finset.univ.val)
              (hscaleone x hx z.1) (Finset.mem_univ z.2)
          _ ≤ C0 * x := hz.2.2.1
          _ ≤ x * x := mul_le_mul_of_nonneg_right (hC0X0.trans hx) (hxpos x hx).le
          _ = x ^ 2 := (pow_two x).symm
      have hd := heathBrown_geometric_derivatives_log_bound Cder
        (fun k => (hCder k).le) D J x (scale x z.1 z.2) (hX0.trans hx)
        (hscaleone x hx z.1 z.2) hNupper (ψFamily x z)
        (hψdata x z hz).2.2.2 j hj u
      simpa only [L, Real.rpow_natCast] using hd
    · simp only [ψFamily, dite_eq_right hz, iteratedDeriv_const_zero, norm_zero]
      exact mul_nonneg hL (Real.rpow_nonneg (zero_le_one.trans (hlog x hx)) _)
  have hLsubpower : ∀ η : ℝ, 0 < η →
      ∀ᶠ x : ℝ in Filter.atTop, (1 : ℝ) ≤ x ^ η ∧ C0 ≤ x ^ η := by
    intro η hη
    filter_upwards [(tendsto_rpow_atTop hη).eventually_ge_atTop C0] with x hx
    exact ⟨hC0.trans hx, hx⟩
  intro A hA
  obtain ⟨K, X, hK, hXX0, hbound⟩ :=
    sourceSmoothFactor_dense_uniform_log_saving sieveOmega δ γ₀ hω hδ hγ₀ hgap hγ₀hi
      MFamily NFamily αFamily ψFamily (fun _ => 1) (fun _ => C0)
      c Cf W X0 40 hc hcCf hCf hW hX0
      (fun _ _ => ⟨zero_lt_one, hC0pos⟩) hLsubpower
      hscaleFamily hαsupport hαcoeff hψ hψsupport hψbounds A hA
  refine ⟨K, X, hK, hX0.trans hXX0, ?_⟩
  intro x hx Θ' t ht htten ν ι' Ni' β' hPlower hPupper s hs hNlower hNupper I hI a ha
  let v : Params := (t, ν)
  let z : Index := (v, s)
  have hz : Active x z := ⟨hXX0.trans hx, hPlower, hPupper, hs, hNlower, hNupper⟩
  have hslotEq (u : ιr) : slot x v u = β' u := by
    dsimp only [slot, tclip, v, β']
    rw [min_eq_left (htten u.1), max_eq_right (ht u.1)]
  have hsample : positiveCompactProfileSequence (ψFamily x z) Cf (NFamily x z) 0 =
      (slot x v s).coeff := by
    simpa only [NFamily, ite_eq_left hz] using (hψdata x z hz).2.2.1.symm
  have hfactor : finiteConvolution (αFamily x z)
      (positiveCompactProfileSequence (ψFamily x z) Cf (NFamily x z) 0) =
        (∏ u, slot x v u).coeff := by
    rw [hsample]
    simp only [αFamily, ite_eq_left hz, finiteConvolution, coeff,
      MonoidAlgebra.ofCoeff_coeff]
    exact congrArg (fun w : MonoidAlgebra ℂ ℕ => w.coeff)
      (Finset.prod_erase_mul Finset.univ (slot x v) (Finset.mem_univ s))
  have hb := hbound x hx z I hI a ha
  simp only [mul_one, hfactor, hslotEq] at hb
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)) hb
  intro q hq
  obtain ⟨hqrange, hqdvd, hqdd⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨hqrange, hqdvd,
    denseDivisibility_mono_order hqdd hdensity⟩

open Classical in
theorem sourceT3_middle_slots_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (density : ℕ) (orders : Fin 3 → Fin 5) (D : ℕ) (hD : 1 ≤ D)
    (sieveOmega δ σclass σdist C0 : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hσclass : 0 < σclass)
    (hσclassHalf : σclass < 1 / 2) (hσσ : σclass < σdist)
    (hσdistHalf : σdist < 1 / 2) (hC0 : 1 ≤ C0)
    (hdist :
      (density = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σdist < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (density = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σdist < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (density = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * σdist < 1 ∧ 64 * sieveOmega + 20 * δ + 2 * σdist < 1)) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ Real.exp 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
        let Θ : ℝ := 1 + (Real.log x) ^ (-(D : ℝ))
        ∀ t : Fin 3 → ℝ, (∀ c, 0 ≤ t c) → (∀ c, t c ≤ 10) →
        ∀ ν : (c : Fin 3) → Fin (2 * ((orders c).val + 1)) → ℕ,
          let ιr := Σ c : Fin 3, Fin (2 * ((orders c).val + 1))
          let Ni : ιr → ℝ := fun s => Θ ^ ν s.1 s.2
          let β : ιr → MonoidAlgebra ℂ ℕ := fun s =>
            minorantHBLocalizedSlot ((orders s.1).val + 1) (x ^ (9 / 100 : ℝ))
              Θ (t s.1) (ν s.1) s.2
          x / C0 ≤ (∏ s, Ni s) → (∏ s, Ni s) ≤ C0 * x →
          ∀ S T : Finset ιr,
            Disjoint S T → S ∪ T = Finset.univ → S.Nonempty → T.Nonempty →
            x ^ (1 / 2 - σclass) / C0 < (∏ s ∈ S, Ni s) →
            (∏ s ∈ S, Ni s) ≤ (∏ s ∈ T, Ni s) →
          ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
          ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
            (∑ q ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
                q ∣ (∏ p ∈ I, p) ∧
                  Nonempty (DenseDivisibilityWitness
                    ⟨max 1 (x ^ δ), by exact le_max_left (1 : ℝ) (x ^ δ)⟩ density q)),
              ‖fullDiscrepancy (∏ s, β s).coeff q a‖) ≤
                K * x / (Real.log x) ^ A := by
  let ιr := Σ c : Fin 3, Fin (2 * ((orders c).val + 1))
  let Params : Type := (Fin 3 → ℝ) × ((c : Fin 3) → Fin (2 * ((orders c).val + 1)) → ℕ)
  let tclip : Params → Fin 3 → ℝ := fun v c => max 0 (min (v.1 c) 10)
  have htclip (v : Params) (c : Fin 3) : 0 ≤ tclip v c ∧ tclip v c ≤ 10 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hcard30 : Fintype.card ιr ≤ 30 := by
    rw [Fintype.card_sigma]
    calc
      (∑ c : Fin 3, Fintype.card (Fin (2 * ((orders c).val + 1)))) ≤
          ∑ _c : Fin 3, (10 : ℕ) :=
        Finset.sum_le_sum fun c _ => by
          simp only [Fintype.card_fin]
          have hc := (orders c).isLt
          omega
      _ = 30 := by norm_num
  have hσdist : 0 < σdist ∧ σdist < 1 / 2 :=
    ⟨hσclass.trans hσσ, hσdistHalf⟩
  have hC0pos : 0 < C0 := zero_lt_one.trans_le hC0
  let d : ℝ := (1 / 2 - σclass) / 2
  have hd : 0 < d := by dsimp only [d]; linarith only [hσclassHalf]
  have hgap : 0 < σdist - σclass := sub_pos.mpr hσσ
  have hlarge : ∀ᶠ x : ℝ in Filter.atTop,
      C0 ≤ x ^ (σdist - σclass) ∧ C0 ≤ x ^ d :=
    ((tendsto_rpow_atTop hgap).eventually_ge_atTop C0).and
      ((tendsto_rpow_atTop hd).eventually_ge_atTop C0)
  obtain ⟨Xbase, hXbase⟩ := Filter.eventually_atTop.1 hlarge
  let X0 : ℝ := max (Real.exp 1) (max C0 Xbase)
  have hX0 : Real.exp 1 ≤ X0 := le_max_left _ _
  have hC0X0 : C0 ≤ X0 := (le_max_left _ _).trans (le_max_right _ _)
  have hbaseX0 : Xbase ≤ X0 := (le_max_right _ _).trans (le_max_right _ _)
  have hxpos (x : ℝ) (hx : X0 ≤ x) : 0 < x :=
    (Real.exp_pos 1).trans_le (hX0.trans hx)
  have hxone (x : ℝ) (hx : X0 ≤ x) : 1 ≤ x :=
    (Real.one_le_exp zero_le_one).trans (hX0.trans hx)
  have hlog (x : ℝ) (hx : X0 ≤ x) : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (hX0.trans hx)
  have hlargeX (x : ℝ) (hx : X0 ≤ x) :
      C0 ≤ x ^ (σdist - σclass) ∧ C0 ≤ x ^ d :=
    hXbase x (hbaseX0.trans hx)
  let Θ : ℝ → ℝ := fun x => 1 + (Real.log x) ^ (-(D : ℝ))
  let U : ℝ → ℝ := fun x => x ^ (9 / 100 : ℝ)
  let η : ℝ → ℝ → ℝ := fun x => minorantHBProfile (Θ x)
  let μU : ℝ → ArithmeticFunction ℝ := fun x =>
    arithmeticFunctionLowCutoff (U x)
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  let f : ℝ → ιr → ArithmeticFunction ℝ := fun x s =>
    minorantHBSlot ((orders s.1).val + 1) (U x) s.2
  let scale : ℝ → Params → ιr → ℝ := fun x v s => Θ x ^ v.2 s.1 s.2
  let slot : ℝ → Params → ιr → MonoidAlgebra ℂ ℕ := fun x v s =>
    minorantHBLocalizedSlot ((orders s.1).val + 1) (U x)
      (Θ x) (tclip v s.1) (v.2 s.1) s.2
  let P : ℝ → Params → ℝ := fun x ν => ∏ i, scale x ν i
  let Q : ℝ → Params → Finset (ιr) → ℝ :=
    fun x ν G => ∏ i ∈ G, scale x ν i
  let coeff : ℝ → Params → Finset (ιr) → ℕ →₀ ℂ :=
    fun x ν G => (∏ i ∈ G, slot x ν i).coeff
  have hΘ (x : ℝ) (hx : X0 ≤ x) : 1 < Θ x ∧ Θ x ≤ 2 := by
    have hℓpos : 0 < Real.log x := zero_lt_one.trans_le (hlog x hx)
    have hsmall : (Real.log x) ^ (-(D : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hlog x hx)
        (neg_nonpos.mpr (by exact_mod_cast (Nat.zero_le 1).trans hD))
    dsimp only [Θ]
    exact ⟨lt_add_of_pos_right 1 (Real.rpow_pos_of_pos hℓpos _), by linarith⟩
  have hscaleone (x : ℝ) (hx : X0 ≤ x) (ν : Params)
      (i : ιr) : 1 ≤ scale x ν i :=
    one_le_pow₀ (hΘ x hx).1.le
  have hQone (x : ℝ) (hx : X0 ≤ x) (ν : Params)
      (G : Finset (ιr)) : 1 ≤ Q x ν G :=
    Finset.one_le_prod₀ fun i _hi => hscaleone x hx ν i
  have hcard40 (G : Finset ιr) : G.card ≤ 40 :=
    (Finset.card_le_univ G).trans (hcard30.trans (by norm_num))
  let B2 : ℝ := (2 : ℝ) ^ 40
  let c : ℝ := 1 / B2
  let Cf : ℝ := B2 * C0 ^ 2
  let W : ℝ := (4 : ℝ) ^ 40
  have hB2pos : 0 < B2 := by positivity
  have hB2one : 1 ≤ B2 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hc : 0 < c := div_pos zero_lt_one hB2pos
  have hC0sq : C0 ≤ C0 ^ 2 := le_self_pow₀ hC0 (by decide)
  have hC0Cf : C0 ≤ Cf :=
    hC0sq.trans (le_mul_of_one_le_left (sq_nonneg C0) hB2one)
  have hCf : 1 ≤ Cf := hC0.trans hC0Cf
  have hW : 0 ≤ W := by positivity
  have hgeometry (x P' PS PT : ℝ) (hx : X0 ≤ x)
      (hPSone : 1 ≤ PS) (hPTone : 1 ≤ PT) (hprod : PS * PT = P')
      (hPlower : x / C0 ≤ P') (hPupper : P' ≤ C0 * x)
      (hPSlower : x ^ (1 / 2 - σclass) / C0 < PS) (hST : PS ≤ PT) :
      (x / Cf ≤ PT * min PS (Real.sqrt x) ∧
        PT * min PS (Real.sqrt x) ≤ Cf * x ∧
        x ^ (1 / 2 - σdist) ≤ min PS (Real.sqrt x) ∧
        min PS (Real.sqrt x) ≤ x ^ (1 / 2 : ℝ)) ∧
      PS ≤ C0 * min PS (Real.sqrt x) ∧ x ^ d ≤ PS ∧ PS ≤ x ^ (2 : ℝ) := by
    have hPSpos : 0 < PS := zero_lt_one.trans_le hPSone
    have hPTpos : 0 < PT := zero_lt_one.trans_le hPTone
    have hPSsq : PS ^ 2 ≤ C0 * x := by
      calc
        PS ^ 2 = PS * PS := pow_two PS
        _ ≤ PS * PT := mul_le_mul_of_nonneg_left hST hPSpos.le
        _ = P' := hprod
        _ ≤ C0 * x := hPupper
    have hPSroot : PS ≤ C0 * Real.sqrt x := by
      calc
        PS ≤ Real.sqrt (C0 * x) := Real.le_sqrt_of_sq_le hPSsq
        _ = Real.sqrt C0 * Real.sqrt x := Real.sqrt_mul hC0pos.le x
        _ ≤ C0 * Real.sqrt x :=
          mul_le_mul_of_nonneg_right
            (Real.sqrt_le_self_iff.mpr (Or.inr hC0)) (Real.sqrt_nonneg x)
    have hPSN : PS ≤ C0 * min PS (Real.sqrt x) := by
      rw [mul_min_of_nonneg _ _ hC0pos.le]
      exact le_min (le_mul_of_one_le_left hPSpos.le hC0) hPSroot
    have hpolyLower : x ^ d ≤ PS := by
      have hh : x ^ d * C0 ≤ x ^ (1 / 2 - σclass) := by
        calc
          x ^ d * C0 ≤ x ^ d * x ^ d :=
            mul_le_mul_of_nonneg_left (hlargeX x hx).2
              (Real.rpow_nonneg (hxpos x hx).le d)
          _ = x ^ (1 / 2 - σclass) := by
            rw [← Real.rpow_add (hxpos x hx)]
            congr 1
            dsimp only [d]
            ring
      exact ((le_div_iff₀ hC0pos).2 hh).trans hPSlower.le
    have hpolyUpper : PS ≤ x ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      calc
        PS ≤ PS * PT := le_mul_of_one_le_right hPSpos.le hPTone
        _ = P' := hprod
        _ ≤ C0 * x := hPupper
        _ ≤ x * x := mul_le_mul_of_nonneg_right (hC0X0.trans hx) (hxpos x hx).le
        _ = x ^ 2 := (pow_two x).symm
    have hNlower : x ^ (1 / 2 - σdist) ≤ min PS (Real.sqrt x) := by
      apply le_min
      · have hh : x ^ (1 / 2 - σdist) * C0 ≤ x ^ (1 / 2 - σclass) := by
          calc
            x ^ (1 / 2 - σdist) * C0 ≤
                x ^ (1 / 2 - σdist) * x ^ (σdist - σclass) :=
              mul_le_mul_of_nonneg_left (hlargeX x hx).1
                (Real.rpow_nonneg (hxpos x hx).le _)
            _ = x ^ (1 / 2 - σclass) := by
              rw [← Real.rpow_add (hxpos x hx)]
              congr 1
              ring
        exact ((le_div_iff₀ hC0pos).2 hh).trans hPSlower.le
      · rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (hxone x hx)
          (sub_le_self _ hσdist.1.le)
    have hMNlower : x / C0 ≤ PT * min PS (Real.sqrt x) := by
      by_cases hh : PS ≤ Real.sqrt x
      · calc
          x / C0 ≤ P' := hPlower
          _ = PT * min PS (Real.sqrt x) := by
            rw [min_eq_left hh, mul_comm, hprod]
      · have hh' : Real.sqrt x ≤ PS := (lt_of_not_ge hh).le
        calc
          x / C0 ≤ x := div_le_self (hxpos x hx).le hC0
          _ = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt (hxpos x hx).le).symm
          _ ≤ PT * Real.sqrt x :=
            mul_le_mul_of_nonneg_right (hh'.trans hST) (Real.sqrt_nonneg x)
          _ = PT * min PS (Real.sqrt x) := by rw [min_eq_right hh']
    have hMNupper : PT * min PS (Real.sqrt x) ≤ C0 * x := by
      calc
        PT * min PS (Real.sqrt x) ≤ PT * PS :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hPTpos.le
        _ = P' := (mul_comm PT PS).trans hprod
        _ ≤ C0 * x := hPupper
    refine ⟨⟨?_, ?_, hNlower, ?_⟩, hPSN, hpolyLower, hpolyUpper⟩
    · exact (div_le_div_of_nonneg_left (hxpos x hx).le hC0pos hC0Cf).trans hMNlower
    · exact hMNupper.trans (mul_le_mul_of_nonneg_right hC0Cf (hxpos x hx).le)
    · simpa only [Real.sqrt_eq_rpow] using min_le_right PS (Real.sqrt x)
  have hbox (x : ℝ) (hx : X0 ≤ x) (ν : Params)
      (hPupper : P x ν ≤ C0 * x) (G : Finset (ιr)) (hG : G.Nonempty) :
      (∀ n ∈ (coeff x ν G).support,
        Q x ν G / (2 : ℝ) ^ G.card ≤ (n : ℝ) ∧
          (n : ℝ) ≤ (2 : ℝ) ^ G.card * Q x ν G) ∧
      ∀ n : ℕ, ‖coeff x ν G n‖ ≤
        W * (n.divisors.card : ℝ) ^ 40 * (Real.log x) ^ 40 := by
    have hslotData (s : ιr) :
        (∀ n ∈ (slot x ν s).coeff.support,
          scale x ν s / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * scale x ν s) ∧
        ∀ n : ℕ, ‖(slot x ν s).coeff n‖ ≤ 1 + Real.log (n : ℝ) :=
      sourceT3_localized_slot_support_norm ((orders s.1).val + 1) (U x)
        (Θ x) (tclip ν s.1) (ν.2 s.1) s.2 (hΘ x hx).1 (hΘ x hx).2 (htclip ν s.1).1
    have hslotNorm (s : ιr) (n : ℕ) : ‖(slot x ν s).coeff n‖ ≤ 4 * Real.log x := by
      by_cases hn : n ∈ (slot x ν s).coeff.support
      · have hNi : scale x ν s ≤ x ^ (2 : ℕ) := by
          calc
            scale x ν s ≤ ∏ u, scale x ν u :=
              Multiset.mem_le_prod_of_one_le (s := Finset.univ.val)
                (hscaleone x hx ν) (Finset.mem_univ s)
            _ ≤ C0 * x := hPupper
            _ ≤ x * x := mul_le_mul_of_nonneg_right (hC0X0.trans hx) (hxpos x hx).le
            _ = x ^ 2 := (pow_two x).symm
        have hns := (hslotData s).1 n hn
        have hnpos : 0 < (n : ℝ) :=
          (div_pos (zero_lt_one.trans_le (hscaleone x hx ν s)) zero_lt_two).trans_le hns.1
        have hnup : (n : ℝ) ≤ 2 * x ^ (2 : ℕ) :=
          hns.2.trans (mul_le_mul_of_nonneg_left hNi zero_le_two)
        have hln := Real.log_le_log hnpos hnup
        rw [Real.log_mul two_ne_zero (pow_ne_zero 2 (hxpos x hx).ne'), Real.log_pow] at hln
        norm_num only [Nat.cast_ofNat] at hln
        have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        exact ((hslotData s).2 n).trans (by linarith [hlog x hx])
      · rw [Finsupp.notMem_support_iff.mp hn, norm_zero]
        exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (zero_le_one.trans (hlog x hx))
    have hℓ : 1 ≤ Real.log x := hlog x hx
    have hbase : 1 ≤ 4 * Real.log x := by linarith
    have hraw := heathBrown_box_product_support_norm_bound G hG
      (slot x ν) (scale x ν) (4 * Real.log x) (zero_le_one.trans hbase)
      (fun i _hi => hscaleone x hx ν i)
      (fun i _hi => (hslotData i).1) (fun i _hi => hslotNorm i)
    change (∀ n ∈ (coeff x ν G).support,
      Q x ν G / (2 : ℝ) ^ G.card ≤ (n : ℝ) ∧
        (n : ℝ) ≤ (2 : ℝ) ^ G.card * Q x ν G) ∧
      (∀ n : ℕ, ‖coeff x ν G n‖ ≤
        (4 * Real.log x) ^ G.card * (n.divisors.card : ℝ) ^ (G.card - 1)) at hraw
    have hzero : coeff x ν G 0 = 0 := by
      apply Finsupp.notMem_support_iff.mp
      intro hn
      have hh := (hraw.1 0 hn).1
      have hpos : 0 < Q x ν G / (2 : ℝ) ^ G.card :=
        div_pos (zero_lt_one.trans_le (hQone x hx ν G)) (pow_pos zero_lt_two _)
      exact hpos.not_ge (by simpa only [Nat.cast_zero] using hh)
    refine ⟨hraw.1, ?_⟩
    intro n
    by_cases hn : n = 0
    · subst n
      simp [hzero]
    · have hdv : 1 ≤ (n.divisors.card : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr (Nat.nonempty_divisors.mpr hn)
      calc
        ‖coeff x ν G n‖ ≤ (4 * Real.log x) ^ G.card *
            (n.divisors.card : ℝ) ^ (G.card - 1) := hraw.2 n
        _ ≤ (4 * Real.log x) ^ 40 * (n.divisors.card : ℝ) ^ 40 :=
          mul_le_mul (pow_le_pow_right₀ hbase (hcard40 G))
            (pow_le_pow_right₀ hdv ((Nat.sub_le _ _).trans (hcard40 G)))
            (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (zero_le_one.trans hbase) _)
        _ = W * (n.divisors.card : ℝ) ^ 40 * (Real.log x) ^ 40 := by
          dsimp only [W]
          rw [mul_pow]
          ring
  have hsupportTransfer (x : ℝ) (hx : X0 ≤ x) (ν : Params)
      (G : Finset (ιr)) (L : ℝ) (hL : 0 ≤ L)
      (hLQ : L ≤ Q x ν G) (hQL : Q x ν G ≤ C0 * L)
      (hs : ∀ n ∈ (coeff x ν G).support,
        Q x ν G / (2 : ℝ) ^ G.card ≤ (n : ℝ) ∧
          (n : ℝ) ≤ (2 : ℝ) ^ G.card * Q x ν G) :
      ∀ n ∈ (coeff x ν G).support, c * L ≤ (n : ℝ) ∧ (n : ℝ) ≤ Cf * L := by
    have hQ : 0 ≤ Q x ν G := zero_le_one.trans (hQone x hx ν G)
    have hpow : (2 : ℝ) ^ G.card ≤ B2 :=
      pow_le_pow_right₀ (by norm_num) (hcard40 G)
    intro n hn
    constructor
    · calc
        c * L = L / B2 := by dsimp only [c]; ring
        _ ≤ Q x ν G / B2 := div_le_div_of_nonneg_right hLQ hB2pos.le
        _ ≤ Q x ν G / (2 : ℝ) ^ G.card :=
          div_le_div_of_nonneg_left hQ (pow_pos zero_lt_two _) hpow
        _ ≤ (n : ℝ) := (hs n hn).1
    · calc
        (n : ℝ) ≤ (2 : ℝ) ^ G.card * Q x ν G := (hs n hn).2
        _ ≤ B2 * Q x ν G := mul_le_mul_of_nonneg_right hpow hQ
        _ ≤ B2 * (C0 * L) := mul_le_mul_of_nonneg_left hQL hB2pos.le
        _ ≤ B2 * (C0 ^ 2 * L) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hC0sq hL) hB2pos.le
        _ = Cf * L := by dsimp only [Cf]; ring
  let Index : Type := Params ×
    (Finset (ιr) × Finset (ιr))
  let Active : ℝ → Index → Prop := fun x z =>
    x / C0 ≤ P x z.1 ∧ P x z.1 ≤ C0 * x ∧
      Disjoint z.2.1 z.2.2 ∧ z.2.1 ∪ z.2.2 = Finset.univ ∧
      z.2.1.Nonempty ∧ z.2.2.Nonempty ∧
      x ^ (1 / 2 - σclass) / C0 < Q x z.1 z.2.1 ∧
      Q x z.1 z.2.1 ≤ Q x z.1 z.2.2
  let MFamily : ℝ → Index → ℝ := fun x z =>
    if Active x z then Q x z.1 z.2.2 else Real.sqrt x
  let NFamily : ℝ → Index → ℝ := fun x z =>
    if Active x z then min (Q x z.1 z.2.1) (Real.sqrt x) else Real.sqrt x
  let αFamily : ℝ → Index → ℕ →₀ ℂ := fun x z =>
    if Active x z then coeff x z.1 z.2.2 else 0
  let βFamily : ℝ → Index → ℕ →₀ ℂ := fun x z =>
    if Active x z then coeff x z.1 z.2.1 else 0
  have hgeom (x : ℝ) (hx : X0 ≤ x) (z : Index) (hz : Active x z) :
      (x / Cf ≤ MFamily x z * NFamily x z ∧
        MFamily x z * NFamily x z ≤ Cf * x ∧
        x ^ (1 / 2 - σdist) ≤ NFamily x z ∧
        NFamily x z ≤ x ^ (1 / 2 : ℝ)) ∧
      Q x z.1 z.2.1 ≤ C0 * NFamily x z ∧
        x ^ d ≤ Q x z.1 z.2.1 ∧ Q x z.1 z.2.1 ≤ x ^ (2 : ℝ) := by
    have hact := hz
    rcases hact with ⟨hPlower, hPupper, hdisj, hunion, _, _, hPSlower, hST⟩
    have hprod : Q x z.1 z.2.1 * Q x z.1 z.2.2 = P x z.1 := by
      dsimp only [Q, P]
      rw [← Finset.prod_union hdisj, hunion]
    simpa only [MFamily, NFamily, ite_eq_left hz] using
      hgeometry x (P x z.1) (Q x z.1 z.2.1) (Q x z.1 z.2.2) hx
        (hQone x hx z.1 z.2.1) (hQone x hx z.1 z.2.2)
        hprod hPlower hPupper hPSlower hST
  have hscaleFamily : ∀ x : ℝ, X0 ≤ x → ∀ z : Index,
      x / Cf ≤ MFamily x z * NFamily x z ∧
        MFamily x z * NFamily x z ≤ Cf * x ∧
        x ^ (1 / 2 - σdist) ≤ NFamily x z ∧
        NFamily x z ≤ x ^ (1 / 2 : ℝ) := by
    intro x hx z
    by_cases hz : Active x z
    · exact (hgeom x hx z hz).1
    · simp only [MFamily, NFamily, ite_eq_right hz]
      simp only [Real.mul_self_sqrt (hxpos x hx).le]
      refine ⟨div_le_self (hxpos x hx).le hCf,
        le_mul_of_one_le_left (hxpos x hx).le hCf, ?_, ?_⟩
      · rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (hxone x hx)
          (sub_le_self _ hσdist.1.le)
      · exact (Real.sqrt_eq_rpow x).le
  have hsupportFamily : ∀ x : ℝ, X0 ≤ x → ∀ z : Index,
      (∀ n ∈ (αFamily x z).support,
        c * MFamily x z ≤ (n : ℝ) ∧ (n : ℝ) ≤ Cf * MFamily x z) ∧
      (∀ n ∈ (βFamily x z).support,
        c * NFamily x z ≤ (n : ℝ) ∧ (n : ℝ) ≤ Cf * NFamily x z) := by
    intro x hx z
    by_cases hz : Active x z
    · have hact := hz
      rcases hact with ⟨_, hPupper, _, _, hSne, hTne, _, _⟩
      have hs := (hbox x hx z.1 hPupper z.2.1 hSne).1
      have ht := (hbox x hx z.1 hPupper z.2.2 hTne).1
      have hgg := hgeom x hx z hz
      have hTnonneg : 0 ≤ Q x z.1 z.2.2 := zero_le_one.trans (hQone x hx z.1 z.2.2)
      have hNnonneg : 0 ≤ NFamily x z :=
        (Real.rpow_nonneg (hxpos x hx).le _).trans hgg.1.2.2.1
      constructor
      · simpa only [αFamily, MFamily, ite_eq_left hz] using
          hsupportTransfer x hx z.1 z.2.2 (Q x z.1 z.2.2) hTnonneg le_rfl
            (le_mul_of_one_le_left hTnonneg hC0) ht
      · have hNQ : NFamily x z ≤ Q x z.1 z.2.1 := by
          simp only [NFamily, ite_eq_left hz]
          exact min_le_left _ _
        simpa only [βFamily, ite_eq_left hz] using
          hsupportTransfer x hx z.1 z.2.1 (NFamily x z) hNnonneg hNQ hgg.2.1 hs
    · have hαzero : αFamily x z = 0 := ite_eq_right hz
      have hβzero : βFamily x z = 0 := ite_eq_right hz
      rw [hαzero, hβzero, Finsupp.support_zero]
      exact ⟨fun n hn => (Finset.notMem_empty n hn).elim,
        fun n hn => (Finset.notMem_empty n hn).elim⟩
  have hcoeffFamily : ∀ x : ℝ, X0 ≤ x → ∀ z : Index, ∀ n : ℕ,
      ‖αFamily x z n‖ ≤ W * (n.divisors.card : ℝ) ^ 40 * (Real.log x) ^ 40 ∧
      ‖βFamily x z n‖ ≤ W * (n.divisors.card : ℝ) ^ 40 * (Real.log x) ^ 40 := by
    intro x hx z n
    by_cases hz : Active x z
    · have hact := hz
      rcases hact with ⟨_, hPupper, _, _, hSne, hTne, _, _⟩
      simpa only [αFamily, βFamily, ite_eq_left hz] using
        And.intro ((hbox x hx z.1 hPupper z.2.2 hTne).2 n)
          ((hbox x hx z.1 hPupper z.2.1 hSne).2 n)
    · have hℓ : 0 ≤ Real.log x := zero_le_one.trans (hlog x hx)
      have hαzero : αFamily x z = 0 := ite_eq_right hz
      have hβzero : βFamily x z = 0 := ite_eq_right hz
      rw [hαzero, hβzero, Finsupp.zero_apply, norm_zero]
      have hbound : 0 ≤ W * (n.divisors.card : ℝ) ^ 40 * (Real.log x) ^ 40 :=
        mul_nonneg (mul_nonneg hW (pow_nonneg (Nat.cast_nonneg _) _))
          (pow_nonneg hℓ _)
      exact ⟨hbound, hbound⟩
  have hSWFamily : ∀ Asw : ℝ, 0 < Asw →
      ∃ KSW XSW : ℝ, 0 < KSW ∧ X0 ≤ XSW ∧
        ∀ x : ℝ, XSW ≤ x → ∀ z : Index,
        ∀ q r a : ℕ, 0 < q → 0 < r → Nat.Coprime a q →
          ‖fullDiscrepancy
              ((βFamily x z).filter (fun n : ℕ => Nat.Coprime n r)) q a‖ ≤
            KSW * ((q * r).divisors.card : ℝ) ^ 2 * NFamily x z /
              (Real.log x) ^ Asw := by
    intro Asw hAsw
    have hDpos : (0 : ℝ) < (D : ℝ) := by
      exact_mod_cast (show 0 < D by omega)
    obtain ⟨Csw, Xsw, hCsw, _, hsw⟩ :=
      heathBrown_localized_products_fixedPower_siegelWalfisz
        40 (by norm_num) d 2 hd (by norm_num) (D : ℝ) hDpos Asw hAsw
    refine ⟨Csw * C0, max X0 Xsw, mul_pos hCsw hC0pos, le_max_left _ _, ?_⟩
    intro x hx z q r a hq hr ha
    have hx0 : X0 ≤ x := (le_max_left _ _).trans hx
    have hxsw : Xsw ≤ x := (le_max_right _ _).trans hx
    have hℓpos : 0 < Real.log x := zero_lt_one.trans_le (hlog x hx0)
    by_cases hz : Active x z
    · have hact := hz
      rcases hact with ⟨_, _, _, _, hSne, _, _, _⟩
      let S : Finset (ιr) := z.2.1
      let ν : Params := z.1
      let G : ℕ →₀ ℂ := coeff x ν S
      let e : Fin S.card ≃ S := S.equivFin.symm
      have hNprod :
          (∏ b : Fin S.card, scale x ν (e b)) = Q x ν S :=
        (e.prod_comp (fun i : S => scale x ν i)).trans
          (Finset.prod_coe_sort S (scale x ν))
      let role : Fin S.card → Fin 4 := fun b =>
        if (e b).1.2.val < (orders (e b).1.1).val + 1 then 0
        else if (e b).1.2.val + 1 = 2 * ((orders (e b).1.1).val + 1) then 3 else 2
      let fsw : Fin S.card → ℕ → ℝ := fun b n =>
        if role b = 0 then μU x n else if role b = 1 then |μU x n|
        else if role b = 2 then (ArithmeticFunction.zeta : ArithmeticFunction ℝ) n
        else ArithmeticFunction.log n
      have hfsw (b : Fin S.card) (n : ℕ) : fsw b n = f x (e b) n := by
        by_cases hμ : (e b).1.2.val < (orders (e b).1.1).val + 1
        · simp only [fsw, role, hμ, ↓reduceIte, f, minorantHBSlot, μU]
        · by_cases hln : (e b).1.2.val + 1 = 2 * ((orders (e b).1.1).val + 1)
          · simp only [fsw, role, hμ, hln, ↓reduceIte, f, minorantHBSlot]
            norm_num [Fin.ext_iff]
          · simp only [fsw, role, hμ, hln, ↓reduceIte, f, minorantHBSlot]
            norm_num [Fin.ext_iff]
      let βsw : Fin S.card → MonoidAlgebra ℂ ℕ := fun b =>
        ∑ n ∈ Finset.Icc (max 1 (1 : ℕ)) ⌊Θ x * scale x ν (e b)⌋₊,
          MonoidAlgebra.single n
            (((η x ((n : ℝ) / scale x ν (e b)) *
              Real.rpow (n : ℝ) (-(tclip ν (e b).1.1)) * fsw b n : ℝ) : ℂ))
      have hβsw (b : Fin S.card) : βsw b = slot x ν (e b) := by
        simp only [βsw, slot, minorantHBLocalizedSlot, max_self, hfsw, η, scale, f]
      have hβprod : (∏ b : Fin S.card, βsw b) = ∏ i ∈ S, slot x ν i := by
        calc
          _ = ∏ b : Fin S.card, slot x ν (e b) :=
            Finset.prod_congr rfl fun b _hb => hβsw b
          _ = _ := (e.prod_comp (fun i : S => slot x ν i)).trans
            (Finset.prod_coe_sort S (slot x ν))
      have hR (b : Fin S.card) :
          (⌊Θ x * scale x ν (e b)⌋₊ : ℝ) ≤ 2 * scale x ν (e b) :=
        (Nat.floor_le
          (mul_nonneg (zero_lt_one.trans (hΘ x hx0).1).le
            (zero_le_one.trans (hscaleone x hx0 ν (e b))))).trans
          (mul_le_mul_of_nonneg_right (hΘ x hx0).2
            (zero_le_one.trans (hscaleone x hx0 ν (e b))))
      have hfilter :
          G.filter (fun n : ℕ => 0 ≤ n ∧ n ≤ G.support.sup id) = G := by
        apply (Finsupp.filter_eq_self_iff _ _).2
        intro n hn
        exact ⟨Nat.zero_le n,
          Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hn)⟩
      have hgg := hgeom x hx0 z hz
      have hraw := hsw x hxsw S.card hSne.card_pos (hcard40 S)
        (fun b => scale x ν (e b)) (fun _ => U x) (fun b => tclip ν (e b).1.1)
        (fun b => hscaleone x hx0 ν (e b))
        (by simpa only [hNprod] using hgg.2.2.1)
        (by simpa only [hNprod] using hgg.2.2.2)
        (fun b => htclip ν (e b).1.1) role (fun _ => 1)
        (fun b => ⌊Θ x * scale x ν (e b)⌋₊) hR 0 (G.support.sup id)
      have hh := hraw.2.2 q r a hq hr ha
      change
        ‖fullDiscrepancy
          (((∏ b : Fin S.card, βsw b).coeff.filter
            (fun n : ℕ => 0 ≤ n ∧ n ≤ G.support.sup id)).filter
              (fun n => Nat.Coprime n r)) q a‖ ≤
          Csw * ((q * r).divisors.card : ℝ) ^ 2 *
            (∏ b : Fin S.card, scale x ν (e b)) / (Real.log x) ^ Asw at hh
      rw [hNprod, hβprod] at hh
      change ‖fullDiscrepancy
          ((G.filter (fun n : ℕ => 0 ≤ n ∧ n ≤ G.support.sup id)).filter
            (fun n => Nat.Coprime n r)) q a‖ ≤
          Csw * ((q * r).divisors.card : ℝ) ^ 2 * Q x ν S /
            (Real.log x) ^ Asw at hh
      rw [hfilter] at hh
      have hmain : ‖fullDiscrepancy (G.filter (fun n => Nat.Coprime n r)) q a‖ ≤
          (Csw * C0) * ((q * r).divisors.card : ℝ) ^ 2 * NFamily x z /
            (Real.log x) ^ Asw := by
        calc
          _ ≤ Csw * ((q * r).divisors.card : ℝ) ^ 2 * Q x ν S /
              (Real.log x) ^ Asw := hh
          _ ≤ Csw * ((q * r).divisors.card : ℝ) ^ 2 * (C0 * NFamily x z) /
              (Real.log x) ^ Asw :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hgg.2.1
                (mul_nonneg hCsw.le (sq_nonneg _)))
              (Real.rpow_pos_of_pos hℓpos Asw).le
          _ = (Csw * C0) * ((q * r).divisors.card : ℝ) ^ 2 * NFamily x z /
              (Real.log x) ^ Asw := by ring
      simpa only [βFamily, ite_eq_left hz] using hmain
    · have hNinactive : NFamily x z = Real.sqrt x := ite_eq_right hz
      have hNnonneg : 0 ≤ NFamily x z := hNinactive.symm ▸ Real.sqrt_nonneg x
      have hβzero : βFamily x z = 0 := ite_eq_right hz
      have hzero : fullDiscrepancy
          ((βFamily x z).filter (fun n : ℕ => Nat.Coprime n r)) q a = 0 := by
        rw [hβzero, Finsupp.filter_zero]
        simp only [fullDiscrepancy, progressionMass, reducedMass,
          Finsupp.support_zero, Finset.sum_empty, zero_div, sub_self]
      rw [hzero, norm_zero]
      exact div_nonneg
        (mul_nonneg
          (mul_nonneg (mul_nonneg hCsw.le hC0pos.le)
            (sq_nonneg (((q * r).divisors.card : ℝ)))) hNnonneg)
        (Real.rpow_pos_of_pos hℓpos Asw).le
  intro A hAsave
  have hinput : ∃ K X : ℝ, 0 < K ∧ X0 ≤ X ∧
      ∀ x : ℝ, X ≤ x → ∀ z : Index,
      ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
      ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
        (∑ q ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
            q ∣ (∏ p ∈ I, p) ∧
              Nonempty (DenseDivisibilityWitness
                ⟨max 1 (x ^ δ), by exact le_max_left (1 : ℝ) (x ^ δ)⟩ density q)),
          ‖fullDiscrepancy (finiteConvolution (αFamily x z) (βFamily x z)) q a‖) ≤
            K * x / (Real.log x) ^ A := by
    rcases hdist with ⟨rfl, hI, hII⟩ | ⟨rfl, hI, hII⟩ | ⟨rfl, hI, hII, hIII⟩
    · exact sourceTypeI_II_lowerOrder_dense_uniform_log_saving
        1 sieveOmega δ σdist hω hδ hσdist.1 (Or.inl ⟨rfl, hI⟩) hII
        MFamily NFamily αFamily βFamily c Cf W X0 40 2
        hc hCf hW hX0 hscaleFamily hsupportFamily hcoeffFamily hSWFamily A hAsave
    · exact sourceTypeI_II_lowerOrder_dense_uniform_log_saving
        2 sieveOmega δ σdist hω hδ hσdist.1 (Or.inr ⟨rfl, hI⟩) hII
        MFamily NFamily αFamily βFamily c Cf W X0 40 2
        hc hCf hW hX0 hscaleFamily hsupportFamily hcoeffFamily hSWFamily A hAsave
    · exact sourceTypeI_II_triply_dense_uniform_log_saving_of_deligne hDeligne
        sieveOmega δ σdist hω hδ hσdist.1 hI hII hIII
        MFamily NFamily αFamily βFamily c Cf W X0 40 2
        hc hCf hW hX0 hscaleFamily hsupportFamily hcoeffFamily hSWFamily A hAsave
  obtain ⟨K, X, hK, hXX0, hbound⟩ := hinput
  refine ⟨K, X, hK, hX0.trans hXX0, ?_⟩
  intro x hx Θ' t ht htten ν ι' Ni' β' hPlower hPupper
    S T hdisj hunion hSne hTne hPSlower hST I hI a ha
  let v : Params := (t, ν)
  have hslotEq (s : ιr) : slot x v s = β' s := by
    dsimp only [slot, tclip, v, β']
    rw [min_eq_left (htten s.1), max_eq_right (ht s.1)]
  let z : Index := (v, S, T)
  have hz : Active x z := ⟨hPlower, hPupper, hdisj, hunion, hSne, hTne, hPSlower, hST⟩
  have hfactor : finiteConvolution (αFamily x z) (βFamily x z) =
      (∏ i, slot x v i).coeff := by
    simp only [αFamily, βFamily, ite_eq_left hz]
    change ((∏ i ∈ T, slot x v i) * (∏ i ∈ S, slot x v i)).coeff =
      (∏ i, slot x v i).coeff
    apply congrArg (fun w : MonoidAlgebra ℂ ℕ => w.coeff)
    rw [← Finset.prod_union hdisj.symm, Finset.union_comm, hunion]
  simpa only [hfactor, hslotEq] using hbound x hx z I hI a ha

open Classical in
theorem sourceT3_three_smooth_slots_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (density : ℕ) (hdensity : 1 ≤ density) (D : ℕ) (hD : 1 ≤ D)
    (sieveOmega δ σ C0 : ℝ) (hω : 0 < sieveOmega) (hωupper : sieveOmega < 1 / 12)
    (hδ : 0 < δ) (hσhalf : σ < 1 / 2) (hC0 : 1 ≤ C0)
    (hσ : 1 / 18 + 28 / 9 * sieveOmega + 2 / 9 * δ < σ) :
    ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ Real.exp 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
        let Θ : ℝ := 1 + (Real.log x) ^ (-(D : ℝ))
        ∀ r : Fin 3 → Fin 5, ∀ t : Fin 3 → ℝ,
          (∀ c, 0 ≤ t c) → (∀ c, t c ≤ 10) →
        ∀ ν : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℕ,
          let ιr := Σ c : Fin 3, Fin (2 * ((r c).val + 1))
          let Ni : ιr → ℝ := fun s => Θ ^ ν s.1 s.2
          let β : ιr → MonoidAlgebra ℂ ℕ := fun s =>
            minorantHBLocalizedSlot ((r s.1).val + 1) (x ^ (9 / 100 : ℝ))
              Θ (t s.1) (ν s.1) s.2
          x / C0 ≤ (∏ s, Ni s) → (∏ s, Ni s) ≤ C0 * x →
          ∀ s₁ s₂ s₃ : ιr,
            s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ →
            (r s₁.1).val + 1 ≤ s₁.2.val →
            (r s₂.1).val + 1 ≤ s₂.2.val →
            (r s₃.1).val + 1 ≤ s₃.2.val →
            x ^ (1 / 2 + σ) / C0 ≤ Ni s₁ * Ni s₂ →
            x ^ (1 / 2 + σ) / C0 ≤ Ni s₁ * Ni s₃ →
            x ^ (1 / 2 + σ) / C0 ≤ Ni s₂ * Ni s₃ →
            Ni s₁ ≤ C0 * x ^ (1 / 2 - σ) →
            Ni s₂ ≤ C0 * x ^ (1 / 2 - σ) →
            Ni s₃ ≤ C0 * x ^ (1 / 2 - σ) →
          ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) →
          ∀ a : ℕ, Nat.Coprime a (∏ p ∈ P, p) →
            (∑ q ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
                q ∣ (∏ p ∈ P, p) ∧
                  Nonempty (DenseDivisibilityWitness
                    ⟨max 1 (x ^ δ), by exact le_max_left (1 : ℝ) (x ^ δ)⟩ density q)),
              ‖fullDiscrepancy (∏ s, β s).coeff q a‖) ≤
                K * x / (Real.log x) ^ A := by
  let C : ℝ := (2 : ℝ) ^ 30 * C0
  have hC0pos : 0 < C0 := zero_lt_one.trans_le hC0
  have hC0C : C0 ≤ C := by
    exact le_mul_of_one_le_left hC0pos.le (one_le_pow₀ (by norm_num))
  have hCtwo : 2 ≤ C := by
    have htwo : (2 : ℝ) ≤ (2 : ℝ) ^ 30 := by norm_num
    exact htwo.trans (le_mul_of_one_le_right (by positivity) hC0)
  have hC : 1 ≤ C := one_le_two.trans hCtwo
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  let ε : ℝ := min (1 / 100)
    (min ((3 * σ / 4 - 7 * sieveOmega / 3 - δ / 6 - 1 / 24) / 8)
      ((1 / 2 + δ - 6 * sieveOmega) / 12))
  have hε : 0 < ε :=
    (typeIII_positive_smooth_convolution_global_log_saving_of_deligne
      hDeligne sieveOmega δ σ C 0 30 30 hω hωupper hδ hC hσ).1
  let κ : ℝ := ε / 4
  have hκ : 0 ≤ κ := (div_pos hε (by norm_num)).le
  let J : ℕ := Nat.ceil (22 / ε)
  let E : ℝ := ((D * (J + 2) + 1 : ℕ) : ℝ)
  obtain ⟨Cder, hCder, hprofiles⟩ := sourceT3_smooth_slot_profiles
  let Lder : ℝ := 3 * (1 + ∑ r ∈ Finset.range (J + 2 + 1), Cder r)
  have hLder : 0 < Lder := by
    have hsum : 0 ≤ ∑ r ∈ Finset.range (J + 2 + 1), Cder r :=
      Finset.sum_nonneg fun r _ => (hCder r).le
    dsimp only [Lder]
    positivity
  intro A hA
  obtain ⟨K0, X0, hK0, hX0, hglobal⟩ :=
    (typeIII_positive_smooth_convolution_global_log_saving_of_deligne
      hDeligne sieveOmega δ σ C E 30 30 hω hωupper hδ hC hσ).2
        ε hε le_rfl A hA
  refine ⟨K0 * ((4 : ℝ) ^ 30 * Lder * Lder * Lder), max X0 C0,
    by positivity, hX0.trans (le_max_left _ _), ?_⟩
  intro x hx Θ r t ht htten ν ιr Ni β hlo hhi i₁ i₂ i₃ h12 h13 h23 hi₁ hi₂ hi₃
    hpair12 hpair13 hpair23 hupper₁ hupper₂ hupper₃ I hI a ha
  have hx0 : X0 ≤ x := (le_max_left _ _).trans hx
  have hC0x : C0 ≤ x := (le_max_right _ _).trans hx
  have hxexp : Real.exp 1 ≤ x := hX0.trans hx0
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxexp
  have hxone : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hxexp
  have hlog : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxexp
  have hlogpos : 0 < Real.log x := zero_lt_one.trans_le hlog
  have hΘ : 1 < Θ :=
    lt_add_of_pos_right 1 (Real.rpow_pos_of_pos hlogpos _)
  have hΘtwo : Θ ≤ 2 := by
    have hh : (Real.log x) ^ (-(D : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlog
        (neg_nonpos.mpr (by exact_mod_cast (Nat.zero_le 1).trans hD))
    change 1 + (Real.log x) ^ (-(D : ℝ)) ≤ 2
    linarith
  have hNi (i : ιr) : 1 ≤ Ni i := one_le_pow₀ hΘ.le
  have hNiupper (i : ιr) : Ni i ≤ x ^ 2 := by
    calc
      Ni i ≤ ∏ l, Ni l :=
        Multiset.mem_le_prod_of_one_le (s := Finset.univ.val) hNi (Finset.mem_univ i)
      _ ≤ C0 * x := hhi
      _ ≤ x * x := mul_le_mul_of_nonneg_right hC0x hxpos.le
      _ = x ^ 2 := (sq x).symm
  have hslotdata (s : ιr) :
      (∀ n ∈ (β s).coeff.support,
        Ni s / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Ni s) ∧
        ∀ n : ℕ, ‖(β s).coeff n‖ ≤ 1 + Real.log (n : ℝ) :=
    sourceT3_localized_slot_support_norm ((r s.1).val + 1)
      (x ^ (9 / 100 : ℝ)) Θ (t s.1) (ν s.1) s.2 hΘ hΘtwo (ht s.1)
  have hslots (s : ιr) : ∀ n ∈ (β s).coeff.support,
      Ni s / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Ni s := (hslotdata s).1
  have hslotnorm (s : ιr) (n : ℕ) : ‖(β s).coeff n‖ ≤ 4 * Real.log x := by
    by_cases hn : n ∈ (β s).coeff.support
    · have hNpos : 0 < Ni s := zero_lt_one.trans_le (hNi s)
      have hnpos : 0 < (n : ℝ) :=
        (div_pos hNpos zero_lt_two).trans_le (hslots s n hn).1
      have hlogN := Real.log_le_log hNpos (hNiupper s)
      rw [Real.log_pow x 2] at hlogN
      norm_num only [Nat.cast_ofNat] at hlogN
      have hlogn := Real.log_le_log hnpos (hslots s n hn).2
      rw [Real.log_mul two_ne_zero hNpos.ne'] at hlogn
      have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      exact ((hslotdata s).2 n).trans (by linarith only [hlogn, hlogN, hlog2, hlog])
    · rw [Finsupp.notMem_support_iff.mp hn, norm_zero]
      linarith only [hlog]
  have hcardι : Fintype.card ιr = ∑ c : Fin 3, 2 * ((r c).val + 1) := by
    change Fintype.card (Σ c : Fin 3, Fin (2 * ((r c).val + 1))) = _
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
  have hcardLower : 6 ≤ Fintype.card ιr := by
    rw [hcardι]
    calc
      6 = ∑ _c : Fin 3, (2 : ℕ) := by norm_num
      _ ≤ ∑ c : Fin 3, 2 * ((r c).val + 1) :=
        Finset.sum_le_sum (fun c _ => by omega)
  have hcardUpper : Fintype.card ιr ≤ 30 := by
    rw [hcardι]
    calc
      (∑ c : Fin 3, 2 * ((r c).val + 1)) ≤ ∑ _c : Fin 3, (10 : ℕ) := by
        apply Finset.sum_le_sum
        intro c _
        have hc := (r c).isLt
        omega
      _ = 30 := by norm_num
  let T : Finset ιr := Finset.univ \ {i₁, i₂, i₃}
  have hselectedCard : ({i₁, i₂, i₃} : Finset ιr).card = 3 := by
    simp [h12, h13, h23]
  have hTcardEq : T.card + 3 = Fintype.card ιr := by
    simpa only [T, hselectedCard, Finset.card_univ] using
      Finset.card_sdiff_add_card_eq_card
        (Finset.subset_univ ({i₁, i₂, i₃} : Finset ιr))
  have hTne : T.Nonempty := by
    apply Finset.card_pos.mp
    omega
  have hTcard : T.card ≤ 30 := by omega
  let M : ℝ := ∏ i ∈ T, Ni i
  let α : ℕ →₀ ℂ := (∏ i ∈ T, β i).coeff
  have hM : 1 ≤ M := Finset.one_le_prod₀ fun i _ => hNi i
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hsplitN : (∏ i, Ni i) = M * (Ni i₁ * Ni i₂ * Ni i₃) := by
    simpa [M, T, h12, h13, h23, mul_assoc] using
      (Finset.prod_sdiff (f := Ni)
        (Finset.subset_univ ({i₁, i₂, i₃} : Finset (ιr)))).symm
  have hsplitβ : (∏ i, β i) = (∏ i ∈ T, β i) * (β i₁ * β i₂ * β i₃) := by
    simpa [T, h12, h13, h23, mul_assoc] using
      (Finset.prod_sdiff (f := β)
        (Finset.subset_univ ({i₁, i₂, i₃} : Finset (ιr)))).symm
  have hfactor : (∏ i, β i).coeff =
      finiteConvolution α (finiteConvolution (β i₁).coeff
        (finiteConvolution (β i₂).coeff (β i₃).coeff)) := by
    simpa only [finiteConvolution, α, MonoidAlgebra.ofCoeff_coeff, mul_assoc] using
      congrArg (fun v : MonoidAlgebra ℂ ℕ => v.coeff) hsplitβ
  obtain ⟨hαsupport, hαnorm⟩ :=
    heathBrown_box_product_support_norm_bound T hTne β Ni (4 * Real.log x)
      (by positivity) (fun i _ => hNi i) (fun i _ => hslots i) (fun i _ => hslotnorm i)
  change ∀ n ∈ α.support,
    M / (2 : ℝ) ^ T.card ≤ (n : ℝ) ∧ (n : ℝ) ≤ (2 : ℝ) ^ T.card * M at hαsupport
  change ∀ n, ‖α n‖ ≤ (4 * Real.log x) ^ T.card *
    (n.divisors.card : ℝ) ^ (T.card - 1) at hαnorm
  have htwoCard : (2 : ℝ) ^ T.card ≤ C :=
    (pow_le_pow_right₀ one_le_two hTcard).trans
      (le_mul_of_one_le_right (by positivity) hC0)
  have hαwindow (n : ℕ) (hn : n ∈ α.support) :
      M / C ≤ (n : ℝ) ∧ (n : ℝ) ≤ C * M :=
    ⟨(div_le_div_of_nonneg_left hMpos.le (pow_pos zero_lt_two _) htwoCard).trans
        (hαsupport n hn).1,
      (hαsupport n hn).2.trans (mul_le_mul_of_nonneg_right htwoCard hMpos.le)⟩
  have hαgrowth (n : ℕ) (hn : n ∈ α.support) :
      ‖α n‖ ≤ (4 : ℝ) ^ 30 * (n.divisors.card : ℝ) ^ 30 * (Real.log x) ^ (30 : ℝ) := by
    have hnpos : 0 < n := by
      exact_mod_cast (div_pos hMpos (pow_pos zero_lt_two T.card)).trans_le
        (hαsupport n hn).1
    have hτ : 1 ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr (Nat.nonempty_divisors.mpr hnpos.ne')
    have hFour : (4 : ℝ) ^ T.card ≤ (4 : ℝ) ^ 30 :=
      pow_le_pow_right₀ (by norm_num) hTcard
    have hL : (Real.log x) ^ T.card ≤ (Real.log x) ^ 30 :=
      pow_le_pow_right₀ hlog hTcard
    have hτpow : (n.divisors.card : ℝ) ^ (T.card - 1) ≤
        (n.divisors.card : ℝ) ^ 30 :=
      pow_le_pow_right₀ hτ ((Nat.sub_le _ _).trans hTcard)
    calc
      ‖α n‖ ≤ (4 * Real.log x) ^ T.card *
          (n.divisors.card : ℝ) ^ (T.card - 1) := hαnorm n
      _ = (4 : ℝ) ^ T.card * (Real.log x) ^ T.card *
          (n.divisors.card : ℝ) ^ (T.card - 1) := by rw [mul_pow]
      _ ≤ (4 : ℝ) ^ 30 * (Real.log x) ^ 30 * (n.divisors.card : ℝ) ^ 30 :=
        mul_le_mul
          (mul_le_mul hFour hL (pow_nonneg hlogpos.le _)
            (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _)) hτpow
          (pow_nonneg (Nat.cast_nonneg _) _)
          (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _)
            (pow_nonneg hlogpos.le _))
      _ = (4 : ℝ) ^ 30 * (n.divisors.card : ℝ) ^ 30 *
          (Real.log x) ^ (30 : ℝ) := by
        simpa only [Real.rpow_ofNat] using
          (mul_right_comm ((4 : ℝ) ^ (30 : ℕ)) ((Real.log x) ^ (30 : ℕ))
            ((n.divisors.card : ℝ) ^ (30 : ℕ)))
  obtain ⟨ψ₁, hψ₁, hsupp₁, hβ₁, hder₁⟩ :=
    hprofiles Θ hΘ hΘtwo ((r i₁.1).val + 1) (x ^ (9 / 100 : ℝ))
      (t i₁.1) (ν i₁.1) i₁.2 hi₁ (ht i₁.1) (htten i₁.1) C hCtwo
  obtain ⟨ψ₂, hψ₂, hsupp₂, hβ₂, hder₂⟩ :=
    hprofiles Θ hΘ hΘtwo ((r i₂.1).val + 1) (x ^ (9 / 100 : ℝ))
      (t i₂.1) (ν i₂.1) i₂.2 hi₂ (ht i₂.1) (htten i₂.1) C hCtwo
  obtain ⟨ψ₃, hψ₃, hsupp₃, hβ₃, hder₃⟩ :=
    hprofiles Θ hΘ hΘtwo ((r i₃.1).val + 1) (x ^ (9 / 100 : ℝ))
      (t i₃.1) (ν i₃.1) i₃.2 hi₃ (ht i₃.1) (htten i₃.1) C hCtwo
  change (β i₁).coeff = positiveCompactProfileSequence ψ₁ C (Ni i₁) 0 at hβ₁
  change (β i₂).coeff = positiveCompactProfileSequence ψ₂ C (Ni i₂) 0 at hβ₂
  change (β i₃).coeff = positiveCompactProfileSequence ψ₃ C (Ni i₃) 0 at hβ₃
  have hderivative (s : ιr) (ψ : ℝ → ℂ)
      (hh : ∀ ℓ u, ‖iteratedDeriv ℓ ψ u‖ ≤
        Cder ℓ * (1 + Real.log (Ni s)) / (Θ - 1) ^ ℓ) :
      ∀ ℓ : ℕ, ℓ ≤ J + 2 → ∀ u : ℝ,
        ‖iteratedDeriv ℓ ψ u‖ ≤ Lder * (Real.log x) ^ E := by
    simpa only [Lder, E, Real.rpow_natCast] using
      heathBrown_geometric_derivatives_log_bound Cder (fun ℓ => (hCder ℓ).le)
        D (J + 2) x (Ni s) hxexp (hNi s) (hNiupper s) ψ hh
  have hpair {u v : ℝ} (h : x ^ (1 / 2 + σ) / C0 ≤ u * v) :
      x ^ (1 / 2 + σ - κ) / C ≤ u * v := by
    calc
      x ^ (1 / 2 + σ - κ) / C ≤ x ^ (1 / 2 + σ) / C :=
        div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hxone (by linarith)) hCpos.le
      _ ≤ x ^ (1 / 2 + σ) / C0 :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hxpos.le _) hC0pos hC0C
      _ ≤ u * v := h
  have hupper {u : ℝ} (h : u ≤ C0 * x ^ (1 / 2 - σ)) :
      u ≤ C * x ^ (1 / 2 - σ + κ) :=
    h.trans (mul_le_mul hC0C
      (Real.rpow_le_rpow_of_exponent_le hxone (by linarith))
      (zero_le_one.trans (Real.one_le_rpow hxone (sub_pos.mpr hσhalf).le)) hCpos.le)
  have htotalLower : x / C ≤ M * (Ni i₁ * Ni i₂ * Ni i₃) := by
    rw [← hsplitN]
    exact (div_le_div_of_nonneg_left hxpos.le hC0pos hC0C).trans hlo
  have htotalUpper : M * (Ni i₁ * Ni i₂ * Ni i₃) ≤ C * x := by
    rw [← hsplitN]
    exact hhi.trans (mul_le_mul_of_nonneg_right hC0C hxpos.le)
  let Y : Set.Ici (1 : ℝ) := ⟨max 1 (x ^ δ), by exact le_max_left (1 : ℝ) (x ^ δ)⟩
  have hY : (Y : ℝ) = x ^ δ := max_eq_right (Real.one_le_rpow hxone hδ.le)
  let S : Finset ℕ := (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
      q ∣ (∏ p ∈ I, p) ∧
        Nonempty (DenseDivisibilityWitness
          Y density q))
  change (∑ q ∈ S, ‖fullDiscrepancy (∏ i, β i).coeff q a‖) ≤
    (K0 * ((4 : ℝ) ^ 30 * Lder * Lder * Lder)) * x / (Real.log x) ^ A
  have hSdata (q : ℕ) (hq : q ∈ S) :
      1 ≤ q ∧ q ≤ ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊ ∧ q ∣ (∏ p ∈ I, p) ∧
        Nonempty (DenseDivisibilityWitness Y density q) := by
    change q ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter
      (fun q => q ∣ (∏ p ∈ I, p) ∧
        Nonempty (DenseDivisibilityWitness Y density q)) at hq
    obtain ⟨hqIcc, hqdvd, hqdd⟩ := Finset.mem_filter.mp hq
    exact ⟨(Finset.mem_Icc.mp hqIcc).1, (Finset.mem_Icc.mp hqIcc).2, hqdvd, hqdd⟩
  let lift : {q // q ∈ S} → ℕ+ := fun q =>
    ⟨q.val, lt_of_lt_of_le Nat.zero_lt_one (hSdata q.val q.property).1⟩
  let Qset : Finset ℕ+ := S.attach.image lift
  have hlift : Function.Injective lift := by
    intro q r h
    apply Subtype.ext
    exact congrArg (fun z : ℕ+ => (z : ℕ)) h
  have hIcf : Squarefree (∏ p ∈ I, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hpq => ?_) (fun p hp => (hI p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hI p hp) (hI q hq)).2 hpq)
  have hQset (q : ℕ+) (hq : q ∈ Qset) :
      Squarefree (q : ℕ) ∧
      Nonempty (DenseDivisibilityWitness Y 1 (q : ℕ)) ∧
      (q : ℝ) ≤ C * x ^ (1 / 2 + 2 * sieveOmega + κ) := by
    rcases Finset.mem_image.mp hq with ⟨r, _, rfl⟩
    obtain ⟨_, hrupper, hrdvd, hrdd⟩ := hSdata r.val r.property
    refine ⟨hIcf.squarefree_of_dvd hrdvd,
      denseDivisibility_mono_order hrdd hdensity, ?_⟩
    calc
      ((lift r : ℕ+) : ℝ) = (r.val : ℝ) := rfl
      _ ≤ (⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊ : ℝ) := Nat.cast_le.mpr hrupper
      _ ≤ x ^ (1 / 2 + 2 * sieveOmega) := Nat.floor_le (Real.rpow_nonneg hxpos.le _)
      _ ≤ x ^ (1 / 2 + 2 * sieveOmega + κ) :=
        Real.rpow_le_rpow_of_exponent_le hxone (by linarith)
      _ ≤ C * x ^ (1 / 2 + 2 * sieveOmega + κ) :=
        le_mul_of_one_le_left (Real.rpow_nonneg hxpos.le _) hC
  have haunit (q : ℕ+) (hq : q ∈ Qset) : IsUnit ((a : ℤ) : ZMod (q : ℕ)) := by
    rcases Finset.mem_image.mp hq with ⟨r, _, rfl⟩
    change IsUnit ((a : ℤ) : ZMod r.val)
    simpa only [Int.cast_natCast] using
      (ZMod.isUnit_iff_coprime a r.val).mpr
        (ha.of_dvd_right (hSdata r.val r.property).2.2.1)
  have hphysical := hglobal x hx0 M (Ni i₁) (Ni i₂) (Ni i₃)
    hM (hNi i₁) (hNi i₂) (hNi i₃) htotalLower htotalUpper
    (hpair hpair12) (hpair hpair13) (hpair hpair23)
    (hupper hupper₁) (hupper hupper₂) (hupper hupper₃)
    Y hY Qset hQset ((4 : ℝ) ^ 30) Lder Lder Lder
    (by positivity) hLder.le hLder.le hLder.le α hαwindow hαgrowth
    ψ₁ ψ₂ ψ₃ hψ₁ hψ₂ hψ₃ hsupp₁ hsupp₂ hsupp₃
    (hderivative i₁ ψ₁ hder₁) (hderivative i₂ ψ₂ hder₂) (hderivative i₃ ψ₃ hder₃)
    (a : ℤ) haunit
  have hf : finiteConvolution α
      (finiteConvolution (positiveCompactProfileSequence ψ₁ C (Ni i₁) 0)
        (finiteConvolution (positiveCompactProfileSequence ψ₂ C (Ni i₂) 0)
          (positiveCompactProfileSequence ψ₃ C (Ni i₃) 0))) =
        (∏ i, β i).coeff := by
    rw [← hβ₁, ← hβ₂, ← hβ₃, ← hfactor]
  rw [hf] at hphysical
  have hdisc (q : ℕ+) :
      ((∑ n ∈ (∏ i, β i).coeff.support,
          if (n : ZMod (q : ℕ)) = ((a : ℤ) : ZMod (q : ℕ)) then
            (∏ i, β i).coeff n else 0) -
        ((q : ℕ).totient : ℂ)⁻¹ *
          (∑ n ∈ (∏ i, β i).coeff.support,
            if Nat.Coprime n (q : ℕ) then (∏ i, β i).coeff n else 0)) =
        fullDiscrepancy (∏ i, β i).coeff (q : ℕ) a := by
    simp only [fullDiscrepancy, progressionMass, reducedMass, Int.cast_natCast,
      ZMod.natCast_eq_natCast_iff', div_eq_mul_inv, mul_comm]
  simp only [hdisc] at hphysical
  have hsum : (∑ q ∈ Qset, ‖fullDiscrepancy (∏ i, β i).coeff (q : ℕ) a‖) =
      ∑ q ∈ S, ‖fullDiscrepancy (∏ i, β i).coeff q a‖ := by
    change (∑ q ∈ S.attach.image lift,
      ‖fullDiscrepancy (∏ i, β i).coeff (q : ℕ) a‖) = _
    rw [Finset.sum_image hlift.injOn]
    exact Finset.sum_attach S (fun q => ‖fullDiscrepancy (∏ i, β i).coeff q a‖)
  rw [hsum] at hphysical
  exact hphysical

open Classical in
theorem sourceT3_coefficient_case_log_saving_of_deligne
    (τ : ℝ) (hτ : 0 < τ) (hτsmall : τ ≤ (1 / 10 ^ 10 : ℝ))
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (density : ℕ) (hdensity : 1 ≤ density) (orders : Fin 3 → Fin 5)
    (D : ℕ) (hD : 1 ≤ D) (sieveOmega δ : ℝ)
    (hω : 0 < sieveOmega) (hωupper : sieveOmega < 1 / 12) (hδ : 0 < δ) :
    let a : ℝ := 40481 / 100000
    let ζ : ℝ := 1 - 1058 / 3125 - a
    let σclass : ℝ := 1 / 2 - a + τ
    let γ₀ : ℝ := 1058 / 3125 - τ
    ∀ σdist σIII : ℝ, σclass < σdist → σdist < 1 / 2 →
      1 / 18 + 28 / 9 * sieveOmega + 2 / 9 * δ < σIII →
      σIII < 19 / 200 - τ →
      1 / 4 + 7 * sieveOmega + 2 * δ < γ₀ →
      ((density = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σdist < 1 ∧
          68 * sieveOmega + 14 * δ < 1) ∨
        (density = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σdist < 1 ∧
          68 * sieveOmega + 14 * δ < 1) ∨
        (density = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
          48 * sieveOmega + 16 * δ + 4 * σdist < 1 ∧
          64 * sieveOmega + 20 * δ + 2 * σdist < 1)) →
      ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ Real.exp 1 ≤ X ∧
        ∀ x : ℝ, X ≤ x →
          let Θ : ℝ := 1 + (Real.log x) ^ (-(D : ℝ))
          ∀ t : Fin 3 → ℝ, (∀ c, 0 ≤ t c) → (∀ c, t c ≤ 10) →
          ∀ ν : (c : Fin 3) → Fin (2 * ((orders c).val + 1)) → ℕ,
            ν ∈ Fintype.piFinset (fun c : Fin 3 =>
              minorantHBBoxes ((orders c).val + 1)
                (x ^ (ζ - τ / 10)) (x ^ (a + τ / 10)) Θ) →
            let ιr := Σ c : Fin 3, Fin (2 * ((orders c).val + 1))
            let β : ιr → MonoidAlgebra ℂ ℕ := fun s =>
              minorantHBLocalizedSlot ((orders s.1).val + 1) (x ^ (9 / 100 : ℝ))
                Θ (t s.1) (ν s.1) s.2
            (∃ n : ℕ, x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 3 * x ∧
              (∏ s, β s).coeff n ≠ 0) →
            ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
            ∀ a₀ : ℕ, Nat.Coprime a₀ (∏ p ∈ I, p) →
              (∑ q ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
                  q ∣ (∏ p ∈ I, p) ∧
                    Nonempty (DenseDivisibilityWitness
                      ⟨max 1 (x ^ δ), by exact le_max_left (1 : ℝ) (x ^ δ)⟩ density q)),
                ‖fullDiscrepancy (∏ s, β s).coeff q a₀‖) ≤
                  K * x / (Real.log x) ^ A := by
  intro a ζ σclass γ₀ σdist σIII hσσ hσdistHalf hσIIIlo hσIIIhi hgap hdist
  have hmiddleGeometry :
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (Ni : ι → ℝ) (x Cbase b : ℝ),
        (∀ i, 1 ≤ Ni i) → 1 < x → 1 < Cbase →
        2 * Cbase < x ^ b → x / Cbase ≤ ∏ i, Ni i →
        ∀ S : Finset ι,
          b ≤ ∑ i ∈ S, Real.logb x (Ni i) →
          (∑ i ∈ S, Real.logb x (Ni i)) ≤ 1 - b →
          ∃ S' T' : Finset ι,
            Disjoint S' T' ∧ S' ∪ T' = Finset.univ ∧
            S'.Nonempty ∧ T'.Nonempty ∧
            x ^ b / (2 * Cbase) < ∏ i ∈ S', Ni i ∧
            (∏ i ∈ S', Ni i) ≤ ∏ i ∈ T', Ni i := by
    intro ι _ _ Ni x Cbase b hNi hx hC hlarge hP S hSlo hShi
    classical
    have hxpos : 0 < x := zero_lt_one.trans hx
    have hCpos : 0 < Cbase := zero_lt_one.trans hC
    have hNpos (i : ι) : 0 < Ni i := zero_lt_one.trans_le (hNi i)
    let A : ℝ := ∏ i ∈ S, Ni i
    let B : ℝ := ∏ i ∈ Sᶜ, Ni i
    have hApos : 0 < A := Finset.prod_pos fun i _ => hNpos i
    have hBpos : 0 < B := Finset.prod_pos fun i _ => hNpos i
    have hprod : A * B = ∏ i, Ni i := Finset.prod_mul_prod_compl S Ni
    have hlog : Real.logb x A = ∑ i ∈ S, Real.logb x (Ni i) :=
      Real.logb_prod S Ni fun i _ => (hNpos i).ne'
    have hAlo : x ^ b ≤ A :=
      (Real.le_logb_iff_rpow_le hx hApos).mp (hSlo.trans_eq hlog.symm)
    have hAhi : A ≤ x ^ (1 - b) :=
      (Real.logb_le_iff_le_rpow hx hApos).mp (hlog.trans_le hShi)
    have hBbound : x ^ b / Cbase ≤ B := by
      apply (div_le_iff₀ hCpos).2
      apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hxpos (1 - b))).1
      calc
        x ^ b * x ^ (1 - b) = x := by
          rw [← Real.rpow_add hxpos, show b + (1 - b) = 1 by ring, Real.rpow_one]
        _ ≤ (A * B) * Cbase := (div_le_iff₀ hCpos).1 (hP.trans_eq hprod.symm)
        _ ≤ (x ^ (1 - b) * B) * Cbase :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hAhi hBpos.le) hCpos.le
        _ = (B * Cbase) * x ^ (1 - b) := by ring
    have hxbpos : 0 < x ^ b := Real.rpow_pos_of_pos hxpos b
    have hAbound : x ^ b / Cbase ≤ A :=
      (div_le_self hxbpos.le hC.le).trans hAlo
    have hstrict : x ^ b / (2 * Cbase) < x ^ b / Cbase :=
      div_lt_div_of_pos_left hxbpos hCpos (by linarith)
    have hAstrict : x ^ b / (2 * Cbase) < A := hstrict.trans_le hAbound
    have hBstrict : x ^ b / (2 * Cbase) < B := hstrict.trans_le hBbound
    have hthreshold : 1 < x ^ b / (2 * Cbase) :=
      (lt_div_iff₀ (mul_pos zero_lt_two hCpos)).2 (by simpa using hlarge)
    have hnonempty (U : Finset ι)
        (hU : x ^ b / (2 * Cbase) < ∏ i ∈ U, Ni i) : U.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro hUempty
      exact (lt_irrefl (1 : ℝ)) (by simpa [hUempty] using hthreshold.trans hU)
    rcases le_total A B with hAB | hBA
    · exact ⟨S, Sᶜ, disjoint_compl_right, Finset.union_compl S,
        hnonempty S hAstrict, hnonempty Sᶜ hBstrict, hAstrict, hAB⟩
    · refine ⟨Sᶜ, S, disjoint_compl_left, ?_,
        hnonempty Sᶜ hBstrict, hnonempty S hAstrict, hBstrict, hBA⟩
      simpa only [Finset.union_comm] using Finset.union_compl S
  let Cbase : ℝ := 3 * (2 : ℝ) ^ 30
  let C0 : ℝ := 2 * Cbase
  have hCbase : 1 < Cbase := by norm_num [Cbase]
  have hCbasepos : 0 < Cbase := zero_lt_one.trans hCbase
  have hC0 : 1 ≤ C0 := by norm_num [C0, Cbase]
  have hCbaseC0 : Cbase ≤ C0 := by dsimp only [C0]; linarith
  have hσclass : 0 < σclass := by dsimp only [σclass, a]; linarith only [hτ, hτsmall]
  have hσclassHalf : σclass < 1 / 2 := by dsimp only [σclass, a]; linarith only [hτ, hτsmall]
  have hγ₀ : 0 < γ₀ := by dsimp only [γ₀]; linarith only [hτ, hτsmall]
  have hγ₀hi : γ₀ ≤ 1 / 2 := by dsimp only [γ₀]; linarith only [hτ, hτsmall]
  have hσIIIhalf : σIII < 1 / 2 := by
    linarith only [hσIIIhi, hτ]
  have hb : 0 < a - τ := by dsimp only [a]; linarith only [hτ, hτsmall]
  obtain ⟨Xcase, hXcase, hcases⟩ :=
    minorantHB_three_unmasked_coefficient_cases τ hτ hτsmall
  obtain ⟨Xlarge, hlarge⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop hb).eventually_gt_atTop C0)
  intro A hA
  obtain ⟨Kone, Xone, hKone, hXone, hone⟩ :=
    sourceT3_one_smooth_slot_log_saving density hdensity orders D hD
      sieveOmega δ γ₀ C0 hω hδ hγ₀ hγ₀hi hC0 hgap A hA
  obtain ⟨Kmid, Xmid, hKmid, _, hmid⟩ :=
    sourceT3_middle_slots_log_saving_of_deligne hDeligne density orders D hD
      sieveOmega δ σclass σdist C0 hω hδ hσclass hσclassHalf hσσ
      hσdistHalf hC0 hdist A hA
  obtain ⟨Kthree, Xthree, hKthree, _, hthree⟩ :=
    sourceT3_three_smooth_slots_log_saving_of_deligne hDeligne density hdensity D hD
      sieveOmega δ σIII C0 hω hωupper hδ hσIIIhalf hC0 hσIIIlo A hA
  refine ⟨Kone + Kmid + Kthree,
    max Xone (max Xmid (max Xthree (max Xcase Xlarge))), by positivity,
    hXone.trans (le_max_left _ _), ?_⟩
  intro x hx Θ t ht htten ν hν ιr β hactive I hI a₀ ha
  let Ni : ιr → ℝ := fun s => Θ ^ ν s.1 s.2
  have hxone : Xone ≤ x := (le_max_left _ _).trans hx
  have hxrest : max Xmid (max Xthree (max Xcase Xlarge)) ≤ x :=
    (le_max_right _ _).trans hx
  have hxmid : Xmid ≤ x := (le_max_left _ _).trans hxrest
  have hxrest' : max Xthree (max Xcase Xlarge) ≤ x :=
    (le_max_right _ _).trans hxrest
  have hxthree : Xthree ≤ x := (le_max_left _ _).trans hxrest'
  have hxlast : max Xcase Xlarge ≤ x := (le_max_right _ _).trans hxrest'
  have hxcase : Xcase ≤ x := (le_max_left _ _).trans hxlast
  have hxlarge : Xlarge ≤ x := (le_max_right _ _).trans hxlast
  have hxTwo : 2 ≤ x := hXcase.trans hxcase
  have hxOne : 1 < x := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hxTwo
  have hxpos : 0 < x := zero_lt_one.trans hxOne
  have hxexp : Real.exp 1 ≤ x := hXone.trans hxone
  have hlog : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxexp
  have hlogpos : 0 < Real.log x := zero_lt_one.trans_le hlog
  have hΘ : 1 < Θ :=
    lt_add_of_pos_right 1 (Real.rpow_pos_of_pos hlogpos _)
  have hΘtwo : Θ ≤ 2 := by
    have hD0 : 0 ≤ (D : ℝ) := by exact_mod_cast (Nat.zero_le 1).trans hD
    have hh : (Real.log x) ^ (-(D : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlog (neg_nonpos.mpr hD0)
    change 1 + (Real.log x) ^ (-(D : ℝ)) ≤ 2
    linarith only [hh]
  have hNi (s : ιr) : 1 ≤ Ni s := one_le_pow₀ hΘ.le
  have hNipos (s : ιr) : 0 < Ni s := zero_lt_one.trans_le (hNi s)
  obtain ⟨n, hnlo, hnhi, hn⟩ := hactive
  obtain ⟨hcard30, hclass⟩ :=
    hcases x hxcase Θ hΘ hΘtwo orders t ht htten ν hν n hnlo hnhi hn
  let P : ℝ := ∏ s, Ni s
  have hPpos : 0 < P := Finset.prod_pos fun s _ => hNipos s
  have hslot (s : ιr) : ∀ m ∈ (β s).coeff.support,
      Ni s / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * Ni s :=
    (sourceT3_localized_slot_support_norm ((orders s.1).val + 1)
      (x ^ (9 / 100 : ℝ)) Θ (t s.1) (ν s.1) s.2 hΘ hΘtwo (ht s.1)).1
  let Wslot : ℝ := ∑ s : ιr, ∑ m ∈ (β s).coeff.support, ‖(β s).coeff m‖
  have hWslot : 0 ≤ Wslot :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun m _ => norm_nonneg _
  have hslotnorm (s : ιr) (m : ℕ) : ‖(β s).coeff m‖ ≤ Wslot := by
    have hlocal : ‖(β s).coeff m‖ ≤
        ∑ l ∈ (β s).coeff.support, ‖(β s).coeff l‖ := by
      simpa only [Finsupp.sum] using
        Finsupp.single_eval_le_sum (β s).coeff norm_zero norm_nonneg m
    exact hlocal.trans
      (Finset.single_le_sum
        (f := fun u : ιr => ∑ l ∈ (β u).coeff.support, ‖(β u).coeff l‖)
        (fun u _ => Finset.sum_nonneg fun l _ => norm_nonneg _) (Finset.mem_univ s))
  have huniv : (Finset.univ : Finset ιr).Nonempty :=
    ⟨⟨0, ⟨0, by omega⟩⟩, Finset.mem_univ _⟩
  have hsupport := (heathBrown_box_product_support_norm_bound
    Finset.univ huniv β Ni Wslot hWslot
      (fun s _ => hNi s) (fun s _ => hslot s) (fun s _ => hslotnorm s)).1
        n (Finsupp.mem_support_iff.mpr hn)
  change P / (2 : ℝ) ^ Fintype.card ιr ≤ (n : ℝ) ∧
    (n : ℝ) ≤ (2 : ℝ) ^ Fintype.card ιr * P at hsupport
  have hpow30 : (2 : ℝ) ^ Fintype.card ιr ≤ (2 : ℝ) ^ 30 :=
    pow_le_pow_right₀ one_le_two hcard30
  have hpowBase : (2 : ℝ) ^ Fintype.card ιr ≤ Cbase :=
    hpow30.trans (le_mul_of_one_le_left (pow_nonneg zero_le_two _)
      (by norm_num : (1 : ℝ) ≤ 3))
  have hPlower : x / Cbase ≤ P := by
    apply (div_le_iff₀ hCbasepos).2
    calc
      x ≤ (n : ℝ) := hnlo
      _ ≤ (2 : ℝ) ^ Fintype.card ιr * P := hsupport.2
      _ ≤ Cbase * P := mul_le_mul_of_nonneg_right hpowBase hPpos.le
      _ = P * Cbase := mul_comm _ _
  have hPupper : P ≤ Cbase * x := by
    calc
      P ≤ (n : ℝ) * (2 : ℝ) ^ Fintype.card ιr :=
        (div_le_iff₀ (pow_pos zero_lt_two _)).1 hsupport.1
      _ ≤ (3 * x) * (2 : ℝ) ^ 30 :=
        mul_le_mul hnhi hpow30 (pow_nonneg zero_le_two _) (by positivity)
      _ = Cbase * x := by dsimp only [Cbase]; ring
  have hPlower0 : x / C0 ≤ P :=
    (div_le_div_of_nonneg_left hxpos.le hCbasepos hCbaseC0).trans hPlower
  have hPupper0 : P ≤ C0 * x :=
    hPupper.trans (mul_le_mul_of_nonneg_right hCbaseC0 hxpos.le)
  have hslotUpper (s : ιr) : Ni s ≤ C0 * Real.sqrt x := by
    have hνc := Fintype.mem_piFinset.mp hν s.1
    dsimp only [minorantHBBoxes] at hνc
    have hboxUpper := (Finset.mem_filter.mp hνc).2.2
    have hslots : 2 * ((orders s.1).val + 1) ≤ 10 := by
      have hh := (orders s.1).isLt
      omega
    have hΘpow : Θ ^ (2 * ((orders s.1).val + 1)) ≤ (2 : ℝ) ^ 10 :=
      (pow_le_pow_left₀ (zero_lt_one.trans hΘ).le hΘtwo _).trans
        (pow_le_pow_right₀ one_le_two hslots)
    have hxpow : x ^ (a + τ / 10) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hxOne.le (by dsimp only [a]; linarith only [hτ, hτsmall])
    calc
      Ni s ≤ ∏ i : Fin (2 * ((orders s.1).val + 1)), Θ ^ ν s.1 i :=
        Multiset.mem_le_prod_of_one_le (s := Finset.univ.val)
          (fun i => one_le_pow₀ hΘ.le) (Finset.mem_univ s.2)
      _ ≤ x ^ (a + τ / 10) * Θ ^ (2 * ((orders s.1).val + 1)) := hboxUpper
      _ ≤ x ^ (1 / 2 : ℝ) * (2 : ℝ) ^ 10 :=
        mul_le_mul hxpow hΘpow (pow_nonneg (zero_lt_one.trans hΘ).le _)
          (Real.rpow_nonneg hxpos.le _)
      _ = (2 : ℝ) ^ 10 * Real.sqrt x := by rw [Real.sqrt_eq_rpow]; ring
      _ ≤ C0 * Real.sqrt x :=
        mul_le_mul_of_nonneg_right (by norm_num [C0, Cbase]) (Real.sqrt_nonneg x)
  let Err : ℝ :=
    ∑ q ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
        q ∣ (∏ p ∈ I, p) ∧
          Nonempty (DenseDivisibilityWitness
            ⟨max 1 (x ^ δ), by exact le_max_left (1 : ℝ) (x ^ δ)⟩ density q)),
      ‖fullDiscrepancy (∏ s, β s).coeff q a₀‖
  change Err ≤ (Kone + Kmid + Kthree) * x / (Real.log x) ^ A
  have hpromote (K : ℝ) (hK : K ≤ Kone + Kmid + Kthree)
      (h : Err ≤ K * x / (Real.log x) ^ A) :
      Err ≤ (Kone + Kmid + Kthree) * x / (Real.log x) ^ A :=
    h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK hxpos.le) (Real.rpow_nonneg hlogpos.le A))
  rcases hclass with honeCase | hmidCase | hthreeCase
  · obtain ⟨s, hs, hscale⟩ := honeCase
    have hsLower : x ^ γ₀ ≤ Ni s :=
      (Real.le_logb_iff_rpow_le hxOne (hNipos s)).mp hscale
    exact hpromote Kone (by linarith only [hKmid, hKthree])
      (hone x hxone t ht htten ν hPlower0 hPupper0 s hs hsLower (hslotUpper s) I hI a₀ ha)
  · obtain ⟨S, hSlo, hShi⟩ := hmidCase
    have hShi' : (∑ s ∈ S, Real.logb x (Ni s)) ≤ 1 - (a - τ) := by
      have ha : (59519 / 100000 : ℝ) + τ = 1 - (a - τ) := by
        dsimp only [a]
        ring
      exact hShi.trans_eq ha
    obtain ⟨S', T', hdisj, hunion, hSne, hTne, hSmall, hST⟩ :=
      hmiddleGeometry Ni x Cbase (a - τ) hNi hxOne hCbase
        (hlarge x hxlarge) hPlower S hSlo hShi'
    have hSmall' : x ^ (1 / 2 - σclass) / C0 < ∏ s ∈ S', Ni s := by
      have he : (1 / 2 : ℝ) - σclass = a - τ := by
        dsimp only [σclass]
        ring
      simpa only [he, C0] using hSmall
    exact hpromote Kmid (by linarith only [hKone, hKthree])
      (hmid x hxmid t ht htten ν hPlower0 hPupper0 S' T' hdisj hunion hSne hTne
        hSmall' hST I hI a₀ ha)
  · obtain ⟨s₁, s₂, s₃, h12, h13, h23, hμ₁, hμ₂, hμ₃,
      hsize₁, hsize₂, hsize₃, hpair12, hpair13, hpair23⟩ := hthreeCase
    have hpair (s u : ιr)
        (hh : 119 / 200 - τ ≤ Real.logb x (Ni s) + Real.logb x (Ni u)) :
        x ^ (1 / 2 + σIII) / C0 ≤ Ni s * Ni u := by
      have hraw : x ^ (119 / 200 - τ) ≤ Ni s * Ni u :=
        (Real.le_logb_iff_rpow_le hxOne (mul_pos (hNipos s) (hNipos u))).mp (by
          rw [Real.logb_mul (hNipos s).ne' (hNipos u).ne']
          exact hh)
      calc
        x ^ (1 / 2 + σIII) / C0 ≤ x ^ (1 / 2 + σIII) :=
          div_le_self (Real.rpow_nonneg hxpos.le _) hC0
        _ ≤ x ^ (119 / 200 - τ) :=
          Real.rpow_le_rpow_of_exponent_le hxOne.le (by linarith only [hσIIIhi])
        _ ≤ Ni s * Ni u := hraw
    have hupper (s : ιr) (hh : Real.logb x (Ni s) ≤ 81 / 200 + τ) :
        Ni s ≤ C0 * x ^ (1 / 2 - σIII) := by
      calc
        Ni s ≤ x ^ (81 / 200 + τ) :=
          (Real.logb_le_iff_le_rpow hxOne (hNipos s)).mp hh
        _ ≤ x ^ (1 / 2 - σIII) :=
          Real.rpow_le_rpow_of_exponent_le hxOne.le (by linarith only [hσIIIhi])
        _ ≤ C0 * x ^ (1 / 2 - σIII) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hxpos.le _) hC0
    exact hpromote Kthree (by linarith only [hKone, hKmid])
      (hthree x hxthree orders t ht htten ν hPlower0 hPupper0
        s₁ s₂ s₃ h12 h13 h23 hμ₁ hμ₂ hμ₃
        (hpair s₁ s₂ hpair12) (hpair s₁ s₃ hpair13) (hpair s₂ s₃ hpair23)
        (hupper s₁ hsize₁.2) (hupper s₂ hsize₂.2) (hupper s₃ hsize₃.2) I hI a₀ ha)

set_option maxRecDepth 8192 in
open Classical in
theorem sourceT3_selected_boxes_log_saving_of_deligne
    (τ : ℝ) (hτ : 0 < τ) (hτsmall : τ ≤ (1 / 10 ^ 10 : ℝ))
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (density : ℕ) (hdensity : 1 ≤ density)
    (D : ℕ) (hD : 1 ≤ D) (sieveOmega δ : ℝ)
    (hω : 0 < sieveOmega) (hωupper : sieveOmega < 1 / 12) (hδ : 0 < δ) :
    let a : ℝ := 40481 / 100000
    let ζ : ℝ := 1 - 1058 / 3125 - a
    let σclass : ℝ := 1 / 2 - a + τ
    let γ₀ : ℝ := 1058 / 3125 - τ
    ∀ σdist σIII : ℝ, σclass < σdist → σdist < 1 / 2 →
      1 / 18 + 28 / 9 * sieveOmega + 2 / 9 * δ < σIII →
      σIII < 19 / 200 - τ →
      1 / 4 + 7 * sieveOmega + 2 * δ < γ₀ →
      ((density = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σdist < 1 ∧
          68 * sieveOmega + 14 * δ < 1) ∨
        (density = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σdist < 1 ∧
          68 * sieveOmega + 14 * δ < 1) ∨
        (density = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
          48 * sieveOmega + 16 * δ + 4 * σdist < 1 ∧
          64 * sieveOmega + 20 * δ + 2 * σdist < 1)) →
      ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 < K ∧ Real.exp 1 ≤ X ∧
        ∀ x : ℝ, X ≤ x →
          let Θ : ℝ := 1 + (Real.log x) ^ (-(D : ℝ))
          ∀ t : Fin 3 → ℝ, (∀ c, 0 ≤ t c) → (∀ c, t c ≤ 10) →
          ∀ Awin Bwin : Fin 3 → ℝ,
            (∀ c, x ^ (ζ - τ / 10) ≤ Awin c) →
            (∀ c, Awin c ≤ Bwin c) →
            (∀ c, Bwin c ≤ x ^ (a + τ / 10)) →
          let E : (r : Fin 3 → Fin 5) →
              Finset ((c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℕ) := fun r =>
            (Fintype.piFinset (fun c : Fin 3 =>
              minorantHBBoxes ((r c).val + 1)
                (Awin c) (Bwin c) Θ)).filter (fun ν =>
              x * Θ ^ 30 ≤ (∏ s : Σ c : Fin 3, Fin (2 * ((r c).val + 1)),
                Θ ^ ν s.1 s.2) ∧
              (∏ s : Σ c : Fin 3, Fin (2 * ((r c).val + 1)), Θ ^ ν s.1 s.2) *
                Θ ^ 30 ≤ 2 * x)
          let β : (r : Fin 3 → Fin 5) →
              ((c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℕ) →
              (Σ c : Fin 3, Fin (2 * ((r c).val + 1))) → MonoidAlgebra ℂ ℕ :=
            fun r ν s => minorantHBLocalizedSlot ((r s.1).val + 1)
              (x ^ (9 / 100 : ℝ)) Θ (t s.1) (ν s.1) s.2
          let selected : ℕ →₀ ℂ :=
            ∑ r : Fin 3 → Fin 5,
              (∏ c : Fin 3,
                (((-1 : ℝ) ^ (r c).val *
                  ((5 : ℕ).choose ((r c).val + 1) : ℝ) : ℝ) : ℂ)) •
                ∑ ν ∈ E r, (∏ s, β r ν s).coeff
          ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
          ∀ a₀ : ℕ, Nat.Coprime a₀ (∏ p ∈ I, p) →
            (∑ q ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
                q ∣ (∏ p ∈ I, p) ∧
                  Nonempty (DenseDivisibilityWitness
                    ⟨max 1 (x ^ δ), by exact le_max_left (1 : ℝ) (x ^ δ)⟩ density q)),
              ‖fullDiscrepancy selected q a₀‖) ≤
                K * x / (Real.log x) ^ A := by
  intro a ζ σclass γ₀ σdist σIII hσσ hσdistHalf hσIIIlo hσIIIhi hgap hdist A hA
  let loss : ℕ := 30 * (D + 1)
  let Abox : ℝ := A + loss
  have hAbox : 0 < Abox := add_pos_of_pos_of_nonneg hA (Nat.cast_nonneg loss)
  have hcases (r : Fin 3 → Fin 5) :=
    sourceT3_coefficient_case_log_saving_of_deligne τ hτ hτsmall
      hDeligne density hdensity r D hD sieveOmega δ hω hωupper hδ
      σdist σIII hσσ hσdistHalf hσIIIlo hσIIIhi hgap hdist Abox hAbox
  choose Kr Xr hKr hXr hcase using hcases
  let ar : (Fin 3 → Fin 5) → ℂ := fun r =>
    ∏ c : Fin 3, (((-1 : ℝ) ^ (r c).val *
      ((5 : ℕ).choose ((r c).val + 1) : ℝ) : ℝ) : ℂ)
  have hKsumNonneg : 0 ≤ ∑ r : Fin 3 → Fin 5, ‖ar r‖ * Kr r :=
    Finset.sum_nonneg fun r _ => mul_nonneg (norm_nonneg _) (hKr r).le
  obtain ⟨Ssum, hSsumDef⟩ : ∃ S' : ℝ, S' = ∑ r : Fin 3 → Fin 5, ‖ar r‖ * Kr r :=
    ⟨_, rfl⟩
  have hSsumNonneg : 0 ≤ Ssum := by
    rw [hSsumDef]
    exact hKsumNonneg
  let Ksum : ℝ := 1 + Ssum
  have hKsum : 0 < Ksum := by
    dsimp only [Ksum]
    linarith only [hSsumNonneg]
  let Cgrid : ℝ := 125 * (8 : ℝ) ^ 30
  have hCgrid : 0 < Cgrid := by positivity
  let Xmax : ℝ := (Finset.univ : Finset (Fin 3 → Fin 5)).sup' Finset.univ_nonempty Xr
  have hXrmax (r : Fin 3 → Fin 5) : Xr r ≤ Xmax :=
    Finset.le_sup' Xr (Finset.mem_univ r)
  have hXmax : Real.exp 1 ≤ Xmax :=
    (hXr (fun _ => 0)).trans (hXrmax (fun _ => 0))
  refine ⟨Cgrid * Ksum, Xmax, mul_pos hCgrid hKsum, hXmax, ?_⟩
  intro x hx Θ t ht htten Awin Bwin hAwin hABwin hBwin E β selected I hI a₀ ha
  have hxexp : Real.exp 1 ≤ x := hXmax.trans hx
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxexp
  have hxone : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hxexp
  have hlog : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxexp
  have hlogpos : 0 < Real.log x := zero_lt_one.trans_le hlog
  have hΘ : 1 < Θ := lt_add_of_pos_right 1 (Real.rpow_pos_of_pos hlogpos _)
  have hΘtwo : Θ ≤ 2 := by
    have hs : (Real.log x) ^ (-(D : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlog (neg_nonpos.mpr (Nat.cast_nonneg D))
    change 1 + (Real.log x) ^ (-(D : ℝ)) ≤ 2
    linarith only [hs]
  have hleft : 1 ≤ x ^ (ζ - τ / 10) :=
    Real.one_le_rpow hxone (by dsimp only [ζ, a]; linarith only [hτ, hτsmall])
  have hwindowLeft (c : Fin 3) : 1 ≤ Awin c := hleft.trans (hAwin c)
  have hboxesMono (c : Fin 3) (j : ℕ) :
      minorantHBBoxes j (Awin c) (Bwin c) Θ ⊆
        minorantHBBoxes j (x ^ (ζ - τ / 10)) (x ^ (a + τ / 10)) Θ := by
    have hBpos : 0 < Bwin c := (zero_lt_one.trans_le (hwindowLeft c)).trans_le (hABwin c)
    have hceil : ⌈Real.log (Bwin c) / Real.log Θ⌉₊ ≤
        ⌈Real.log (x ^ (a + τ / 10)) / Real.log Θ⌉₊ :=
      Nat.ceil_mono (div_le_div_of_nonneg_right
        (Real.log_le_log hBpos (hBwin c)) (Real.log_pos hΘ).le)
    intro ν hν
    dsimp only [minorantHBBoxes] at hν ⊢
    obtain ⟨hνgrid, hνlower, hνupper⟩ := Finset.mem_filter.mp hν
    refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      exact Finset.mem_range.mpr
        ((Finset.mem_range.mp (Fintype.mem_piFinset.mp hνgrid i)).trans_le
          (Nat.add_le_add_right hceil 1))
    · exact (div_le_div_of_nonneg_right (hAwin c)
        (pow_nonneg (zero_lt_one.trans hΘ).le _)).trans hνlower
    · exact hνupper.trans (mul_le_mul_of_nonneg_right (hBwin c)
        (pow_nonneg (zero_lt_one.trans hΘ).le _))
  have hEwide (r : Fin 3 → Fin 5) : E r ⊆
      Fintype.piFinset (fun c : Fin 3 => minorantHBBoxes ((r c).val + 1)
        (x ^ (ζ - τ / 10)) (x ^ (a + τ / 10)) Θ) := by
    intro ν hν
    have hνbox := (Finset.mem_filter.mp hν).1
    exact Fintype.mem_piFinset.mpr fun c =>
      hboxesMono c ((r c).val + 1) (Fintype.mem_piFinset.mp hνbox c)
  let Q : Finset ℕ := (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
    q ∣ (∏ p ∈ I, p) ∧ Nonempty (DenseDivisibilityWitness
      ⟨max 1 (x ^ δ), by exact le_max_left (1 : ℝ) (x ^ δ)⟩ density q))
  have hbox (r : Fin 3 → Fin 5)
      (ν : (c : Fin 3) → Fin (2 * ((r c).val + 1)) → ℕ) (hν : ν ∈ E r) :
      (∑ q ∈ Q, ‖fullDiscrepancy (∏ s, β r ν s).coeff q a₀‖) ≤
        Kr r * x / (Real.log x) ^ Abox := by
    obtain ⟨hνbox, hradial⟩ := Finset.mem_filter.mp hν
    by_cases hzero : (∏ s, β r ν s).coeff = 0
    · simp only [hzero, fullDiscrepancy, progressionMass, reducedMass,
        Finsupp.support_zero, Finset.sum_empty, zero_div, sub_zero,
        norm_zero, Finset.sum_const_zero]
      exact div_nonneg (mul_nonneg (hKr r).le hxpos.le)
        (Real.rpow_nonneg hlogpos.le _)
    · obtain ⟨n, hn⟩ := Finsupp.support_nonempty_iff.mpr hzero
      have hs := minorantHB_three_radial_selected_support
        Awin Bwin t (x ^ (9 / 100 : ℝ)) Θ x hwindowLeft hABwin
        hΘ hΘtwo ht htten r ν hνbox hradial.1 hradial.2 n hn
      exact hcase r x ((hXrmax r).trans hx) t ht htten ν (hEwide r hν)
        ⟨n, hs.1, hs.2.trans (by linarith only [hxpos]),
          Finsupp.mem_support_iff.mp hn⟩ I hI a₀ ha
  let M : ℕ := ⌈Real.log (2 * x) / Real.log Θ⌉₊
  have hMmono :
      ⌈Real.log (x ^ (a + τ / 10)) / Real.log Θ⌉₊ ≤ M := by
    apply Nat.ceil_mono
    apply div_le_div_of_nonneg_right _ (Real.log_pos hΘ).le
    apply Real.log_le_log (Real.rpow_pos_of_pos hxpos _)
    exact (Real.rpow_le_rpow_of_exponent_le hxone
      (by dsimp only [a]; linarith only [hτ, hτsmall] : a + τ / 10 ≤ (1 : ℝ))).trans
        (by rw [Real.rpow_one]; linarith only [hxpos])
  have hgrid : (((M + 1 : ℕ) : ℝ) ^ 30) ≤
      (8 : ℝ) ^ 30 * (Real.log x) ^ loss := by
    have hg := heathBrown_geometric_grid_card_bound 30 D x hxexp
    simpa only [Fintype.card_piFinset, Finset.card_range, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.cast_pow, M, loss] using hg
  have hcard (r : Fin 3 → Fin 5) :
      ((E r).card : ℝ) ≤ Cgrid * (Real.log x) ^ loss := by
    have htotal := minorantHB_three_box_count
      (x ^ (ζ - τ / 10)) (x ^ (a + τ / 10)) Θ
    have hsingle :
        (Fintype.piFinset (fun c : Fin 3 =>
          minorantHBBoxes ((r c).val + 1)
            (x ^ (ζ - τ / 10)) (x ^ (a + τ / 10)) Θ)).card ≤
          125 * (⌈Real.log (x ^ (a + τ / 10)) / Real.log Θ⌉₊ + 1) ^ 30 :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)).trans htotal
    have hncard : (E r).card ≤ 125 * (M + 1) ^ 30 :=
      (Finset.card_le_card (hEwide r)).trans (hsingle.trans
        (Nat.mul_le_mul_left 125 (pow_le_pow_left₀ (Nat.zero_le _)
          (Nat.add_le_add_right hMmono 1) 30)))
    have hrcard : ((E r).card : ℝ) ≤ 125 * (((M + 1 : ℕ) : ℝ) ^ 30) := by
      exact_mod_cast hncard
    exact hrcard.trans (by
      calc
        125 * (((M + 1 : ℕ) : ℝ) ^ 30) ≤
            125 * ((8 : ℝ) ^ 30 * (Real.log x) ^ loss) :=
          mul_le_mul_of_nonneg_left hgrid (by norm_num)
        _ = Cgrid * (Real.log x) ^ loss := by dsimp only [Cgrid]; ring)
  have hcancel : (Real.log x) ^ loss / (Real.log x) ^ Abox =
      1 / (Real.log x) ^ A := by
    dsimp only [Abox]
    rw [Real.rpow_add hlogpos, Real.rpow_natCast]
    simpa only [one_mul] using mul_div_mul_right (1 : ℝ)
      ((Real.log x) ^ A) (pow_ne_zero loss hlogpos.ne')
  have hsumBoxes (r : Fin 3 → Fin 5) :
      (∑ ν ∈ E r, ∑ q ∈ Q, ‖fullDiscrepancy (∏ s, β r ν s).coeff q a₀‖) ≤
        Cgrid * Kr r * x / (Real.log x) ^ A := by
    calc
      _ ≤ ((E r).card : ℝ) * (Kr r * x / (Real.log x) ^ Abox) := by
        simpa only [nsmul_eq_mul] using
          Finset.sum_le_card_nsmul (E r)
            (fun ν => ∑ q ∈ Q, ‖fullDiscrepancy (∏ s, β r ν s).coeff q a₀‖)
            (Kr r * x / (Real.log x) ^ Abox) (hbox r)
      _ ≤ (Cgrid * (Real.log x) ^ loss) *
          (Kr r * x / (Real.log x) ^ Abox) :=
        mul_le_mul_of_nonneg_right (hcard r)
          (div_nonneg (mul_nonneg (hKr r).le hxpos.le) (Real.rpow_nonneg hlogpos.le _))
      _ = (Cgrid * Kr r * x) *
          ((Real.log x) ^ loss / (Real.log x) ^ Abox) := by ring
      _ = Cgrid * Kr r * x / (Real.log x) ^ A := by rw [hcancel]; ring
  let Ldisc : ℕ → (ℕ →₀ ℂ) →ₗ[ℂ] ℂ := fun q =>
    Finsupp.linearCombination ℂ (fun n : ℕ =>
      (if n % q = a₀ % q then (1 : ℂ) else 0) -
        (if Nat.Coprime n q then (1 : ℂ) else 0) / (q.totient : ℂ))
  have hLdisc (q : ℕ) (f : ℕ →₀ ℂ) : Ldisc q f = fullDiscrepancy f q a₀ := by
    simp only [Ldisc, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul,
      fullDiscrepancy, progressionMass, reducedMass, mul_sub, mul_div, mul_ite,
      mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_div]
  have hselected (q : ℕ) :
      fullDiscrepancy selected q a₀ =
        ∑ r : Fin 3 → Fin 5, ar r *
          ∑ ν ∈ E r, fullDiscrepancy (∏ s, β r ν s).coeff q a₀ := by
    rw [← hLdisc q selected]
    simp only [selected, map_sum, map_smul, smul_eq_mul]
    simp only [hLdisc, ar]
  have hnormsum :
      (∑ q ∈ Q, ‖fullDiscrepancy selected q a₀‖) ≤
        ∑ r : Fin 3 → Fin 5, ‖ar r‖ *
          ∑ ν ∈ E r, ∑ q ∈ Q, ‖fullDiscrepancy (∏ s, β r ν s).coeff q a₀‖ := by
    calc
      _ ≤ ∑ q ∈ Q, ∑ r : Fin 3 → Fin 5, ‖ar r‖ *
          ∑ ν ∈ E r, ‖fullDiscrepancy (∏ s, β r ν s).coeff q a₀‖ := by
        apply Finset.sum_le_sum
        intro q _
        rw [hselected]
        refine norm_sum_le_of_le _ fun r _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      _ = ∑ r : Fin 3 → Fin 5, ‖ar r‖ *
          ∑ ν ∈ E r, ∑ q ∈ Q, ‖fullDiscrepancy (∏ s, β r ν s).coeff q a₀‖ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        rw [← Finset.mul_sum, Finset.sum_comm]
  change (∑ q ∈ Q, ‖fullDiscrepancy selected q a₀‖) ≤
    (Cgrid * Ksum) * x / (Real.log x) ^ A
  calc
    _ ≤ ∑ r : Fin 3 → Fin 5, ‖ar r‖ *
        (Cgrid * Kr r * x / (Real.log x) ^ A) :=
      hnormsum.trans (Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (hsumBoxes r) (norm_nonneg _))
    _ = Cgrid * (∑ r : Fin 3 → Fin 5, ‖ar r‖ * Kr r) * x /
        (Real.log x) ^ A := by
      simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div,
        mul_div_assoc, mul_left_comm, mul_assoc]
    _ ≤ (Cgrid * Ksum) * x / (Real.log x) ^ A := by
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hlogpos.le _)
      apply mul_le_mul_of_nonneg_right _ hxpos.le
      apply mul_le_mul_of_nonneg_left _ hCgrid.le
      dsimp only [Ksum]
      rw [← hSsumDef]
      exact le_add_of_nonneg_left zero_le_one

end

open Classical in
theorem sourceT3_scalar_retreat
    (τ : ℝ) (hτ : 0 < τ) (hτsmall : τ ≤ (1 / 10 ^ 10 : ℝ))
    (density : ℕ) (sieveOmega δ : ℝ) (hω : 0 < sieveOmega) (hδ : 0 < δ) :
    let a : ℝ := 40481 / 100000
    let σclass : ℝ := 1 / 2 - a + τ
    let γ₀ : ℝ := 1058 / 3125 - τ
    (1 / 2 + 2 * sieveOmega < 59519 / 100000 - τ) →
    (1 / 4 + 7 * sieveOmega + 2 * δ < γ₀) →
    (1 / 18 + 28 / 9 * sieveOmega + 2 / 9 * δ < 19 / 200 - τ) →
    ((density = 1 ∧ 54 * sieveOmega + 15 * δ + 5 * σclass < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (density = 2 ∧ 56 * sieveOmega + 16 * δ + 4 * σclass < 1 ∧ 68 * sieveOmega + 14 * δ < 1) ∨
      (density = 3 ∧ 72 * sieveOmega + 24 * δ < 1 ∧
        48 * sieveOmega + 16 * δ + 4 * σclass < 1 ∧ 64 * sieveOmega + 20 * δ + 2 * σclass < 1)) →
    ∀ L0 : ℝ → ℝ, (∀ x, 0 < L0 x) →
      Tendsto (fun x : ℝ => Real.log (L0 x) / Real.log x) atTop (nhds 0) →
    ∃ ω' δ' σdist σIII : ℝ,
      sieveOmega < ω' ∧ δ < δ' ∧ 0 < ω' ∧ ω' < 1 / 12 ∧ 0 < δ' ∧
      σclass < σdist ∧ σdist < 1 / 2 ∧
      1 / 18 + 28 / 9 * ω' + 2 / 9 * δ' < σIII ∧ σIII < 19 / 200 - τ ∧
      1 / 2 + 2 * ω' < 59519 / 100000 - τ ∧
      1 / 4 + 7 * ω' + 2 * δ' < γ₀ ∧
      ((density = 1 ∧ 54 * ω' + 15 * δ' + 5 * σdist < 1 ∧ 68 * ω' + 14 * δ' < 1) ∨
        (density = 2 ∧ 56 * ω' + 16 * δ' + 4 * σdist < 1 ∧ 68 * ω' + 14 * δ' < 1) ∨
        (density = 3 ∧ 72 * ω' + 24 * δ' < 1 ∧
          48 * ω' + 16 * δ' + 4 * σdist < 1 ∧ 64 * ω' + 20 * δ' + 2 * σdist < 1)) ∧
      ∀ᶠ x : ℝ in atTop, Real.exp 1 ≤ x ∧
        x ^ (1 / 2 + 2 * sieveOmega) * L0 x ≤ x ^ (1 / 2 + 2 * ω') ∧
        ∀ Y : Set.Ici (1 : ℝ), (Y : ℝ) = x ^ δ → ∀ I : Finset ℕ,
          (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega) * L0 x⌋₊).filter (fun q =>
              q ∣ (∏ p ∈ I, p) ∧
                Nonempty (DenseDivisibilityWitness Y density q)) ⊆
            (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * ω')⌋₊).filter (fun q =>
              q ∣ (∏ p ∈ I, p) ∧
                Nonempty (DenseDivisibilityWitness
                  ⟨max 1 (x ^ δ'), by exact le_max_left (1 : ℝ) (x ^ δ')⟩ density q)) := by
  intro a σclass γ₀ hlevel hsmooth hthree hdist L0 hL0 hL0sub
  have hσhalf : σclass < 1 / 2 := by dsimp only [σclass, a]; linarith only [hτ, hτsmall]
  let Good : Set ℝ := {e |
    1 / 2 + 2 * (sieveOmega + e) < 59519 / 100000 - τ ∧
    1 / 4 + 7 * (sieveOmega + e) + 2 * (δ + e) < γ₀ ∧
    1 / 18 + 28 / 9 * (sieveOmega + e) + 2 / 9 * (δ + e) < 19 / 200 - τ ∧
    σclass + e < 1 / 2 ∧
    ((density = 1 ∧ 54 * (sieveOmega + e) + 15 * (δ + e) + 5 * (σclass + e) < 1 ∧
        68 * (sieveOmega + e) + 14 * (δ + e) < 1) ∨
      (density = 2 ∧ 56 * (sieveOmega + e) + 16 * (δ + e) + 4 * (σclass + e) < 1 ∧
        68 * (sieveOmega + e) + 14 * (δ + e) < 1) ∨
      (density = 3 ∧ 72 * (sieveOmega + e) + 24 * (δ + e) < 1 ∧
        48 * (sieveOmega + e) + 16 * (δ + e) + 4 * (σclass + e) < 1 ∧
        64 * (sieveOmega + e) + 20 * (δ + e) + 2 * (σclass + e) < 1))}
  have hI1open : IsOpen {e : ℝ |
      density = 1 ∧ 54 * (sieveOmega + e) + 15 * (δ + e) + 5 * (σclass + e) < 1 ∧
        68 * (sieveOmega + e) + 14 * (δ + e) < 1} :=
    isOpen_const.inter ((isOpen_lt
      (show Continuous (fun e : ℝ => 54 * (sieveOmega + e) + 15 * (δ + e) + 5 * (σclass + e))
        from by fun_prop) continuous_const).inter
      (isOpen_lt (show Continuous (fun e : ℝ => 68 * (sieveOmega + e) + 14 * (δ + e))
        from by fun_prop) continuous_const))
  have hI2open : IsOpen {e : ℝ |
      density = 2 ∧ 56 * (sieveOmega + e) + 16 * (δ + e) + 4 * (σclass + e) < 1 ∧
        68 * (sieveOmega + e) + 14 * (δ + e) < 1} :=
    isOpen_const.inter ((isOpen_lt
      (show Continuous (fun e : ℝ => 56 * (sieveOmega + e) + 16 * (δ + e) + 4 * (σclass + e))
        from by fun_prop) continuous_const).inter
      (isOpen_lt (show Continuous (fun e : ℝ => 68 * (sieveOmega + e) + 14 * (δ + e))
        from by fun_prop) continuous_const))
  have hI3open : IsOpen {e : ℝ |
      density = 3 ∧ 72 * (sieveOmega + e) + 24 * (δ + e) < 1 ∧
        48 * (sieveOmega + e) + 16 * (δ + e) + 4 * (σclass + e) < 1 ∧
        64 * (sieveOmega + e) + 20 * (δ + e) + 2 * (σclass + e) < 1} :=
    isOpen_const.inter ((isOpen_lt
      (show Continuous (fun e : ℝ => 72 * (sieveOmega + e) + 24 * (δ + e))
        from by fun_prop) continuous_const).inter
      ((isOpen_lt
        (show Continuous (fun e : ℝ => 48 * (sieveOmega + e) + 16 * (δ + e) + 4 * (σclass + e))
          from by fun_prop) continuous_const).inter
        (isOpen_lt
          (show Continuous (fun e : ℝ => 64 * (sieveOmega + e) + 20 * (δ + e) + 2 * (σclass + e))
            from by fun_prop) continuous_const)))
  have hopen : IsOpen Good :=
    (isOpen_lt (show Continuous (fun e : ℝ => 1 / 2 + 2 * (sieveOmega + e))
      from by fun_prop) continuous_const).inter
      ((isOpen_lt
        (show Continuous (fun e : ℝ => 1 / 4 + 7 * (sieveOmega + e) + 2 * (δ + e))
          from by fun_prop) continuous_const).inter
        ((isOpen_lt
          (show Continuous (fun e : ℝ => 1 / 18 + 28 / 9 * (sieveOmega + e) + 2 / 9 * (δ + e))
            from by fun_prop) continuous_const).inter
          ((isOpen_lt (show Continuous (fun e : ℝ => σclass + e)
            from by fun_prop) continuous_const).inter
            (hI1open.union (hI2open.union hI3open)))))
  have hzero : (0 : ℝ) ∈ Good := by
    simpa only [Good, add_zero, Set.mem_ofPred_eq] using
      And.intro hlevel (And.intro hsmooth (And.intro hthree (And.intro hσhalf hdist)))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  let e : ℝ := ε / 2
  have he : 0 < e := div_pos hε zero_lt_two
  have heBall : e ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos he]
    dsimp only [e]
    linarith only [hε]
  obtain ⟨hlevel', hsmooth', hthree', hσdistHalf, hdist'⟩ := hball heBall
  let ω' : ℝ := sieveOmega + e
  let δ' : ℝ := δ + e
  let σdist : ℝ := σclass + e
  let σlo : ℝ := 1 / 18 + 28 / 9 * ω' + 2 / 9 * δ'
  let σIII : ℝ := (σlo + (19 / 200 - τ)) / 2
  have hωretreat : sieveOmega < ω' := lt_add_of_pos_right _ he
  have hδretreat : δ < δ' := lt_add_of_pos_right _ he
  have hω' : 0 < ω' := hω.trans hωretreat
  have hδ' : 0 < δ' := hδ.trans hδretreat
  have hσretreat : σclass < σdist := lt_add_of_pos_right _ he
  have hωupper : ω' < 1 / 12 := by
    have hγhalf : γ₀ ≤ 1 / 2 := by dsimp only [γ₀]; linarith only [hτ, hτsmall]
    change 1 / 4 + 7 * ω' + 2 * δ' < γ₀ at hsmooth'
    linarith only [hsmooth', hδ', hγhalf]
  have hσIIIlo : σlo < σIII := by
    change σlo < 19 / 200 - τ at hthree'
    dsimp only [σIII]
    linarith only [hthree']
  have hσIIIhi : σIII < 19 / 200 - τ := by
    change σlo < 19 / 200 - τ at hthree'
    dsimp only [σIII]
    linarith only [hthree']
  refine ⟨ω', δ', σdist, σIII, hωretreat, hδretreat, hω', hωupper, hδ',
    hσretreat, hσdistHalf, hσIIIlo, hσIIIhi, hlevel', hsmooth', hdist', ?_⟩
  have hsmall := (tendsto_order.mp hL0sub).2 e he
  filter_upwards [hsmall, Filter.eventually_ge_atTop (Real.exp 1)] with x hxsmall hxexp
  have hxone : 1 < x :=
    (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hxexp
  have hxpos : 0 < x := zero_lt_one.trans hxone
  have hLbound : L0 x ≤ x ^ e := by
    apply (Real.log_le_log_iff (hL0 x) (Real.rpow_pos_of_pos hxpos e)).mp
    rw [Real.log_rpow hxpos]
    exact ((div_lt_iff₀ (Real.log_pos hxone)).mp hxsmall).le
  have hcutoff : x ^ (1 / 2 + 2 * sieveOmega) * L0 x ≤ x ^ (1 / 2 + 2 * ω') := by
    calc
      x ^ (1 / 2 + 2 * sieveOmega) * L0 x ≤ x ^ (1 / 2 + 2 * sieveOmega) * x ^ e :=
        mul_le_mul_of_nonneg_left hLbound (Real.rpow_nonneg hxpos.le _)
      _ = x ^ ((1 / 2 + 2 * sieveOmega) + e) := (Real.rpow_add hxpos _ _).symm
      _ ≤ x ^ (1 / 2 + 2 * ω') :=
        Real.rpow_le_rpow_of_exponent_le hxone.le (by dsimp only [ω']; linarith only [he])
  refine ⟨hxexp, hcutoff, ?_⟩
  intro Y hY I q hq
  obtain ⟨hqrange, hqdvd, hqdd⟩ := Finset.mem_filter.mp hq
  have hYscale : (Y : ℝ) ≤ max 1 (x ^ δ') := by
    rw [hY]
    exact (Real.rpow_le_rpow_of_exponent_le hxone.le hδretreat.le).trans (le_max_right _ _)
  refine Finset.mem_filter.mpr ⟨?_, hqdvd, ?_⟩
  · exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hqrange).1,
      (Finset.mem_Icc.mp hqrange).2.trans (Nat.floor_mono hcutoff)⟩
  · exact denseDivisibility_mono_scale hYscale hqdd

noncomputable def smallPrimeMobius (z : ℝ) : ArithmeticFunction ℝ := by
  classical
  exact ⟨fun d =>
    if ((max 1 (d.primeFactors.sup id) : ℕ) : ℝ) < z then
      (ArithmeticFunction.moebius d : ℝ) else 0, by simp⟩

noncomputable def harmanA0 (u v : ArithmeticFunction ℝ)
    (z M0 : ℝ) : ArithmeticFunction ℝ := by
  classical
  exact ⟨fun m =>
    if (m : ℝ) ≤ M0 then (u * v * smallPrimeMobius z) m else 0, by simp⟩

theorem roughWeight_eq_smallPrimeMobius_mul_zeta
    (z : ℝ) (hz : 1 < z) :
    roughWeight z = smallPrimeMobius z *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
  classical
  have hceil : 0 < Nat.ceil z := Nat.ceil_pos.mpr (lt_trans zero_lt_one hz)
  let P := primorial (Nat.ceil z - 1)
  have hP : P ≠ 0 := primorial_ne_zero _
  have hprime (p : ℕ) (hp : p.Prime) : p ∣ P ↔ (p : ℝ) < z := by
    rw [hp.dvd_primorial_iff, Nat.le_sub_one_iff_lt hceil, Nat.lt_ceil]
  have hcut (d : ℕ) :
      ((max 1 (d.primeFactors.sup id) : ℕ) : ℝ) < z ↔
        ∀ p ∈ d.primeFactors, (p : ℝ) < z := by
    rw [← Nat.lt_ceil, max_lt_iff, Finset.sup_lt_iff hceil]
    simp only [id_eq, Nat.lt_ceil, Nat.cast_one, hz, true_and]
  have hdivP (d : ℕ) (hd : Squarefree d) :
      d ∣ P ↔ ∀ p ∈ d.primeFactors, (p : ℝ) < z := by
    constructor
    · intro h p hp
      exact (hprime p (Nat.prime_of_mem_primeFactors hp)).mp
        ((Nat.dvd_of_mem_primeFactors hp).trans h)
    · intro h
      rw [← Nat.prod_primeFactors_of_squarefree hd]
      apply (Nat.prod_primeFactors_dvd_iff hP).mpr
      intro p hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        (hprime p (Nat.prime_of_mem_primeFactors hp)).mpr (h p hp), hP⟩
  have hpoint (d : ℕ) : smallPrimeMobius z d =
      if d ∣ P then (ArithmeticFunction.moebius d : ℝ) else 0 := by
    change (if ((max 1 (d.primeFactors.sup id) : ℕ) : ℝ) < z then
      (ArithmeticFunction.moebius d : ℝ) else 0) = _
    by_cases hd : Squarefree d
    · simp only [hcut, ← hdivP d hd]
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd]
  apply ArithmeticFunction.ext
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  have hgcd : n.gcd P = 1 ↔ ∀ p ∈ n.primeFactors, z ≤ (p : ℝ) := by
    constructor
    · intro h p hp
      by_contra! hpz
      have hpd : p ∣ n.gcd P := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp)
        ((hprime p (Nat.prime_of_mem_primeFactors hp)).mpr hpz)
      rw [h] at hpd
      exact (Nat.prime_of_mem_primeFactors hp).ne_one (Nat.dvd_one.mp hpd)
    · intro h
      apply Nat.coprime_iff_gcd_eq_one.mp
      apply Nat.coprime_of_dvd
      intro p hp hpn hpP
      exact not_lt_of_ge (h p (hp.mem_primeFactors hpn hn)) ((hprime p hp).mp hpP)
  have hset : n.divisors.filter (fun d => d ∣ P) = (n.gcd P).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff,
      ne_eq, hn, Nat.gcd_ne_zero_left hn, not_false_eq_true, and_true]
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  calc
    roughWeight z n = if n.gcd P = 1 then 1 else 0 := by
      simp only [roughWeight, ArithmeticFunction.coe_mk, ne_eq, hn, not_false_eq_true,
        true_and, hgcd]
    _ = ∑ d ∈ (n.gcd P).divisors, (ArithmeticFunction.moebius d : ℝ) := by
      symm
      simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
        ArithmeticFunction.intCoe_apply] using
        congrArg (fun f : ArithmeticFunction ℝ => f (n.gcd P))
          (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
    _ = ∑ d ∈ n.divisors, smallPrimeMobius z d := by
      simp_rw [hpoint]
      rw [← Finset.sum_filter, hset]

theorem existsUnique_first_crossing
    (r d0 : ℕ) (H z : ℝ)
    (hr : 0 < r) (hrH : (r : ℝ) < H)
    (hd0 : Squarefree d0)
    (hz : ((max 1 (d0.primeFactors.sup id) : ℕ) : ℝ) < z)
    (hcross : H ≤ ((r * d0 : ℕ) : ℝ)) :
    ∃! hd : ℕ × ℕ,
      hd.1 * hd.2 = d0 ∧
      1 < hd.1 ∧ 0 < hd.2 ∧
      ((max 1 (hd.1.primeFactors.sup id) : ℕ) : ℝ) < z ∧
      ((r * hd.1 : ℕ) : ℝ) / (hd.1.minFac : ℝ) < H ∧
      H ≤ ((r * hd.1 : ℕ) : ℝ) ∧
      ((r * hd.1 : ℕ) : ℝ) < H * z ∧
      max 1 (hd.2.primeFactors.sup id) < hd.1.minFac ∧
      Nat.Coprime hd.1 hd.2 ∧
      ArithmeticFunction.moebius d0 =
        ArithmeticFunction.moebius hd.1 * ArithmeticFunction.moebius hd.2 := by
  classical
  have hH : 0 < H := (Nat.cast_pos.mpr hr).trans hrH
  have hd01 : 1 < d0 := by
    by_contra! h
    have heq : d0 = 1 := Nat.le_antisymm h (Nat.one_le_iff_ne_zero.mpr hd0.ne_zero)
    exact not_le_of_gt hrH (by simpa [heq] using hcross)
  have hpfle {m p : ℕ} (hp : p ∈ m.primeFactors) :
      p ≤ max 1 (m.primeFactors.sup id) :=
    (Finset.le_sup (f := id) hp).trans (le_max_right _ _)
  have hratio (a : ℕ) :
      ((r * a : ℕ) : ℝ) / (a.minFac : ℝ) = ((r * (a / a.minFac) : ℕ) : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_div_charZero (Nat.minFac_dvd a), mul_div_assoc]
  have hquotpos (a : ℕ) (ha : 0 < a) : 0 < a / a.minFac :=
    Nat.div_pos (Nat.le_of_dvd ha (Nat.minFac_dvd a)) (Nat.minFac_pos a)
  have hdiv (a b c : ℕ) (hab : a * b = d0) (hc : c ∣ d0)
      (hgap : max 1 (b.primeFactors.sup id) < a.minFac)
      (hmin : a.minFac ≤ c.minFac) : c ∣ a := by
    have hasf : Squarefree a := hd0.squarefree_of_dvd ⟨b, hab.symm⟩
    have hbsf : Squarefree b := hd0.squarefree_of_dvd ⟨a, by simpa [mul_comm] using hab.symm⟩
    have hcsf : Squarefree c := hd0.squarefree_of_dvd hc
    rw [← Nat.prod_primeFactors_of_squarefree hcsf]
    apply (Nat.prod_primeFactors_dvd_iff hasf.ne_zero).mpr
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd0 : q ∣ d0 := (Nat.dvd_of_mem_primeFactors hq).trans hc
    have hqa : q ∣ a := by
      rcases hqp.dvd_or_dvd (hab ▸ hqd0) with hqa | hqb
      · exact hqa
      · exact (not_lt_of_ge
          (hmin.trans (Nat.minFac_le_of_dvd hqp.two_le (Nat.dvd_of_mem_primeFactors hq)))
          ((hpfle (hqp.mem_primeFactors hqb hbsf.ne_zero)).trans_lt hgap)).elim
    exact hqp.mem_primeFactors hqa hasf.ne_zero
  have hex : ∃ h : ℕ, ∃ d : ℕ, h * d = d0 ∧ 1 < h ∧
      max 1 (d.primeFactors.sup id) < h.minFac ∧ H ≤ ((r * h : ℕ) : ℝ) := by
    refine ⟨d0, 1, by simp, hd01, ?_, hcross⟩
    simpa using (Nat.minFac_prime hd01.ne').one_lt
  let h := Nat.find hex
  obtain ⟨d, hhd, hh, hgap, hcrossh⟩ := Nat.find_spec hex
  change h * d = d0 at hhd
  have hhsf : Squarefree h := hd0.squarefree_of_dvd ⟨d, hhd.symm⟩
  have hdsf : Squarefree d := hd0.squarefree_of_dvd ⟨h, by simpa [mul_comm] using hhd.symm⟩
  have hdpos : 0 < d := Nat.pos_of_ne_zero hdsf.ne_zero
  have hp : h.minFac.Prime := Nat.minFac_prime hh.ne'
  have hprod : h.minFac * (h / h.minFac) = h := Nat.mul_div_cancel' (Nat.minFac_dvd h)
  have hcop : Nat.Coprime h d := Nat.coprime_of_squarefree_mul (hhd ▸ hd0)
  have hcap : ((max 1 (h.primeFactors.sup id) : ℕ) : ℝ) < z := by
    apply lt_of_le_of_lt _ hz
    apply Nat.cast_le.mpr
    apply max_le (le_max_left _ _)
    apply Finset.sup_le
    intro p hpmem
    exact hpfle (Nat.primeFactors_mono ⟨d, hhd.symm⟩ hd0.ne_zero hpmem)
  have hprev : ((r * (h / h.minFac) : ℕ) : ℝ) < H := by
    by_contra! hc
    have ht : 1 < h / h.minFac := by
      have htpos := hquotpos h (lt_trans Nat.zero_lt_one hh)
      by_contra! ht
      have heq : h / h.minFac = 1 := by omega
      exact not_le_of_gt hrH (by simpa [heq] using hc)
    have hpt : h.minFac < (h / h.minFac).minFac := by
      have hq := Nat.minFac_prime ht.ne'
      have hqd : (h / h.minFac).minFac ∣ h :=
        (Nat.minFac_dvd _).trans ⟨h.minFac, by simpa [mul_comm] using hprod.symm⟩
      apply lt_of_le_of_ne (Nat.minFac_le_of_dvd hq.two_le hqd)
      intro heq
      have hpcop : Nat.Coprime h.minFac (h / h.minFac) :=
        Nat.coprime_of_squarefree_mul (by simpa only [hprod] using hhsf)
      apply hp.coprime_iff_not_dvd.mp hpcop
      exact (congrArg (fun p => p ∣ h / h.minFac) heq).mpr (Nat.minFac_dvd _)
    have hgapp : max 1 ((h.minFac * d).primeFactors.sup id) ≤ h.minFac := by
      apply max_le hp.one_le
      apply Finset.sup_le
      intro q hq
      have hqprime := Nat.prime_of_mem_primeFactors hq
      rcases hqprime.dvd_or_dvd (Nat.dvd_of_mem_primeFactors hq) with hqp | hqd
      · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hqprime hp).mp hqp)
      · exact (hpfle (hqprime.mem_primeFactors hqd hdsf.ne_zero)).trans hgap.le
    apply Nat.find_min hex (Nat.div_lt_self (lt_trans Nat.zero_lt_one hh) hp.one_lt)
    refine ⟨h.minFac * d, ?_, ht, hgapp.trans_lt hpt, hc⟩
    calc
      h / h.minFac * (h.minFac * d) = (h.minFac * (h / h.minFac)) * d := by ac_rfl
      _ = d0 := by rw [hprod, hhd]
  have hprev' : ((r * h : ℕ) : ℝ) / (h.minFac : ℝ) < H := by
    rwa [hratio]
  have hupper : ((r * h : ℕ) : ℝ) < H * z := by
    have hpz : (h.minFac : ℝ) < z :=
      lt_of_le_of_lt (Nat.cast_le.mpr (hpfle
        (hp.mem_primeFactors (Nat.minFac_dvd h) hhsf.ne_zero))) hcap
    exact ((div_lt_iff₀ (Nat.cast_pos.mpr hp.pos)).mp hprev').trans
      (mul_lt_mul_of_pos_left hpz hH)
  refine ⟨(h, d), ⟨hhd, hh, hdpos, hcap, hprev', hcrossh, hupper, hgap, hcop, ?_⟩, ?_⟩
  · rw [← hhd]
    exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  · rintro ⟨a, b⟩ ⟨hab, ha, _, _, haprev, hacross, _, hagap, _, _⟩
    have hmin : h.minFac = a.minFac := by
      rcases lt_trichotomy h.minFac a.minFac with hlt | heq | hgt
      · have hadiv : a ∣ h := hdiv h d a hhd ⟨b, hab.symm⟩ hgap hlt.le
        have hpcop : Nat.Coprime h.minFac a := hp.coprime_iff_not_dvd.mpr fun hpa ↦
          not_lt_of_ge (Nat.minFac_le_of_dvd hp.two_le hpa) hlt
        have hat : a ∣ h / h.minFac :=
          hpcop.symm.dvd_of_dvd_mul_left (by simpa only [hprod] using hadiv)
        have hle := Nat.mul_le_mul_left r (Nat.le_of_dvd
          (hquotpos h (lt_trans Nat.zero_lt_one hh)) hat)
        exact (not_lt_of_ge (hacross.trans (Nat.cast_le.mpr hle)) hprev).elim
      · exact heq
      · have hhdiv : h ∣ a := hdiv a b h hab ⟨d, hhd.symm⟩ hagap hgt.le
        have hpa := Nat.minFac_prime ha.ne'
        have hpcop : Nat.Coprime a.minFac h := hpa.coprime_iff_not_dvd.mpr fun hph ↦
          not_lt_of_ge (Nat.minFac_le_of_dvd hpa.two_le hph) hgt
        have hprodA : a.minFac * (a / a.minFac) = a :=
          Nat.mul_div_cancel' (Nat.minFac_dvd a)
        have hht : h ∣ a / a.minFac :=
          hpcop.symm.dvd_of_dvd_mul_left (by simpa only [hprodA] using hhdiv)
        have hle := Nat.mul_le_mul_left r (Nat.le_of_dvd
          (hquotpos a (lt_trans Nat.zero_lt_one ha)) hht)
        rw [hratio] at haprev
        exact (not_lt_of_ge (hcrossh.trans (Nat.cast_le.mpr hle)) haprev).elim
    have haeq : a = h := Nat.dvd_antisymm
      (hdiv h d a hhd ⟨b, hab.symm⟩ hgap hmin.le)
      (hdiv a b h hab ⟨d, hhd.symm⟩ hagap hmin.ge)
    subst a
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (lt_trans Nat.zero_lt_one hh)
      (hab.trans hhd.symm))

open Classical in
theorem restricted_harman_decomposition
    (u v : ArithmeticFunction ℝ) (H z M0 : ℝ)
    (hH : 0 < H) (hz : 1 < z)
    (hu : ∀ r, u r ≠ 0 → (r : ℝ) < H)
    (hv : ∀ s, v s ≠ 0 → (s : ℝ) < M0 / H)
    (n : ℕ) :
    (u * v * roughWeight z) n =
      (harmanA0 u v z M0 *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n +
      ∑ a ∈ n.divisorsAntidiagonal,
        ∑ b ∈ a.2.divisorsAntidiagonal,
          ∑ c ∈ b.2.divisorsAntidiagonal,
            ∑ e ∈ c.2.divisorsAntidiagonal,
              let r := a.1
              let s := b.1
              let h := c.1
              let d := e.1
              if 1 < h ∧
                  ((max 1 (h.primeFactors.sup id) : ℕ) : ℝ) < z ∧
                  ((r * h : ℕ) : ℝ) / (h.minFac : ℝ) < H ∧
                  H ≤ ((r * h : ℕ) : ℝ) ∧
                  max 1 (d.primeFactors.sup id) < h.minFac ∧
                  M0 < ((r * s * h * d : ℕ) : ℝ) then
                u r * v s * (ArithmeticFunction.moebius h : ℝ) *
                  (ArithmeticFunction.moebius d : ℝ)
              else 0 := by
  have hrotate (m : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
      (∑ a ∈ m.divisorsAntidiagonal, ∑ b ∈ a.1.divisorsAntidiagonal, f b.1 b.2 a.2) =
        ∑ a ∈ m.divisorsAntidiagonal, ∑ b ∈ a.2.divisorsAntidiagonal, f a.1 b.1 b.2 := by
    clear * - m f
    simp only [Finset.sum_sigma']
    apply Finset.sum_nbij' (fun ⟨⟨_, j⟩, ⟨k, l⟩⟩ ↦ ⟨(k, l * j), (l, j)⟩)
      (fun ⟨⟨i, _⟩, ⟨k, l⟩⟩ ↦ ⟨(i * k, l), (i, k)⟩) <;> aesop (add simp mul_assoc)
  have hpfle {m p : ℕ} (hp : p ∈ m.primeFactors) :
      p ≤ max 1 (m.primeFactors.sup id) :=
    (Finset.le_sup (f := id) hp).trans (le_max_right _ _)
  have haux (r m : ℕ) (a : ℕ × ℕ) (ha : a ∈ m.divisorsAntidiagonal)
      (hc : 1 < a.1 ∧ ((max 1 (a.1.primeFactors.sup id) : ℕ) : ℝ) < z ∧
        ((r * a.1 : ℕ) : ℝ) / (a.1.minFac : ℝ) < H ∧
        H ≤ ((r * a.1 : ℕ) : ℝ) ∧
        max 1 (a.2.primeFactors.sup id) < a.1.minFac) :
      ((max 1 (m.primeFactors.sup id) : ℕ) : ℝ) < z ∧
        Nat.Coprime a.1 a.2 ∧
        ArithmeticFunction.moebius m =
          ArithmeticFunction.moebius a.1 * ArithmeticFunction.moebius a.2 ∧
        ((r * a.1 : ℕ) : ℝ) < H * z := by
    obtain ⟨hab, _⟩ := Nat.mem_divisorsAntidiagonal.mp ha
    obtain ⟨ha0, hb0⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal ha
    obtain ⟨hh, hcap, hprev, _, hgap⟩ := hc
    have hp := Nat.minFac_prime hh.ne'
    have hpb := hpfle (hp.mem_primeFactors (Nat.minFac_dvd a.1) ha0)
    have hcop : Nat.Coprime a.1 a.2 := by
      apply Nat.coprime_of_dvd
      intro p hprime hpa hpd
      exact not_lt_of_ge (Nat.minFac_le_of_dvd hprime.two_le hpa)
        ((hpfle (hprime.mem_primeFactors hpd hb0)).trans_lt hgap)
    refine ⟨?_, hcop, ?_, ?_⟩
    · apply lt_of_le_of_lt _ hcap
      apply Nat.cast_le.mpr
      apply max_le (le_max_left _ _)
      apply Finset.sup_le
      intro p hpm
      have hprime := Nat.prime_of_mem_primeFactors hpm
      rcases hprime.dvd_or_dvd (hab ▸ Nat.dvd_of_mem_primeFactors hpm) with hpa | hpd
      · exact hpfle (hprime.mem_primeFactors hpa ha0)
      · exact ((hpfle (hprime.mem_primeFactors hpd hb0)).trans hgap.le).trans hpb
    · rw [← hab]
      exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    · exact ((div_lt_iff₀ (Nat.cast_pos.mpr hp.pos)).mp hprev).trans
        (mul_lt_mul_of_pos_left ((Nat.cast_le.mpr hpb).trans_lt hcap) hH)
  have hmu (r m : ℕ) (hr : 0 < r) (hrH : (r : ℝ) < H) (hm : m ≠ 0)
      (hcross : H ≤ ((r * m : ℕ) : ℝ)) :
      smallPrimeMobius z m = ∑ a ∈ m.divisorsAntidiagonal,
        if 1 < a.1 ∧ ((max 1 (a.1.primeFactors.sup id) : ℕ) : ℝ) < z ∧
            ((r * a.1 : ℕ) : ℝ) / (a.1.minFac : ℝ) < H ∧
            H ≤ ((r * a.1 : ℕ) : ℝ) ∧
            max 1 (a.2.primeFactors.sup id) < a.1.minFac then
          (ArithmeticFunction.moebius a.1 : ℝ) * (ArithmeticFunction.moebius a.2 : ℝ)
        else 0 := by
    by_cases hzero : smallPrimeMobius z m = 0
    · rw [hzero]
      symm
      apply Finset.sum_eq_zero
      intro a ha
      split_ifs with hc
      · obtain ⟨hcap, _, hμ, _⟩ := haux r m a ha hc
        have hval : smallPrimeMobius z m = (ArithmeticFunction.moebius m : ℝ) := by
          change (if ((max 1 (m.primeFactors.sup id) : ℕ) : ℝ) < z then
            (ArithmeticFunction.moebius m : ℝ) else 0) = _
          exact ite_eq_left hcap
        rw [← Int.cast_mul, ← hμ, ← hval, hzero]
      · rfl
    have hcap : ((max 1 (m.primeFactors.sup id) : ℕ) : ℝ) < z := by
      by_contra hc
      apply hzero
      change (if ((max 1 (m.primeFactors.sup id) : ℕ) : ℝ) < z then
        (ArithmeticFunction.moebius m : ℝ) else 0) = _
      exact ite_eq_right hc
    have hμ0 : ArithmeticFunction.moebius m ≠ 0 := by
      intro hμ
      exact hzero (by simp only [smallPrimeMobius, ArithmeticFunction.coe_mk,
        hμ, Int.cast_zero, ite_self])
    obtain ⟨⟨h, d⟩, ⟨hhd, hh, hdpos, hcapH, hprev, hcrossH, _, hgap, _, hμ⟩, huniq⟩ :=
      existsUnique_first_crossing r m H z hr hrH
        (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμ0) hcap hcross
    have hmem : (h, d) ∈ m.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨hhd, hm⟩
    have hcond : 1 < h ∧ ((max 1 (h.primeFactors.sup id) : ℕ) : ℝ) < z ∧
        ((r * h : ℕ) : ℝ) / (h.minFac : ℝ) < H ∧ H ≤ ((r * h : ℕ) : ℝ) ∧
        max 1 (d.primeFactors.sup id) < h.minFac :=
      ⟨hh, hcapH, hprev, hcrossH, hgap⟩
    rw [Finset.sum_eq_single (h, d)]
    · change (if ((max 1 (m.primeFactors.sup id) : ℕ) : ℝ) < z then
          (ArithmeticFunction.moebius m : ℝ) else 0) = _
      simp only [ite_eq_left hcap, ite_eq_left hcond, ← Int.cast_mul, ← hμ]
    · intro a ha hne
      split_ifs with hc
      · obtain ⟨_, hcop, hμa, hupper⟩ := haux r m a ha hc
        have heq : a = (h, d) := huniq a
          ⟨(Nat.mem_divisorsAntidiagonal.mp ha).1, hc.1,
            Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal ha),
            hc.2.1, hc.2.2.1, hc.2.2.2.1, hupper, hc.2.2.2.2, hcop, hμa⟩
        exact (hne heq).elim
      · rfl
    · exact fun hnot ↦ (hnot hmem).elim
  have hweight (r s m : ℕ) (hm : m ≠ 0) :
      (if M0 < ((r * s * m : ℕ) : ℝ) then u r * v s * smallPrimeMobius z m else 0) =
        ∑ a ∈ m.divisorsAntidiagonal,
          if 1 < a.1 ∧ ((max 1 (a.1.primeFactors.sup id) : ℕ) : ℝ) < z ∧
              ((r * a.1 : ℕ) : ℝ) / (a.1.minFac : ℝ) < H ∧
              H ≤ ((r * a.1 : ℕ) : ℝ) ∧
              max 1 (a.2.primeFactors.sup id) < a.1.minFac ∧
              M0 < ((r * s * a.1 * a.2 : ℕ) : ℝ) then
            u r * v s * (ArithmeticFunction.moebius a.1 : ℝ) *
              (ArithmeticFunction.moebius a.2 : ℝ)
          else 0 := by
    by_cases hur : u r = 0
    · simp [hur]
    by_cases hvs : v s = 0
    · simp [hvs]
    by_cases hlong : M0 < ((r * s * m : ℕ) : ℝ)
    · have hr : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ hur (by simp [hr0])
      have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
      have hsH : (s : ℝ) * H < M0 := (lt_div_iff₀ hH).mp (hv s hvs)
      have hcross : H ≤ ((r * m : ℕ) : ℝ) := by
        by_contra! hc
        have hle := mul_le_mul_of_nonneg_left hc.le hs
        have heq : (s : ℝ) * ((r * m : ℕ) : ℝ) = ((r * s * m : ℕ) : ℝ) := by
          push_cast
          ring
        rw [heq] at hle
        exact not_lt_of_ge (hle.trans hsH.le) hlong
      rw [ite_eq_left hlong, hmu r m hr (hu r hur) hm hcross, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      have heq := (Nat.mem_divisorsAntidiagonal.mp ha).1
      have hlong' : M0 < ((r * s * a.1 * a.2 : ℕ) : ℝ) := by
        simpa only [mul_assoc, heq] using hlong
      simp only [hlong', and_true]
      simp only [mul_ite, mul_zero, mul_assoc]
    · rw [ite_eq_right hlong]
      symm
      apply Finset.sum_eq_zero
      intro a ha
      have heq := (Nat.mem_divisorsAntidiagonal.mp ha).1
      have hlong' : ¬ M0 < ((r * s * a.1 * a.2 : ℕ) : ℝ) := by
        simpa only [mul_assoc, heq] using hlong
      simp only [hlong', and_false, ite_false]
  have htotal : (u * v * roughWeight z) n =
      ∑ a ∈ n.divisorsAntidiagonal, ∑ b ∈ a.2.divisorsAntidiagonal,
        ∑ c ∈ b.2.divisorsAntidiagonal, u a.1 * v b.1 * smallPrimeMobius z c.1 := by
    rw [roughWeight_eq_smallPrimeMobius_mul_zeta z hz]
    simp only [mul_assoc, ArithmeticFunction.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro c hc
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne
      (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hc), Nat.cast_one, mul_one]
  have hshort : (harmanA0 u v z M0 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n =
      ∑ a ∈ n.divisorsAntidiagonal, ∑ b ∈ a.2.divisorsAntidiagonal,
        ∑ c ∈ b.2.divisorsAntidiagonal,
          if ((a.1 * b.1 * c.1 : ℕ) : ℝ) ≤ M0 then
            u a.1 * v b.1 * smallPrimeMobius z c.1 else 0 := by
    rw [ArithmeticFunction.mul_apply]
    calc
      _ = ∑ a ∈ n.divisorsAntidiagonal, ∑ b ∈ a.1.divisorsAntidiagonal,
          ∑ c ∈ b.2.divisorsAntidiagonal,
            if ((b.1 * c.1 * c.2 : ℕ) : ℝ) ≤ M0 then
              u b.1 * v c.1 * smallPrimeMobius z c.2 else 0 := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne
          (Nat.right_ne_zero_of_mem_divisorsAntidiagonal ha), Nat.cast_one, mul_one]
        change (if (a.1 : ℝ) ≤ M0 then (u * v * smallPrimeMobius z) a.1 else 0) = _
        rw [mul_assoc, ArithmeticFunction.mul_apply]
        simp_rw [ArithmeticFunction.mul_apply, Finset.mul_sum, Finset.ite_sum_zero]
        apply Finset.sum_congr rfl
        intro b hb
        apply Finset.sum_congr rfl
        intro c hc
        simp only [mul_assoc, (Nat.mem_divisorsAntidiagonal.mp hc).1,
          (Nat.mem_divisorsAntidiagonal.mp hb).1]
      _ = _ := by
        rw [hrotate n (fun r t _ ↦ ∑ c ∈ t.divisorsAntidiagonal,
          if ((r * c.1 * c.2 : ℕ) : ℝ) ≤ M0 then u r * v c.1 * smallPrimeMobius z c.2 else 0)]
        apply Finset.sum_congr rfl
        intro a ha
        exact hrotate a.2 (fun s d _ ↦
          if ((a.1 * s * d : ℕ) : ℝ) ≤ M0 then u a.1 * v s * smallPrimeMobius z d else 0)
  have hlongsum (m r s : ℕ) :
      (∑ c ∈ m.divisorsAntidiagonal, ∑ e ∈ c.2.divisorsAntidiagonal,
        if 1 < c.1 ∧ ((max 1 (c.1.primeFactors.sup id) : ℕ) : ℝ) < z ∧
            ((r * c.1 : ℕ) : ℝ) / (c.1.minFac : ℝ) < H ∧
            H ≤ ((r * c.1 : ℕ) : ℝ) ∧
            max 1 (e.1.primeFactors.sup id) < c.1.minFac ∧
            M0 < ((r * s * c.1 * e.1 : ℕ) : ℝ) then
          u r * v s * (ArithmeticFunction.moebius c.1 : ℝ) *
            (ArithmeticFunction.moebius e.1 : ℝ) else 0) =
        ∑ c ∈ m.divisorsAntidiagonal,
          if M0 < ((r * s * c.1 : ℕ) : ℝ) then u r * v s * smallPrimeMobius z c.1 else 0 := by
    rw [← hrotate m (fun h d _ ↦
      if 1 < h ∧ ((max 1 (h.primeFactors.sup id) : ℕ) : ℝ) < z ∧
          ((r * h : ℕ) : ℝ) / (h.minFac : ℝ) < H ∧ H ≤ ((r * h : ℕ) : ℝ) ∧
          max 1 (d.primeFactors.sup id) < h.minFac ∧ M0 < ((r * s * h * d : ℕ) : ℝ) then
        u r * v s * (ArithmeticFunction.moebius h : ℝ) *
          (ArithmeticFunction.moebius d : ℝ) else 0)]
    apply Finset.sum_congr rfl
    intro c hc
    exact (hweight r s c.1 (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hc)).symm
  dsimp only
  rw [htotal, hshort]
  simp_rw [hlongsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  by_cases hle : ((a.1 * b.1 * c.1 : ℕ) : ℝ) ≤ M0
  · simp only [ite_eq_left hle, not_lt_of_ge hle, ite_false, add_zero]
  · simp only [ite_eq_right hle, lt_of_not_ge hle, ite_true, zero_add]

noncomputable def siftedPrimeTuples (x : ℝ) (j : Fin 6) :
    Finset (List ℕ) := by
  classical
  let a : ℝ := 40481 / 100000
  let b : ℝ := 59519 / 100000
  let c : ℝ := 1058 / 3125
  let xi : ℝ := 9519 / 50000
  let zeta : ℝ := 1 - c - a
  let alpha (p : ℕ) : ℝ := Real.logb x (p : ℝ)
  let box (k : ℕ) : Finset (Fin k → ℕ) :=
    Fintype.piFinset (fun _ => Nat.primesBelow (Nat.ceil (x ^ a)))
  exact match j.val with
    | 0 => {[]}
    | 1 => ((box 1).filter fun p =>
        xi ≤ alpha (p 0) ∧ alpha (p 0) < a).image List.ofFn
    | 2 => ((box 2).filter fun p =>
        xi ≤ alpha (p 1) ∧ alpha (p 1) < alpha (p 0) ∧
        alpha (p 0) < a ∧ alpha (p 0) + alpha (p 1) < a).image List.ofFn
    | 3 => ((box 2).filter fun p =>
        xi ≤ alpha (p 1) ∧ alpha (p 1) < alpha (p 0) ∧
        alpha (p 0) < a ∧ b < alpha (p 0) + alpha (p 1) ∧
        alpha (p 1) < zeta).image List.ofFn
    | 4 => ((box 3).filter fun p =>
        xi ≤ alpha (p 2) ∧ alpha (p 2) < alpha (p 1) ∧
        alpha (p 1) < alpha (p 0) ∧ alpha (p 0) < a ∧
        alpha (p 0) + alpha (p 1) < a ∧ alpha (p 2) < zeta).image List.ofFn
    | _ => ((box 3).filter fun p =>
        xi ≤ alpha (p 1) ∧ alpha (p 1) < alpha (p 0) ∧
        alpha (p 0) < a ∧ alpha (p 1) ≤ alpha (p 2) ∧
        alpha (p 1) + alpha (p 2) < a ∧ alpha (p 0) < zeta).image List.ofFn

def siftedPrimeGroups (j : Fin 6) (p : List ℕ) : ℕ × ℕ :=
  if j.val = 5 then
    ((p.drop 1).prod, (p.take 1).prod)
  else
    let k := if j.val = 4 then 2 else 1
    ((p.take k).prod, (p.drop k).prod)

noncomputable def siftedTheta (x : ℝ) (j : Fin 6)
    (w : List ℕ → ℝ) : ArithmeticFunction ℝ := by
  classical
  exact ⟨fun n =>
    ∑ p ∈ siftedPrimeTuples x j, ∑ d ∈ n.divisorsAntidiagonal,
      if d.1 = p.prod then
        w p * roughWeight (x ^ ((9519 : ℝ) / 50000)) d.2
      else 0, by simp⟩

private theorem mem_siftedPrimeTuples_case0
    (x : ℝ) (hx : 1 < x) (p : List ℕ) :
    let a : ℝ := 40481 / 100000
    let b : ℝ := 59519 / 100000
    let c : ℝ := 1058 / 3125
    let xi : ℝ := 9519 / 50000
    let zeta : ℝ := 1 - c - a
    let alpha (q : ℕ) : ℝ := Real.logb x (q : ℝ)
    p ∈ siftedPrimeTuples x (0 : Fin 6) ↔
      match (0 : Fin 6).val, p with
      | 0, [] => True
      | 1, [p1] =>
          p1.Prime ∧ xi ≤ alpha p1 ∧ alpha p1 < a
      | 2, [p1, p2] =>
          p1.Prime ∧ p2.Prime ∧ xi ≤ alpha p2 ∧ alpha p2 < alpha p1 ∧
          alpha p1 < a ∧ alpha p1 + alpha p2 < a
      | 3, [p1, p2] =>
          p1.Prime ∧ p2.Prime ∧ xi ≤ alpha p2 ∧ alpha p2 < alpha p1 ∧
          alpha p1 < a ∧ b < alpha p1 + alpha p2 ∧ alpha p2 < zeta
      | 4, [p1, p2, p3] =>
          p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
          xi ≤ alpha p3 ∧ alpha p3 < alpha p2 ∧ alpha p2 < alpha p1 ∧
          alpha p1 < a ∧ alpha p1 + alpha p2 < a ∧ alpha p3 < zeta
      | 5, [p2, p3, p4] =>
          p2.Prime ∧ p3.Prime ∧ p4.Prime ∧
          xi ≤ alpha p3 ∧ alpha p3 < alpha p2 ∧ alpha p2 < a ∧
          alpha p3 ≤ alpha p4 ∧ alpha p3 + alpha p4 < a ∧ alpha p2 < zeta
      | _, _ => False := by
  dsimp only
  have hbox (q : ℕ) :
      q ∈ Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000))) ↔
        q.Prime ∧ Real.logb x (q : ℝ) < (40481 : ℝ) / 100000 := by
    rw [Nat.mem_primesBelow, Nat.lt_ceil, and_comm]
    exact and_congr_right fun hq =>
      (Real.logb_lt_iff_lt_rpow hx (Nat.cast_pos.mpr hq.pos)).symm
  rcases p with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, ps⟩⟩⟩⟩ <;>
    simp [siftedPrimeTuples]
private theorem mem_siftedPrimeTuples_case1
    (x : ℝ) (hx : 1 < x) (p : List ℕ) :
    let a : ℝ := 40481 / 100000
    let b : ℝ := 59519 / 100000
    let c : ℝ := 1058 / 3125
    let xi : ℝ := 9519 / 50000
    let zeta : ℝ := 1 - c - a
    let alpha (q : ℕ) : ℝ := Real.logb x (q : ℝ)
    p ∈ siftedPrimeTuples x (1 : Fin 6) ↔
      match (1 : Fin 6).val, p with
      | 0, [] => True
      | 1, [p1] =>
          p1.Prime ∧ xi ≤ alpha p1 ∧ alpha p1 < a
      | 2, [p1, p2] =>
          p1.Prime ∧ p2.Prime ∧ xi ≤ alpha p2 ∧ alpha p2 < alpha p1 ∧
          alpha p1 < a ∧ alpha p1 + alpha p2 < a
      | 3, [p1, p2] =>
          p1.Prime ∧ p2.Prime ∧ xi ≤ alpha p2 ∧ alpha p2 < alpha p1 ∧
          alpha p1 < a ∧ b < alpha p1 + alpha p2 ∧ alpha p2 < zeta
      | 4, [p1, p2, p3] =>
          p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
          xi ≤ alpha p3 ∧ alpha p3 < alpha p2 ∧ alpha p2 < alpha p1 ∧
          alpha p1 < a ∧ alpha p1 + alpha p2 < a ∧ alpha p3 < zeta
      | 5, [p2, p3, p4] =>
          p2.Prime ∧ p3.Prime ∧ p4.Prime ∧
          xi ≤ alpha p3 ∧ alpha p3 < alpha p2 ∧ alpha p2 < a ∧
          alpha p3 ≤ alpha p4 ∧ alpha p3 + alpha p4 < a ∧ alpha p2 < zeta
      | _, _ => False := by
  dsimp only
  have hbox (q : ℕ) :
      q ∈ Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000))) ↔
        q.Prime ∧ Real.logb x (q : ℝ) < (40481 : ℝ) / 100000 := by
    rw [Nat.mem_primesBelow, Nat.lt_ceil, and_comm]
    exact and_congr_right fun hq =>
      (Real.logb_lt_iff_lt_rpow hx (Nat.cast_pos.mpr hq.pos)).symm
  rcases p with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, ps⟩⟩⟩⟩ <;>
    simp [siftedPrimeTuples, Finset.mem_image, Finset.mem_filter,
      Fintype.mem_piFinset, Fin.exists_fin_succ_pi,
      Fin.forall_fin_succ, hbox]
  grind
private theorem mem_siftedPrimeTuples_case2
    (x : ℝ) (hx : 1 < x) (p : List ℕ) :
    let a : ℝ := 40481 / 100000
    let b : ℝ := 59519 / 100000
    let c : ℝ := 1058 / 3125
    let xi : ℝ := 9519 / 50000
    let zeta : ℝ := 1 - c - a
    let alpha (q : ℕ) : ℝ := Real.logb x (q : ℝ)
    p ∈ siftedPrimeTuples x (2 : Fin 6) ↔
      match (2 : Fin 6).val, p with
      | 0, [] => True
      | 1, [p1] =>
          p1.Prime ∧ xi ≤ alpha p1 ∧ alpha p1 < a
      | 2, [p1, p2] =>
          p1.Prime ∧ p2.Prime ∧ xi ≤ alpha p2 ∧ alpha p2 < alpha p1 ∧
          alpha p1 < a ∧ alpha p1 + alpha p2 < a
      | 3, [p1, p2] =>
          p1.Prime ∧ p2.Prime ∧ xi ≤ alpha p2 ∧ alpha p2 < alpha p1 ∧
          alpha p1 < a ∧ b < alpha p1 + alpha p2 ∧ alpha p2 < zeta
      | 4, [p1, p2, p3] =>
          p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
          xi ≤ alpha p3 ∧ alpha p3 < alpha p2 ∧ alpha p2 < alpha p1 ∧
          alpha p1 < a ∧ alpha p1 + alpha p2 < a ∧ alpha p3 < zeta
      | 5, [p2, p3, p4] =>
          p2.Prime ∧ p3.Prime ∧ p4.Prime ∧
          xi ≤ alpha p3 ∧ alpha p3 < alpha p2 ∧ alpha p2 < a ∧
          alpha p3 ≤ alpha p4 ∧ alpha p3 + alpha p4 < a ∧ alpha p2 < zeta
      | _, _ => False := by
  dsimp only
  have hbox (q : ℕ) :
      q ∈ Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000))) ↔
        q.Prime ∧ Real.logb x (q : ℝ) < (40481 : ℝ) / 100000 := by
    rw [Nat.mem_primesBelow, Nat.lt_ceil, and_comm]
    exact and_congr_right fun hq =>
      (Real.logb_lt_iff_lt_rpow hx (Nat.cast_pos.mpr hq.pos)).symm
  rcases p with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, ps⟩⟩⟩⟩ <;>
    simp [siftedPrimeTuples, Finset.mem_image, Finset.mem_filter,
      Fintype.mem_piFinset, Fin.exists_fin_succ_pi,
      Fin.forall_fin_succ, hbox]
  grind
private theorem mem_siftedPrimeTuples_case3
    (x : ℝ) (hx : 1 < x) (p : List ℕ) :
    let a : ℝ := 40481 / 100000
    let b : ℝ := 59519 / 100000
    let c : ℝ := 1058 / 3125
    let xi : ℝ := 9519 / 50000
    let zeta : ℝ := 1 - c - a
    let alpha (q : ℕ) : ℝ := Real.logb x (q : ℝ)
    p ∈ siftedPrimeTuples x (3 : Fin 6) ↔
      match (3 : Fin 6).val, p with
      | 0, [] => True
      | 1, [p1] =>
          p1.Prime ∧ xi ≤ alpha p1 ∧ alpha p1 < a
      | 2, [p1, p2] =>
          p1.Prime ∧ p2.Prime ∧ xi ≤ alpha p2 ∧ alpha p2 < alpha p1 ∧
          alpha p1 < a ∧ alpha p1 + alpha p2 < a
      | 3, [p1, p2] =>
          p1.Prime ∧ p2.Prime ∧ xi ≤ alpha p2 ∧ alpha p2 < alpha p1 ∧
          alpha p1 < a ∧ b < alpha p1 + alpha p2 ∧ alpha p2 < zeta
      | 4, [p1, p2, p3] =>
          p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
          xi ≤ alpha p3 ∧ alpha p3 < alpha p2 ∧ alpha p2 < alpha p1 ∧
          alpha p1 < a ∧ alpha p1 + alpha p2 < a ∧ alpha p3 < zeta
      | 5, [p2, p3, p4] =>
          p2.Prime ∧ p3.Prime ∧ p4.Prime ∧
          xi ≤ alpha p3 ∧ alpha p3 < alpha p2 ∧ alpha p2 < a ∧
          alpha p3 ≤ alpha p4 ∧ alpha p3 + alpha p4 < a ∧ alpha p2 < zeta
      | _, _ => False := by
  dsimp only
  have hbox (q : ℕ) :
      q ∈ Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000))) ↔
        q.Prime ∧ Real.logb x (q : ℝ) < (40481 : ℝ) / 100000 := by
    rw [Nat.mem_primesBelow, Nat.lt_ceil, and_comm]
    exact and_congr_right fun hq =>
      (Real.logb_lt_iff_lt_rpow hx (Nat.cast_pos.mpr hq.pos)).symm
  rcases p with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, ps⟩⟩⟩⟩ <;>
    simp [siftedPrimeTuples, Finset.mem_image, Finset.mem_filter,
      Fintype.mem_piFinset, Fin.exists_fin_succ_pi,
      Fin.forall_fin_succ, hbox]
  grind
private theorem mem_siftedPrimeTuples_case4
    (x : ℝ) (hx : 1 < x) (p : List ℕ) :
    let a : ℝ := 40481 / 100000
    let b : ℝ := 59519 / 100000
    let c : ℝ := 1058 / 3125
    let xi : ℝ := 9519 / 50000
    let zeta : ℝ := 1 - c - a
    let alpha (q : ℕ) : ℝ := Real.logb x (q : ℝ)
    p ∈ siftedPrimeTuples x (4 : Fin 6) ↔
      match (4 : Fin 6).val, p with
      | 0, [] => True
      | 1, [p1] =>
          p1.Prime ∧ xi ≤ alpha p1 ∧ alpha p1 < a
      | 2, [p1, p2] =>
          p1.Prime ∧ p2.Prime ∧ xi ≤ alpha p2 ∧ alpha p2 < alpha p1 ∧
          alpha p1 < a ∧ alpha p1 + alpha p2 < a
      | 3, [p1, p2] =>
          p1.Prime ∧ p2.Prime ∧ xi ≤ alpha p2 ∧ alpha p2 < alpha p1 ∧
          alpha p1 < a ∧ b < alpha p1 + alpha p2 ∧ alpha p2 < zeta
      | 4, [p1, p2, p3] =>
          p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
          xi ≤ alpha p3 ∧ alpha p3 < alpha p2 ∧ alpha p2 < alpha p1 ∧
          alpha p1 < a ∧ alpha p1 + alpha p2 < a ∧ alpha p3 < zeta
      | 5, [p2, p3, p4] =>
          p2.Prime ∧ p3.Prime ∧ p4.Prime ∧
          xi ≤ alpha p3 ∧ alpha p3 < alpha p2 ∧ alpha p2 < a ∧
          alpha p3 ≤ alpha p4 ∧ alpha p3 + alpha p4 < a ∧ alpha p2 < zeta
      | _, _ => False := by
  dsimp only
  have hbox (q : ℕ) :
      q ∈ Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000))) ↔
        q.Prime ∧ Real.logb x (q : ℝ) < (40481 : ℝ) / 100000 := by
    rw [Nat.mem_primesBelow, Nat.lt_ceil, and_comm]
    exact and_congr_right fun hq =>
      (Real.logb_lt_iff_lt_rpow hx (Nat.cast_pos.mpr hq.pos)).symm
  rcases p with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, ps⟩⟩⟩⟩ <;>
    simp [siftedPrimeTuples, Finset.mem_image, Finset.mem_filter,
      Fintype.mem_piFinset, Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi,
      Fin.forall_fin_succ, hbox]
  grind
private theorem mem_siftedPrimeTuples_case5_len3
    (x : ℝ) (hx : 1 < x) (p1 p2 p3 : ℕ) :
    let a : ℝ := 40481 / 100000
    let b : ℝ := 59519 / 100000
    let c : ℝ := 1058 / 3125
    let xi : ℝ := 9519 / 50000
    let zeta : ℝ := 1 - c - a
    let alpha (q : ℕ) : ℝ := Real.logb x (q : ℝ)
    [p1, p2, p3] ∈ siftedPrimeTuples x (5 : Fin 6) ↔
      match (5 : Fin 6).val, [p1, p2, p3] with
      | 0, [] => True
      | 1, [p1] =>
          p1.Prime ∧ xi ≤ alpha p1 ∧ alpha p1 < a
      | 2, [p1, p2] =>
          p1.Prime ∧ p2.Prime ∧ xi ≤ alpha p2 ∧ alpha p2 < alpha p1 ∧
          alpha p1 < a ∧ alpha p1 + alpha p2 < a
      | 3, [p1, p2] =>
          p1.Prime ∧ p2.Prime ∧ xi ≤ alpha p2 ∧ alpha p2 < alpha p1 ∧
          alpha p1 < a ∧ b < alpha p1 + alpha p2 ∧ alpha p2 < zeta
      | 4, [p1, p2, p3] =>
          p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
          xi ≤ alpha p3 ∧ alpha p3 < alpha p2 ∧ alpha p2 < alpha p1 ∧
          alpha p1 < a ∧ alpha p1 + alpha p2 < a ∧ alpha p3 < zeta
      | 5, [p2, p3, p4] =>
          p2.Prime ∧ p3.Prime ∧ p4.Prime ∧
          xi ≤ alpha p3 ∧ alpha p3 < alpha p2 ∧ alpha p2 < a ∧
          alpha p3 ≤ alpha p4 ∧ alpha p3 + alpha p4 < a ∧ alpha p2 < zeta
      | _, _ => False := by
  dsimp only
  have hbox (q : ℕ) :
      q ∈ Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000))) ↔
        q.Prime ∧ Real.logb x (q : ℝ) < (40481 : ℝ) / 100000 := by
    rw [Nat.mem_primesBelow, Nat.lt_ceil, and_comm]
    exact and_congr_right fun hq =>
      (Real.logb_lt_iff_lt_rpow hx (Nat.cast_pos.mpr hq.pos)).symm
  suffices h :
      ((Nat.Prime p1 ∧ Real.logb x ↑p1 < 40481 / 100000) ∧
                (Nat.Prime p2 ∧ Real.logb x ↑p2 < 40481 / 100000) ∧ Nat.Prime p3 ∧
                  Real.logb x ↑p3 < 40481 / 100000) ∧
              9519 / 50000 ≤ Real.logb x ↑p2 ∧
                Real.logb x ↑p2 < Real.logb x ↑p1 ∧
                  Real.logb x ↑p1 < 40481 / 100000 ∧
                    Real.logb x ↑p2 ≤ Real.logb x ↑p3 ∧
                      Real.logb x ↑p2 + Real.logb x ↑p3 < 40481 / 100000 ∧
                        Real.logb x ↑p1 < 1 - 1058 / 3125 - 40481 / 100000
      ↔
        Nat.Prime p1 ∧
                Nat.Prime p2 ∧
                  Nat.Prime p3 ∧
                    9519 / 50000 ≤ Real.logb x ↑p2 ∧
                      Real.logb x ↑p2 < Real.logb x ↑p1 ∧
                        Real.logb x ↑p1 < 40481 / 100000 ∧
                          Real.logb x ↑p2 ≤ Real.logb x ↑p3 ∧
                            Real.logb x ↑p2 + Real.logb x ↑p3 < 40481 / 100000 ∧
                              Real.logb x ↑p1 < 1 - 1058 / 3125 - 40481 / 100000
    by
    simpa [siftedPrimeTuples, Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset,
      Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.forall_fin_succ, hbox] using h
  constructor
  · rintro ⟨⟨⟨hp1, _⟩, ⟨hp2, _⟩, hp3, _⟩, hxi, h21, htop, h23, hsum, hcap⟩
    exact ⟨hp1, hp2, hp3, hxi, h21, htop, h23, hsum, hcap⟩
  · rintro ⟨hp1, hp2, hp3, hxi, h21, htop, h23, hsum, hcap⟩
    refine ⟨⟨⟨hp1, htop⟩, ⟨hp2, h21.trans htop⟩, hp3, ?_⟩, hxi, h21, htop, h23, hsum, hcap⟩
    have hpos : 0 < Real.logb x (p2 : ℝ) := lt_of_lt_of_le (by norm_num) hxi
    linarith only [hpos, hsum]
private theorem mem_siftedPrimeTuples_case5
    (x : ℝ) (hx : 1 < x) (p : List ℕ) :
    let a : ℝ := 40481 / 100000
    let b : ℝ := 59519 / 100000
    let c : ℝ := 1058 / 3125
    let xi : ℝ := 9519 / 50000
    let zeta : ℝ := 1 - c - a
    let alpha (q : ℕ) : ℝ := Real.logb x (q : ℝ)
    p ∈ siftedPrimeTuples x (5 : Fin 6) ↔
      match (5 : Fin 6).val, p with
      | 0, [] => True
      | 1, [p1] =>
          p1.Prime ∧ xi ≤ alpha p1 ∧ alpha p1 < a
      | 2, [p1, p2] =>
          p1.Prime ∧ p2.Prime ∧ xi ≤ alpha p2 ∧ alpha p2 < alpha p1 ∧
          alpha p1 < a ∧ alpha p1 + alpha p2 < a
      | 3, [p1, p2] =>
          p1.Prime ∧ p2.Prime ∧ xi ≤ alpha p2 ∧ alpha p2 < alpha p1 ∧
          alpha p1 < a ∧ b < alpha p1 + alpha p2 ∧ alpha p2 < zeta
      | 4, [p1, p2, p3] =>
          p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
          xi ≤ alpha p3 ∧ alpha p3 < alpha p2 ∧ alpha p2 < alpha p1 ∧
          alpha p1 < a ∧ alpha p1 + alpha p2 < a ∧ alpha p3 < zeta
      | 5, [p2, p3, p4] =>
          p2.Prime ∧ p3.Prime ∧ p4.Prime ∧
          xi ≤ alpha p3 ∧ alpha p3 < alpha p2 ∧ alpha p2 < a ∧
          alpha p3 ≤ alpha p4 ∧ alpha p3 + alpha p4 < a ∧ alpha p2 < zeta
      | _, _ => False := by
  dsimp only
  have hbox (q : ℕ) :
      q ∈ Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000))) ↔
        q.Prime ∧ Real.logb x (q : ℝ) < (40481 : ℝ) / 100000 := by
    rw [Nat.mem_primesBelow, Nat.lt_ceil, and_comm]
    exact and_congr_right fun hq =>
      (Real.logb_lt_iff_lt_rpow hx (Nat.cast_pos.mpr hq.pos)).symm
  rcases p with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, ps⟩⟩⟩⟩
  · simp [siftedPrimeTuples, Finset.mem_image, Finset.mem_filter,
      Fintype.mem_piFinset,
      Fin.forall_fin_succ, hbox]
  · simp [siftedPrimeTuples, Finset.mem_image, Finset.mem_filter,
      Fintype.mem_piFinset,
      Fin.forall_fin_succ, hbox]
  · simp [siftedPrimeTuples, Finset.mem_image, Finset.mem_filter,
      Fintype.mem_piFinset,
      Fin.forall_fin_succ, hbox]
  · exact mem_siftedPrimeTuples_case5_len3 x hx p1 p2 p3
  · simp [siftedPrimeTuples, Finset.mem_image, Finset.mem_filter,
      Fintype.mem_piFinset,
      Fin.forall_fin_succ, hbox]

theorem mem_siftedPrimeTuples_iff
    (x : ℝ) (hx : 1 < x) (j : Fin 6) (p : List ℕ) :
    let a : ℝ := 40481 / 100000
    let b : ℝ := 59519 / 100000
    let c : ℝ := 1058 / 3125
    let xi : ℝ := 9519 / 50000
    let zeta : ℝ := 1 - c - a
    let alpha (q : ℕ) : ℝ := Real.logb x (q : ℝ)
    p ∈ siftedPrimeTuples x j ↔
      match j.val, p with
      | 0, [] => True
      | 1, [p1] =>
          p1.Prime ∧ xi ≤ alpha p1 ∧ alpha p1 < a
      | 2, [p1, p2] =>
          p1.Prime ∧ p2.Prime ∧ xi ≤ alpha p2 ∧ alpha p2 < alpha p1 ∧
          alpha p1 < a ∧ alpha p1 + alpha p2 < a
      | 3, [p1, p2] =>
          p1.Prime ∧ p2.Prime ∧ xi ≤ alpha p2 ∧ alpha p2 < alpha p1 ∧
          alpha p1 < a ∧ b < alpha p1 + alpha p2 ∧ alpha p2 < zeta
      | 4, [p1, p2, p3] =>
          p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
          xi ≤ alpha p3 ∧ alpha p3 < alpha p2 ∧ alpha p2 < alpha p1 ∧
          alpha p1 < a ∧ alpha p1 + alpha p2 < a ∧ alpha p3 < zeta
      | 5, [p2, p3, p4] =>
          p2.Prime ∧ p3.Prime ∧ p4.Prime ∧
          xi ≤ alpha p3 ∧ alpha p3 < alpha p2 ∧ alpha p2 < a ∧
          alpha p3 ≤ alpha p4 ∧ alpha p3 + alpha p4 < a ∧ alpha p2 < zeta
      | _, _ => False := by
  dsimp only
  fin_cases j
  · exact mem_siftedPrimeTuples_case0 x hx p
  · exact mem_siftedPrimeTuples_case1 x hx p
  · exact mem_siftedPrimeTuples_case2 x hx p
  · exact mem_siftedPrimeTuples_case3 x hx p
  · exact mem_siftedPrimeTuples_case4 x hx p
  · exact mem_siftedPrimeTuples_case5 x hx p

theorem siftedPrimeTuples_group_bounds
    (x : ℝ) (hx : 1 < x) (j : Fin 6) (p : List ℕ)
    (hp : p ∈ siftedPrimeTuples x j) :
    let g := siftedPrimeGroups j p
    0 < g.1 ∧ 0 < g.2 ∧ g.1 * g.2 = p.prod ∧
      (g.1 : ℝ) < x ^ ((40481 : ℝ) / 100000) ∧
      (g.2 : ℝ) <
        x ^ (1 - (1058 : ℝ) / 3125) / x ^ ((40481 : ℝ) / 100000) ∧
      ∀ q ∈ p, q.Prime ∧ x ^ ((9519 : ℝ) / 50000) ≤ (q : ℝ) := by
  have hlt (q : ℕ) (hq : 0 < q) {s : ℝ}
      (h : Real.logb x (q : ℝ) < s) : (q : ℝ) < x ^ s :=
    (Real.logb_lt_iff_lt_rpow hx (Nat.cast_pos.mpr hq)).mp h
  have hlo (q : ℕ) (hq : 0 < q)
      (h : (9519 : ℝ) / 50000 ≤ Real.logb x (q : ℝ)) :
      x ^ ((9519 : ℝ) / 50000) ≤ (q : ℝ) :=
    (Real.le_logb_iff_rpow_le hx (Nat.cast_pos.mpr hq)).mp h
  have hmul (q r : ℕ) (hq : 0 < q) (hr : 0 < r) {s : ℝ}
      (h : Real.logb x (q : ℝ) + Real.logb x (r : ℝ) < s) :
      (q : ℝ) * (r : ℝ) < x ^ s := by
    apply (Real.logb_lt_iff_lt_rpow hx (by positivity)).mp
    rwa [Real.logb_mul (by positivity) (by positivity)]
  have hmem := (mem_siftedPrimeTuples_iff x hx j p).mp hp
  dsimp only at hmem ⊢
  rw [← Real.rpow_sub (zero_lt_one.trans hx)]
  have ha : (1 : ℝ) < x ^ ((40481 : ℝ) / 100000) :=
    Real.one_lt_rpow hx (by norm_num)
  have hs : (1 : ℝ) < x ^ (1 - (1058 : ℝ) / 3125 - (40481 : ℝ) / 100000) :=
    Real.one_lt_rpow hx (by norm_num)
  fin_cases j <;>
    rcases p with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, ps⟩⟩⟩⟩ <;>
    simp only at hmem
  · simp [siftedPrimeGroups, ha, hs]
  · rcases hmem with ⟨hp1, hxi, htop⟩
    simp [siftedPrimeGroups, hs, hp1.pos, hp1, hlt p1 hp1.pos htop, hlo p1 hp1.pos hxi]
  · rcases hmem with ⟨hp1, hp2, hxi, h21, htop, hsum⟩
    have hR := hlt p1 hp1.pos htop
    have hS := hlt p2 hp2.pos
      (show Real.logb x (p2 : ℝ) <
        1 - (1058 : ℝ) / 3125 - (40481 : ℝ) / 100000 by linarith)
    have hL1 := hlo p1 hp1.pos (hxi.trans h21.le)
    have hL2 := hlo p2 hp2.pos hxi
    simp [siftedPrimeGroups, hp1.pos, hp2.pos, hp1, hp2, hR, hS, hL1, hL2]
  · rcases hmem with ⟨hp1, hp2, hxi, h21, htop, _, hcap⟩
    simp [siftedPrimeGroups, hp1.pos, hp2.pos, hp1, hp2,
      hlt p1 hp1.pos htop, hlt p2 hp2.pos hcap,
      hlo p1 hp1.pos (hxi.trans h21.le), hlo p2 hp2.pos hxi]
  · rcases hmem with ⟨hp1, hp2, hp3, hxi, h32, h21, _, hsum, hcap⟩
    have hR := hmul p1 p2 hp1.pos hp2.pos hsum
    have hS := hlt p3 hp3.pos hcap
    have hL1 := hlo p1 hp1.pos ((hxi.trans h32.le).trans h21.le)
    have hL2 := hlo p2 hp2.pos (hxi.trans h32.le)
    have hL3 := hlo p3 hp3.pos hxi
    simp [siftedPrimeGroups, hp1.pos, hp2.pos, hp3.pos, hp1, hp2, hp3,
      hR, hS, hL1, hL2, hL3, mul_assoc]
  · rcases hmem with ⟨hp1, hp2, hp3, hxi, h21, _, h23, hsum, hcap⟩
    have hR := hmul p2 p3 hp2.pos hp3.pos hsum
    have hS := hlt p1 hp1.pos hcap
    have hL1 := hlo p1 hp1.pos (hxi.trans h21.le)
    have hL2 := hlo p2 hp2.pos hxi
    have hL3 := hlo p3 hp3.pos (hxi.trans h23)
    simp [siftedPrimeGroups, hp1.pos, hp2.pos, hp3.pos, hp1, hp2, hp3,
      hR, hS, hL1, hL2, hL3, mul_comm]

open Classical in
theorem siftedTheta_restricted_harman_decomposition
    (x : ℝ) (hx : 1 < x) (j : Fin 6)
    (w : List ℕ → ℝ) (n : ℕ) :
    let H := x ^ ((40481 : ℝ) / 100000)
    let z := x ^ ((9519 : ℝ) / 50000)
    let M0 := x ^ (1 - (1058 : ℝ) / 3125)
    let U (p : List ℕ) : ArithmeticFunction ℝ :=
      ⟨fun r => if r = 0 then 0 else
        if r = (siftedPrimeGroups j p).1 then 1 else 0, by simp⟩
    let V (p : List ℕ) : ArithmeticFunction ℝ :=
      ⟨fun s => if s = 0 then 0 else
        if s = (siftedPrimeGroups j p).2 then 1 else 0, by simp⟩
    siftedTheta x j w n =
      ∑ p ∈ siftedPrimeTuples x j, w p *
        ((harmanA0 (U p) (V p) z M0 *
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n +
          ∑ a ∈ n.divisorsAntidiagonal,
            ∑ b ∈ a.2.divisorsAntidiagonal,
              ∑ c ∈ b.2.divisorsAntidiagonal,
                ∑ e ∈ c.2.divisorsAntidiagonal,
                  if 1 < c.1 ∧
                      ((max 1 (c.1.primeFactors.sup id) : ℕ) : ℝ) < z ∧
                      ((a.1 * c.1 : ℕ) : ℝ) / (c.1.minFac : ℝ) < H ∧
                      H ≤ ((a.1 * c.1 : ℕ) : ℝ) ∧
                      max 1 (e.1.primeFactors.sup id) < c.1.minFac ∧
                      M0 < ((a.1 * b.1 * c.1 * e.1 : ℕ) : ℝ) then
                    U p a.1 * V p b.1 * (ArithmeticFunction.moebius c.1 : ℝ) *
                      (ArithmeticFunction.moebius e.1 : ℝ)
                  else 0) := by
  intro H z M0 U V
  have hH : 0 < H := Real.rpow_pos_of_pos (zero_lt_one.trans hx) _
  have hz : 1 < z := Real.one_lt_rpow hx (by norm_num)
  have hdelta (d : ℕ) (hd : 0 < d) (m : ℕ) :
      (if m = 0 then (0 : ℝ) else if m = d then 1 else 0) =
        if m = d then 1 else 0 := by
    by_cases hm : m = 0 <;> simp [hm, hd.ne]
  change (∑ p ∈ siftedPrimeTuples x j, ∑ d ∈ n.divisorsAntidiagonal,
    if d.1 = p.prod then w p * roughWeight z d.2 else 0) = _
  apply Finset.sum_congr rfl
  intro p hp
  rcases siftedPrimeTuples_group_bounds x hx j p hp with
    ⟨hrpos, hspos, hprod, hrH, hsH, _⟩
  have hU (r : ℕ) : U p r = if r = (siftedPrimeGroups j p).1 then 1 else 0 :=
    hdelta _ hrpos r
  have hV (s : ℕ) : V p s = if s = (siftedPrimeGroups j p).2 then 1 else 0 :=
    hdelta _ hspos s
  have hprodpos : 0 < p.prod := hprod ▸ Nat.mul_pos hrpos hspos
  have hUV (m : ℕ) : (U p * V p) m = if m = p.prod then 1 else 0 := by
    rw [ArithmeticFunction.mul_apply]
    have hpoint (d : ℕ × ℕ) :
        U p d.1 * V p d.2 = if d = siftedPrimeGroups j p then 1 else 0 := by
      simp only [hU, hV, ite_mul, one_mul, zero_mul, Prod.ext_iff, ite_and]
    simp_rw [hpoint]
    rw [Finset.sum_ite_eq']
    by_cases hm : m = p.prod <;>
      simp [Nat.mem_divisorsAntidiagonal, hprod, hm, hprodpos.ne', eq_comm]
  have hu : ∀ r, U p r ≠ 0 → (r : ℝ) < H := by
    intro r hr
    simp only [hU, ite_ne_right_iff] at hr
    simpa only [hr] using hrH
  have hv : ∀ s, V p s ≠ 0 → (s : ℝ) < M0 / H := by
    intro s hs
    simp only [hV, ite_ne_right_iff] at hs
    simpa only [hs] using hsH
  rw [← restricted_harman_decomposition (U p) (V p) H z M0 hH hz hu hv n,
    ArithmeticFunction.mul_apply, Finset.mul_sum]
  simp only [hUV, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]

theorem family_one_upper_bound_of_weak_cuts
    (α : Fin 5 → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hlo : ∀ i, (9519 : ℝ) / 50000 ≤ α i)
    (hsum : (∑ i, α i) ≤ 1 + δ)
    (h10 : α 1 ≤ α 0) (h12 : α 1 ≤ α 2)
    (hpair : α 0 + α 2 ≤ (40481 : ℝ) / 100000)
    (htriple : (59519 : ℝ) / 100000 ≤ α 0 + α 1 + α 3)
    (h34 : α 3 ≤ α 4) :
    ∀ i, α i ≤ (40481 : ℝ) / 100000 - (9519 : ℝ) / 50000 + δ := by
  have h0 : α 0 ≤ (40481 : ℝ) / 100000 - (9519 : ℝ) / 50000 + δ := by
    linarith only [hpair, hlo 2, hδ]
  have h2 : α 2 ≤ (40481 : ℝ) / 100000 - (9519 : ℝ) / 50000 + δ := by
    linarith only [hpair, hlo 0, hδ]
  have h1sum : α 1 + α 1 ≤ α 0 + α 2 := add_le_add h10 h12
  have h1 : α 1 ≤ (40481 : ℝ) / 100000 - (9519 : ℝ) / 50000 + δ := by
    linarith only [h1sum, hpair, hδ]
  have h4 : α 4 ≤ (40481 : ℝ) / 100000 - (9519 : ℝ) / 50000 + δ := by
    simp only [Fin.sum_univ_five] at hsum
    linarith only [hsum, htriple, hlo 2]
  have h3 := h34.trans h4
  intro i
  fin_cases i <;> assumption

theorem family_one_upper_cuts_of_small_total
    (α : Fin 5 → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hδsmall : δ < (481 : ℝ) / 20000)
    (hlo : ∀ i, (9519 : ℝ) / 50000 ≤ α i)
    (hsum : (∑ i, α i) ≤ 1 + δ)
    (h10 : α 1 < α 0) (h12 : α 1 < α 2)
    (hpair : α 0 + α 2 < (40481 : ℝ) / 100000)
    (htriple : (59519 : ℝ) / 100000 < α 0 + α 1 + α 3)
    (h34 : α 3 ≤ α 4) :
    ∀ i, α i < 1 - 4 * ((9519 : ℝ) / 50000) := by
  intro i
  have hi := family_one_upper_bound_of_weak_cuts α δ hδ hlo hsum
    h10.le h12.le hpair.le htriple.le h34 i
  linarith only [hi, hδsmall]

theorem family_one_closed_upper_gap
    (α : Fin 5 → ℝ)
    (hlo : ∀ i, (9519 : ℝ) / 50000 ≤ α i)
    (hsum : (∑ i, α i) = 1)
    (h10 : α 1 ≤ α 0) (h12 : α 1 ≤ α 2)
    (hpair : α 0 + α 2 ≤ (40481 : ℝ) / 100000)
    (htriple : (59519 : ℝ) / 100000 ≤ α 0 + α 1 + α 3)
    (h34 : α 3 ≤ α 4) :
    ∀ i, α i ≤ (1 - 4 * ((9519 : ℝ) / 50000)) - (481 : ℝ) / 20000 := by
  intro i
  have hi := family_one_upper_bound_of_weak_cuts α 0 (le_refl 0) hlo
    (by simpa only [add_zero] using hsum.le) h10 h12 hpair htriple h34 i
  linarith only [hi]

theorem source_final_exponent_mem_compact_band
    (t : Fin 4 → ℝ) (γ δ : ℝ)
    (ht : ∀ i, (9519 : ℝ) / 50000 ≤ t i)
    (hmove0 : 0 ≤ γ - (1 - ∑ i, t i))
    (hmove : γ - (1 - ∑ i, t i) ≤ δ)
    (hδsmall : δ < (19 : ℝ) / 12500)
    (horder : t 3 ≤ 1 - ∑ i, t i) :
    (9519 : ℝ) / 50000 ≤ γ ∧ γ ≤ (6 : ℝ) / 25 := by
  have hbeta : 1 - ∑ i, t i ≤ 1 - 4 * ((9519 : ℝ) / 50000) := by
    rw [Fin.sum_univ_four]
    linarith only [ht 0, ht 1, ht 2, ht 3]
  constructor
  · linarith only [ht 3, horder, hmove0]
  · linarith only [hbeta, hmove, hδsmall]

theorem sum_Icc_inv_sq_le (N r : ℕ) (hr : 2 ≤ r) :
    (∑ m ∈ Finset.Icc r N, (1 : ℝ) / (m : ℝ) ^ 2) ≤
      1 / ((r - 1 : ℕ) : ℝ) := by
  by_cases hrN : r ≤ N
  · simpa only [← Finset.Icc_add_one_left_eq_Ioc,
      Nat.sub_add_cancel (by omega : 1 ≤ r), one_div] using
      (sum_Ioc_inv_sq_le_sub (α := ℝ) (k := r - 1) (n := N)
        (by omega) (by omega)).trans
        (sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg N)))
  · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hrN), Finset.sum_empty]
    positivity

theorem large_square_divisor_count_le (N r : ℕ) (hr : 2 ≤ r) :
    (((Finset.Icc 1 N).filter
      (fun n => ∃ m ∈ Finset.Icc r N, m ^ 2 ∣ n)).card : ℝ) ≤
      (N : ℝ) / ((r - 1 : ℕ) : ℝ) := by
  have hI : Finset.Icc 1 N = Finset.Ioc 0 N :=
    Finset.Icc_succ_left_eq_Ioc (0 : ℕ) N
  have hU : (Finset.Icc 1 N).filter
      (fun n => ∃ m ∈ Finset.Icc r N, m ^ 2 ∣ n) =
      (Finset.Icc r N).biUnion
        (fun m => (Finset.Icc 1 N).filter (fun n => m ^ 2 ∣ n)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_biUnion, ← exists_and_left, and_left_comm]
  have hcard : ((Finset.Icc 1 N).filter
      (fun n => ∃ m ∈ Finset.Icc r N, m ^ 2 ∣ n)).card ≤
      ∑ m ∈ Finset.Icc r N, N / (m ^ 2) := by
    rw [hU]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun m _ => ?_)
    exact (show ((Finset.Icc 1 N).filter (fun n => m ^ 2 ∣ n)).card =
        N / (m ^ 2) by rw [hI, Nat.Ioc_filter_dvd_card_eq_div]).le
  have hcast : (((Finset.Icc 1 N).filter
      (fun n => ∃ m ∈ Finset.Icc r N, m ^ 2 ∣ n)).card : ℝ) ≤
      ∑ m ∈ Finset.Icc r N, ((N / (m ^ 2) : ℕ) : ℝ) := by
    exact_mod_cast hcard
  calc
    _ ≤ ∑ m ∈ Finset.Icc r N, ((N / (m ^ 2) : ℕ) : ℝ) := hcast
    _ ≤ ∑ m ∈ Finset.Icc r N, (N : ℝ) / (m : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun m _ => ?_
      simpa only [Nat.cast_pow] using
        (Nat.cast_div_le (m := N) (n := m ^ 2) :
          ((N / (m ^ 2) : ℕ) : ℝ) ≤ (N : ℝ) / ((m ^ 2 : ℕ) : ℝ))
    _ = (N : ℝ) * (∑ m ∈ Finset.Icc r N, (1 : ℝ) / (m : ℝ) ^ 2) := by
      simp only [div_eq_mul_inv, Finset.mul_sum, one_mul]
    _ ≤ (N : ℝ) * (1 / ((r - 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le N r hr) (Nat.cast_nonneg N)
    _ = (N : ℝ) / ((r - 1 : ℕ) : ℝ) := by rw [mul_one_div]

theorem exceptional_rank_permutation_counts
    (E : Finset (Fin 5 × Fin 5))
    (hE : ∀ t ∈ E, t.1 < t.2) :
    ((Finset.univ : Finset (Equiv.Perm (Fin 5))).filter
      (fun σ => σ 3 < σ 2 ∧ σ 2 < σ 1 ∧ σ 1 < σ 0 ∧
        σ 3 ≤ σ 4 ∧ (σ 1, σ 0) ∈ E)).card =
        (if (3, 4) ∈ E then 2 else 0) +
          (if (2, 4) ∈ E then 1 else 0) +
          (if (2, 3) ∈ E then 1 else 0) ∧
    ((Finset.univ : Finset (Equiv.Perm (Fin 5))).filter
      (fun σ => σ 1 < σ 0 ∧ σ 1 < σ 2 ∧ σ 3 ≤ σ 4 ∧
        (min (σ 0) (σ 2), max (σ 0) (σ 2)) ∈ E)).card =
        2 * ∑ t ∈ E, t.1.val := by
  let P : Finset (Equiv.Perm (Fin 5)) := permsOfFinset (Finset.univ : Finset (Fin 5))
  let A := P.filter
    (fun σ => σ 3 < σ 2 ∧ σ 2 < σ 1 ∧ σ 1 < σ 0 ∧ σ 3 ≤ σ 4)
  let B := P.filter (fun σ => σ 1 < σ 0 ∧ σ 1 < σ 2 ∧ σ 3 ≤ σ 4)
  have hP : P = (Finset.univ : Finset (Equiv.Perm (Fin 5))) := by
    ext σ
    simp [P, mem_perms_of_finset_iff]
  have hfibers : ∀ t : Fin 5 × Fin 5,
      (A.filter (fun σ => (σ 1, σ 0) = t)).card =
        (if t = (3, 4) then 2 else 0) +
          (if t = (2, 4) then 1 else 0) +
          (if t = (2, 3) then 1 else 0) ∧
      (B.filter (fun σ => (min (σ 0) (σ 2), max (σ 0) (σ 2)) = t)).card =
        if t.1 < t.2 then 2 * t.1.val else 0 := by
    decide
  constructor
  · calc
      _ = (A.filter (fun σ => (σ 1, σ 0) ∈ E)).card := by
        simp only [A, Finset.filter_filter, hP, and_assoc]
      _ = ∑ t ∈ E, (A.filter (fun σ => (σ 1, σ 0) = t)).card :=
        (Finset.sum_card_fiberwise_eq_card_filter A E (fun σ => (σ 1, σ 0))).symm
      _ = ∑ t ∈ E, ((if t = (3, 4) then 2 else 0) +
          (if t = (2, 4) then 1 else 0) +
          (if t = (2, 3) then 1 else 0)) :=
        Finset.sum_congr rfl fun t _ => (hfibers t).1
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_ite_eq']
  · calc
      _ = (B.filter
          (fun σ => (min (σ 0) (σ 2), max (σ 0) (σ 2)) ∈ E)).card := by
        simp only [B, Finset.filter_filter, hP, and_assoc]
      _ = ∑ t ∈ E,
          (B.filter (fun σ => (min (σ 0) (σ 2), max (σ 0) (σ 2)) = t)).card :=
        (Finset.sum_card_fiberwise_eq_card_filter B E
          (fun σ => (min (σ 0) (σ 2), max (σ 0) (σ 2)))).symm
      _ = ∑ t ∈ E, 2 * t.1.val := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [(hfibers t).2, ite_eq_left (hE t ht)]
      _ = _ := by rw [Finset.mul_sum]

theorem exceptional_rank_lower_set_bound
    (E : Finset (Fin 5 × Fin 5))
    (hE : ∀ t ∈ E, t.1 < t.2)
    (hlower : ∀ t ∈ E, ∀ r s : Fin 5,
      r < s → r ≤ t.1 → s ≤ t.2 → (r, s) ∈ E) :
    5 * ((if (3, 4) ∈ E then 2 else 0) +
      (if (2, 4) ∈ E then 1 else 0) +
      (if (2, 3) ∈ E then 1 else 0) +
      2 * ∑ t ∈ E, t.1.val) ≤ 12 * E.card := by
  let T : Finset (Fin 5 × Fin 5) := Finset.univ.filter (fun t => t.1 < t.2)
  have hET : E ⊆ T := by
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, hE t ht⟩
  have hsum (S : Finset (Fin 5 × Fin 5)) (hES : E ⊆ S) :
      (∑ t ∈ E, t.1.val) ≤ ∑ t ∈ S, t.1.val :=
    Finset.sum_le_sum_of_subset hES
  have hdown (r s : Fin 5) (hrs : (r, s) ∈ E) :
      (T.filter (fun t => t.1 ≤ r ∧ t.2 ≤ s)).card ≤ E.card := by
    apply Finset.card_le_card
    intro t ht
    obtain ⟨htT, htr, hts⟩ := Finset.mem_filter.mp ht
    exact hlower (r, s) hrs t.1 t.2 (Finset.mem_filter.mp htT).2 htr hts
  by_cases h45 : (3, 4) ∈ E
  · have h35 : (2, 4) ∈ E := hlower (3, 4) h45 2 4 (by decide) (by decide) (by decide)
    have h34 : (2, 3) ∈ E := hlower (3, 4) h45 2 3 (by decide) (by decide) (by decide)
    have hcard : 10 ≤ E.card := by
      have hc := hdown 3 4 h45
      have he : (T.filter (fun t => t.1 ≤ 3 ∧ t.2 ≤ 4)).card = 10 := by decide
      simpa only [he] using hc
    have hsum10 : (∑ t ∈ E, t.1.val) ≤ 10 := by
      have hs := hsum T hET
      have he : (∑ t ∈ T, t.1.val) = 10 := by decide
      simpa only [he] using hs
    simp only [h45, h35, h34, ite_true]
    omega
  · have hET45 : E ⊆ T.erase (3, 4) := Finset.subset_erase.mpr ⟨hET, h45⟩
    by_cases h35 : (2, 4) ∈ E
    · have h34 : (2, 3) ∈ E :=
        hlower (2, 4) h35 2 3 (by decide) (by decide) (by decide)
      have hcard : 9 ≤ E.card := by
        have hc := hdown 2 4 h35
        have he : (T.filter (fun t => t.1 ≤ 2 ∧ t.2 ≤ 4)).card = 9 := by decide
        simpa only [he] using hc
      have hsum7 : (∑ t ∈ E, t.1.val) ≤ 7 := by
        have hs := hsum (T.erase (3, 4)) hET45
        have he : (∑ t ∈ T.erase (3, 4), t.1.val) = 7 := by decide
        simpa only [he] using hs
      simp only [h45, h35, h34, ite_false, ite_true]
      omega
    · have hET35 : E ⊆ (T.erase (3, 4)).erase (2, 4) :=
        Finset.subset_erase.mpr ⟨hET45, h35⟩
      by_cases h34 : (2, 3) ∈ E
      · have hcard : 6 ≤ E.card := by
          have hc := hdown 2 3 h34
          have he : (T.filter (fun t => t.1 ≤ 2 ∧ t.2 ≤ 3)).card = 6 := by decide
          simpa only [he] using hc
        have hsum5 : (∑ t ∈ E, t.1.val) ≤ 5 := by
          have hs := hsum ((T.erase (3, 4)).erase (2, 4)) hET35
          have he : (∑ t ∈ (T.erase (3, 4)).erase (2, 4), t.1.val) = 5 := by decide
          simpa only [he] using hs
        simp only [h45, h35, h34, ite_false, ite_true]
        omega
      · have hsmall : ∀ t : Fin 5 × Fin 5,
            t.1 < t.2 → t ≠ (3, 4) → t ≠ (2, 4) → t ≠ (2, 3) → t.1.val ≤ 1 := by
          decide
        have hsum1 : (∑ t ∈ E, t.1.val) ≤ E.card := by
          simpa using Finset.sum_le_card_nsmul E (fun t => t.1.val) 1
            (fun t ht => hsmall t (hE t ht) (fun h => h45 (h ▸ ht))
              (fun h => h35 (h ▸ ht)) (fun h => h34 (h ▸ ht)))
        simp only [h45, h35, h34, ite_false]
        omega

open Set

theorem integral_positivePart_pow (n : ℕ) (hn : 0 < n) (x : ℝ) :
    (∫ t in (0 : ℝ)..1, (max (x - t) 0) ^ n) =
      ((max x 0) ^ (n + 1) - (max (x - 1) 0) ^ (n + 1)) /
        ((n + 1 : ℕ) : ℝ) := by
  have hc : Continuous (fun y : ℝ => (max y 0) ^ n) :=
    (continuous_id.max continuous_const).pow n
  have hzero (y : ℝ) :
      (∫ t in (0 : ℝ)..y, (max t 0) ^ n) =
        (max y 0) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
    by_cases hy : 0 ≤ y
    · have heq : (∫ t in (0 : ℝ)..y, (max t 0) ^ n) =
          ∫ t in (0 : ℝ)..y, t ^ n := by
        apply intervalIntegral.integral_congr_Ioo_of_le hy
        intro t ht
        exact congrArg (fun z : ℝ => z ^ n) (max_eq_left ht.1.le)
      rw [heq, integral_pow]
      simp [max_eq_left hy]
    · have hy0 : y ≤ 0 := (lt_of_not_ge hy).le
      have heq : (∫ t in y..(0 : ℝ), (max t 0) ^ n) = 0 := by
        calc
          _ = ∫ _ in y..(0 : ℝ), (0 : ℝ) := by
            apply intervalIntegral.integral_congr_Ioo_of_le hy0
            intro t ht
            simp [max_eq_right ht.2.le, zero_pow (Nat.ne_of_gt hn)]
          _ = 0 := by simp
      rw [intervalIntegral.integral_symm y 0, heq]
      simp [max_eq_right hy0]
  have hinter (a b : ℝ) :
      (∫ t in a..b, (max t 0) ^ n) =
        ((max b 0) ^ (n + 1) - (max a 0) ^ (n + 1)) /
          ((n + 1 : ℕ) : ℝ) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a b)
    rw [hzero a, hzero b] at hadd
    rw [sub_div]
    linarith
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => (max t 0) ^ n) x]
  simpa using hinter (x - 1) x

theorem integral_iterate_fwdDiff (n : ℕ) (f : ℝ → ℝ)
    (hf : Continuous f) (x : ℝ) :
    (∫ t in (0 : ℝ)..1, ((fwdDiff (1 : ℝ))^[n] f) (x - t)) =
      ((fwdDiff (1 : ℝ))^[n] (fun y => ∫ t in (0 : ℝ)..1, f (y - t))) x := by
  simp_rw [fwdDiff_iter_eq_sum_shift, zsmul_eq_mul, nsmul_eq_mul, mul_one]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    exact congrArg f (by ring)
  · intro k _
    exact (continuous_const.mul
      (hf.comp ((continuous_const.sub continuous_id).add continuous_const))).intervalIntegrable _ _

theorem unitCubeCDF_succ (m : ℕ) (x : ℝ) :
    (Measure.pi (fun _ : Fin (m + 1) =>
      volume.restrict (Ico (0 : ℝ) 1))).real
        {u : Fin (m + 1) → ℝ | (∑ i, u i) < x} =
      ∫ t in (0 : ℝ)..1,
        (Measure.pi (fun _ : Fin m =>
          volume.restrict (Ico (0 : ℝ) 1))).real
            {u : Fin m → ℝ | (∑ i, u i) < x - t} := by
  classical
  let μ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := by
    constructor
    simp [μ, Real.volume_Ico]
  let CDF (n : ℕ) (y : ℝ) :=
    (Measure.pi (fun _ : Fin n => μ)).real {u : Fin n → ℝ | (∑ i, u i) < y}
  have hs (n : ℕ) (y : ℝ) :
      MeasurableSet {u : Fin n → ℝ | (∑ i, u i) < y} :=
    measurableSet_lt
      (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)) measurable_const
  have hCDF (n : ℕ) (y : ℝ) :
      CDF n y = ∫ u, ({u : Fin n → ℝ | (∑ i, u i) < y}).indicator
        (fun _ => (1 : ℝ)) u ∂Measure.pi (fun _ : Fin n => μ) := by
    simpa only [CDF, smul_eq_mul, mul_one] using
      (integral_indicator_const (μ := Measure.pi (fun _ : Fin n => μ))
        (1 : ℝ) (hs n y)).symm
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  let s : Set (ℝ × (Fin m → ℝ)) := {v | v.1 + (∑ i, v.2 i) < x}
  let F : ℝ × (Fin m → ℝ) → ℝ := s.indicator (fun _ => 1)
  have hs' : MeasurableSet s :=
    measurableSet_lt (measurable_fst.add
      (Finset.measurable_sum Finset.univ (fun i _ =>
        (measurable_pi_apply i).comp measurable_snd))) measurable_const
  have hF : Integrable F (μ.prod (Measure.pi (fun _ : Fin m => μ))) :=
    (integrable_const (μ := μ.prod (Measure.pi (fun _ : Fin m => μ)))
      (1 : ℝ)).indicator hs'
  have hp : MeasurePreserving e (Measure.pi (fun _ : Fin (m + 1) => μ))
      (μ.prod (Measure.pi (fun _ : Fin m => μ))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0
  have hcomp : (fun u => F (e u)) =
      ({u : Fin (m + 1) → ℝ | (∑ i, u i) < x}).indicator (fun _ => (1 : ℝ)) := by
    funext u
    have hsum : (e u).1 + (∑ i, (e u).2 i) = ∑ i, u i := by
      change u 0 + (∑ i : Fin m, u i.succ) = ∑ i : Fin (m + 1), u i
      exact (Fin.sum_univ_succ u).symm
    change (if (e u).1 + (∑ i, (e u).2 i) < x then (1 : ℝ) else 0) =
      (if (∑ i, u i) < x then 1 else 0)
    rw [hsum]
  change CDF (m + 1) x = ∫ t in (0 : ℝ)..1, CDF m (x - t)
  calc
    CDF (m + 1) x = ∫ u, F (e u) ∂Measure.pi (fun _ : Fin (m + 1) => μ) := by
      rw [hCDF, hcomp]
    _ = ∫ v, F v ∂μ.prod (Measure.pi (fun _ : Fin m => μ)) := hp.integral_comp' F
    _ = ∫ t, ∫ u, F (t, u) ∂Measure.pi (fun _ : Fin m => μ) ∂μ := integral_prod F hF
    _ = ∫ t, CDF m (x - t) ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      change (∫ u, F (t, u) ∂Measure.pi (fun _ : Fin m => μ)) = CDF m (x - t)
      rw [hCDF]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      have hlt : t + (∑ i, u i) < x ↔ (∑ i, u i) < x - t :=
        lt_sub_iff_add_lt'.symm
      simp only [F, s, Set.indicator_apply, Set.mem_ofPred_eq, hlt]
    _ = ∫ t in (0 : ℝ)..1, CDF m (x - t) := by
      dsimp only [μ]
      rw [integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

theorem unitCubeCDF_one (x : ℝ) :
    (Measure.pi (fun _ : Fin 1 =>
      volume.restrict (Ico (0 : ℝ) 1))).real
        {u : Fin 1 → ℝ | (∑ i, u i) < x} =
      max x 0 - max (x - 1) 0 := by
  let μ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hp : MeasurePreserving e (Measure.pi (fun _ : Fin 1 => μ)) μ :=
    measurePreserving_piUnique (fun _ : Fin 1 => μ)
  have hset : e ⁻¹' Iio x = {u : Fin 1 → ℝ | (∑ i, u i) < x} := by
    ext u
    change u 0 < x ↔ (∑ i : Fin 1, u i) < x
    simp only [Fin.sum_univ_one]
  have hclip :
      (Measure.pi (fun _ : Fin 1 => μ)).real
        {u : Fin 1 → ℝ | (∑ i, u i) < x} = max (min x 1) 0 := by
    calc
      _ = ((Measure.pi (fun _ : Fin 1 => μ)).map e).real (Iio x) := by
        rw [map_measureReal_apply e.measurable measurableSet_Iio, hset]
      _ = μ.real (Iio x) := by rw [hp.map_eq]
      _ = volume.real (Ico (0 : ℝ) (min x 1)) := by
        dsimp only [μ]
        rw [measureReal_restrict_apply measurableSet_Iio]
        congr 1
        ext t
        simp only [mem_inter_iff, mem_Iio, mem_Ico, lt_min_iff]
        tauto
      _ = max (min x 1) 0 := by rw [Real.volume_real_Ico]; simp
  change (Measure.pi (fun _ : Fin 1 => μ)).real
    {u : Fin 1 → ℝ | (∑ i, u i) < x} = _
  rw [hclip, max_min_distrib_right, max_eq_left zero_le_one]
  have h := min_add_max (max x 0) (1 : ℝ)
  rw [max_assoc, max_eq_right zero_le_one] at h
  have ht : max (x - 1) 0 = max x 1 - 1 := by
    simpa using max_sub_sub_right x (1 : ℝ) 1
  rw [ht]
  linarith

theorem unitCubeCDF_forwardDifference (m : ℕ) (hm : 0 < m) (x : ℝ) :
    (Measure.pi (fun _ : Fin m =>
      volume.restrict (Ico (0 : ℝ) 1))).real
        {u : Fin m → ℝ | (∑ i, u i) < x} =
      ((fwdDiff (1 : ℝ))^[m] (fun y : ℝ => (max y 0) ^ m))
        (x - (m : ℝ)) / (m.factorial : ℝ) := by
  have hdiv (k : ℕ) (f : ℝ → ℝ) (a : ℝ) :
      (fwdDiff (1 : ℝ))^[k] (fun y => f y / a) =
        fun y => ((fwdDiff (1 : ℝ))^[k] f) y / a := by
    simpa only [Pi.smul_def, div_eq_mul_inv, smul_eq_mul, mul_comm] using
      fwdDiff_iter_const_smul (1 : ℝ) a⁻¹ f k
  have hback (k : ℕ) (f : ℝ → ℝ) (y : ℝ) :
      ((fwdDiff (1 : ℝ))^[k] (fun z => f z - f (z - 1))) y =
        ((fwdDiff (1 : ℝ))^[k + 1] f) (y - 1) := by
    have hfun : (fun z => f z - f (z - 1)) =
        fun z => fwdDiff (1 : ℝ) f (z + (-1)) := by
      funext z
      simp [fwdDiff, sub_eq_add_neg]
    rw [hfun, fwdDiff_iter_comp_add, ← Function.iterate_succ_apply]
    rfl
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  clear hm
  induction n generalizing x with
  | zero => simpa [fwdDiff] using unitCubeCDF_one x
  | succ n ih =>
    rw [unitCubeCDF_succ]
    simp_rw [ih]
    simp_rw [sub_right_comm x _ ((n + 1 : ℕ) : ℝ)]
    rw [intervalIntegral.integral_div,
      integral_iterate_fwdDiff (n + 1) (fun y : ℝ => (max y 0) ^ (n + 1))
        ((continuous_id.max continuous_const).pow (n + 1))]
    simp_rw [integral_positivePart_pow (n + 1) (by omega)]
    rw [hdiv]
    dsimp only
    rw [hback, div_div, Nat.factorial_succ (n + 1), Nat.cast_mul]
    simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub]

theorem unitCube_carry_eq_forwardDifference (m a : ℕ) (hm : 0 < m) :
    (volume : Measure (Fin m → ℝ))
      (Icc (fun _ : Fin m => (0 : ℝ)) (fun _ => (1 : ℝ)) ∩
        {x | (a : ℝ) ≤ ∑ i : Fin m, x i ∧
          (∑ i : Fin m, x i) < (a : ℝ) + 1}) =
      ENNReal.ofReal
        (((fwdDiff (1 : ℝ))^[m + 1] (fun x : ℝ => (max x 0) ^ m))
          ((a : ℝ) - (m : ℝ)) / (m.factorial : ℝ)) := by
  classical
  let μ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := by
    constructor
    simp [μ, Real.volume_Ico]
  let A : Set (Fin m → ℝ) :=
    {u | (a : ℝ) ≤ ∑ i, u i ∧ (∑ i, u i) < (a : ℝ) + 1}
  have hsum : Measurable (fun u : Fin m → ℝ => ∑ i, u i) :=
    Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have hA : MeasurableSet A :=
    (measurableSet_le measurable_const hsum).inter (measurableSet_lt hsum measurable_const)
  have hclosed :
      volume (Icc (fun _ : Fin m => (0 : ℝ)) (fun _ => (1 : ℝ)) ∩ A) =
        (Measure.pi (fun _ : Fin m => μ)) A := by
    have heq :
        (Set.univ.pi (fun _ : Fin m => Ico (0 : ℝ) 1)) =ᵐ[volume]
          Icc (fun _ : Fin m => (0 : ℝ)) (fun _ => (1 : ℝ)) :=
      Measure.univ_pi_Ico_ae_eq_Icc
    calc
      _ = volume ((Set.univ.pi (fun _ : Fin m => Ico (0 : ℝ) 1)) ∩ A) :=
        (measure_congr (heq.inter EventuallyEqSet.rfl)).symm
      _ = (Measure.pi (fun _ : Fin m => μ)) A := by
        rw [← Measure.restrict_pi_pi, ← volume_pi, Measure.restrict_apply hA, Set.inter_comm]
  have hreal :
      (Measure.pi (fun _ : Fin m => μ)).real A =
        ((fwdDiff (1 : ℝ))^[m + 1] (fun x : ℝ => (max x 0) ^ m))
          ((a : ℝ) - (m : ℝ)) / (m.factorial : ℝ) := by
    let S (y : ℝ) : Set (Fin m → ℝ) := {u | (∑ i, u i) < y}
    have hset : A = S ((a : ℝ) + 1) \ S a := by
      ext u
      simp [A, S, and_comm]
    have hsub : S (a : ℝ) ⊆ S ((a : ℝ) + 1) := by
      intro u hu
      change (∑ i, u i) < (a : ℝ) at hu
      exact lt_trans hu (lt_add_of_pos_right _ zero_lt_one)
    rw [hset, measureReal_sdiff hsub (measurableSet_lt hsum measurable_const)]
    change (Measure.pi (fun _ : Fin m => volume.restrict (Ico (0 : ℝ) 1))).real
        {u : Fin m → ℝ | (∑ i, u i) < (a : ℝ) + 1} -
      (Measure.pi (fun _ : Fin m => volume.restrict (Ico (0 : ℝ) 1))).real
        {u : Fin m → ℝ | (∑ i, u i) < (a : ℝ)} = _
    rw [unitCubeCDF_forwardDifference m hm, unitCubeCDF_forwardDifference m hm, ← sub_div]
    congr 1
    rw [Function.iterate_succ_apply']
    simp only [fwdDiff]
    rw [show (a : ℝ) + 1 - (m : ℝ) = (a : ℝ) - (m : ℝ) + 1 by ring]
  change volume (Icc (fun _ : Fin m => (0 : ℝ)) (fun _ => (1 : ℝ)) ∩ A) = _
  rw [hclosed, ← ofReal_measureReal, hreal]

end PrimeGap186

theorem PrimeGap186.theta6_a0_largest_prime_split
    (p m : ℕ) (hp : Nat.Prime p) (hm : 0 < m)
    (hmax : ∀ t : ℕ, Nat.Prime t → t ∣ m → t < p)
    (z H S M0 : ℝ) :
    (if 1 < z ∧ ((p * m : ℕ) : ℝ) ≤ M0 then
      ∑ p2 ∈ (p * m).primeFactors,
        ∑ p3 ∈ (p * m).primeFactors,
          ∑ p4 ∈ (p * m).primeFactors,
            if p2 * p3 * p4 ∣ p * m ∧
                z ≤ (p3 : ℝ) ∧ p3 < p2 ∧ (p2 : ℝ) < H ∧
                p3 ≤ p4 ∧ ((p3 * p4 : ℕ) : ℝ) < H ∧
                (p2 : ℝ) < S ∧
                (p * m) / (p2 * p3 * p4) ∈ Nat.smoothNumbers ⌈z⌉₊
            then ArithmeticFunction.moebius ((p * m) / (p2 * p3 * p4))
            else 0
      else 0) =
    if 1 < z ∧ ((p * m : ℕ) : ℝ) ≤ M0 then
      (∑ u ∈ m.primeFactors, ∑ v ∈ m.primeFactors,
        if u * v ∣ m ∧
            z ≤ (u : ℝ) ∧ u < p ∧ (p : ℝ) < H ∧
            u ≤ v ∧ ((u * v : ℕ) : ℝ) < H ∧ (p : ℝ) < S ∧
            m / (u * v) ∈ Nat.smoothNumbers ⌈z⌉₊
        then ArithmeticFunction.moebius (m / (u * v))
        else 0) +
      (∑ u ∈ m.primeFactors, ∑ v ∈ m.primeFactors,
        if u * v ∣ m ∧
            z ≤ (v : ℝ) ∧ v < u ∧ (u : ℝ) < H ∧
            v ≤ p ∧ ((v * p : ℕ) : ℝ) < H ∧ (u : ℝ) < S ∧
            m / (u * v) ∈ Nat.smoothNumbers ⌈z⌉₊
        then ArithmeticFunction.moebius (m / (u * v))
        else 0)
    else 0 := by
  split_ifs
  · let F (a b c : ℕ) : ℤ :=
      if a * b * c ∣ p * m ∧
          z ≤ (b : ℝ) ∧ b < a ∧ (a : ℝ) < H ∧
          b ≤ c ∧ ((b * c : ℕ) : ℝ) < H ∧ (a : ℝ) < S ∧
          (p * m) / (a * b * c) ∈ Nat.smoothNumbers ⌈z⌉₊
      then ArithmeticFunction.moebius ((p * m) / (a * b * c))
      else 0
    change (∑ a ∈ (p * m).primeFactors, ∑ b ∈ (p * m).primeFactors,
      ∑ c ∈ (p * m).primeFactors, F a b c) = _
    have hnot : ¬p ∣ m := fun h => (lt_irrefl p) (hmax p hp h)
    have hnotmem : p ∉ m.primeFactors := by simp [Nat.mem_primeFactors, hnot]
    have hlt (t : ℕ) (ht : t ∈ m.primeFactors) : t < p :=
      hmax t (Nat.prime_of_mem_primeFactors ht) (Nat.dvd_of_mem_primeFactors ht)
    have hdouble (b : ℕ) : F p b p = 0 := by
      apply ite_eq_right
      rintro ⟨hdiv, _⟩
      simp only [mul_assoc, Nat.mul_dvd_mul_iff_left hp.pos] at hdiv
      exact hnot ((dvd_mul_left p b).trans hdiv)
    have hsmall (a b c : ℕ) (ha : a ∈ m.primeFactors)
        (hb : b ∈ m.primeFactors) (hc : c ∈ m.primeFactors) : F a b c = 0 := by
      apply ite_eq_right
      rintro ⟨hdiv, hz, _, _, _, _, _, hsmooth⟩
      have hndiv : ¬p ∣ a * b * c :=
        hp.not_dvd_mul
          (hp.not_dvd_mul
            (fun h => hnot (h.trans (Nat.dvd_of_mem_primeFactors ha)))
            (fun h => hnot (h.trans (Nat.dvd_of_mem_primeFactors hb))))
          (fun h => hnot (h.trans (Nat.dvd_of_mem_primeFactors hc)))
      have hpd : p ∣ (p * m) / (a * b * c) :=
        (hp.dvd_or_dvd (by
          simpa only [Nat.mul_div_cancel' hdiv] using dvd_mul_right p m)).resolve_left hndiv
      have hpz : (p : ℝ) < z := Nat.lt_ceil.mp
        ((Nat.mem_smoothNumbers'.mp hsmooth) p hp hpd)
      exact not_lt_of_ge hz ((Nat.cast_lt.mpr (hlt b hb)).trans hpz)
    have hrow (a : ℕ) (ha : a ≤ p) :
        (∑ b ∈ insert p m.primeFactors, ∑ c ∈ insert p m.primeFactors, F a b c) =
          ∑ b ∈ m.primeFactors, (F a b p + ∑ c ∈ m.primeFactors, F a b c) := by
      simp [Finset.sum_insert, hnotmem, F, not_lt_of_ge ha]
    simp only [Nat.primeFactors_mul hp.ne_zero hm.ne', hp.primeFactors, Finset.singleton_union]
    rw [Finset.sum_insert hnotmem, hrow p le_rfl]
    simp only [hdouble, zero_add]
    congr 1
    · simp only [F, mul_assoc, Nat.mul_dvd_mul_iff_left hp.pos,
        Nat.mul_div_mul_left _ _ hp.pos]
    · apply Finset.sum_congr rfl
      intro u hu
      rw [hrow u (hlt u hu).le]
      apply Finset.sum_congr rfl
      intro v hv
      rw [Finset.sum_eq_zero (fun c hc => hsmall u v c hu hv hc), add_zero]
      simp only [F, mul_comm (u * v) p, Nat.mul_dvd_mul_iff_left hp.pos,
        Nat.mul_div_mul_left _ _ hp.pos]
  · rfl

namespace PrimeGap186

theorem theta2_prime_tuples_eq (x : ℝ) (hx : 1 < x) :
    siftedPrimeTuples x (1 : Fin 6) =
      ((Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000)))).filter
        (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ))).image
        (fun p => [p]) := by
  classical
  ext ps
  have hm := mem_siftedPrimeTuples_iff x hx (1 : Fin 6) ps
  dsimp only at hm
  rw [hm]
  rcases ps with _ | ⟨p, _ | ⟨q, qs⟩⟩
  · simp
  · simp only [Finset.mem_image, List.cons.injEq, and_true,
      exists_eq_right, Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_ceil]
    constructor
    · rintro ⟨hp, hlo, hhi⟩
      exact ⟨⟨(Real.logb_lt_iff_lt_rpow hx (Nat.cast_pos.mpr hp.pos)).1 hhi, hp⟩,
        (Real.le_logb_iff_rpow_le hx (Nat.cast_pos.mpr hp.pos)).1 hlo⟩
    · rintro ⟨⟨hhi, hp⟩, hlo⟩
      exact ⟨hp, (Real.le_logb_iff_rpow_le hx (Nat.cast_pos.mpr hp.pos)).2 hlo,
        (Real.logb_lt_iff_lt_rpow hx (Nat.cast_pos.mpr hp.pos)).2 hhi⟩
  · simp

theorem siftedTheta_one_eq_prime_sum (x : ℝ) (hx : 1 < x) (n : ℕ) :
    siftedTheta x (1 : Fin 6) (fun _ => 1) n =
      ∑ p ∈ (Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000)))).filter
          (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ)),
        ∑ d ∈ n.divisorsAntidiagonal,
          if d.1 = p then roughWeight (x ^ ((9519 : ℝ) / 50000)) d.2 else 0 := by
  classical
  change (∑ ps ∈ siftedPrimeTuples x (1 : Fin 6),
    ∑ d ∈ n.divisorsAntidiagonal,
      if d.1 = ps.prod then 1 * roughWeight (x ^ ((9519 : ℝ) / 50000)) d.2
      else 0) = _
  rw [theta2_prime_tuples_eq x hx, Finset.sum_image List.singleton_injective.injOn]
  simp

theorem theta2_semiprime_summand (x : ℝ) (hx : 1 < x) (n : ℕ)
    (hn : x ≤ (n : ℝ)) :
    (if ArithmeticFunction.cardFactors n = 2 then
      siftedTheta x (1 : Fin 6) (fun _ => 1) n else 0) =
      ∑ p ∈ (Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000)))).filter
          (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ)),
        ∑ d ∈ n.divisorsAntidiagonal,
          if d.1 = p then if d.2.Prime then (1 : ℝ) else 0 else 0 := by
  classical
  rw [siftedTheta_one_eq_prime_sum x hx]
  simp_rw [Finset.ite_sum_zero]
  apply Finset.sum_congr rfl
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hp, _⟩
  rcases Nat.mem_primesBelow.mp hp with ⟨hpceil, hp⟩
  have hpx : (p : ℝ) < x ^ ((40481 : ℝ) / 100000) := Nat.lt_ceil.mp hpceil
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hdp : d.1 = p
  · have hdq0 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hd
    have hprod : p * d.2 = n := by
      simpa only [hdp] using (Nat.mem_divisorsAntidiagonal.mp hd).1
    have hcard : ArithmeticFunction.cardFactors n = 2 ↔ d.2.Prime := by
      rw [← hprod, ArithmeticFunction.cardFactors_mul hp.ne_zero hdq0,
        ArithmeticFunction.cardFactors_apply_prime hp,
        ← ArithmeticFunction.cardFactors_eq_one_iff_prime]
      omega
    have hrough : d.2.Prime →
        roughWeight (x ^ ((9519 : ℝ) / 50000)) d.2 = 1 := by
      intro hq
      have hx0 : 0 < x := zero_lt_one.trans hx
      have hbound : (p : ℝ) * x ^ ((9519 : ℝ) / 50000) < x := by
        calc
          (p : ℝ) * x ^ ((9519 : ℝ) / 50000) <
              x ^ ((40481 : ℝ) / 100000) * x ^ ((9519 : ℝ) / 50000) :=
            mul_lt_mul_of_pos_right hpx (Real.rpow_pos_of_pos hx0 _)
          _ = x ^ (((40481 : ℝ) / 100000) + ((9519 : ℝ) / 50000)) :=
            (Real.rpow_add hx0 _ _).symm
          _ < x := Real.rpow_lt_self_of_one_lt hx (by norm_num)
      have hprodR : (p : ℝ) * (d.2 : ℝ) = n := by exact_mod_cast hprod
      have hcut : x ^ ((9519 : ℝ) / 50000) ≤ (d.2 : ℝ) := by
        nlinarith
      change (if d.2 ≠ 0 ∧ ∀ r ∈ d.2.primeFactors,
        x ^ ((9519 : ℝ) / 50000) ≤ (r : ℝ) then (1 : ℝ) else 0) = 1
      rw [hq.primeFactors]
      simp [hq.ne_zero, hcut]
    by_cases hq : d.2.Prime
    · simp [hdp, hcard, hq, hrough hq]
    · simp [hdp, hcard, hq]
  · simp [hdp]

theorem theta2_semiprime_interval_eq_prime_counts
    (x u v : ℝ) (hx : 1 < x) (hu : 1 ≤ u) (huv : u ≤ v) (_hv : v ≤ 2) :
    (∑ n ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x)),
      if ArithmeticFunction.cardFactors n = 2 then
        siftedTheta x (1 : Fin 6) (fun _ => 1) n else 0) =
      ∑ p ∈ (Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000)))).filter
          (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ)),
        (((Finset.Icc (Nat.ceil (u * x / (p : ℝ)))
          (Nat.floor (v * x / (p : ℝ)))).filter Nat.Prime).card : ℝ) := by
  classical
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hA : 0 < u * x := mul_pos (zero_lt_one.trans_le hu) hx0
  have hAB : u * x ≤ v * x := mul_le_mul_of_nonneg_right huv hx0.le
  have hs (n : ℕ) (hn : n ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x))) :=
    theta2_semiprime_summand x hx n
      ((le_mul_of_one_le_left hx0.le hu).trans
        (Nat.le_of_ceil_le (Finset.mem_Icc.mp hn).1))
  rw [Finset.sum_congr rfl hs, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  have hpPrime := Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1
  rw [sum_real_Icc_divisorsAntidiagonal_fixed
    (u * x) (v * x) p hA hAB hpPrime.pos (fun q => if q.Prime then 1 else 0)]
  rw [← Finset.sum_filter]
  simp

theorem primeCounting_scaled_endpoint_error
    (C Y0 x p w : ℝ) (hC : 0 < C)
    (hpi : ∀ y : ℝ, Y0 ≤ y →
      |(Nat.primeCounting (Nat.floor y) : ℝ) - y / Real.log y| ≤
        C * y / (Real.log y) ^ 2)
    (hx : 1 < x) (hYx : Y0 ^ 2 ≤ x) (hp : 0 < p)
    (hpx : p ≤ Real.sqrt x) (hw1 : 1 ≤ w) (hw2 : w ≤ 2) :
    |Real.log x / x * (Nat.primeCounting (Nat.floor (w * x / p)) : ℝ) -
        w * (p * (1 - Real.logb x p))⁻¹| ≤
      8 * (C + 1) / (p * Real.log x) := by
  let L := Real.log x
  let D := L - Real.log p
  let t := w * x / p
  have hx0 : 0 < x := by linarith
  have hL : 0 < L := Real.log_pos hx
  have hw0 : 0 < w := by linarith
  have hDhalf : L / 2 ≤ D := by
    have h := Real.log_le_log hp hpx
    rw [Real.log_sqrt hx0.le] at h
    dsimp [D, L]
    linarith
  have hD : 0 < D := by linarith
  have hsqrt : Y0 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hYx
  have htY : Y0 ≤ t := by
    apply (le_div_iff₀ hp).2
    have hprod : Y0 * p ≤ x := by
      calc
        Y0 * p ≤ Real.sqrt x * Real.sqrt x :=
          mul_le_mul hsqrt hpx hp.le (Real.sqrt_nonneg x)
        _ = x := Real.mul_self_sqrt hx0.le
    exact hprod.trans (by nlinarith)
  have hwlog0 : 0 ≤ Real.log w := Real.log_nonneg hw1
  have hwlog1 : Real.log w ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos hw0
    linarith
  have htlog : Real.log t = D + Real.log w := by
    dsimp [t, D, L]
    rw [Real.log_div (mul_pos hw0 hx0).ne' hp.ne', Real.log_mul hw0.ne' hx0.ne']
    ring
  have htloghalf : L / 2 ≤ Real.log t := by rw [htlog]; linarith
  have htlog0 : 0 < Real.log t := by linarith
  have hsq : L ^ 2 / 4 ≤ (Real.log t) ^ 2 := by
    nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ L / 2) htloghalf]
  have hprod : L ^ 2 / 4 ≤ Real.log t * D := by
    have h := mul_le_mul htloghalf hDhalf (by positivity : 0 ≤ L / 2) htlog0.le
    nlinarith
  have hscale0 : 0 ≤ L / x := by positivity
  have hpi' := mul_le_mul_of_nonneg_left (hpi t htY) hscale0
  have hcount :
      |L / x * (Nat.primeCounting (Nat.floor t) : ℝ) -
          L / x * (t / Real.log t)| ≤ 8 * C / (p * L) := by
    calc
      _ = (L / x) *
          |(Nat.primeCounting (Nat.floor t) : ℝ) - t / Real.log t| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hscale0]
      _ ≤ (L / x) * (C * t / (Real.log t) ^ 2) := hpi'
      _ = C * w * L / (p * (Real.log t) ^ 2) := by
        dsimp [t]
        field_simp
      _ ≤ C * 2 * L / (p * (L ^ 2 / 4)) := by
        apply div_le_div₀ (by positivity)
        · gcongr
        · positivity
        · exact mul_le_mul_of_nonneg_left hsq hp.le
      _ = 8 * C / (p * L) := by field_simp; ring
  have hd : 1 - Real.logb x p = D / L := by
    change 1 - Real.log p / L = (L - Real.log p) / L
    field_simp
  have hmain : w * (p * (1 - Real.logb x p))⁻¹ = w * L / (p * D) := by
    rw [hd]
    field_simp
  have hshift :
      |L / x * (t / Real.log t) - w * (p * (1 - Real.logb x p))⁻¹| ≤
        8 / (p * L) := by
    have hdiff :
        w * L / (p * D) - L / x * (t / Real.log t) =
          w * L * Real.log w / (p * (Real.log t * D)) := by
      dsimp [t]
      rw [htlog]
      field_simp
      ring
    rw [hmain, abs_sub_comm, hdiff, abs_of_nonneg (by positivity)]
    calc
      _ ≤ 2 * L / (p * (L ^ 2 / 4)) := by
        apply div_le_div₀ (by positivity)
        · calc
            w * L * Real.log w ≤ 2 * L * 1 := by gcongr
            _ = 2 * L := by ring
        · positivity
        · exact mul_le_mul_of_nonneg_left hprod hp.le
      _ = 8 / (p * L) := by field_simp; ring
  calc
    _ ≤ |L / x * (Nat.primeCounting (Nat.floor t) : ℝ) -
        L / x * (t / Real.log t)| +
        |L / x * (t / Real.log t) - w * (p * (1 - Real.logb x p))⁻¹| :=
      abs_sub_le _ _ _
    _ ≤ 8 * C / (p * L) + 8 / (p * L) := add_le_add hcount hshift
    _ = 8 * (C + 1) / (p * L) := by ring

theorem theta2_sum_prime_count_error_le
    (x u v K : ℝ) (hx : 1 < x) (hK : 0 ≤ K)
    (hpoint : ∀ p ∈ (Nat.primesBelow
        (Nat.ceil (x ^ ((40481 : ℝ) / 100000)))).filter
          (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ)),
      |Real.log x / x *
          (((Finset.Icc (Nat.ceil (u * x / (p : ℝ)))
            (Nat.floor (v * x / (p : ℝ)))).filter Nat.Prime).card : ℝ) -
        (v - u) * ((p : ℝ) * (1 - Real.logb x (p : ℝ)))⁻¹| ≤
        K / ((p : ℝ) * Real.log x) + Real.log x / x) :
    let P := (Nat.primesBelow
      (Nat.ceil (x ^ ((40481 : ℝ) / 100000)))).filter
        (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ))
    |Real.log x / x *
        (∑ p ∈ P,
          (((Finset.Icc (Nat.ceil (u * x / (p : ℝ)))
            (Nat.floor (v * x / (p : ℝ)))).filter Nat.Prime).card : ℝ)) -
      (v - u) * (∑ p ∈ P, ((p : ℝ) * (1 - Real.logb x (p : ℝ)))⁻¹)| ≤
      K / Real.log x *
          (∑ p ∈ P, ((p : ℝ) * (1 - Real.logb x (p : ℝ)))⁻¹) +
        Real.log x / x * (x ^ ((40481 : ℝ) / 100000) + 1) := by
  classical
  dsimp only
  let P := (Nat.primesBelow
    (Nat.ceil (x ^ ((40481 : ℝ) / 100000)))).filter
      (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ))
  let W (p : ℕ) : ℝ := ((p : ℝ) * (1 - Real.logb x (p : ℝ)))⁻¹
  let N (p : ℕ) : ℝ :=
    (((Finset.Icc (Nat.ceil (u * x / (p : ℝ)))
      (Nat.floor (v * x / (p : ℝ)))).filter Nat.Prime).card : ℝ)
  change |Real.log x / x * (∑ p ∈ P, N p) - (v - u) * (∑ p ∈ P, W p)| ≤
    K / Real.log x * (∑ p ∈ P, W p) +
      Real.log x / x * (x ^ ((40481 : ℝ) / 100000) + 1)
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hmass : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ ∑ p ∈ P, W p := by
    apply Finset.sum_le_sum
    intro p hp
    have hp' := Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp'.2.pos
    have ht : Real.logb x (p : ℝ) < (40481 : ℝ) / 100000 :=
      (Real.logb_lt_iff_lt_rpow hx hp0).mpr (Nat.lt_ceil.mp hp'.1)
    have ht0 : 0 ≤ Real.logb x (p : ℝ) :=
      Real.logb_nonneg hx (by exact_mod_cast hp'.2.one_le)
    apply inv_anti₀ (mul_pos hp0 (by linarith : 0 < 1 - Real.logb x (p : ℝ)))
    nlinarith
  have hcard : (P.card : ℝ) ≤ x ^ ((40481 : ℝ) / 100000) + 1 := by
    have hn : P.card ≤ Nat.ceil (x ^ ((40481 : ℝ) / 100000)) :=
      (Finset.card_filter_le _ _).trans
        ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
    exact (by exact_mod_cast hn : (P.card : ℝ) ≤
      (Nat.ceil (x ^ ((40481 : ℝ) / 100000)) : ℝ)).trans
        (Nat.ceil_lt_add_one (Real.rpow_nonneg hx0.le _)).le
  calc
    _ = |∑ p ∈ P, (Real.log x / x * N p - (v - u) * W p)| := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ∑ p ∈ P, |Real.log x / x * N p - (v - u) * W p| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ P, (K / ((p : ℝ) * Real.log x) + Real.log x / x) :=
      Finset.sum_le_sum hpoint
    _ = K / Real.log x * (∑ p ∈ P, (p : ℝ)⁻¹) +
        Real.log x / x * (P.card : ℝ) := by
      simp [Finset.sum_add_distrib, Finset.mul_sum, div_eq_mul_inv,
        mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left hmass (div_nonneg hK hlog.le))
      (mul_le_mul_of_nonneg_left hcard (div_nonneg hlog.le hx0.le))

theorem theta2_endpoint_envelope_tendsto :
    Filter.Tendsto
      (fun x : ℝ => Real.log x / x * (x ^ ((40481 : ℝ) / 100000) + 1))
      Filter.atTop (nhds 0) := by
  have hsmall := (isLittleO_log_rpow_atTop
    (by norm_num : (0 : ℝ) < 1 - (40481 : ℝ) / 100000)).tendsto_div_nhds_zero
  have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hsum : Filter.Tendsto
      (fun x : ℝ => Real.log x / x ^ (1 - (40481 : ℝ) / 100000) + Real.log x / x)
      Filter.atTop (nhds 0) := by simpa using hsmall.add hlog
  apply hsum.congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_sub hx, Real.rpow_one]
  field_simp

theorem roughWeight_cardFactors_two_eq_sorted_pairs (z : ℝ) (m : ℕ) :
    (if ArithmeticFunction.cardFactors m = 2 then roughWeight z m else 0) =
      (((m.divisorsAntidiagonal.filter fun d : ℕ × ℕ =>
        d.1.Prime ∧ d.2.Prime ∧ d.1 ≤ d.2 ∧ z ≤ (d.1 : ℝ)).card : ℕ) : ℝ) := by
  classical
  by_cases hc : ArithmeticFunction.cardFactors m = 2
  · have hm0 : m ≠ 0 := by
      intro hm
      simp [hm] at hc
    obtain ⟨q, r, hlist⟩ := List.length_eq_two.mp
      (show m.primeFactorsList.length = 2 from hc)
    have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (n := m) (by simp [hlist])
    have hr : r.Prime := Nat.prime_of_mem_primeFactorsList (n := m) (by simp [hlist])
    have hqr : q ≤ r := by
      simpa [hlist] using Nat.isChain_primeFactorsList m
    have hm : q * r = m := by
      simpa [hlist] using Nat.prod_primeFactorsList hm0
    have hmem (d : ℕ × ℕ) :
        d ∈ m.divisorsAntidiagonal.filter (fun d : ℕ × ℕ =>
          d.1.Prime ∧ d.2.Prime ∧ d.1 ≤ d.2 ∧ z ≤ (d.1 : ℝ)) ↔
          d = (q, r) ∧ z ≤ (q : ℝ) := by
      constructor
      · intro hd
        obtain ⟨hdm, hd1, hd2, hle, hz⟩ := Finset.mem_filter.mp hd
        have hp : [d.1, d.2].Perm [q, r] := by
          rw [← hlist]
          exact Nat.primeFactorsList_unique
            (by simpa using (Nat.mem_divisorsAntidiagonal.mp hdm).1)
            (by simpa using And.intro hd1 hd2)
        have hd : d = (q, r) := Prod.ext_iff.mpr (by
          simpa using hp.eq_of_sortedLE
            (by simpa [List.sortedLE_iff_isChain] using hle)
            (by simpa [List.sortedLE_iff_isChain] using hqr))
        exact ⟨hd, by simpa [hd] using hz⟩
      · rintro ⟨rfl, hz⟩
        exact Finset.mem_filter.mpr
          ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hm, hm0⟩, hq, hr, hqr, hz⟩
    have hs : m.divisorsAntidiagonal.filter (fun d : ℕ × ℕ =>
        d.1.Prime ∧ d.2.Prime ∧ d.1 ≤ d.2 ∧ z ≤ (d.1 : ℝ)) =
        if z ≤ (q : ℝ) then {(q, r)} else ∅ := by
      ext d
      by_cases hz : z ≤ (q : ℝ) <;> simp [hmem, hz]
    rw [ite_eq_left hc, hs, ← hm]
    change (if q * r ≠ 0 ∧ ∀ p ∈ (q * r).primeFactors, z ≤ (p : ℝ)
      then (1 : ℝ) else 0) = _
    rw [Nat.primeFactors_mul hq.ne_zero hr.ne_zero, hq.primeFactors, hr.primeFactors]
    by_cases hz : z ≤ (q : ℝ)
    · have hzr : z ≤ (r : ℝ) := hz.trans (by exact_mod_cast hqr)
      simp [hq.ne_zero, hr.ne_zero, hz, hzr]
    · simp [hz]
  · rw [ite_eq_right hc]
    have hs : m.divisorsAntidiagonal.filter
        (fun d : ℕ × ℕ => d.1.Prime ∧ d.2.Prime ∧ d.1 ≤ d.2 ∧ z ≤ (d.1 : ℝ)) =
        ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      rintro d hdm ⟨hd1, hd2, _⟩
      apply hc
      simpa only [(Nat.mem_divisorsAntidiagonal.mp hdm).1] using
        (hd1.mul_isAlmostPrime_two hd2).2
    simp [hs]

theorem theta2_three_prime_summand (x : ℝ) (hx : 1 < x) (n : ℕ) :
    (if ArithmeticFunction.cardFactors n = 3 then
      siftedTheta x (1 : Fin 6) (fun _ => 1) n else 0) =
      ∑ p ∈ (Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000)))).filter
          (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ)),
        ∑ d ∈ n.divisorsAntidiagonal,
          if d.1 = p then
            if ArithmeticFunction.cardFactors d.2 = 2 then
              roughWeight (x ^ ((9519 : ℝ) / 50000)) d.2 else 0
          else 0 := by
  classical
  rw [siftedTheta_one_eq_prime_sum x hx]
  simp_rw [Finset.ite_sum_zero]
  apply Finset.sum_congr rfl
  intro p hp
  have hpPrime := Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hdp : d.1 = p
  · have hdq0 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hd
    have hprod : p * d.2 = n := by
      simpa only [hdp] using (Nat.mem_divisorsAntidiagonal.mp hd).1
    have hcard : ArithmeticFunction.cardFactors n = 3 ↔
        ArithmeticFunction.cardFactors d.2 = 2 := by
      rw [← hprod, ArithmeticFunction.cardFactors_mul hpPrime.ne_zero hdq0,
        ArithmeticFunction.cardFactors_apply_prime hpPrime]
      omega
    simp [hdp, hcard]
  · simp [hdp]

theorem theta2_three_prime_interval_eq_residual_mass
    (x u v : ℝ) (hx : 1 < x) (hu : 1 ≤ u) (huv : u ≤ v) :
    (∑ n ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x)),
      if ArithmeticFunction.cardFactors n = 3 then
        siftedTheta x (1 : Fin 6) (fun _ => 1) n else 0) =
      ∑ p ∈ (Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000)))).filter
          (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ)),
        ∑ m ∈ Finset.Icc (Nat.ceil (u * x / (p : ℝ)))
            (Nat.floor (v * x / (p : ℝ))),
          if ArithmeticFunction.cardFactors m = 2 then
            roughWeight (x ^ ((9519 : ℝ) / 50000)) m else 0 := by
  classical
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hA : 0 < u * x := mul_pos (zero_lt_one.trans_le hu) hx0
  have hAB : u * x ≤ v * x := mul_le_mul_of_nonneg_right huv hx0.le
  simp_rw [theta2_three_prime_summand x hx]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  have hpPrime := Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1
  exact sum_real_Icc_divisorsAntidiagonal_fixed
    (u * x) (v * x) p hA hAB hpPrime.pos
    (fun m => if ArithmeticFunction.cardFactors m = 2 then
      roughWeight (x ^ ((9519 : ℝ) / 50000)) m else 0)

theorem sum_sorted_prime_pairs_real_Icc
    (A B z : ℝ) (hA : 0 < A) (hAB : A ≤ B) :
    (∑ m ∈ Finset.Icc (Nat.ceil A) (Nat.floor B),
      (((m.divisorsAntidiagonal.filter fun d : ℕ × ℕ =>
        d.1.Prime ∧ d.2.Prime ∧ d.1 ≤ d.2 ∧ z ≤ (d.1 : ℝ)).card : ℕ) : ℝ)) =
      ∑ q ∈ (Nat.primesLE (Nat.floor (Real.sqrt B))).filter
          (fun q : ℕ => z ≤ (q : ℝ)),
        (((Finset.Icc (max q (Nat.ceil (A / (q : ℝ))))
            (Nat.floor (B / (q : ℝ)))).filter Nat.Prime).card : ℝ) := by
  classical
  let Q := (Nat.primesLE (Nat.floor (Real.sqrt B))).filter
    (fun q : ℕ => z ≤ (q : ℝ))
  have hB : 0 ≤ B := hA.le.trans hAB
  have hsplit (m : ℕ) (hm : m ≤ Nat.floor B) :
      (((m.divisorsAntidiagonal.filter fun d : ℕ × ℕ =>
        d.1.Prime ∧ d.2.Prime ∧ d.1 ≤ d.2 ∧ z ≤ (d.1 : ℝ)).card : ℕ) : ℝ) =
        ∑ q ∈ Q, ∑ d ∈ m.divisorsAntidiagonal,
          if d.1 = q then if q ≤ d.2 ∧ d.2.Prime then (1 : ℝ) else 0 else 0 := by
    have hmap : ((m.divisorsAntidiagonal.filter fun d : ℕ × ℕ =>
        d.1.Prime ∧ d.2.Prime ∧ d.1 ≤ d.2 ∧ z ≤ (d.1 : ℝ)) :
          Set (ℕ × ℕ)).MapsTo Prod.fst Q := by
      intro d hd
      obtain ⟨hd, hdgood⟩ := Finset.mem_filter.mp hd
      have hprod := (Nat.mem_divisorsAntidiagonal.mp hd).1
      have hmB : (m : ℝ) ≤ B := (Nat.le_floor_iff hB).mp hm
      refine Finset.mem_filter.mpr
        ⟨Nat.mem_primesLE.mpr ⟨?_, hdgood.1⟩, hdgood.2.2.2⟩
      apply (Nat.le_floor_iff (Real.sqrt_nonneg B)).mpr
      apply Real.le_sqrt_of_sq_le
      have hle : (d.1 : ℝ) ≤ d.2 := by exact_mod_cast hdgood.2.2.1
      have hprodR : (d.1 : ℝ) * d.2 = m := by exact_mod_cast hprod
      have hd0 : (0 : ℝ) ≤ d.1 := Nat.cast_nonneg _
      nlinarith
    rw [Finset.card_eq_sum_card_fiberwise hmap, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨hq, hzq⟩ := Finset.mem_filter.mp hq
    have hqp := Nat.prime_of_mem_primesLE hq
    simp only [Finset.filter_filter]
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hdq : d.1 = q
    · simp [hdq, hqp, hzq, and_comm]
    · simp [hdq]
  rw [Finset.sum_congr rfl (fun m hm => hsplit m (Finset.mem_Icc.mp hm).2),
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  have hqPrime := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1
  rw [sum_real_Icc_divisorsAntidiagonal_fixed
    A B q hA hAB hqPrime.pos (fun r => if q ≤ r ∧ r.Prime then 1 else 0)]
  rw [← Finset.sum_filter]
  have hsets :
      (Finset.Icc (Nat.ceil (A / (q : ℝ))) (Nat.floor (B / (q : ℝ)))).filter
          (fun r => q ≤ r ∧ r.Prime) =
        (Finset.Icc (max q (Nat.ceil (A / (q : ℝ))))
            (Nat.floor (B / (q : ℝ)))).filter Nat.Prime := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, max_le_iff]
    tauto
  rw [hsets]
  simp

theorem theta2_three_prime_interval_eq_sorted_prime_counts
    (x u v : ℝ) (hx : 1 < x) (hu : 1 ≤ u) (huv : u ≤ v) :
    (∑ n ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x)),
      if ArithmeticFunction.cardFactors n = 3 then
        siftedTheta x (1 : Fin 6) (fun _ => 1) n else 0) =
      ∑ p ∈ (Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000)))).filter
          (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ)),
        ∑ q ∈ (Nat.primesLE
            (Nat.floor (Real.sqrt (v * x / (p : ℝ))))).filter
            (fun q : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (q : ℝ)),
          (((Finset.Icc
              (max q (Nat.ceil (u * x / ((p : ℝ) * (q : ℝ)))))
              (Nat.floor (v * x / ((p : ℝ) * (q : ℝ))))).filter
              Nat.Prime).card : ℝ) := by
  classical
  rw [theta2_three_prime_interval_eq_residual_mass x u v hx hu huv]
  apply Finset.sum_congr rfl
  intro p hp
  have hpPrime := Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hpPrime.pos
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hA : 0 < u * x / (p : ℝ) :=
    div_pos (mul_pos (zero_lt_one.trans_le hu) hx0) hp0
  have hAB : u * x / (p : ℝ) ≤ v * x / (p : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right huv hx0.le) hp0.le
  simp_rw [roughWeight_cardFactors_two_eq_sorted_pairs]
  rw [sum_sorted_prime_pairs_real_Icc _ _ _ hA hAB]
  simp only [div_div]

theorem sorted_prime_count_bulk_strip (X z u v : ℝ) (hX : 0 < X)
    (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ 2) :
    let S : ℝ :=
      ∑ q ∈ (Nat.primesLE (Nat.floor (Real.sqrt (v * X)))).filter (fun q : ℕ => z ≤ (q : ℝ)),
        (((Finset.Icc (max q (Nat.ceil (u * X / q))) (Nat.floor (v * X / q))).filter
          Nat.Prime).card : ℝ)
    let B : ℝ :=
      ∑ q ∈ (Nat.primesLE (Nat.floor (Real.sqrt X))).filter (fun q : ℕ => z ≤ (q : ℝ)),
        (((Finset.Icc (Nat.ceil (u * X / q)) (Nat.floor (v * X / q))).filter
          Nat.Prime).card : ℝ)
    let T : ℝ :=
      ∑ q ∈ (Nat.primesLE (Nat.floor (Real.sqrt (2 * X)))).filter
          (fun q : ℕ => z ≤ (q : ℝ) ∧ Real.sqrt X < (q : ℝ)),
        (Nat.primeCounting (Nat.floor (2 * X / q)) : ℝ)
    0 ≤ S - B ∧ S - B ≤ T := by
  classical
  let S := (Nat.primesLE (Nat.floor (Real.sqrt (v * X)))).filter (fun q : ℕ => z ≤ (q : ℝ))
  let B := (Nat.primesLE (Nat.floor (Real.sqrt X))).filter (fun q : ℕ => z ≤ (q : ℝ))
  let T := (Nat.primesLE (Nat.floor (Real.sqrt (2 * X)))).filter
    (fun q : ℕ => z ≤ (q : ℝ) ∧ Real.sqrt X < (q : ℝ))
  let f := fun q : ℕ =>
    (((Finset.Icc (max q (Nat.ceil (u * X / q))) (Nat.floor (v * X / q))).filter
      Nat.Prime).card : ℝ)
  let g := fun q : ℕ =>
    (((Finset.Icc (Nat.ceil (u * X / q)) (Nat.floor (v * X / q))).filter
      Nat.Prime).card : ℝ)
  let k := fun q : ℕ => (Nat.primeCounting (Nat.floor (2 * X / q)) : ℝ)
  change 0 ≤ (∑ q ∈ S, f q) - ∑ q ∈ B, g q ∧
    (∑ q ∈ S, f q) - ∑ q ∈ B, g q ≤ ∑ q ∈ T, k q
  have hXu : X ≤ u * X := by nlinarith
  have hXv : X ≤ v * X := by nlinarith
  have hsub : B ⊆ S :=
    Finset.filter_subset_filter _
      (Nat.primesLE_mono (Nat.floor_mono (Real.sqrt_le_sqrt hXv)))
  have hagree : ∀ q ∈ B, g q = f q := by
    intro q hq
    have hqp := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1
    have hqpos : 0 < (q : ℝ) := Nat.cast_pos.mpr hqp.pos
    have hqle : (q : ℝ) ≤ Real.sqrt X :=
      (Nat.le_floor_iff (Real.sqrt_nonneg X)).mp
        (Nat.le_of_mem_primesLE (Finset.mem_filter.mp hq).1)
    have hsq := (Real.le_sqrt' hqpos).mp hqle
    have hqdiv : (q : ℝ) ≤ u * X / q := by
      apply (le_div_iff₀ hqpos).mpr
      nlinarith
    have hceil : q ≤ Nat.ceil (u * X / q) := by
      exact_mod_cast hqdiv.trans (Nat.le_ceil (u * X / q))
    simp only [f, g, max_eq_right hceil]
  have hsum :
      (∑ q ∈ S, f q) - ∑ q ∈ B, g q = ∑ q ∈ S \ B, f q := by
    rw [Finset.sum_congr rfl hagree]
    exact (Finset.sum_sdiff_eq_sub hsub).symm
  rw [hsum]
  constructor
  · exact Finset.sum_nonneg fun q _ => Nat.cast_nonneg _
  · have hstrip : S \ B ⊆ T := by
      intro q hq
      rcases Finset.mem_sdiff.mp hq with ⟨hqs, hqb⟩
      rcases Finset.mem_filter.mp hqs with ⟨hqp, hz⟩
      apply Finset.mem_filter.mpr
      refine ⟨Nat.primesLE_mono
        (Nat.floor_mono (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_right hv hX.le))) hqp, hz, ?_⟩
      by_contra hq
      apply hqb
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨Nat.le_floor (le_of_not_gt hq), Nat.prime_of_mem_primesLE hqp⟩, hz⟩
    calc
      ∑ q ∈ S \ B, f q ≤ ∑ q ∈ S \ B, k q := by
        apply Finset.sum_le_sum
        intro q _
        apply Nat.cast_le.mpr
        rw [← Nat.primesLE_card_eq_primeCounting]
        apply Finset.card_le_card
        intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hr, hrp⟩
        exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Icc.mp hr).2.trans
          (Nat.floor_mono (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hv hX.le) (Nat.cast_nonneg q))), hrp⟩
      _ ≤ ∑ q ∈ T, k q :=
        Finset.sum_le_sum_of_subset_of_nonneg hstrip fun q _ _ => Nat.cast_nonneg _

theorem theta2_three_prime_interval_bulk_strip
    (x u v : ℝ) (hx : 1 < x) (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ 2) :
    let P : Finset ℕ :=
      (Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000)))).filter
        (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ))
    let B : ℝ :=
      ∑ p ∈ P, ∑ q ∈ (Nat.primesLE (Nat.floor (Real.sqrt (x / (p : ℝ))))).filter
          (fun q : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (q : ℝ)),
        (((Finset.Icc (Nat.ceil (u * x / ((p : ℝ) * (q : ℝ))))
            (Nat.floor (v * x / ((p : ℝ) * (q : ℝ))))).filter Nat.Prime).card : ℝ)
    let E : ℝ :=
      ∑ p ∈ P, ∑ q ∈ (Nat.primesLE (Nat.floor (Real.sqrt (2 * (x / (p : ℝ)))))).filter
          (fun q : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (q : ℝ) ∧
            Real.sqrt (x / (p : ℝ)) < (q : ℝ)),
        (Nat.primeCounting (Nat.floor (2 * (x / (p : ℝ)) / (q : ℝ))) : ℝ)
    let S : ℝ :=
      ∑ n ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x)),
        if ArithmeticFunction.cardFactors n = 3 then
          siftedTheta x (1 : Fin 6) (fun _ => 1) n else 0
    0 ≤ S - B ∧ S - B ≤ E := by
  classical
  dsimp only
  simp only [theta2_three_prime_interval_eq_sorted_prime_counts x u v hx hu huv,
    ← Finset.sum_sub_distrib]
  have hx0 : 0 < x := zero_lt_one.trans hx
  have h (p : ℕ) (hp : p.Prime) :=
    sorted_prime_count_bulk_strip (x / (p : ℝ))
      (x ^ ((9519 : ℝ) / 50000)) u v (div_pos hx0 (Nat.cast_pos.mpr hp.pos)) hu huv hv
  constructor
  · apply Finset.sum_nonneg
    intro p hp
    simpa only [mul_div_assoc', div_div] using
      (h p (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1)).1
  · apply Finset.sum_le_sum
    intro p hp
    simpa only [mul_div_assoc', div_div] using
      (h p (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1)).2

theorem theta2_named_prime_geometry (x : ℝ) (hx : 1 < x)
    (p : ℕ) (hp : p ∈ (Nat.primesBelow
      (Nat.ceil (x ^ ((40481 : ℝ) / 100000)))).filter
        (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ))) :
    0 < (p : ℝ) ∧ x ^ ((59519 : ℝ) / 100000) ≤ x / (p : ℝ) ∧
      (59519 : ℝ) / 100000 * Real.log x ≤ Real.log (x / (p : ℝ)) ∧
      Real.sqrt (x / (p : ℝ)) ≤ x ^ ((40481 : ℝ) / 100000) := by
  obtain ⟨hpP, hplo⟩ := Finset.mem_filter.mp hp
  have hpprime := Nat.prime_of_mem_primesBelow hpP
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hx0 : 0 < x := by linarith
  have hphi : (p : ℝ) < x ^ ((40481 : ℝ) / 100000) :=
    Nat.lt_ceil.mp (Nat.lt_of_mem_primesBelow hpP)
  have hXlo : x ^ ((59519 : ℝ) / 100000) ≤ x / (p : ℝ) := by
    apply (le_div_iff₀ hp0).2
    calc
      x ^ ((59519 : ℝ) / 100000) * (p : ℝ) ≤
          x ^ ((59519 : ℝ) / 100000) * x ^ ((40481 : ℝ) / 100000) := by gcongr
      _ = x := by rw [← Real.rpow_add hx0]; norm_num
  refine ⟨hp0, hXlo, ?_, ?_⟩
  · have h := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hXlo
    rwa [Real.log_rpow hx0] at h
  · apply Real.sqrt_le_iff.2 ⟨Real.rpow_nonneg hx0.le _, ?_⟩
    apply (div_le_iff₀ hp0).2
    calc
      x = (x ^ ((40481 : ℝ) / 100000)) ^ 2 * x ^ ((9519 : ℝ) / 50000) := by
        rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
        norm_num
      _ ≤ _ := by gcongr

theorem theta3_sum_prime_count_error_le (x u v K H : ℝ)
    (hx : 1 < x) (hK : 0 ≤ K) (hH : 0 ≤ H) :
    let P := (Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000)))).filter
      (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ))
    let Q (p : ℕ) := (Nat.primesLE (Nat.floor (Real.sqrt (x / (p : ℝ))))).filter
      (fun q : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (q : ℝ))
    let R := (Nat.primesLE (Nat.floor (x ^ ((40481 : ℝ) / 100000)))).filter
      (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ))
    (∑ p ∈ R, (p : ℝ)⁻¹) ≤ H →
    (∀ p ∈ P, ∀ q ∈ Q p,
      |Real.log x / x *
          (((Finset.Icc (Nat.ceil (u * x / ((p : ℝ) * q)))
            (Nat.floor (v * x / ((p : ℝ) * q))))).filter Nat.Prime).card -
          (v - u) * ((p : ℝ) * q *
            (1 - Real.logb x (p : ℝ) - Real.logb x (q : ℝ)))⁻¹| ≤
        K / ((p : ℝ) * q * Real.log x) + Real.log x / x) →
    |Real.log x / x *
        (∑ p ∈ P, ∑ q ∈ Q p,
          ((((Finset.Icc (Nat.ceil (u * x / ((p : ℝ) * q)))
            (Nat.floor (v * x / ((p : ℝ) * q))))).filter Nat.Prime).card : ℝ)) -
        (v - u) * (∑ p ∈ P, ∑ q ∈ Q p,
          ((p : ℝ) * q *
            (1 - Real.logb x (p : ℝ) - Real.logb x (q : ℝ)))⁻¹)| ≤
      K / Real.log x * H ^ 2 +
        Real.log x / x * (x ^ ((40481 : ℝ) / 100000) + 1) ^ 2 := by
  classical
  dsimp only
  let P := (Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000)))).filter
    (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ))
  let Q (p : ℕ) := (Nat.primesLE (Nat.floor (Real.sqrt (x / (p : ℝ))))).filter
    (fun q : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (q : ℝ))
  let R := (Nat.primesLE (Nat.floor (x ^ ((40481 : ℝ) / 100000)))).filter
    (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ))
  let T := x ^ ((40481 : ℝ) / 100000) + 1
  let N (p q : ℕ) : ℝ := ((Finset.Icc (Nat.ceil (u * x / ((p : ℝ) * q)))
    (Nat.floor (v * x / ((p : ℝ) * q)))).filter Nat.Prime).card
  let W (p q : ℕ) : ℝ := ((p : ℝ) * q *
    (1 - Real.logb x (p : ℝ) - Real.logb x (q : ℝ)))⁻¹
  intro hmass hpoint
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hPR : P ⊆ R :=
    Finset.filter_subset_filter _ (Nat.primesBelow_mono (Nat.ceil_le_floor_add_one _))
  have hQR (p : ℕ) (hp : p ∈ P) : Q p ⊆ R :=
    Finset.filter_subset_filter _ (Nat.primesLE_mono
      (Nat.floor_mono (theta2_named_prime_geometry x hx p hp).2.2.2))
  have hrecip (S : Finset ℕ) (hS : S ⊆ R) : (∑ p ∈ S, (p : ℝ)⁻¹) ≤ H :=
    (Finset.sum_le_sum_of_subset_of_nonneg hS
      (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))).trans hmass
  have hRcard : (R.card : ℝ) ≤ T := by
    have hn : R.card ≤ Nat.floor (x ^ ((40481 : ℝ) / 100000)) + 1 :=
      (Finset.card_filter_le _ _).trans
        ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
    calc
      (R.card : ℝ) ≤ (Nat.floor (x ^ ((40481 : ℝ) / 100000)) + 1 : ℕ) := by
        exact_mod_cast hn
      _ ≤ T := by
        push_cast
        exact add_le_add (Nat.floor_le (Real.rpow_nonneg hx0.le _)) le_rfl
  have hPcard : (P.card : ℝ) ≤ T :=
    (Nat.cast_le.mpr (Finset.card_le_card hPR)).trans hRcard
  have hQcard (p : ℕ) (hp : p ∈ P) : ((Q p).card : ℝ) ≤ T :=
    (Nat.cast_le.mpr (Finset.card_le_card (hQR p hp))).trans hRcard
  have hdouble : (∑ p ∈ P, ∑ q ∈ Q p, (p : ℝ)⁻¹ * (q : ℝ)⁻¹) ≤ H ^ 2 := by
    calc
      _ = ∑ p ∈ P, (p : ℝ)⁻¹ * (∑ q ∈ Q p, (q : ℝ)⁻¹) := by
        simp_rw [Finset.mul_sum]
      _ ≤ ∑ p ∈ P, (p : ℝ)⁻¹ * H :=
        Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
          (hrecip _ (hQR p hp)) (inv_nonneg.mpr (Nat.cast_nonneg p))
      _ = (∑ p ∈ P, (p : ℝ)⁻¹) * H := by rw [Finset.sum_mul]
      _ ≤ H * H := mul_le_mul_of_nonneg_right (hrecip _ hPR) hH
      _ = H ^ 2 := by ring
  have hcards : (∑ p ∈ P, ((Q p).card : ℝ)) ≤ T ^ 2 := by
    calc
      _ ≤ ∑ _p ∈ P, T := Finset.sum_le_sum hQcard
      _ = (P.card : ℝ) * T := by simp
      _ ≤ T * T := mul_le_mul_of_nonneg_right hPcard hT
      _ = T ^ 2 := by ring
  change |Real.log x / x * (∑ p ∈ P, ∑ q ∈ Q p, N p q) -
    (v - u) * (∑ p ∈ P, ∑ q ∈ Q p, W p q)| ≤ _
  calc
    _ = |∑ p ∈ P, ∑ q ∈ Q p, (Real.log x / x * N p q - (v - u) * W p q)| := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ ≤ ∑ p ∈ P, |∑ q ∈ Q p, (Real.log x / x * N p q - (v - u) * W p q)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ P, ∑ q ∈ Q p, |Real.log x / x * N p q - (v - u) * W p q| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ P, ∑ q ∈ Q p, (K / ((p : ℝ) * q * Real.log x) + Real.log x / x) :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum (hpoint p hp)
    _ = K / Real.log x *
        (∑ p ∈ P, ∑ q ∈ Q p, (p : ℝ)⁻¹ * (q : ℝ)⁻¹) +
        Real.log x / x * (∑ p ∈ P, ((Q p).card : ℝ)) := by
      simp [Finset.sum_add_distrib, Finset.mul_sum, div_eq_mul_inv,
        mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left hdouble (div_nonneg hK hlog.le))
      (mul_le_mul_of_nonneg_left hcards (div_nonneg hlog.le hx0.le))

theorem theta3_sum_sqrt_strip_le (x C H : ℝ) (hx : 1 < x) (hC : 0 ≤ C) :
    let P := (Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000)))).filter
      (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ))
    let E (p : ℕ) : ℝ :=
      ∑ q ∈ (Nat.primesLE (Nat.floor (Real.sqrt (2 * (x / (p : ℝ)))))).filter
        (fun q : ℕ => Real.sqrt (x / (p : ℝ)) < (q : ℝ)),
        (Nat.primeCounting (Nat.floor (2 * (x / (p : ℝ)) / (q : ℝ))) : ℝ)
    (∑ p ∈ P, (p : ℝ)⁻¹) ≤ H →
    (∀ p ∈ P, Real.log (x / (p : ℝ)) / (x / (p : ℝ)) * E p ≤
      C / Real.log (x / (p : ℝ))) →
    Real.log x / x * (∑ p ∈ P, E p) ≤
      C / (((59519 : ℝ) / 100000) ^ 2 * Real.log x) * H := by
  classical
  dsimp only
  let P := (Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000)))).filter
    (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ))
  let E (p : ℕ) : ℝ :=
    ∑ q ∈ (Nat.primesLE (Nat.floor (Real.sqrt (2 * (x / (p : ℝ)))))).filter
      (fun q : ℕ => Real.sqrt (x / (p : ℝ)) < (q : ℝ)),
      (Nat.primeCounting (Nat.floor (2 * (x / (p : ℝ)) / (q : ℝ))) : ℝ)
  intro hmass hpoint
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos hx
  have hpair (p : ℕ) (hp : p ∈ P) :
      Real.log x / x * E p ≤
        C / (((59519 : ℝ) / 100000) ^ 2 * Real.log x) * (p : ℝ)⁻¹ := by
    let X := x / (p : ℝ)
    let L := Real.log x
    let D := Real.log X
    let b : ℝ := 59519 / 100000
    have hb : 0 < b := by norm_num [b]
    have hg := theta2_named_prime_geometry x hx p hp
    have hp0 : 0 < (p : ℝ) := hg.1
    have hX0 : 0 < X := by dsimp [X]; positivity
    have hlog : b * L ≤ D := hg.2.2.1
    have hD : 0 < D := lt_of_lt_of_le (mul_pos hb hL) hlog
    have hs : 0 ≤ L / ((p : ℝ) * D) := by positivity
    have hnorm : L / x * E p = L / ((p : ℝ) * D) * (D / X * E p) := by
      dsimp [X]
      field_simp
    have hsq : (b * L) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) hlog 2
    calc
      Real.log x / x * E p = L / ((p : ℝ) * D) * (D / X * E p) := hnorm
      _ ≤ L / ((p : ℝ) * D) * (C / D) :=
        mul_le_mul_of_nonneg_left (hpoint p hp) hs
      _ = C * L / ((p : ℝ) * D ^ 2) := by ring
      _ ≤ C * L / ((p : ℝ) * (b * L) ^ 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hsq hp0.le
      _ = C / (((59519 : ℝ) / 100000) ^ 2 * Real.log x) * (p : ℝ)⁻¹ := by
        change C * L / ((p : ℝ) * (b * L) ^ 2) = C / (b ^ 2 * L) * (p : ℝ)⁻¹
        field_simp
  calc
    _ = ∑ p ∈ P, Real.log x / x * E p := by rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ P, C / (((59519 : ℝ) / 100000) ^ 2 * Real.log x) * (p : ℝ)⁻¹ :=
      Finset.sum_le_sum hpair
    _ = C / (((59519 : ℝ) / 100000) ^ 2 * Real.log x) *
        (∑ p ∈ P, (p : ℝ)⁻¹) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)

theorem theta3_endpoint_envelope_tendsto :
    Filter.Tendsto
      (fun x : ℝ => Real.log x / x * (x ^ ((40481 : ℝ) / 100000) + 1) ^ 2)
      Filter.atTop (nhds 0) := by
  have hfirst := (isLittleO_log_rpow_atTop
    (by norm_num : (0 : ℝ) < 1 - 2 * ((40481 : ℝ) / 100000))).tendsto_div_nhds_zero
  have hsecond := (isLittleO_log_rpow_atTop
    (by norm_num : (0 : ℝ) < 1 - ((40481 : ℝ) / 100000))).tendsto_div_nhds_zero
  have hthird := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hsum : Filter.Tendsto
      (fun x : ℝ => Real.log x / x ^ (1 - 2 * ((40481 : ℝ) / 100000)) +
        2 * (Real.log x / x ^ (1 - ((40481 : ℝ) / 100000))) + Real.log x / x)
      Filter.atTop (nhds 0) := by
    simpa using (hfirst.add (hsecond.const_mul 2)).add hthird
  apply hsum.congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_sub hx, Real.rpow_sub hx, Real.rpow_one, two_mul, Real.rpow_add hx]
  field_simp
  ring

noncomputable def exceptionalPrimeDefect (x : ℝ) (j : Fin 2) :
    ArithmeticFunction ℝ := by
  classical
  let a : ℝ := 40481 / 100000
  let b : ℝ := 59519 / 100000
  let xi : ℝ := 9519 / 50000
  let uStar : ℝ := 1 - 4 * xi
  let alpha (p : ℕ) : ℝ := Real.logb x (p : ℝ)
  exact ⟨fun n =>
    if j.val = 0 then
      ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => Nat.primesLE n),
        ∑ r ∈ Finset.Icc 1 n,
          if (∏ i, p i) * r = n ∧ xi ≤ alpha (p 3) ∧
              alpha (p 3) < alpha (p 2) ∧
              alpha (p 2) < alpha (p 1) ∧
              alpha (p 1) < alpha (p 0) ∧ alpha (p 0) < a ∧
              alpha (p 0) + alpha (p 1) < a ∧
              b < alpha (p 1) + alpha (p 2) + alpha (p 3)
          then roughWeight (p 3 : ℝ) r else 0
    else
      ∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE n),
        if (∏ i, p i) = n ∧
            (∀ i, xi ≤ alpha (p i) ∧ alpha (p i) ≤ uStar) ∧
            alpha (p 1) < alpha (p 0) ∧
            alpha (p 1) < alpha (p 2) ∧
            alpha (p 0) + alpha (p 2) < a ∧
            b < alpha (p 0) + alpha (p 1) + alpha (p 3) ∧
            alpha (p 3) ≤ alpha (p 4)
        then 1 else 0, by simp⟩

noncomputable def exceptionalMassCoefficient (j : Fin 2) : ℝ := by
  classical
  let a : ℝ := 40481 / 100000
  let b : ℝ := 59519 / 100000
  let xi : ℝ := 9519 / 50000
  exact ∫ t : Fin 4 → ℝ,
    let alpha := Fin.snoc t (1 - ∑ i, t i)
    if (∀ i, xi ≤ alpha i) ∧
        (if j.val = 0 then
          alpha 3 ≤ alpha 2 ∧ alpha 2 ≤ alpha 1 ∧ alpha 1 ≤ alpha 0 ∧
          alpha 3 ≤ alpha 4 ∧ alpha 0 + alpha 1 ≤ a ∧
          b ≤ alpha 1 + alpha 2 + alpha 3
        else
          alpha 1 ≤ alpha 0 ∧ alpha 1 ≤ alpha 2 ∧ alpha 3 ≤ alpha 4 ∧
          alpha 0 + alpha 2 ≤ a ∧ b ≤ alpha 0 + alpha 1 + alpha 3)
    then (∏ i, alpha i)⁻¹ else 0

theorem roughWeight_nonneg (z : ℝ) (n : ℕ) : 0 ≤ roughWeight z n := by
  classical
  simp only [roughWeight, ArithmeticFunction.coe_mk]
  positivity

theorem exceptionalPrimeDefect_nonneg (x : ℝ) (j : Fin 2) (n : ℕ) :
    0 ≤ exceptionalPrimeDefect x j n := by
  classical
  simp only [exceptionalPrimeDefect, ArithmeticFunction.coe_mk]
  split_ifs with hj
  · exact Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun r hr =>
      ite_nonneg (roughWeight_nonneg _ _) le_rfl
  · exact Finset.sum_nonneg fun p hp => by positivity

theorem eventually_exceptional_large :
    ∀ᶠ x : ℝ in Filter.atTop,
      1 < x ∧ 2 * x < x ^ (6 * ((9519 : ℝ) / 50000)) := by
  have h := tendsto_rpow_atTop
    (by norm_num : (0 : ℝ) < 6 * ((9519 : ℝ) / 50000) - 1)
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ), h.eventually_gt_atTop 2] with x hx hh
  have hx0 : 0 < x := by linarith
  have heq : x ^ (6 * ((9519 : ℝ) / 50000)) =
      x * x ^ (6 * ((9519 : ℝ) / 50000) - 1) := by
    conv_lhs => rw [show (6 * ((9519 : ℝ) / 50000)) = 1 + (6 * ((9519 : ℝ) / 50000) - 1) by ring]
    rw [Real.rpow_add hx0, Real.rpow_one]
  exact ⟨hx, by rw [heq]; nlinarith⟩

theorem exceptional_residual_prime {x : ℝ} (hx : 1 < x)
    (hg : 2 * x < x ^ (6 * ((9519 : ℝ) / 50000)))
    {n : ℕ} (hlo : x ≤ (n : ℝ)) (hhi : (n : ℝ) ≤ 2 * x)
    (p : Fin 4 → ℕ) (hp : ∀ i, (p i).Prime) (r : ℕ)
    (heq : (∏ i, p i) * r = n)
    (h0 : ((9519 : ℝ) / 50000) ≤ Real.logb x (p 3 : ℝ))
    (h32 : Real.logb x (p 3 : ℝ) < Real.logb x (p 2 : ℝ))
    (h21 : Real.logb x (p 2 : ℝ) < Real.logb x (p 1 : ℝ))
    (h10 : Real.logb x (p 1 : ℝ) < Real.logb x (p 0 : ℝ))
    (hs : Real.logb x (p 0 : ℝ) + Real.logb x (p 1 : ℝ) < (40481 : ℝ) / 100000)
    (hr : r ≠ 0 ∧ ∀ q ∈ r.primeFactors, (p 3 : ℝ) ≤ (q : ℝ)) :
    r.Prime ∧ (p 3 : ℝ) ≤ (r : ℝ) := by
  classical
  have hx0 : 0 < x := by linarith
  have hpos (i : Fin 4) : 0 < (p i : ℝ) := Nat.cast_pos.mpr (hp i).pos
  have hlow : ∀ i : Fin 4, x ^ ((9519 : ℝ) / 50000) ≤ (p i : ℝ) := by
    intro i
    apply (Real.le_logb_iff_rpow_le hx (hpos i)).mp
    fin_cases i
    · change (9519 : ℝ) / 50000 ≤ Real.logb x (p 0 : ℝ)
      linarith
    · change (9519 : ℝ) / 50000 ≤ Real.logb x (p 1 : ℝ)
      linarith
    · change (9519 : ℝ) / 50000 ≤ Real.logb x (p 2 : ℝ)
      linarith
    · change (9519 : ℝ) / 50000 ≤ Real.logb x (p 3 : ℝ)
      exact h0
  have hn0 : 0 < (n : ℝ) := hx0.trans_le hlo
  have hrone : r ≠ 1 := by
    intro hr1
    have heqp : (∏ i, p i) = n := by simpa [hr1] using heq
    have hl : Real.logb x (n : ℝ) < 2 * ((40481 : ℝ) / 100000) := by
      rw [← heqp, Nat.cast_prod,
        Real.logb_prod Finset.univ (fun i : Fin 4 => (p i : ℝ))
          (fun i _ => (hpos i).ne')]
      simp only [Fin.sum_univ_four]
      linarith
    have hlt : (n : ℝ) < x ^ (2 * ((40481 : ℝ) / 100000)) :=
      (Real.logb_lt_iff_lt_rpow hx hn0).mp hl
    have hlx : x ^ (2 * ((40481 : ℝ) / 100000)) < x := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt hx
        (by norm_num : (2 * ((40481 : ℝ) / 100000)) < 1)
    exact (not_lt_of_ge hlo) (hlt.trans hlx)
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr.1
  have hrp : r.Prime := by
    by_contra hnp
    have hm := Nat.minFac_sq_le_self hrpos hnp
    have hmprime := Nat.minFac_prime hrone
    have hmem : r.minFac ∈ r.primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero hr.1).mpr ⟨hmprime, Nat.minFac_dvd r⟩
    have hmlo := hr.2 (Nat.minFac r) hmem
    have hrlo : (x ^ ((9519 : ℝ) / 50000)) ^ 2 ≤ (r : ℝ) := by
      have hmin : x ^ ((9519 : ℝ) / 50000) ≤ (r.minFac : ℝ) := (hlow 3).trans hmlo
      have hsquare : (r.minFac : ℝ) ^ 2 ≤ (r : ℝ) := by exact_mod_cast hm
      exact (pow_le_pow_left₀ (by positivity) hmin 2).trans hsquare
    have hfour : (x ^ ((9519 : ℝ) / 50000)) ^ 4 ≤ (∏ i, (p i : ℝ)) := by
      simpa using (Finset.prod_le_prod₀ (s := Finset.univ)
        (f := fun _ : Fin 4 => x ^ ((9519 : ℝ) / 50000))
        (g := fun i : Fin 4 => (p i : ℝ)) (by intro i hi; positivity)
        (fun i hi => hlow i))
    have hh : x ^ (6 * ((9519 : ℝ) / 50000)) ≤ (n : ℝ) := by
      have hm' := mul_le_mul hfour hrlo (by positivity) (by positivity)
      rw [← Nat.cast_prod, ← Nat.cast_mul, heq] at hm'
      have hxp : (x ^ ((9519 : ℝ) / 50000)) ^ (6 : ℕ) =
          x ^ (6 * ((9519 : ℝ) / 50000)) := by
        rw [← Real.rpow_mul_natCast hx0.le _ 6]
        norm_num [mul_comm]
      simpa only [← hxp, ← pow_add, show 4 + 2 = 6 from rfl] using hm'
    linarith
  have hrle : (p 3 : ℝ) ≤ (r : ℝ) := by
    simpa only using hr.2 r (hrp.mem_primeFactors_self)
  exact ⟨hrp, hrle⟩

theorem exceptionalPrimeDefect_zero_eq_five {x : ℝ} (hx : 1 < x)
    (hg : 2 * x < x ^ (6 * ((9519 : ℝ) / 50000)))
    {n : ℕ} (hlo : x ≤ (n : ℝ)) (hhi : (n : ℝ) ≤ 2 * x) :
    exceptionalPrimeDefect x 0 n =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE n),
        if (∏ i, p i) = n ∧
            (9519 : ℝ) / 50000 ≤ Real.logb x (p 3 : ℝ) ∧
            Real.logb x (p 3 : ℝ) < Real.logb x (p 2 : ℝ) ∧
            Real.logb x (p 2 : ℝ) < Real.logb x (p 1 : ℝ) ∧
            Real.logb x (p 1 : ℝ) < Real.logb x (p 0 : ℝ) ∧
            Real.logb x (p 0 : ℝ) < (40481 : ℝ) / 100000 ∧
            Real.logb x (p 0 : ℝ) + Real.logb x (p 1 : ℝ) < (40481 : ℝ) / 100000 ∧
            (59519 : ℝ) / 100000 < Real.logb x (p 1 : ℝ) +
              Real.logb x (p 2 : ℝ) + Real.logb x (p 3 : ℝ) ∧
            (p 3 : ℝ) ≤ (p 4 : ℝ)
        then (1 : ℝ) else 0 := by
  classical
  have hs : Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE n) =
      (Nat.primesLE n ×ˢ Fintype.piFinset (fun _ : Fin 4 => Nat.primesLE n)).map
        (Fin.snocEquiv (fun _ : Fin 5 => ℕ)).toEmbedding := by
    have he : Fin.init (fun _ : Fin 5 => Nat.primesLE n) =
        (fun _ : Fin 4 => Nat.primesLE n) := rfl
    simpa only [Finset.filter_true, he] using
      Finset.filter_piFinset_eq_map_snocEquiv
        (fun _ : Fin 5 => Nat.primesLE n) (fun _ : Fin 4 → ℕ => True)
  rw [hs, Finset.sum_map, Finset.sum_product, Finset.sum_comm]
  simp only [Equiv.toEmbedding_apply, Fin.snocEquiv_apply, Fin.prod_snoc]
  simp only [exceptionalPrimeDefect, ArithmeticFunction.coe_mk,
    Fin.val_zero]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' : ∀ i, (p i).Prime := fun i => (Nat.mem_primesLE.mp
    (Fintype.mem_piFinset.mp hp i)).2
  rw [Nat.primesLE_eq_filter_Icc_one, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r hr
  have h0a : (Fin.snoc p r : Fin 5 → ℕ) 0 = p 0 := rfl
  have h1a : (Fin.snoc p r : Fin 5 → ℕ) 1 = p 1 := rfl
  have h2a : (Fin.snoc p r : Fin 5 → ℕ) 2 = p 2 := rfl
  have h3a : (Fin.snoc p r : Fin 5 → ℕ) 3 = p 3 := rfl
  have h4a : (Fin.snoc p r : Fin 5 → ℕ) 4 = r := rfl
  simp only [h0a, h1a, h2a, h3a, h4a]
  by_cases h : (∏ i, p i) * r = n ∧
      (9519 : ℝ) / 50000 ≤ Real.logb x (p 3 : ℝ) ∧
      Real.logb x (p 3 : ℝ) < Real.logb x (p 2 : ℝ) ∧
      Real.logb x (p 2 : ℝ) < Real.logb x (p 1 : ℝ) ∧
      Real.logb x (p 1 : ℝ) < Real.logb x (p 0 : ℝ) ∧
      Real.logb x (p 0 : ℝ) < (40481 : ℝ) / 100000 ∧
      Real.logb x (p 0 : ℝ) + Real.logb x (p 1 : ℝ) < (40481 : ℝ) / 100000 ∧
      (59519 : ℝ) / 100000 < Real.logb x (p 1 : ℝ) +
        Real.logb x (p 2 : ℝ) + Real.logb x (p 3 : ℝ)
  · have hiff : (r ≠ 0 ∧ ∀ q ∈ r.primeFactors, (p 3 : ℝ) ≤ (q : ℝ)) ↔
        r.Prime ∧ (p 3 : ℝ) ≤ (r : ℝ) := by
      constructor
      · intro hrough
        exact exceptional_residual_prime hx hg hlo hhi p hp' r h.1 h.2.1
          h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2.1 hrough
      · rintro ⟨hprime, hbound⟩
        refine ⟨hprime.ne_zero, ?_⟩
        intro q hq
        have hqr : q = r := by simpa only [hprime.primeFactors, Finset.mem_singleton] using hq
        simpa only [hqr] using hbound
    rw [ite_eq_left h]
    change (if r ≠ 0 ∧ ∀ q ∈ r.primeFactors, (p 3 : ℝ) ≤ (q : ℝ)
      then (1 : ℝ) else 0) = _
    simp only [hiff]
    simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, ite_and]
  · simp only [← and_assoc] at h ⊢
    simp [h]

theorem sum_primeTuples_Icc {k : ℕ} (A B : ℕ) (g : (Fin k → ℕ) → ℝ) :
    (∑ n ∈ Finset.Icc A B,
      ∑ p ∈ Fintype.piFinset (fun _ : Fin k => Nat.primesLE n),
        if (∏ i, p i) = n then g p else 0) =
    ∑ p ∈ Fintype.piFinset (fun _ : Fin k => Nat.primesLE B),
      if (∏ i, p i) ∈ Finset.Icc A B then g p else 0 := by
  classical
  have hmem {p : Fin k → ℕ} {n : ℕ}
      (hp : p ∈ Fintype.piFinset (fun _ : Fin k => Nat.primesLE B))
      (hn : (∏ i, p i) = n) :
      p ∈ Fintype.piFinset (fun _ : Fin k => Nat.primesLE n) := by
    have h1 : ∀ i : Fin k, 1 ≤ p i := fun i =>
      (Nat.one_lt_of_mem_primesLE (Fintype.mem_piFinset.mp hp i)).le
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Nat.mem_primesLE.mpr
    refine ⟨?_, (Nat.prime_of_mem_primesLE (Fintype.mem_piFinset.mp hp i))⟩
    simpa [← hn] using
      (Finset.single_le_prod (s := (Finset.univ : Finset (Fin k)))
        (f := fun i : Fin k => p i) (fun i _ => h1 i) (Finset.mem_univ i))
  have hext (n : ℕ) (hn : n ≤ B) :
      (∑ p ∈ Fintype.piFinset (fun _ : Fin k => Nat.primesLE n),
        if (∏ i, p i) = n then g p else 0) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin k => Nat.primesLE B),
        if (∏ i, p i) = n then g p else 0 := by
    apply Finset.sum_subset
    · intro p hp
      exact Fintype.mem_piFinset.mpr (fun i => Nat.primesLE_mono hn
        (Fintype.mem_piFinset.mp hp i))
    · intro p hpB hpnot
      exact ite_eq_right (fun h => hpnot (hmem hpB h))
  rw [Finset.sum_congr rfl (fun n hn => hext n (Finset.mem_Icc.mp hn).2),
    Finset.sum_comm]
  exact Finset.sum_congr rfl (fun p _ => Finset.sum_ite_eq _ _ _)

theorem exceptionalPrimeDefect_zero_interval_as_tuple :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ u v : ℝ, 1 ≤ u → u ≤ v → v ≤ 2 →
        (∑ n ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x)),
          exceptionalPrimeDefect x (0 : Fin 2) n) =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE (Nat.floor (v * x))),
          if (∏ i, p i) ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x)) ∧
              (9519 : ℝ) / 50000 ≤ Real.logb x (p 3 : ℝ) ∧
              Real.logb x (p 3 : ℝ) < Real.logb x (p 2 : ℝ) ∧
              Real.logb x (p 2 : ℝ) < Real.logb x (p 1 : ℝ) ∧
              Real.logb x (p 1 : ℝ) < Real.logb x (p 0 : ℝ) ∧
              Real.logb x (p 0 : ℝ) < (40481 : ℝ) / 100000 ∧
              Real.logb x (p 0 : ℝ) + Real.logb x (p 1 : ℝ) < (40481 : ℝ) / 100000 ∧
              (59519 : ℝ) / 100000 < Real.logb x (p 1 : ℝ) +
                Real.logb x (p 2 : ℝ) + Real.logb x (p 3 : ℝ) ∧ (p 3 : ℝ) ≤ (p 4 : ℝ)
          then (1 : ℝ) else 0 := by
  classical
  filter_upwards [eventually_exceptional_large] with x hx
  intro u v hu huv hv
  have hux : x ≤ u * x := by nlinarith [hx.1]
  have hvx : 0 ≤ v * x := by nlinarith [hx.1]
  have hsum (n : ℕ) (hn : n ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x))) :=
    exceptionalPrimeDefect_zero_eq_five hx.1 hx.2
      (hux.trans (Nat.ceil_le.mp (Finset.mem_Icc.mp hn).1))
      ((Nat.le_floor_iff hvx).mp (Finset.mem_Icc.mp hn).2 |>.trans
        (mul_le_mul_of_nonneg_right hv (le_of_lt (by linarith : 0 < x))))
  rw [Finset.sum_congr rfl hsum]
  simp only [ite_and]
  rw [sum_primeTuples_Icc]

theorem pow_card_mul_add_sum_le_mul_prod {ι : Type*}
    (s : Finset ι) (d : ℝ) (y : ι → ℝ) (hd : 0 ≤ d)
    (hy : ∀ i ∈ s, 0 ≤ y i) :
    d ^ s.card * (d + ∑ i ∈ s, y i) ≤ d * ∏ i ∈ s, (d + y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hyi : 0 ≤ y i := hy i (by simp)
      have hys (a : ι) (ha : a ∈ s) : 0 ≤ y a := hy a (by simp [ha])
      have hs : 0 ≤ ∑ j ∈ s, y j := Finset.sum_nonneg hys
      have hpair : d * (d + (y i + ∑ j ∈ s, y j)) ≤
          (d + ∑ j ∈ s, y j) * (d + y i) := by
        nlinarith [mul_nonneg hs hyi]
      simp only [Finset.sum_insert hi, Finset.prod_insert hi,
        Finset.card_insert_of_notMem hi, pow_succ]
      calc
        d ^ s.card * d * (d + (y i + ∑ j ∈ s, y j))
            ≤ d ^ s.card * ((d + ∑ j ∈ s, y j) * (d + y i)) :=
              by simpa only [mul_assoc] using
                (mul_le_mul_of_nonneg_left hpair (pow_nonneg hd s.card))
        _ ≤ (d * ∏ j ∈ s, (d + y j)) * (d + y i) :=
              by
                simpa only [mul_assoc] using
                  (mul_le_mul_of_nonneg_right (ih hys) (add_nonneg hd hyi))
        _ = d * ((d + y i) * ∏ j ∈ s, (d + y j)) := by ring

theorem density_product_lower {f : Fin 5 → ℝ} (h : ∀ i, (9519 : ℝ) / 50000 ≤ f i)
    (hs : ∑ i, f i = 1) :
    ((9519 : ℝ) / 50000) ^ 4 * (1 - 4 * ((9519 : ℝ) / 50000)) ≤ ∏ i, f i := by
  have haux := pow_card_mul_add_sum_le_mul_prod (Finset.univ : Finset (Fin 5))
    ((9519 : ℝ) / 50000) (fun i => f i - 9519 / 50000)
    (by norm_num) (fun i _ => sub_nonneg.mpr (h i))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, hs,
    ← add_sub_assoc, add_sub_cancel_left] at haux
  norm_num at haux ⊢
  linarith

theorem coefficient_coord_continuous (i : Fin 5) :
    Continuous (fun t : Fin 4 → ℝ => (Fin.snoc t (1 - ∑ j, t j) : Fin 5 → ℝ) i) := by
  fun_prop

theorem coefficient_sum_one (t : Fin 4 → ℝ) :
    ∑ i, (Fin.snoc t (1 - ∑ k, t k) : Fin 5 → ℝ) i = 1 := by
  rw [Fin.sum_snoc]
  ring

theorem exceptionalCut_measurable (j : Fin 2) :
    MeasurableSet {t : Fin 4 → ℝ |
      let alpha : Fin 5 → ℝ := Fin.snoc t (1 - ∑ k, t k)
      (∀ i, (9519 : ℝ) / 50000 ≤ alpha i) ∧
        (if j.val = 0 then
          alpha 3 ≤ alpha 2 ∧ alpha 2 ≤ alpha 1 ∧ alpha 1 ≤ alpha 0 ∧
          alpha 3 ≤ alpha 4 ∧ alpha 0 + alpha 1 ≤ (40481 : ℝ) / 100000 ∧
          (59519 : ℝ) / 100000 ≤ alpha 1 + alpha 2 + alpha 3
        else
          alpha 1 ≤ alpha 0 ∧ alpha 1 ≤ alpha 2 ∧ alpha 3 ≤ alpha 4 ∧
          alpha 0 + alpha 2 ≤ (40481 : ℝ) / 100000 ∧
          (59519 : ℝ) / 100000 ≤ alpha 0 + alpha 1 + alpha 3)} := by
  classical
  by_cases hj : j.val = 0 <;>
    simp only [hj, ↓reduceIte, Set.ofPred_and, Set.ofPred_forall] <;>
    measurability

theorem exceptional_density_integrable (j : Fin 2) :
    Integrable (fun t : Fin 4 → ℝ =>
      let alpha := (Fin.snoc t (1 - ∑ i, t i) : Fin 5 → ℝ)
      if (∀ i, (9519 : ℝ) / 50000 ≤ alpha i) ∧
          (if j.val = 0 then
            alpha 3 ≤ alpha 2 ∧ alpha 2 ≤ alpha 1 ∧ alpha 1 ≤ alpha 0 ∧
            alpha 3 ≤ alpha 4 ∧ alpha 0 + alpha 1 ≤ (40481 : ℝ) / 100000 ∧
            (59519 : ℝ) / 100000 ≤ alpha 1 + alpha 2 + alpha 3
          else
            alpha 1 ≤ alpha 0 ∧ alpha 1 ≤ alpha 2 ∧ alpha 3 ≤ alpha 4 ∧
            alpha 0 + alpha 2 ≤ (40481 : ℝ) / 100000 ∧
            (59519 : ℝ) / 100000 ≤ alpha 0 + alpha 1 + alpha 3)
      then (∏ i, alpha i)⁻¹ else 0) volume := by
  classical
  let f : (Fin 4 → ℝ) → ℝ := fun t =>
    let alpha := (Fin.snoc t (1 - ∑ i, t i) : Fin 5 → ℝ)
    if (∀ i, (9519 : ℝ) / 50000 ≤ alpha i) ∧
        (if j.val = 0 then
          alpha 3 ≤ alpha 2 ∧ alpha 2 ≤ alpha 1 ∧ alpha 1 ≤ alpha 0 ∧
          alpha 3 ≤ alpha 4 ∧ alpha 0 + alpha 1 ≤ (40481 : ℝ) / 100000 ∧
          (59519 : ℝ) / 100000 ≤ alpha 1 + alpha 2 + alpha 3
        else
          alpha 1 ≤ alpha 0 ∧ alpha 1 ≤ alpha 2 ∧ alpha 3 ≤ alpha 4 ∧
          alpha 0 + alpha 2 ≤ (40481 : ℝ) / 100000 ∧
          (59519 : ℝ) / 100000 ≤ alpha 0 + alpha 1 + alpha 3)
    then (∏ i, alpha i)⁻¹ else 0
  change Integrable f volume
  have hmeas : Measurable f :=
    Measurable.ite (exceptionalCut_measurable j) (by fun_prop) measurable_const
  have hdpos : 0 < ((9519 : ℝ) / 50000) ^ 4 * (1 - 4 * ((9519 : ℝ) / 50000)) := by norm_num
  have hpoint (t : Fin 4 → ℝ) :
      0 ≤ f t ∧ f t ≤ (((9519 : ℝ) / 50000) ^ 4 * (1 - 4 * ((9519 : ℝ) / 50000)))⁻¹ := by
    have hcase (ht : ∀ i : Fin 5,
        (9519 : ℝ) / 50000 ≤ (Fin.snoc t (1 - ∑ k, t k) : Fin 5 → ℝ) i) :
        0 ≤ (∏ i, (Fin.snoc t (1 - ∑ k, t k) : Fin 5 → ℝ) i)⁻¹ ∧
          (∏ i, (Fin.snoc t (1 - ∑ k, t k) : Fin 5 → ℝ) i)⁻¹ ≤
            (((9519 : ℝ) / 50000) ^ 4 * (1 - 4 * ((9519 : ℝ) / 50000)))⁻¹ := by
      have hl := density_product_lower ht (coefficient_sum_one t)
      exact ⟨inv_nonneg.mpr (hdpos.le.trans hl), inv_anti₀ hdpos hl⟩
    dsimp only [f]
    by_cases hj : j.val = 0 <;> simp only [hj, ↓reduceIte]
    all_goals split_ifs with ht
    all_goals first | exact hcase ht.1 | exact ⟨le_rfl, (inv_pos.mpr hdpos).le⟩
  have hbox : Function.support f ⊆ Set.Icc (0 : Fin 4 → ℝ) 1 := by
    intro t ht
    have ht' : f t ≠ 0 := ht
    have hout : (∀ i : Fin 5,
        (9519 : ℝ) / 50000 ≤ (Fin.snoc t (1 - ∑ k, t k) : Fin 5 → ℝ) i) := by
      by_cases hj : j.val = 0 <;> simp only [f, hj, ↓reduceIte] at ht'
      all_goals split_ifs at ht' with hh
      all_goals first | exact hh.1 | exact (ht' rfl).elim
    have hg (i : Fin 5) : 0 ≤ (Fin.snoc t (1 - ∑ k, t k) : Fin 5 → ℝ) i :=
      (by norm_num : (0 : ℝ) ≤ 9519 / 50000) |>.trans (hout i)
    have hle (i : Fin 5) : (Fin.snoc t (1 - ∑ k, t k) : Fin 5 → ℝ) i ≤ 1 := by
      simpa [coefficient_sum_one t] using
        (Finset.single_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin 5))) => hg k)
          (Finset.mem_univ i))
    constructor
    · intro i
      simpa only [Pi.zero_apply, Fin.snoc_castSucc] using hg (Fin.castSucc i)
    · intro i
      simpa only [Pi.one_apply, Fin.snoc_castSucc] using hle (Fin.castSucc i)
  rw [← integrableOn_iff_integrable_of_support_subset hbox]
  refine Measure.integrableOn_of_bounded
    (M := (((9519 : ℝ) / 50000) ^ 4 * (1 - 4 * ((9519 : ℝ) / 50000)))⁻¹) ?_
    (hmeas.aestronglyMeasurable) ?_
  · exact isCompact_Icc.measure_ne_top
  · filter_upwards [] with t
    rw [Real.norm_eq_abs, abs_of_nonneg (hpoint t).1]
    exact (hpoint t).2

theorem exceptionalMassCoefficient_nonneg (j : Fin 2) : 0 ≤ exceptionalMassCoefficient j := by
  classical
  simp only [exceptionalMassCoefficient]
  apply integral_nonneg
  intro t
  simp only [Pi.zero_apply]
  by_cases hj : j.val = 0 <;> simp only [hj, ↓reduceIte]
  all_goals split_ifs with hh
  all_goals first
    | exact inv_nonneg.mpr (Finset.prod_nonneg (fun i _ =>
        (by norm_num : (0 : ℝ) ≤ 9519 / 50000) |>.trans (hh.1 i)))
    | exact le_rfl

theorem affine_hyperplane_null (c : Fin 4 → ℝ) (d : ℝ)
    (hc : ∃ i, c i ≠ 0) : volume {t : Fin 4 → ℝ | (∑ i, c i * t i) = d} = 0 := by
  classical
  let s : AffineSubspace ℝ (Fin 4 → ℝ) :=
    (affineSpan ℝ ({d} : Set ℝ)).comap (dotProductBilin ℝ ℝ c).toAffineMap
  have hneq : s ≠ ⊤ := by
    intro hs
    have he (t : Fin 4 → ℝ) : (∑ i, c i * t i) = d := by
      simpa [s, dotProduct] using
        (hs.symm ▸ AffineSubspace.mem_top ℝ (Fin 4 → ℝ) t : t ∈ s)
    have hd : d = 0 := by
      simpa only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, eq_comm] using
        he (0 : Fin 4 → ℝ)
    obtain ⟨i, hi⟩ := hc
    have hz := he (Pi.single i 1)
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hd] at hz
    exact hi hz
  simpa [s, Set.preimage, dotProduct] using Measure.addHaar_affineSubspace volume s hneq

theorem snoc_affine_boundary_null (e : Fin 5 → ℝ) (d : ℝ)
    (he : ∃ i j, e i ≠ e j) :
    volume {t : Fin 4 → ℝ | (∑ i, e i * (Fin.snoc t (1 - ∑ k, t k) : Fin 5 → ℝ) i) = d} = 0 := by
  classical
  have he' : ∃ i : Fin 4, e (Fin.castSucc i) ≠ e (Fin.last 4) := by
    by_contra h
    simp only [not_exists, not_not] at h
    obtain ⟨i, j, hij⟩ := he
    have hc (k : Fin 5) : e k = e (Fin.last 4) := by
      refine Fin.lastCases ?_ (fun k' => ?_) k
      · rfl
      · exact h k'
    exact hij ((hc i).trans (hc j).symm)
  apply Eq.trans _ (affine_hyperplane_null (fun i => e (Fin.castSucc i) - e (Fin.last 4))
    (d - e (Fin.last 4)) (by obtain ⟨i, hi⟩ := he'; exact ⟨i, sub_ne_zero.mpr hi⟩))
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  rw [Fin.sum_univ_castSucc (fun i : Fin 5 => e i * (Fin.snoc t (1 - ∑ k, t k) : Fin 5 → ℝ) i)]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hdist : (∑ i : Fin 4, (e i.castSucc - e (Fin.last 4)) * t i) =
      (∑ i : Fin 4, e i.castSucc * t i) - e (Fin.last 4) * (∑ i : Fin 4, t i) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hdist]
  constructor <;> intro h <;> linarith

open Classical in
theorem exceptionalPrimeDefect_one_interval_as_tuple (x u v : ℝ) :
    (∑ n ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x)),
      exceptionalPrimeDefect x (1 : Fin 2) n) =
    ∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE (Nat.floor (v * x))),
      if (∏ i, p i) ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x)) ∧
          (∀ i, (9519 : ℝ) / 50000 ≤ Real.logb x (p i : ℝ) ∧
            Real.logb x (p i : ℝ) ≤ 1 - 4 * ((9519 : ℝ) / 50000)) ∧
          Real.logb x (p 1 : ℝ) < Real.logb x (p 0 : ℝ) ∧
          Real.logb x (p 1 : ℝ) < Real.logb x (p 2 : ℝ) ∧
          Real.logb x (p 0 : ℝ) + Real.logb x (p 2 : ℝ) < (40481 : ℝ) / 100000 ∧
          (59519 : ℝ) / 100000 < Real.logb x (p 0 : ℝ) +
            Real.logb x (p 1 : ℝ) + Real.logb x (p 3 : ℝ) ∧
          Real.logb x (p 3 : ℝ) ≤ Real.logb x (p 4 : ℝ)
      then (1 : ℝ) else 0 := by
  simp only [exceptionalPrimeDefect, ArithmeticFunction.coe_mk, Fin.val_one,
    Nat.one_ne_zero, ite_false, ite_and]
  rw [sum_primeTuples_Icc]

theorem prime_five_mem_compact_band
    (x : ℝ) (hx : 1 < x)
    (hg : 2 ≤ x ^ ((6 : ℝ) / 25 - (1 - 4 * ((9519 : ℝ) / 50000))))
    (p : Fin 5 → ℕ) (hp : ∀ i, (p i).Prime)
    (hl : ∀ i, (9519 : ℝ) / 50000 ≤ Real.logb x (p i : ℝ))
    (hprod : ((∏ i, p i : ℕ) : ℝ) ≤ 2 * x) :
    ∀ i, p i ∈ (Finset.Icc (Nat.ceil (x ^ ((9519 : ℝ) / 50000)))
      (Nat.floor (x ^ ((6 : ℝ) / 25)))).filter Nat.Prime := by
  classical
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hpos (i : Fin 5) : 0 < (p i : ℝ) := Nat.cast_pos.mpr (hp i).pos
  have hPpos : 0 < ∏ i, (p i : ℝ) := Finset.prod_pos (fun i _ => hpos i)
  have hPupper : (∏ i, (p i : ℝ)) ≤ 2 * x := by
    simpa only [Nat.cast_prod] using hprod
  have hlog : Real.logb x (∏ i, (p i : ℝ)) = ∑ i, Real.logb x (p i : ℝ) :=
    Real.logb_prod Finset.univ (fun i : Fin 5 => (p i : ℝ))
      (fun i _ => (hpos i).ne')
  have hsum : (∑ i, Real.logb x (p i : ℝ)) ≤ Real.logb x 2 + 1 := by
    calc
      _ = Real.logb x (∏ i, (p i : ℝ)) := hlog.symm
      _ ≤ Real.logb x (2 * x) := Real.logb_le_logb_of_le hx hPpos hPupper
      _ = _ := by
        rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne',
          Real.logb_self_eq_one hx]
  have htwo : Real.logb x 2 ≤ (6 : ℝ) / 25 - (1 - 4 * ((9519 : ℝ) / 50000)) :=
    (Real.logb_le_iff_le_rpow hx (by norm_num : (0 : ℝ) < 2)).mpr hg
  have hu (i : Fin 5) : Real.logb x (p i : ℝ) ≤ (6 : ℝ) / 25 := by
    have hi := Finset.single_le_sum
      (s := Finset.univ) (f := fun j : Fin 5 => Real.logb x (p j : ℝ) - 9519 / 50000)
      (fun j _ => sub_nonneg.mpr (hl j)) (Finset.mem_univ i)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hi
    linarith only [hi, hsum, htwo]
  intro i
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hp i⟩
  · exact Nat.ceil_le.mpr ((Real.le_logb_iff_rpow_le hx (hpos i)).mp (hl i))
  · exact Nat.le_floor ((Real.logb_le_iff_le_rpow hx (hpos i)).mp (hu i))

open Classical in
theorem exceptionalPrimeDefect_interval_as_compact_tuple :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ j : Fin 2, ∀ u v : ℝ, 1 ≤ u → u ≤ v → v ≤ 2 →
        (∑ n ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x)),
          exceptionalPrimeDefect x j n) =
        let P : Finset ℕ :=
          (Finset.Icc (Nat.ceil (x ^ ((9519 : ℝ) / 50000)))
            (Nat.floor (x ^ ((6 : ℝ) / 25)))).filter Nat.Prime
        ∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => P),
          let alpha : Fin 5 → ℝ := fun i => Real.logb x (p i : ℝ)
          if (∏ i, p i) ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x)) ∧
              (if j.val = 0 then
                (9519 : ℝ) / 50000 ≤ alpha 3 ∧
                alpha 3 < alpha 2 ∧ alpha 2 < alpha 1 ∧ alpha 1 < alpha 0 ∧
                alpha 0 < (40481 : ℝ) / 100000 ∧
                alpha 0 + alpha 1 < (40481 : ℝ) / 100000 ∧
                (59519 : ℝ) / 100000 < alpha 1 + alpha 2 + alpha 3 ∧
                (p 3 : ℝ) ≤ (p 4 : ℝ)
              else
                (∀ i, (9519 : ℝ) / 50000 ≤ alpha i ∧
                  alpha i ≤ 1 - 4 * ((9519 : ℝ) / 50000)) ∧
                alpha 1 < alpha 0 ∧ alpha 1 < alpha 2 ∧
                alpha 0 + alpha 2 < (40481 : ℝ) / 100000 ∧
                (59519 : ℝ) / 100000 < alpha 0 + alpha 1 + alpha 3 ∧
                alpha 3 ≤ alpha 4)
          then (1 : ℝ) else 0 := by
  have hg := tendsto_rpow_atTop (by norm_num :
    (0 : ℝ) < (6 : ℝ) / 25 - (1 - 4 * ((9519 : ℝ) / 50000)))
  filter_upwards [exceptionalPrimeDefect_zero_interval_as_tuple,
    Filter.eventually_gt_atTop (1 : ℝ), hg.eventually_ge_atTop 2] with x hzero hx hgap
  intro j u v hu huv hv
  let P : Finset ℕ :=
    (Finset.Icc (Nat.ceil (x ^ ((9519 : ℝ) / 50000)))
      (Nat.floor (x ^ ((6 : ℝ) / 25)))).filter Nat.Prime
  let Q : Finset ℕ := Nat.primesLE (Nat.floor (v * x))
  let C (k : Fin 2) (p : Fin 5 → ℕ) : Prop :=
    let alpha : Fin 5 → ℝ := fun i => Real.logb x (p i : ℝ)
    if k.val = 0 then
      (9519 : ℝ) / 50000 ≤ alpha 3 ∧
      alpha 3 < alpha 2 ∧ alpha 2 < alpha 1 ∧ alpha 1 < alpha 0 ∧
      alpha 0 < (40481 : ℝ) / 100000 ∧
      alpha 0 + alpha 1 < (40481 : ℝ) / 100000 ∧
      (59519 : ℝ) / 100000 < alpha 1 + alpha 2 + alpha 3 ∧
      (p 3 : ℝ) ≤ (p 4 : ℝ)
    else
      (∀ i, (9519 : ℝ) / 50000 ≤ alpha i ∧
        alpha i ≤ 1 - 4 * ((9519 : ℝ) / 50000)) ∧
      alpha 1 < alpha 0 ∧ alpha 1 < alpha 2 ∧
      alpha 0 + alpha 2 < (40481 : ℝ) / 100000 ∧
      (59519 : ℝ) / 100000 < alpha 0 + alpha 1 + alpha 3 ∧ alpha 3 ≤ alpha 4
  let w (p : Fin 5 → ℕ) : ℝ :=
    if (∏ i, p i) ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x)) ∧ C j p
    then 1 else 0
  change (∑ n ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x)),
    exceptionalPrimeDefect x j n) = ∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => P), w p
  have hsource : (∑ n ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x)),
      exceptionalPrimeDefect x j n) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => Q), w p := by
    fin_cases j
    · simpa [w, C, Q] using hzero u v hu huv hv
    · simpa [w, C, Q] using exceptionalPrimeDefect_one_interval_as_tuple x u v
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hv1 : 1 ≤ v := hu.trans huv
  have hvx : 0 ≤ v * x := mul_nonneg (zero_le_one.trans hv1) hx0.le
  have hBx : x ^ ((6 : ℝ) / 25) ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le
      (by norm_num : (6 : ℝ) / 25 ≤ 1)
  have hxvx : x ≤ v * x := by nlinarith
  have hPQ : P ⊆ Q := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hi, hprime⟩
    apply Nat.mem_primesLE.mpr
    exact ⟨(Finset.mem_Icc.mp hi).2.trans (Nat.floor_mono (hBx.trans hxvx)), hprime⟩
  have hsubset : Fintype.piFinset (fun _ : Fin 5 => P) ⊆
      Fintype.piFinset (fun _ : Fin 5 => Q) :=
    Fintype.piFinset_subset _ _ (fun _ => hPQ)
  calc
    _ = ∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => Q), w p := hsource
    _ = ∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => P), w p := by
      symm
      apply Finset.sum_subset hsubset
      intro p hpQ hpnot
      change (if (∏ i, p i) ∈
        Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x)) ∧ C j p then (1 : ℝ) else 0) = 0
      apply ite_eq_right
      intro h
      have hpprime : ∀ i, (p i).Prime := fun i =>
        Nat.prime_of_mem_primesLE (Fintype.mem_piFinset.mp hpQ i)
      have hpos (i : Fin 5) : 0 < (p i : ℝ) := Nat.cast_pos.mpr (hpprime i).pos
      have hl : ∀ i, (9519 : ℝ) / 50000 ≤ Real.logb x (p i : ℝ) := by
        by_cases hj : j.val = 0
        · have hc := h.2
          simp only [C, hj, ite_true] at hc
          rcases hc with ⟨h3, h32, h21, h10, _, _, _, h34⟩
          have hlog34 := Real.logb_le_logb_of_le hx (hpos 3) h34
          intro i
          fin_cases i
          · change (9519 : ℝ) / 50000 ≤ Real.logb x (p 0 : ℝ)
            exact h3.trans (h32.le.trans (h21.le.trans h10.le))
          · change (9519 : ℝ) / 50000 ≤ Real.logb x (p 1 : ℝ)
            exact h3.trans (h32.le.trans h21.le)
          · change (9519 : ℝ) / 50000 ≤ Real.logb x (p 2 : ℝ)
            exact h3.trans h32.le
          · change (9519 : ℝ) / 50000 ≤ Real.logb x (p 3 : ℝ)
            exact h3
          · change (9519 : ℝ) / 50000 ≤ Real.logb x (p 4 : ℝ)
            exact h3.trans hlog34
        · have hc := h.2
          simp only [C, hj, ite_false] at hc
          exact fun i => (hc.1 i).1
      have hupper : ((∏ i, p i : ℕ) : ℝ) ≤ 2 * x :=
        ((Nat.le_floor_iff hvx).mp (Finset.mem_Icc.mp h.1).2).trans
          (mul_le_mul_of_nonneg_right hv hx0.le)
      exact hpnot (Fintype.mem_piFinset.mpr
        (prime_five_mem_compact_band x hx hgap p hpprime hl hupper))

open Classical in
theorem prime_prefix_interval_log_geometry
    (x u v : ℝ) (hx : 1 < x) (hu : 1 ≤ u) (hv : v ≤ 2)
    (p : Fin 4 → ℕ)
    (hp : ∀ i, p i ∈
      (Finset.Icc (Nat.ceil (x ^ ((9519 : ℝ) / 50000)))
        (Nat.floor (x ^ ((6 : ℝ) / 25)))).filter Nat.Prime)
    (q : ℕ)
    (hprod : (∏ i, p i) * q ∈
      Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x))) :
    let t : Fin 4 → ℝ := fun i => Real.logb x (p i : ℝ)
    let P : ℝ := ∏ i, (p i : ℝ)
    let beta : ℝ := 1 - ∑ i, t i
    let w : ℝ := (q : ℝ) * P / x
    (∀ i, (9519 : ℝ) / 50000 ≤ t i ∧ t i ≤ (6 : ℝ) / 25) ∧
      0 < P ∧
      x ^ (4 * ((9519 : ℝ) / 50000)) ≤ P ∧ P ≤ x ^ ((24 : ℝ) / 25) ∧
      (1 : ℝ) / 25 ≤ beta ∧ beta ≤ 1 - 4 * ((9519 : ℝ) / 50000) ∧
      Real.logb x P = ∑ i, t i ∧
      u ≤ w ∧ w ≤ v ∧
      Real.logb x (q : ℝ) = beta + Real.log w / Real.log x ∧
      0 ≤ Real.log w / Real.log x ∧
      Real.log w / Real.log x ≤ Real.log 2 / Real.log x := by
  let t : Fin 4 → ℝ := fun i => Real.logb x (p i : ℝ)
  let P : ℝ := ∏ i, (p i : ℝ)
  let beta : ℝ := 1 - ∑ i, t i
  let w : ℝ := (q : ℝ) * P / x
  change (∀ i, (9519 : ℝ) / 50000 ≤ t i ∧ t i ≤ (6 : ℝ) / 25) ∧
    0 < P ∧ x ^ (4 * ((9519 : ℝ) / 50000)) ≤ P ∧ P ≤ x ^ ((24 : ℝ) / 25) ∧
    (1 : ℝ) / 25 ≤ beta ∧ beta ≤ 1 - 4 * ((9519 : ℝ) / 50000) ∧
    Real.logb x P = ∑ i, t i ∧ u ≤ w ∧ w ≤ v ∧
    Real.logb x (q : ℝ) = beta + Real.log w / Real.log x ∧
    0 ≤ Real.log w / Real.log x ∧
    Real.log w / Real.log x ≤ Real.log 2 / Real.log x
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hpos (i : Fin 4) : 0 < (p i : ℝ) :=
    Nat.cast_pos.mpr (Finset.mem_filter.mp (hp i)).2.pos
  have ht : ∀ i, (9519 : ℝ) / 50000 ≤ t i ∧ t i ≤ (6 : ℝ) / 25 := by
    intro i
    have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp (hp i)).1
    constructor
    · exact (Real.le_logb_iff_rpow_le hx (hpos i)).mpr (Nat.ceil_le.mp hi.1)
    · exact (Real.logb_le_iff_le_rpow hx (hpos i)).mpr
        ((Nat.le_floor_iff (Real.rpow_pos_of_pos hx0 _).le).mp hi.2)
  have hPpos : 0 < P := Finset.prod_pos (fun i _ => hpos i)
  have hlog : Real.logb x P = ∑ i, t i :=
    Real.logb_prod Finset.univ (fun i : Fin 4 => (p i : ℝ))
      (fun i _ => (hpos i).ne')
  have hsum : 4 * ((9519 : ℝ) / 50000) ≤ ∑ i, t i ∧
      (∑ i, t i) ≤ (24 : ℝ) / 25 := by
    simp only [Fin.sum_univ_four]
    constructor <;> linarith [(ht 0).1, (ht 1).1, (ht 2).1, (ht 3).1,
      (ht 0).2, (ht 1).2, (ht 2).2, (ht 3).2]
  have hPlo : x ^ (4 * ((9519 : ℝ) / 50000)) ≤ P :=
    (Real.le_logb_iff_rpow_le hx hPpos).mp (by rw [hlog]; exact hsum.1)
  have hPhi : P ≤ x ^ ((24 : ℝ) / 25) :=
    (Real.logb_le_iff_le_rpow hx hPpos).mp (by rw [hlog]; exact hsum.2)
  have hbetalo : (1 : ℝ) / 25 ≤ beta := by dsimp only [beta]; linarith [hsum.2]
  have hbetahi : beta ≤ 1 - 4 * ((9519 : ℝ) / 50000) := by
    dsimp only [beta]
    linarith [hsum.1]
  have huxpos : 0 < u * x := mul_pos (zero_lt_one.trans_le hu) hx0
  have hNpos : 0 < (∏ i, p i) * q :=
    (Nat.ceil_pos.mpr huxpos).trans_le (Finset.mem_Icc.mp hprod).1
  have hq0 : q ≠ 0 := by
    intro hq
    simp only [hq, mul_zero, lt_self_iff_false] at hNpos
  have hqpos : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
  have hvx : 0 ≤ v * x :=
    (Nat.pos_of_floor_pos (hNpos.trans_le (Finset.mem_Icc.mp hprod).2)).le
  have hlow : u * x ≤ (q : ℝ) * P := by
    simpa only [Nat.cast_mul, Nat.cast_prod, P, mul_comm] using
      Nat.ceil_le.mp (Finset.mem_Icc.mp hprod).1
  have hhigh : (q : ℝ) * P ≤ v * x := by
    simpa only [Nat.cast_mul, Nat.cast_prod, P, mul_comm] using
      (Nat.le_floor_iff hvx).mp (Finset.mem_Icc.mp hprod).2
  have hwlo : u ≤ w := (le_div_iff₀ hx0).mpr hlow
  have hwhi : w ≤ v := (div_le_iff₀ hx0).mpr hhigh
  have hwone : 1 ≤ w := hu.trans hwlo
  have hwtwo : w ≤ 2 := hwhi.trans hv
  have hwpos : 0 < w := zero_lt_one.trans_le hwone
  have hlogw : Real.logb x w = Real.logb x (q : ℝ) + (∑ i, t i) - 1 := by
    dsimp only [w]
    rw [Real.logb_div (mul_ne_zero hqpos.ne' hPpos.ne') hx0.ne',
      Real.logb_mul hqpos.ne' hPpos.ne', hlog, Real.logb_self_eq_one hx]
  have hlast : Real.logb x (q : ℝ) = beta + Real.log w / Real.log x := by
    change Real.logb x (q : ℝ) = beta + Real.logb x w
    dsimp only [beta]
    linarith [hlogw]
  refine ⟨ht, hPpos, hPlo, hPhi, hbetalo, hbetahi, hlog, hwlo, hwhi, hlast, ?_, ?_⟩
  · exact div_nonneg (Real.log_nonneg hwone) (Real.log_pos hx).le
  · exact div_le_div_of_nonneg_right (Real.log_le_log hwpos hwtwo) (Real.log_pos hx).le

theorem five_prime_product_not_prime (p : Fin 5 → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) :
    ¬Nat.Prime (∏ i, p i) := by
  rw [Fin.prod_univ_succ]
  refine Nat.not_prime_mul (hp 0).ne_one ?_
  intro h
  have hd : p (1 : Fin 5) ∣ ∏ i : Fin 4, p i.succ :=
    Finset.dvd_prod_of_mem (fun i : Fin 4 => p i.succ) (Finset.mem_univ 0)
  rw [h] at hd
  exact (hp 1).not_dvd_one hd

theorem five_prime_product_rough (z : ℝ) (p : Fin 5 → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) (hz : ∀ i, z ≤ (p i : ℝ))
    {n : ℕ} (hn : n = ∏ i, p i) :
    n ≠ 0 ∧ ∀ q ∈ n.primeFactors, z ≤ (q : ℝ) := by
  subst n
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => (hp i).ne_zero), ?_⟩
  intro q hq
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  obtain ⟨i, _, hqi⟩ :=
    (hqprime.prime.dvd_finsetProd_iff p).mp (Nat.dvd_of_mem_primeFactors hq)
  have heq : q = p i := (Nat.prime_dvd_prime_iff_eq hqprime (hp i)).mp hqi
  simpa only [heq] using hz i

theorem sum_five_prime_tuple_indicator_le
    (n : ℕ) (P : (Fin 5 → ℕ) → Prop) [DecidablePred P]
    (hprod : ∀ p ∈ Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE n),
      P p → (∏ i, p i) = n) :
    (∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE n),
      if P p then (1 : ℝ) else 0) ≤ 3125 := by
  classical
  rw [Finset.sum_boole]
  let S := Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE n)
  change ((S.filter P).card : ℝ) ≤ 3125
  suffices hcard : (S.filter P).card ≤ 3125 by exact_mod_cast hcard
  by_cases h : (S.filter P).Nonempty
  · obtain ⟨v, hv⟩ := h
    rcases Finset.mem_filter.mp hv with ⟨hvS, hvP⟩
    let R : Finset ℕ := Finset.univ.image v
    have hsubset : S.filter P ⊆ Fintype.piFinset (fun _ : Fin 5 => R) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqS, hqP⟩
      apply Fintype.mem_piFinset.mpr
      intro i
      have hqi : (q i).Prime :=
        Nat.prime_of_mem_primesLE (Fintype.mem_piFinset.mp hqS i)
      have hdiv : q i ∣ ∏ j, v j := by
        rw [hprod v hvS hvP, ← hprod q hqS hqP]
        exact Finset.dvd_prod_of_mem q (Finset.mem_univ i)
      obtain ⟨j, hj, hqj⟩ := hqi.prime.exists_mem_finset_dvd hdiv
      have hvj : (v j).Prime :=
        Nat.prime_of_mem_primesLE (Fintype.mem_piFinset.mp hvS j)
      exact Finset.mem_image.mpr
        ⟨j, hj, ((Nat.prime_dvd_prime_iff_eq hqi hvj).mp hqj).symm⟩
    have hR : R.card ≤ 5 := by
      simpa [R] using
        (Finset.card_image_le (s := (Finset.univ : Finset (Fin 5))) (f := v))
    calc
      (S.filter P).card ≤
          (Fintype.piFinset (fun _ : Fin 5 => R)).card :=
        Finset.card_le_card hsubset
      _ = R.card ^ 5 := Fintype.card_piFinset_const R 5
      _ ≤ 5 ^ 5 := Nat.pow_le_pow_left hR 5
      _ = 3125 := by norm_num
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

theorem five_prime_indicator_properties
    (n : ℕ) (z : ℝ) (P : (Fin 5 → ℕ) → Prop) [DecidablePred P]
    (hP : ∀ p ∈ Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE n),
      P p → (∏ i, p i) = n ∧ ∀ i, z ≤ (p i : ℝ)) :
    (n.Prime →
      (∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE n),
        if P p then (1 : ℝ) else 0) = 0) ∧
      ((∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE n),
        if P p then (1 : ℝ) else 0) ≠ 0 →
        n ≠ 0 ∧ ∀ q ∈ n.primeFactors, z ≤ (q : ℝ)) ∧
      (∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE n),
        if P p then (1 : ℝ) else 0) ≤ 3125 := by
  classical
  have hprime (p : Fin 5 → ℕ)
      (hp : p ∈ Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE n)) :
      ∀ i, (p i).Prime :=
    fun i => Nat.prime_of_mem_primesLE (Fintype.mem_piFinset.mp hp i)
  refine ⟨?_, ?_, sum_five_prime_tuple_indicator_le n P
    (fun p hp h => (hP p hp h).1)⟩
  · intro hn
    apply Finset.sum_eq_zero
    intro p hp
    by_cases h : P p
    · exfalso
      exact five_prime_product_not_prime p (hprime p hp)
        (by simpa only [(hP p hp h).1] using hn)
    · exact ite_eq_right h
  · intro hs
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    have h : P p := by
      by_contra h
      exact hne (ite_eq_right h)
    exact five_prime_product_rough z p (hprime p hp)
      (hP p hp h).2 (hP p hp h).1.symm

theorem exceptionalPrimeDefect_pointwise_properties
    {x : ℝ} (hx : 1 < x)
    (hg : 2 * x < x ^ (6 * ((9519 : ℝ) / 50000)))
    {n : ℕ} (hlo : x ≤ (n : ℝ)) (hhi : (n : ℝ) ≤ 2 * x) (j : Fin 2) :
    (n.Prime → exceptionalPrimeDefect x j n = 0) ∧
      (exceptionalPrimeDefect x j n ≠ 0 →
        n ≠ 0 ∧ ∀ p ∈ n.primeFactors,
          x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ)) ∧
      exceptionalPrimeDefect x j n ≤ 3125 := by
  classical
  fin_cases j
  · change (n.Prime → exceptionalPrimeDefect x 0 n = 0) ∧
      (exceptionalPrimeDefect x 0 n ≠ 0 → n ≠ 0 ∧ ∀ p ∈ n.primeFactors,
        x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ)) ∧
      exceptionalPrimeDefect x 0 n ≤ 3125
    rw [exceptionalPrimeDefect_zero_eq_five hx hg hlo hhi]
    apply five_prime_indicator_properties n (x ^ ((9519 : ℝ) / 50000))
    intro p hp h
    rcases h with ⟨hprod, hxi, h32, h21, h10, _, _, _, h34⟩
    have hprime (i : Fin 5) : (p i).Prime :=
      Nat.prime_of_mem_primesLE (Fintype.mem_piFinset.mp hp i)
    have hpos (i : Fin 5) : 0 < (p i : ℝ) := Nat.cast_pos.mpr (hprime i).pos
    have h3 : x ^ ((9519 : ℝ) / 50000) ≤ (p 3 : ℝ) :=
      (Real.le_logb_iff_rpow_le hx (hpos 3)).mp hxi
    refine ⟨hprod, ?_⟩
    intro i
    fin_cases i
    · apply (Real.le_logb_iff_rpow_le hx (hpos 0)).mp
      linarith
    · apply (Real.le_logb_iff_rpow_le hx (hpos 1)).mp
      linarith
    · apply (Real.le_logb_iff_rpow_le hx (hpos 2)).mp
      linarith
    · exact h3
    · exact h3.trans h34
  · let C (p : Fin 5 → ℕ) : Prop :=
      (∏ i, p i) = n ∧
        (∀ i, (9519 : ℝ) / 50000 ≤ Real.logb x (p i : ℝ) ∧
          Real.logb x (p i : ℝ) ≤ 1 - 4 * ((9519 : ℝ) / 50000)) ∧
        Real.logb x (p 1 : ℝ) < Real.logb x (p 0 : ℝ) ∧
        Real.logb x (p 1 : ℝ) < Real.logb x (p 2 : ℝ) ∧
        Real.logb x (p 0 : ℝ) + Real.logb x (p 2 : ℝ) < (40481 : ℝ) / 100000 ∧
        (59519 : ℝ) / 100000 < Real.logb x (p 0 : ℝ) +
          Real.logb x (p 1 : ℝ) + Real.logb x (p 3 : ℝ) ∧
        Real.logb x (p 3 : ℝ) ≤ Real.logb x (p 4 : ℝ)
    let S : ℝ := ∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE n),
      if C p then 1 else 0
    change (n.Prime → S = 0) ∧
      (S ≠ 0 → n ≠ 0 ∧ ∀ p ∈ n.primeFactors,
        x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ)) ∧ S ≤ 3125
    apply five_prime_indicator_properties n (x ^ ((9519 : ℝ) / 50000)) C
    intro p hp h
    rcases h with ⟨hprod, hlow, _⟩
    refine ⟨hprod, fun i => ?_⟩
    have hpos : 0 < (p i : ℝ) :=
      Nat.cast_pos.mpr
        (Nat.prime_of_mem_primesLE (Fintype.mem_piFinset.mp hp i)).pos
    exact (Real.le_logb_iff_rpow_le hx hpos).mp (hlow i).1

theorem eventually_literal_minorant_pointwise :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ n : ℕ,
      x ≤ (n : ℝ) → (n : ℝ) ≤ 2 * x →
      let rho : ℝ := (if n.Prime then 1 else 0) -
        exceptionalPrimeDefect x 0 n - exceptionalPrimeDefect x 1 n
      (n.Prime → rho = 1) ∧
        (¬n.Prime → rho ≤ 0) ∧
        (rho ≠ 0 → n ≠ 0 ∧
          ∀ p ∈ n.primeFactors, x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ)) ∧
        |rho| ≤ 6251 := by
  classical
  filter_upwards [eventually_exceptional_large] with x hx
  intro n hlo hhi
  dsimp only
  have h0 := exceptionalPrimeDefect_pointwise_properties hx.1 hx.2 hlo hhi 0
  have h1 := exceptionalPrimeDefect_pointwise_properties hx.1 hx.2 hlo hhi 1
  have hn0 := exceptionalPrimeDefect_nonneg x 0 n
  have hn1 := exceptionalPrimeDefect_nonneg x 1 n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hp
    simp [hp, h0.1 hp, h1.1 hp]
  · intro hp
    simp only [hp, ite_false, zero_sub]
    linarith
  · intro hrho
    by_cases hp : n.Prime
    · refine ⟨hp.ne_zero, ?_⟩
      intro p hpm
      have hpn : p = n := by
        simpa only [hp.primeFactors, Finset.mem_singleton] using hpm
      rw [hpn]
      have hpow : x ^ ((9519 : ℝ) / 50000) ≤ x := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hx.1.le
            (by norm_num : (9519 : ℝ) / 50000 ≤ 1)
      exact hpow.trans hlo
    · by_cases hzero : exceptionalPrimeDefect x 0 n = 0
      · have hone : exceptionalPrimeDefect x 1 n ≠ 0 := by
          intro heq
          exact hrho (by simp [hp, hzero, heq])
        exact h1.2.1 hone
      · exact h0.2.1 hzero
  · have hp0 : 0 ≤ (if n.Prime then (1 : ℝ) else 0) := by positivity
    have hp1 : (if n.Prime then (1 : ℝ) else 0) ≤ 1 := ite_le_one le_rfl zero_le_one
    apply abs_le.mpr
    constructor <;> linarith [h0.2.2, h1.2.2]

theorem real_primes_closed_compare (A B : ℝ) (hA : 0 ≤ A) :
    Nat.primesLE (Nat.floor B) \ Nat.primesLE (Nat.floor A) ⊆
      (Finset.Icc (Nat.ceil A) (Nat.floor B)).filter Nat.Prime ∧
    (Finset.Icc (Nat.ceil A) (Nat.floor B)).filter Nat.Prime ⊆
      insert (Nat.floor A) (Nat.primesLE (Nat.floor B) \ Nat.primesLE (Nat.floor A)) := by
  classical
  let S := Nat.primesLE (Nat.floor B) \ Nat.primesLE (Nat.floor A)
  let T := (Finset.Icc (Nat.ceil A) (Nat.floor B)).filter Nat.Prime
  have hST : S ⊆ T := by
    intro p hp
    obtain ⟨hpB, hpA⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpB, hp⟩ := Nat.mem_primesLE.mp hpB
    have hAp : Nat.floor A < p :=
      lt_of_not_ge fun h => hpA (Nat.mem_primesLE.mpr ⟨h, hp⟩)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr ((Nat.floor_lt hA).mp hAp).le, hpB⟩, hp⟩
  have hTS : T ⊆ insert (Nat.floor A) S := by
    intro p hp
    obtain ⟨hpI, hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hAp, hpB⟩ := Finset.mem_Icc.mp hpI
    by_cases hpA : p ≤ Nat.floor A
    · exact Finset.mem_insert.mpr
        (Or.inl (le_antisymm hpA ((Nat.floor_le_ceil A).trans hAp)))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mpr
        ⟨Nat.mem_primesLE.mpr ⟨hpB, hp⟩,
          fun h => hpA (Nat.mem_primesLE.mp h).1⟩))
  exact ⟨hST, hTS⟩

theorem abs_closed_prime_count_sub_primeCounting_le_one
    (A B : ℝ) (hA : 0 ≤ A) (hAB : A ≤ B) :
    |(((Finset.Icc (Nat.ceil A) (Nat.floor B)).filter Nat.Prime).card : ℝ) -
      ((Nat.primeCounting (Nat.floor B) : ℝ) -
        (Nat.primeCounting (Nat.floor A) : ℝ))| ≤ 1 := by
  classical
  let S := Nat.primesLE (Nat.floor B) \ Nat.primesLE (Nat.floor A)
  let T := (Finset.Icc (Nat.ceil A) (Nat.floor B)).filter Nat.Prime
  have hsub := Nat.primesLE_mono (Nat.floor_mono hAB)
  have hcard : S.card = Nat.primeCounting (Nat.floor B) -
      Nat.primeCounting (Nat.floor A) := by
    simp [S, Finset.card_sdiff_of_subset hsub]
  obtain ⟨hST, hTS⟩ := real_primes_closed_compare A B hA
  have hlo : (S.card : ℝ) ≤ (T.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hST
  have hhi : (T.card : ℝ) ≤ (S.card : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card hTS).trans
      (Finset.card_insert_le (Nat.floor A) S)
  have hmono := Nat.monotone_primeCounting (Nat.floor_mono hAB)
  have hcardR : (S.card : ℝ) = (Nat.primeCounting (Nat.floor B) : ℝ) -
      (Nat.primeCounting (Nat.floor A) : ℝ) := by
    rw [hcard, Nat.cast_sub hmono]
  change |(T.card : ℝ) - _| ≤ 1
  rw [← hcardR, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

theorem last_prime_count_uniform_error_of_primeCounting_bound
    (C Y0 : ℝ) (hC : 0 < C)
    (hpi : ∀ y : ℝ, Y0 ≤ y →
      |(Nat.primeCounting (Nat.floor y) : ℝ) - y / Real.log y| ≤
        C * y / (Real.log y) ^ 2) :
    ∃ K X0 : ℝ, 0 < K ∧ 1 < X0 ∧
      ∀ x : ℝ, X0 ≤ x →
      ∀ p ∈ (Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000)))).filter
        (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ)),
      ∀ u v : ℝ, 1 ≤ u → u ≤ v → v ≤ 2 →
      |Real.log x / x *
          (((Finset.Icc (Nat.ceil (u * x / (p : ℝ)))
            (Nat.floor (v * x / (p : ℝ)))).filter Nat.Prime).card : ℝ) -
          (v - u) * ((p : ℝ) * (1 - Real.logb x (p : ℝ)))⁻¹| ≤
        K / ((p : ℝ) * Real.log x) + Real.log x / x := by
  refine ⟨16 * (C + 1), Y0 ^ 2 + 2, by positivity, by nlinarith [sq_nonneg Y0], ?_⟩
  intro x hx p hpband u v hu huv hv
  have hx1 : 1 < x := by nlinarith [sq_nonneg Y0]
  have hx0 : 0 < x := by linarith
  have hYx : Y0 ^ 2 ≤ x := by linarith
  have hpprime := Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hpband).1
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hpa : (p : ℝ) < x ^ ((40481 : ℝ) / 100000) :=
    Nat.lt_ceil.mp (Nat.lt_of_mem_primesBelow (Finset.mem_filter.mp hpband).1)
  have hpsqrt : (p : ℝ) ≤ Real.sqrt x := by
    apply hpa.le.trans
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
  have hscale : 0 ≤ Real.log x / x := div_nonneg (Real.log_pos hx1).le hx0.le
  have hclosed := abs_closed_prime_count_sub_primeCounting_le_one
    (u * x / (p : ℝ)) (v * x / (p : ℝ))
    (by positivity) (by gcongr)
  have hclosed' := mul_le_mul_of_nonneg_left hclosed hscale
  rw [← abs_of_nonneg hscale, ← abs_mul] at hclosed'
  have huError := primeCounting_scaled_endpoint_error C Y0 x p u hC hpi
    hx1 hYx hp0 hpsqrt hu (huv.trans hv)
  have hvError := primeCounting_scaled_endpoint_error C Y0 x p v hC hpi
    hx1 hYx hp0 hpsqrt (hu.trans huv) hv
  let c := ((p : ℝ) * (1 - Real.logb x (p : ℝ)))⁻¹
  let U : ℝ := Nat.primeCounting (Nat.floor (u * x / (p : ℝ)))
  let V : ℝ := Nat.primeCounting (Nat.floor (v * x / (p : ℝ)))
  let N : ℝ := ((Finset.Icc (Nat.ceil (u * x / (p : ℝ)))
    (Nat.floor (v * x / (p : ℝ)))).filter Nat.Prime).card
  let s := Real.log x / x
  change |s * N - (v - u) * c| ≤ _
  have hdiff : |(s * V - v * c) - (s * U - u * c)| ≤
      16 * (C + 1) / ((p : ℝ) * Real.log x) := by
    calc
      _ ≤ |s * V - v * c| + |s * U - u * c| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          (abs_sub_le (s * V - v * c) 0 (s * U - u * c))
      _ ≤ 8 * (C + 1) / ((p : ℝ) * Real.log x) +
          8 * (C + 1) / ((p : ℝ) * Real.log x) := add_le_add hvError huError
      _ = 16 * (C + 1) / ((p : ℝ) * Real.log x) := by ring
  calc
    _ = |s * (N - (V - U)) + ((s * V - v * c) - (s * U - u * c))| := by
      congr 1
      ring
    _ ≤ |s * (N - (V - U))| + |(s * V - v * c) - (s * U - u * c)| :=
      abs_add_le _ _
    _ ≤ s + 16 * (C + 1) / ((p : ℝ) * Real.log x) :=
      (add_le_add) (by simpa only [mul_one, abs_of_nonneg hscale] using hclosed') hdiff
    _ = 16 * (C + 1) / ((p : ℝ) * Real.log x) + Real.log x / x := by ring

theorem siftedTheta_semiprime_interval_mass :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∀ᶠ x : ℝ in Filter.atTop,
        ∀ u v : ℝ, 1 ≤ u → u ≤ v → v ≤ 2 →
          |Real.log x / x *
              (∑ n ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x)),
                if ArithmeticFunction.cardFactors n = 2 then
                  siftedTheta x (1 : Fin 6) (fun _ => 1) n else 0) -
            (v - u) *
              (∫ t in ((9519 : ℝ) / 50000)..((40481 : ℝ) / 100000),
                (t * (1 - t))⁻¹)| ≤ epsilon := by
  classical
  intro epsilon hepsilon
  let I : ℝ := ∫ t in ((9519 : ℝ) / 50000)..((40481 : ℝ) / 100000),
    (t * (1 - t))⁻¹
  let S : ℝ → ℝ := fun x =>
    ∑ p ∈ (Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000)))).filter
      (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ)),
      ((p : ℝ) * (1 - Real.logb x (p : ℝ)))⁻¹
  have hS : Filter.Tendsto S Filter.atTop (nhds I) :=
    semiprime_weighted_prime_kernel_tendsto
  obtain ⟨C, c, hC, hc, N0, hN0, hExp⟩ :=
    exists_abs_chebyshevPsi_sub_natCast_le_exp_neg_sqrtLog
  obtain ⟨hK, hNat⟩ :=
    abs_psi_nat_sub_self_le_mul_div_log_of_exp_bound
      C c N0 hC hc hN0 hExp
  have hReal := abs_psi_sub_self_le_mul_div_log_of_nat_bound
    (2 * C / c ^ 2) N0 hK hN0 hNat
  obtain ⟨Cpi, Y0, hCpi, _, hpi⟩ :=
    exists_primeCounting_real_logSquare_error_of_psi_bound
      (2 * (2 * C / c ^ 2) + 1) (N0 : ℝ)
      (by positivity) (by exact_mod_cast hN0) hReal
  obtain ⟨K, X0, hKpos, hX0, hpoint⟩ :=
    last_prime_count_uniform_error_of_primeCounting_bound Cpi Y0 hCpi hpi
  have hfirst : Filter.Tendsto (fun x : ℝ => K / Real.log x * S x)
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (Real.tendsto_log_atTop.const_div_atTop K).mul hS
  have hdev : Filter.Tendsto (fun x : ℝ => |S x - I|) Filter.atTop (nhds 0) := by
    simpa only [sub_self, abs_zero] using (hS.sub_const I).abs
  have herror : Filter.Tendsto
      (fun x : ℝ => K / Real.log x * S x +
        Real.log x / x * (x ^ ((40481 : ℝ) / 100000) + 1) + |S x - I|)
      Filter.atTop (nhds 0) := by
    simpa only [zero_add] using (hfirst.add theta2_endpoint_envelope_tendsto).add hdev
  filter_upwards [Filter.eventually_ge_atTop X0, herror.eventually_lt_const hepsilon]
    with x hxX0 hxerror
  intro u v hu huv hv
  have hx : 1 < x := hX0.trans_le hxX0
  let A : ℝ := Real.log x / x *
    (∑ n ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x)),
      if ArithmeticFunction.cardFactors n = 2 then
        siftedTheta x (1 : Fin 6) (fun _ => 1) n else 0)
  change |A - (v - u) * I| ≤ epsilon
  have hmain : |A - (v - u) * S x| ≤ K / Real.log x * S x +
      Real.log x / x * (x ^ ((40481 : ℝ) / 100000) + 1) := by
    dsimp only [A]
    rw [theta2_semiprime_interval_eq_prime_counts x u v hx hu huv hv]
    exact theta2_sum_prime_count_error_le x u v K hx hKpos.le
      (fun p hp => hpoint x hxX0 p hp u v hu huv hv)
  have hprod : |(v - u) * (S x - I)| ≤ |S x - I| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith : v - u ≤ 1)
  calc
    |A - (v - u) * I| = |(A - (v - u) * S x) + (v - u) * (S x - I)| := by
      congr 1
      ring
    _ ≤ |A - (v - u) * S x| + |(v - u) * (S x - I)| := abs_add_le _ _
    _ ≤ K / Real.log x * S x +
        Real.log x / x * (x ^ ((40481 : ℝ) / 100000) + 1) + |S x - I| :=
      (add_le_add) hmain hprod
    _ ≤ epsilon := hxerror.le

theorem three_prime_bulk_pair_error
    (C Y0 b x p q u v : ℝ) (hC : 0 < C)
    (hpi : ∀ y : ℝ, Y0 ≤ y →
      |(Nat.primeCounting (Nat.floor y) : ℝ) - y / Real.log y| ≤
        C * y / (Real.log y) ^ 2)
    (hb : 0 < b) (hx : 1 < x) (hp : 0 < p) (hX : 1 < x / p)
    (hYx : Y0 ^ 2 ≤ x / p) (hq : 0 < q) (hqsqrt : q ≤ Real.sqrt (x / p))
    (hlog : b * Real.log x ≤ Real.log (x / p))
    (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ 2) :
    |Real.log x / x *
        (((Finset.Icc (Nat.ceil (u * x / (p * q)))
          (Nat.floor (v * x / (p * q)))).filter Nat.Prime).card : ℝ) -
        (v - u) * (p * q * (1 - Real.logb x p - Real.logb x q))⁻¹| ≤
      16 * (C + 1) / (b ^ 2 * p * q * Real.log x) + Real.log x / x := by
  let X := x / p
  let L := Real.log x
  let D := Real.log X
  let s := L / (p * D)
  let c := (q * (1 - Real.logb X q))⁻¹
  let U : ℝ := Nat.primeCounting (Nat.floor (u * X / q))
  let V : ℝ := Nat.primeCounting (Nat.floor (v * X / q))
  let N : ℝ := ((Finset.Icc (Nat.ceil (u * X / q))
    (Nat.floor (v * X / q))).filter Nat.Prime).card
  have hx0 : 0 < x := by linarith
  have hX0 : 0 < X := by dsimp [X]; positivity
  have hL : 0 < L := Real.log_pos hx
  have hD : 0 < D := Real.log_pos hX
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hscale : 0 ≤ D / X := by positivity
  have hclosed := abs_closed_prime_count_sub_primeCounting_le_one
    (u * X / q) (v * X / q) (by positivity) (by gcongr)
  have hclosed' : |D / X * (N - (V - U))| ≤ D / X := by
    rw [abs_mul, abs_of_nonneg hscale]
    exact (mul_le_mul_of_nonneg_left hclosed hscale).trans_eq (mul_one _)
  have eu := primeCounting_scaled_endpoint_error C Y0 X q u hC hpi
    hX hYx hq hqsqrt hu (huv.trans hv)
  have ev := primeCounting_scaled_endpoint_error C Y0 X q v hC hpi
    hX hYx hq hqsqrt (hu.trans huv) hv
  have ediff : |(D / X * V - v * c) - (D / X * U - u * c)| ≤
      16 * (C + 1) / (q * D) := by
    calc
      _ ≤ |D / X * V - v * c| + |D / X * U - u * c| := abs_sub _ _
      _ ≤ 8 * (C + 1) / (q * D) + 8 * (C + 1) / (q * D) :=
        (add_le_add) ev eu
      _ = _ := by ring
  have ebase : |D / X * N - (v - u) * c| ≤
      16 * (C + 1) / (q * D) + D / X := by
    calc
      _ = |D / X * (N - (V - U)) +
          ((D / X * V - v * c) - (D / X * U - u * c))| := by
        congr 1
        ring
      _ ≤ |D / X * (N - (V - U))| +
          |(D / X * V - v * c) - (D / X * U - u * c)| := abs_add_le _ _
      _ ≤ D / X + 16 * (C + 1) / (q * D) := add_le_add hclosed' ediff
      _ = _ := by ring
  have hDX : D = L - Real.log p := Real.log_div hx0.ne' hp.ne'
  have hlogq : Real.log q ≤ D / 2 := by
    have h := Real.log_le_log hq hqsqrt
    rw [Real.log_sqrt hX0.le] at h
    exact h
  have hDq : 0 < D - Real.log q := by linarith
  have hsmall : 1 - Real.logb X q = (D - Real.log q) / D :=
    one_sub_div hD.ne'
  have hlarge : 1 - Real.logb x p - Real.logb x q =
      (D - Real.log q) / L := by
    change 1 - Real.log p / L - Real.log q / L = _
    rw [hDX]
    field_simp
  have hmul : s * (D / X) = L / x := by
    dsimp [s, X]
    field_simp
  have hkernel : s * ((v - u) * c) =
      (v - u) * (p * q * (1 - Real.logb x p - Real.logb x q))⁻¹ := by
    dsimp [s, c]
    rw [hsmall, hlarge]
    field_simp
  have harg (w : ℝ) : w * X / q = w * x / (p * q) := by
    dsimp [X]
    field_simp
  have hsq : (b * L) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) hlog 2
  have ebound : s * (16 * (C + 1) / (q * D)) ≤
      16 * (C + 1) / (b ^ 2 * p * q * L) := by
    calc
      _ = 16 * (C + 1) * L / (p * q * D ^ 2) := by dsimp [s]; ring
      _ ≤ 16 * (C + 1) * L / (p * q * (b * L) ^ 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by field_simp
  have escaled : |s * (D / X * N - (v - u) * c)| ≤
      s * (16 * (C + 1) / (q * D) + D / X) := by
    rw [abs_mul, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left ebase hs
  have e : |L / x * N -
      (v - u) * (p * q * (1 - Real.logb x p - Real.logb x q))⁻¹| ≤
      16 * (C + 1) / (b ^ 2 * p * q * L) + L / x := by
    calc
      _ = |s * (D / X * N - (v - u) * c)| := by
        rw [← hkernel, ← hmul]
        congr 1
        ring
      _ ≤ s * (16 * (C + 1) / (q * D) + D / X) := escaled
      _ = s * (16 * (C + 1) / (q * D)) + L / x := by rw [mul_add, hmul]
      _ ≤ _ := add_le_add ebound le_rfl
  simpa only [N, L, harg] using e

theorem exists_count_prefix_error :
    ∃ C Y : ℝ, 0 < C ∧ 2 ≤ Y ∧
      ∀ y : ℝ, Y ≤ y →
        |(Nat.primeCounting (Nat.floor y) : ℝ) - y / Real.log y| ≤
          C * y / (Real.log y) ^ 2 := by
  obtain ⟨C, c, hC, hc, N0, hN0, hExp⟩ :=
    exists_abs_chebyshevPsi_sub_natCast_le_exp_neg_sqrtLog
  obtain ⟨hK, hNat⟩ :=
    abs_psi_nat_sub_self_le_mul_div_log_of_exp_bound
      C c N0 hC hc hN0 hExp
  have hReal := abs_psi_sub_self_le_mul_div_log_of_nat_bound
    (2 * C / c ^ 2) N0 hK hN0 hNat
  exact exists_primeCounting_real_logSquare_error_of_psi_bound
    (2 * (2 * C / c ^ 2) + 1) (N0 : ℝ)
    (by positivity) (by exact_mod_cast hN0) hReal

theorem scaled_prefix_error_margin (C Y x eta p w : ℝ) (hC : 0 < C)
    (hpi : ∀ y : ℝ, Y ≤ y → |(Nat.primeCounting (Nat.floor y) : ℝ) - y / Real.log y|
      ≤ C * y / (Real.log y) ^ 2)
    (heta : 0 < eta) (hx : 1 < x) (hY : Y ≤ x ^ eta)
    (hp : 0 < p) (hpX : p ≤ x ^ (1 - eta)) (hw : 1 ≤ w) (hw' : w ≤ 2) :
    |Real.log x / x * (Nat.primeCounting (Nat.floor (w * x / p)) : ℝ) -
       w * (p * (1 - Real.logb x p))⁻¹| ≤
        2 * (C + 1) / (p * eta ^ 2 * Real.log x) := by
  let L : ℝ := Real.log x
  let D : ℝ := L - Real.log p
  let t : ℝ := w * x / p
  have hx0 : 0 < x := by linarith
  have hw0 : 0 < w := by linarith
  have hL : 0 < L := Real.log_pos hx
  have hDlo : eta * L ≤ D := by
    have h := Real.log_le_log hp hpX
    rw [Real.log_rpow hx0] at h
    dsimp [L, D]
    linarith
  have hD : 0 < D := (mul_pos heta hL).trans_le hDlo
  have htY : Y ≤ t := by
    apply (le_div_iff₀ hp).2
    have heq : x ^ eta * x ^ (1 - eta) = x := by
      rw [← Real.rpow_add hx0]
      simp
    have hprod : Y * p ≤ x := by
      calc
        _ ≤ x ^ eta * x ^ (1 - eta) := mul_le_mul hY hpX hp.le (by positivity)
        _ = x := heq
    exact hprod.trans (by nlinarith)
  have hwlog0 : 0 ≤ Real.log w := Real.log_nonneg hw
  have hwlog1 : Real.log w ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos hw0
    linarith
  have htlogeq : Real.log t = D + Real.log w := by
    dsimp [t, D, L]
    rw [Real.log_div (mul_pos hw0 hx0).ne' hp.ne', Real.log_mul hw0.ne' hx0.ne']
    ring
  have htloglo : eta * L ≤ Real.log t := by rw [htlogeq]; linarith
  have htlog : 0 < Real.log t := lt_of_lt_of_le (mul_pos heta hL) htloglo
  have hsquare : (eta * L) ^ 2 ≤ (Real.log t) ^ 2 := by
    nlinarith [mul_self_le_mul_self (le_of_lt (mul_pos heta hL)) htloglo]
  have hprod : (eta * L) ^ 2 ≤ Real.log t * D := by
    nlinarith [mul_le_mul htloglo hDlo (le_of_lt (mul_pos heta hL)) (le_of_lt htlog)]
  have hscale0 : 0 ≤ L / x := by positivity
  have hpi' := mul_le_mul_of_nonneg_left (hpi t htY) hscale0
  have hcount :
      |L / x * (Nat.primeCounting (Nat.floor t) : ℝ) - L / x * (t / Real.log t)| ≤
        2 * C / (p * eta ^ 2 * L) := by
    calc
      _ = (L / x) * |(Nat.primeCounting (Nat.floor t) : ℝ) - t / Real.log t| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hscale0]
      _ ≤ (L / x) * (C * t / (Real.log t) ^ 2) := hpi'
      _ = C * w * L / (p * (Real.log t) ^ 2) := by
        dsimp [t]
        field_simp
      _ ≤ C * 2 * L / (p * (eta * L) ^ 2) := by
        apply div_le_div₀ (by positivity)
        · gcongr
        · positivity
        · exact mul_le_mul_of_nonneg_left hsquare hp.le
      _ = 2 * C / (p * eta ^ 2 * L) := by field_simp
  have hd : 1 - Real.logb x p = D / L := by
    change 1 - Real.log p / L = (L - Real.log p) / L
    field_simp
  have hmain : w * (p * (1 - Real.logb x p))⁻¹ = w * L / (p * D) := by
    rw [hd]
    field_simp
  have hshift :
      |L / x * (t / Real.log t) - w * (p * (1 - Real.logb x p))⁻¹| ≤
        2 / (p * eta ^ 2 * L) := by
    have hdiff : w * L / (p * D) - L / x * (t / Real.log t) =
        w * L * Real.log w / (p * (Real.log t * D)) := by
      rw [htlogeq]
      dsimp [t]
      have htlogD : 0 < D + Real.log w := by linarith
      field_simp [hp.ne', hD.ne', htlogD.ne', hx0.ne']
      dsimp only [D]
      ring
    rw [hmain, abs_sub_comm, hdiff, abs_of_nonneg (by positivity)]
    calc
      _ ≤ 2 * L / (p * (eta * L) ^ 2) := by
        apply div_le_div₀ (by positivity)
        · calc
            w * L * Real.log w ≤ 2 * L * 1 := by gcongr
            _ = 2 * L := by ring
        · positivity
        · exact mul_le_mul_of_nonneg_left hprod hp.le
      _ = 2 / (p * eta ^ 2 * L) := by field_simp
  calc
    _ ≤ |L / x * (Nat.primeCounting (Nat.floor t) : ℝ) -
          L / x * (t / Real.log t)| +
        |L / x * (t / Real.log t) - w * (p * (1 - Real.logb x p))⁻¹| := abs_sub_le _ _ _
    _ ≤ 2 * C / (p * eta ^ 2 * L) + 2 / (p * eta ^ 2 * L) := add_le_add hcount hshift
    _ = _ := by ring

theorem exists_closed_final_prime_uniform :
    ∃ K Y : ℝ, 0 < K ∧ 2 ≤ Y ∧
      ∀ eta x p u v : ℝ, 0 < eta → 1 < x → Y ≤ x ^ eta →
        0 < p → p ≤ x ^ (1 - eta) → 1 ≤ u → u ≤ v → v ≤ 2 →
        |Real.log x / x *
            (((Finset.Icc (Nat.ceil (u * x / p)) (Nat.floor (v * x / p))).filter
              Nat.Prime).card : ℝ) -
            (v - u) * (p * (1 - Real.logb x p))⁻¹| ≤
          K / (p * eta ^ 2 * Real.log x) + Real.log x / x := by
  obtain ⟨C, Y, hC, hY, hpi⟩ := exists_count_prefix_error
  refine ⟨4 * (C + 1), Y, by positivity, hY, ?_⟩
  intro eta x p u v heta hx hYx hp hpx hu huv hv
  have hx0 : 0 < x := by linarith
  have hu0 : 0 < u := by linarith
  have huv' : u * x / p ≤ v * x / p := by gcongr
  have hclosed := abs_closed_prime_count_sub_primeCounting_le_one (u * x / p) (v * x / p)
    (by positivity) huv'
  have hlx : 0 < Real.log x := Real.log_pos hx
  have hL : 0 < Real.log x / x := by positivity
  have hd :
      |(Real.log x / x *
          (((Finset.Icc (Nat.ceil (u * x / p)) (Nat.floor (v * x / p))).filter
              Nat.Prime).card : ℝ) -
        Real.log x / x * ((Nat.primeCounting (Nat.floor (v * x / p)) : ℝ) -
          (Nat.primeCounting (Nat.floor (u * x / p)) : ℝ)))| ≤ Real.log x / x := by
    calc
      _ = (Real.log x / x) *
        |((((Finset.Icc (Nat.ceil (u * x / p)) (Nat.floor (v * x / p))).filter
              Nat.Prime).card : ℝ) -
         ((Nat.primeCounting (Nat.floor (v * x / p)) : ℝ) -
            (Nat.primeCounting (Nat.floor (u * x / p)) : ℝ)))| := by
              rw [← mul_sub, abs_mul, abs_of_pos hL]
      _ ≤ (Real.log x / x) * 1 := mul_le_mul_of_nonneg_left hclosed hL.le
      _ = _ := by ring
  have hv' := scaled_prefix_error_margin C Y x eta p v hC hpi heta hx hYx hp hpx
    (by linarith) hv
  have hu' := scaled_prefix_error_margin C Y x eta p u hC hpi heta hx hYx hp hpx
    hu (huv.trans hv)
  have ht :
      |Real.log x / x *
            ((Nat.primeCounting (Nat.floor (v * x / p)) : ℝ) -
              (Nat.primeCounting (Nat.floor (u * x / p)) : ℝ)) -
         (v - u) * (p * (1 - Real.logb x p))⁻¹| ≤
            4 * (C + 1) / (p * eta ^ 2 * Real.log x) := by
    calc
      _ = |(Real.log x / x * (Nat.primeCounting (Nat.floor (v * x / p)) : ℝ) -
           v * (p * (1 - Real.logb x p))⁻¹) -
          (Real.log x / x * (Nat.primeCounting (Nat.floor (u * x / p)) : ℝ) -
           u * (p * (1 - Real.logb x p))⁻¹)| := by congr 1; ring
      _ ≤ _ := by
        calc
          _ ≤ _ := abs_sub _ _
          _ ≤ 2 * (C + 1) / (p * eta ^ 2 * Real.log x) +
            2 * (C + 1) / (p * eta ^ 2 * Real.log x) := add_le_add hv' hu'
          _ = _ := by ring
  calc
    _ = |(Real.log x / x *
          (((Finset.Icc (Nat.ceil (u * x / p)) (Nat.floor (v * x / p))).filter
              Nat.Prime).card : ℝ) -
          Real.log x / x * ((Nat.primeCounting (Nat.floor (v * x / p)) : ℝ) -
            (Nat.primeCounting (Nat.floor (u * x / p)) : ℝ))) +
        (Real.log x / x * ((Nat.primeCounting (Nat.floor (v * x / p)) : ℝ) -
            (Nat.primeCounting (Nat.floor (u * x / p)) : ℝ)) -
            (v - u) * (p * (1 - Real.logb x p))⁻¹)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hd ht).trans (le_of_eq (add_comm _ _)))

theorem abs_closed_recip_sub_prefix (A B : ℝ) (ha : 0 < A) (hab : A ≤ B) :
    |(∑ p ∈ (Finset.Icc (Nat.ceil A) (Nat.floor B)).filter Nat.Prime, (p : ℝ)⁻¹) -
      ((∑ p ∈ Nat.primesLE (Nat.floor B), (p : ℝ)⁻¹) -
        (∑ p ∈ Nat.primesLE (Nat.floor A), (p : ℝ)⁻¹))| ≤ A⁻¹ := by
  classical
  let S := Nat.primesLE (Nat.floor B) \ Nat.primesLE (Nat.floor A)
  let T := (Finset.Icc (Nat.ceil A) (Nat.floor B)).filter Nat.Prime
  let f : ℕ → ℝ := fun p => (p : ℝ)⁻¹
  have hf (k : ℕ) : 0 ≤ f k := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hmono := Nat.primesLE_mono (Nat.floor_mono hab)
  have hsum : (∑ p ∈ S, f p) = (∑ p ∈ Nat.primesLE (Nat.floor B), (p : ℝ)⁻¹) -
      (∑ p ∈ Nat.primesLE (Nat.floor A), (p : ℝ)⁻¹) := Finset.sum_sdiff_eq_sub hmono
  obtain ⟨hST, hTS⟩ := real_primes_closed_compare A B ha.le
  have hdiffsub : T \ S ⊆ {Nat.floor A} := by
    intro p hp
    obtain ⟨ht, hnot⟩ := Finset.mem_sdiff.mp hp
    cases Finset.mem_insert.mp (hTS ht) with
    | inl h => simpa only [Finset.mem_singleton] using h
    | inr h => exact (hnot h).elim
  have hcard : (T \ S).card ≤ 1 := by
    simpa using Finset.card_le_card hdiffsub
  have hdiff : (∑ p ∈ T \ S, f p) ≤ A⁻¹ := by
    have hpoint (p : ℕ) (hp : p ∈ T \ S) : f p ≤ A⁻¹ := by
      have hA : A ≤ (p : ℝ) := Nat.ceil_le.mp
        (Finset.mem_Icc.mp ((Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)).1
      exact inv_anti₀ ha hA
    have hb := Finset.sum_le_card_nsmul (T \ S) f (A⁻¹) hpoint
    calc
      _ ≤ (T \ S).card • A⁻¹ := hb
      _ ≤ _ := by simpa only [one_nsmul] using nsmul_le_nsmul_left (inv_nonneg.mpr ha.le) hcard
  change |(∑ p ∈ T, f p) - _| ≤ _
  rw [← hsum, ← Finset.sum_sdiff hST]
  rw [add_sub_cancel_right]
  rw [abs_of_nonneg (Finset.sum_nonneg (fun p _ => hf p))]
  exact hdiff

theorem exists_recip_band_error :
    ∃ D : ℝ, 0 < D ∧
      ∀ x : ℝ, 1 < x → 2 ≤ x ^ ((9519 : ℝ) / 50000) →
        ∀ a b : ℝ, 9519 / 50000 ≤ a → a ≤ b → b ≤ 6 / 25 →
          |(∑ p ∈ (Finset.Icc (Nat.ceil (x ^ a)) (Nat.floor (x ^ b))).filter Nat.Prime,
              (p : ℝ)⁻¹) - Real.log (b / a)| ≤
           2 * D / (((9519 : ℝ) / 50000) * Real.log x) + (x ^ ((9519 : ℝ) / 50000))⁻¹ := by
  obtain ⟨D, M, hD, hbound⟩ := exists_real_reciprocal_prefix
  refine ⟨D, hD, ?_⟩
  intro x hx hax a b ha hab hb
  have hx0 : 0 < x := by linarith
  have hL := Real.log_pos hx
  have hxi : 0 < (9519 : ℝ) / 50000 := by norm_num
  have ha0 : 0 < a := hxi.trans_le ha
  have hb0 : 0 < b := ha0.trans_le hab
  have hA : 2 ≤ x ^ a := hax.trans (Real.rpow_le_rpow_of_exponent_le hx.le ha)
  have hB : 2 ≤ x ^ b := hA.trans (Real.rpow_le_rpow_of_exponent_le hx.le hab)
  have hlogA : Real.log (x ^ a) = a * Real.log x := Real.log_rpow hx0 a
  have hlogB : Real.log (x ^ b) = b * Real.log x := Real.log_rpow hx0 b
  have hmain : Real.log (Real.log (x ^ b)) - Real.log (Real.log (x ^ a)) = Real.log (b / a) := by
    rw [hlogA, hlogB]
    rw [Real.log_mul hb0.ne' hL.ne', Real.log_mul ha0.ne' hL.ne', Real.log_div hb0.ne' ha0.ne']
    ring
  have hpreA := hbound (x ^ a) hA
  have hpreB := hbound (x ^ b) hB
  have hpre :
      |((∑ p ∈ Nat.primesLE (Nat.floor (x ^ b)), (p : ℝ)⁻¹) -
          (∑ p ∈ Nat.primesLE (Nat.floor (x ^ a)), (p : ℝ)⁻¹)) - Real.log (b / a)| ≤
        2 * D / (((9519 : ℝ) / 50000) * Real.log x) := by
    have hle (c : ℝ) (hc : 9519 / 50000 ≤ c) :
        D / Real.log (x ^ c) ≤ D / (((9519 : ℝ) / 50000) * Real.log x) := by
      rw [Real.log_rpow hx0]
      apply div_le_div_of_nonneg_left hD.le (mul_pos hxi hL)
      gcongr
    calc
      _ = |((∑ p ∈ Nat.primesLE (Nat.floor (x ^ b)), (p : ℝ)⁻¹) - Real.log (Real.log (x ^ b)) - M) -
          ((∑ p ∈ Nat.primesLE (Nat.floor (x ^ a)), (p : ℝ)⁻¹) -
            Real.log (Real.log (x ^ a)) - M)| := by
              rw [← hmain]; congr 1; ring
      _ ≤ _ := by
        calc
          _ ≤ _ := abs_sub _ _
          _ ≤ D / Real.log (x ^ b) + D / Real.log (x ^ a) := add_le_add hpreB hpreA
          _ ≤ D / (((9519 : ℝ) / 50000) * Real.log x) + D / (((9519 : ℝ) / 50000) * Real.log x) :=
            (add_le_add) (hle _ (ha.trans hab)) (hle _ ha)
          _ = _ := by ring
  calc
    _ ≤ |(∑ p ∈ (Finset.Icc (Nat.ceil (x ^ a)) (Nat.floor (x ^ b))).filter Nat.Prime, (p : ℝ)⁻¹) -
      ((∑ p ∈ Nat.primesLE (Nat.floor (x ^ b)), (p : ℝ)⁻¹) -
        (∑ p ∈ Nat.primesLE (Nat.floor (x ^ a)), (p : ℝ)⁻¹))| +
      |((∑ p ∈ Nat.primesLE (Nat.floor (x ^ b)), (p : ℝ)⁻¹) -
        (∑ p ∈ Nat.primesLE (Nat.floor (x ^ a)), (p : ℝ)⁻¹)) - Real.log (b / a)| := abs_sub_le _ _ _
    _ ≤ _ := by
      have hcls := abs_closed_recip_sub_prefix (x ^ a) (x ^ b)
        (Real.rpow_pos_of_pos hx0 _) (Real.rpow_le_rpow_of_exponent_le hx.le hab)
      have hxil := (Real.rpow_le_rpow_of_exponent_le hx.le ha)
      have hins : (x ^ a)⁻¹ ≤ (x ^ ((9519 : ℝ) / 50000))⁻¹ :=
        inv_anti₀ (by positivity) hxil
      linarith

theorem reciprocal_band_tendsto {a b : ℝ}
    (ha : (9519 : ℝ) / 50000 ≤ a) (hab : a ≤ b) (hb : b ≤ 6 / 25) :
    Tendsto (fun x : ℝ =>
      ∑ p ∈ (Finset.Icc (Nat.ceil (x ^ a)) (Nat.floor (x ^ b))).filter Nat.Prime, (p : ℝ)⁻¹)
      atTop (nhds (Real.log (b / a))) := by
  obtain ⟨D, hD, hbnd⟩ := exists_recip_band_error
  have he : Tendsto (fun x : ℝ => (2 * D / ((9519 : ℝ) / 50000) / Real.log x) +
      (x ^ ((9519 : ℝ) / 50000))⁻¹) atTop (nhds 0) := by
    simpa only [zero_add, Pi.inv_apply] using
      (Real.tendsto_log_atTop.const_div_atTop (2 * D / ((9519 : ℝ) / 50000))).add
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9519 / 50000)).inv_tendsto_atTop)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ he
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9519 / 50000)).eventually_ge_atTop 2]
    with x hx hscale
  simpa only [Real.dist_eq, div_div] using hbnd x hx hscale a b ha hab hb

theorem reciprocal_four_box_tendsto (a b : Fin 4 → ℝ)
    (ha : ∀ i, 9519 / 50000 ≤ a i) (hab : ∀ i, a i ≤ b i) (hb : ∀ i, b i ≤ 6 / 25) :
    Tendsto (fun x : ℝ =>
      ∑ p ∈ Fintype.piFinset (fun i : Fin 4 =>
        (Finset.Icc (Nat.ceil (x ^ (a i))) (Nat.floor (x ^ (b i)))).filter Nat.Prime),
            ∏ i, (p i : ℝ)⁻¹) atTop (nhds (∏ i, Real.log (b i / a i))) := by
  have hprod := tendsto_finsetProd (Finset.univ : Finset (Fin 4))
    (fun i _ => reciprocal_band_tendsto (ha i) (hab i) (hb i))
  simpa only [Finset.prod_univ_sum] using hprod

theorem five_prime_error_envelope (K : ℝ) :
    Tendsto (fun x : ℝ =>
      K / (Real.log x) *
        (∑ p ∈ (Finset.Icc (Nat.ceil (x ^ ((9519 : ℝ) / 50000)))
            (Nat.floor (x ^ ((6 : ℝ) / 25)))).filter Nat.Prime, (p : ℝ)⁻¹) ^ 4 +
      Real.log x / x * (Nat.floor (x ^ ((6 : ℝ) / 25)) : ℝ) ^ 4)
    atTop (nhds 0) := by
  have hH := reciprocal_band_tendsto (b := (6 : ℝ) / 25) (a := (9519 : ℝ) / 50000)
        (by norm_num) (by norm_num) (by norm_num)
  have hH4 := hH.pow 4
  have hsmall : Tendsto (fun x : ℝ => K / Real.log x) atTop (nhds 0) :=
    Real.tendsto_log_atTop.const_div_atTop K
  have hfirst := hsmall.mul hH4
  have hsecond : Tendsto
      (fun x : ℝ => Real.log x / x * (Nat.floor (x ^ ((6 : ℝ) / 25)) : ℝ) ^ 4)
      atTop (nhds 0) := by
    have hmaj := (isLittleO_log_rpow_atTop
      (by norm_num : (0 : ℝ) < 1-4 * ((6 : ℝ) / 25))).tendsto_div_nhds_zero
    apply squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      exact mul_nonneg (div_nonneg (Real.log_nonneg hx) (le_trans (by norm_num) hx))
        (pow_nonneg (Nat.cast_nonneg _) _)
    · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
      have hlog := Real.log_pos hx
      have hfl : ((Nat.floor (x ^ ((6 : ℝ) / 25)) : ℕ) : ℝ) ≤ x ^ ((6 : ℝ) / 25) :=
        Nat.floor_le (by positivity)
      have hx0 : 0 < x := by linarith
      have hpows : (x ^ ((6 : ℝ) / 25)) ^ 4 * (x ^ (1-4 * ((6 : ℝ) / 25))) = x := by
        rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
        norm_num
      calc
        _ ≤ Real.log x / x * (x ^ ((6 : ℝ) / 25)) ^ 4 := by
          gcongr
        _ = Real.log x / (x ^ (1-4 * ((6 : ℝ) / 25))) := by
          have hne : (x ^ (1-4 * ((6 : ℝ) / 25))) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
          rw [eq_div_iff hne]
          field_simp [hx0.ne']
          nlinarith [hpows]
  simpa only [zero_mul, zero_add] using hfirst.add hsecond

section
open Real Finset

set_option maxHeartbeats 4000000 in

theorem three_prime_inner_density_integrable {t : ℝ}
    (ht : t ∈ Set.Icc ((9519 : ℝ) / 50000) ((40481 : ℝ) / 100000)) :
    IntervalIntegrable (fun s : ℝ => (t * s * (1 - t - s))⁻¹) volume
      ((9519 : ℝ) / 50000) ((1 - t) / 2) := by
  apply ContinuousOn.intervalIntegrable
  have hcont : ContinuousOn (fun s : ℝ => t * s * (1 - t - s))
      (Set.uIcc ((9519 : ℝ) / 50000) ((1 - t) / 2)) := by fun_prop
  apply ContinuousOn.inv₀ hcont
  intro s hs
  rw [Set.uIcc_of_le (by linarith [ht.2] : (9519 : ℝ) / 50000 ≤ (1 - t) / 2)] at hs
  apply mul_ne_zero
  · apply mul_ne_zero <;> linarith [ht.1, hs.1]
  · linarith [ht.2, hs.2]

theorem three_prime_outer_density_integrable :
    IntervalIntegrable
      (fun t : ℝ => ∫ s in ((9519 : ℝ) / 50000)..((1 - t) / 2),
        (t * s * (1 - t - s))⁻¹) volume
      ((9519 : ℝ) / 50000) ((40481 : ℝ) / 100000) := by
  have hcont := HasDerivAt.continuousOn three_prime_coefficient_regular.1
  apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
  apply (hcont.div continuousOn_id (fun t ht => by
    change t ≠ 0
    linarith [ht.1])).congr
  intro t ht
  simpa only [Pi.div_apply, id_eq, div_div, mul_comm] using
    three_prime_inner_density_integral ht

end

theorem prime_reciprocal_sqrt_strip_le :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 4 ≤ X →
      (∑ q ∈ (Nat.primesLE (Nat.floor (Real.sqrt (2 * X)))).filter
          (fun q : ℕ => Real.sqrt X < (q : ℝ)), (q : ℝ)⁻¹) ≤
        (1 + 4 * C) / Real.log X := by
  classical
  obtain ⟨C, hC, herror⟩ := prime_second_error_bounded
  refine ⟨C, hC, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hA : 2 ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by nlinarith)
  have hAB : Real.sqrt X ≤ Real.sqrt (2 * X) := Real.sqrt_le_sqrt (by linarith)
  have hB : 2 ≤ Real.sqrt (2 * X) := hA.trans hAB
  have hLA : 0 < Real.log (Real.sqrt X) := Real.log_pos (by linarith)
  have hLB : 0 < Real.log (Real.sqrt (2 * X)) := Real.log_pos (by linarith)
  have hlogs : Real.log (Real.sqrt X) ≤ Real.log (Real.sqrt (2 * X)) :=
    Real.log_le_log (by linarith) hAB
  have hAbel := prime_band_abel_identity
    (Real.sqrt X) (Real.sqrt (2 * X)) hA hAB (fun _ => 1) (fun _ => 0)
    (fun t _ => hasDerivAt_const t 1) continuousOn_const
  simp only [one_div, mul_inv, ← div_eq_mul_inv, one_mul, zero_mul,
    intervalIntegral.integral_zero, sub_zero, integral_inv_div_log
      (one_lt_two.trans_le hA) (one_lt_two.trans_le hB)] at hAbel
  have hmain :
      Real.log (Real.log (Real.sqrt (2 * X))) -
          Real.log (Real.log (Real.sqrt X)) ≤ 1 / Real.log X := by
    rw [← Real.log_div hLB.ne' hLA.ne']
    calc
      Real.log (Real.log (Real.sqrt (2 * X)) / Real.log (Real.sqrt X)) ≤
          Real.log (Real.sqrt (2 * X)) / Real.log (Real.sqrt X) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hLB hLA)
      _ = Real.log 2 / Real.log X := by
        rw [Real.log_sqrt (by positivity), Real.log_sqrt hX0.le,
          Real.log_mul (by norm_num) hX0.ne']
        field_simp
        ring
      _ ≤ 1 / Real.log X := by
        apply div_le_div_of_nonneg_right _ hL.le
        have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
  have herrA : |primeSecondError (Real.sqrt X)| ≤ 2 * C / Real.log X := by
    calc
      _ ≤ C / Real.log (Real.sqrt X) := herror _ hA
      _ = 2 * C / Real.log X := by rw [Real.log_sqrt hX0.le]; ring
  have herrB : |primeSecondError (Real.sqrt (2 * X))| ≤ 2 * C / Real.log X := by
    calc
      _ ≤ C / Real.log (Real.sqrt (2 * X)) := herror _ hB
      _ ≤ C / Real.log (Real.sqrt X) := div_le_div_of_nonneg_left hC.le hLA hlogs
      _ = 2 * C / Real.log X := by rw [Real.log_sqrt hX0.le]; ring
  have ha := (abs_le.mp herrA).1
  have hb := (abs_le.mp herrB).2
  have hcombine : 1 / Real.log X + 2 * C / Real.log X + 2 * C / Real.log X =
      (1 + 4 * C) / Real.log X := by ring
  linarith

theorem primeCounting_sqrt_strip_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
      Real.log X / X *
          (∑ q ∈ (Nat.primesLE (Nat.floor (Real.sqrt (2 * X)))).filter
              (fun q : ℕ => Real.sqrt X < (q : ℝ)),
            (Nat.primeCounting (Nat.floor (2 * X / (q : ℝ))) : ℝ)) ≤
        C / Real.log X := by
  classical
  obtain ⟨CM, hCM, hMertens⟩ := prime_reciprocal_sqrt_strip_le
  obtain ⟨Y, hCheb⟩ := Filter.eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (ε := (1 : ℝ)) (by norm_num))
  have hK : 0 < Real.log 4 + 1 :=
    (add_pos) (Real.log_pos (by norm_num)) zero_lt_one
  refine ⟨4 * (Real.log 4 + 1) * (1 + 4 * CM), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    eventually_ge_atTop (Y ^ 2)] with X hX hY
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hsqrtY : Y ≤ Real.sqrt X := Real.le_sqrt_of_sq_le hY
  have hAB : Real.sqrt X ≤ Real.sqrt (2 * X) := Real.sqrt_le_sqrt (by linarith)
  have hpoint (q : ℕ)
      (hq : q ∈ (Nat.primesLE (Nat.floor (Real.sqrt (2 * X)))).filter
        (fun q : ℕ => Real.sqrt X < (q : ℝ))) :
      (Nat.primeCounting (Nat.floor (2 * X / (q : ℝ))) : ℝ) ≤
        4 * (Real.log 4 + 1) * X / ((q : ℝ) * Real.log X) := by
    have hqa := (Finset.mem_filter.mp hq).2
    have hq0 : 0 < (q : ℝ) := (Real.sqrt_pos.2 hX0).trans hqa
    have hqB : (q : ℝ) ≤ Real.sqrt (2 * X) :=
      (Nat.le_floor_iff (Real.sqrt_nonneg _)).1
        (Nat.le_of_mem_primesLE (Finset.mem_filter.mp hq).1)
    let y := 2 * X / (q : ℝ)
    have hBy : Real.sqrt (2 * X) ≤ y := by
      apply (le_div_iff₀ hq0).2
      calc
        Real.sqrt (2 * X) * (q : ℝ) ≤
            Real.sqrt (2 * X) * Real.sqrt (2 * X) :=
          mul_le_mul_of_nonneg_left hqB (Real.sqrt_nonneg _)
        _ = 2 * X := Real.mul_self_sqrt (by positivity)
    have hy0 : 0 < y := by dsimp [y]; positivity
    have hlogs : Real.log X / 2 ≤ Real.log y := by
      rw [← Real.log_sqrt hX0.le]
      exact Real.log_le_log (Real.sqrt_pos.2 hX0) (hAB.trans hBy)
    have hlogy : 0 < Real.log y := by linarith
    have hrecip : 1 / Real.log y ≤ 2 / Real.log X := by
      apply (div_le_div_iff₀ hlogy hL).2
      linarith
    calc
      (Nat.primeCounting (Nat.floor (2 * X / (q : ℝ))) : ℝ) ≤
          (Real.log 4 + 1) * y / Real.log y :=
        hCheb y (hsqrtY.trans (hAB.trans hBy))
      _ = ((Real.log 4 + 1) * y) * (1 / Real.log y) := by ring
      _ ≤ ((Real.log 4 + 1) * y) * (2 / Real.log X) :=
        mul_le_mul_of_nonneg_left hrecip (mul_nonneg hK.le hy0.le)
      _ = 4 * (Real.log 4 + 1) * X / ((q : ℝ) * Real.log X) := by
        dsimp [y]
        field_simp
        ring
  calc
    Real.log X / X *
        (∑ q ∈ (Nat.primesLE (Nat.floor (Real.sqrt (2 * X)))).filter
            (fun q : ℕ => Real.sqrt X < (q : ℝ)),
          (Nat.primeCounting (Nat.floor (2 * X / (q : ℝ))) : ℝ)) ≤
        Real.log X / X *
          (∑ q ∈ (Nat.primesLE (Nat.floor (Real.sqrt (2 * X)))).filter
              (fun q : ℕ => Real.sqrt X < (q : ℝ)),
            4 * (Real.log 4 + 1) * X / ((q : ℝ) * Real.log X)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpoint) (div_nonneg hL.le hX0.le)
    _ = 4 * (Real.log 4 + 1) *
        (∑ q ∈ (Nat.primesLE (Nat.floor (Real.sqrt (2 * X)))).filter
            (fun q : ℕ => Real.sqrt X < (q : ℝ)), (q : ℝ)⁻¹) := by
      simp [Finset.mul_sum, div_eq_mul_inv, mul_inv_rev, mul_assoc,
        mul_left_comm, mul_comm, hX0.ne', hL.ne']
    _ ≤ 4 * (Real.log 4 + 1) * ((1 + 4 * CM) / Real.log X) :=
      mul_le_mul_of_nonneg_left (hMertens X hX) (by positivity)
    _ = 4 * (Real.log 4 + 1) * (1 + 4 * CM) / Real.log X := by ring

theorem siftedTheta_three_prime_interval_mass :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∀ᶠ x : ℝ in Filter.atTop,
        ∀ u v : ℝ, 1 ≤ u → u ≤ v → v ≤ 2 →
          |Real.log x / x *
              (∑ n ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x)),
                if ArithmeticFunction.cardFactors n = 3 then
                  siftedTheta x (1 : Fin 6) (fun _ => 1) n else 0) -
            (v - u) *
              (∫ t in ((9519 : ℝ) / 50000)..((40481 : ℝ) / 100000),
                ∫ s in ((9519 : ℝ) / 50000)..((1 - t) / 2),
                  (t * s * (1 - t - s))⁻¹)| ≤ epsilon := by
  classical
  intro epsilon hepsilon
  let I : ℝ :=
    ∫ t in ((9519 : ℝ) / 50000)..((40481 : ℝ) / 100000),
      ∫ s in ((9519 : ℝ) / 50000)..((1 - t) / 2), (t * s * (1 - t - s))⁻¹
  let S : ℝ → ℝ := fun x =>
    ∑ p ∈ (Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000)))).filter
        (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ)),
      ∑ q ∈ (Nat.primesLE (Nat.floor (Real.sqrt (x / (p : ℝ))))).filter
          (fun q : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (q : ℝ)),
        ((p : ℝ) * (q : ℝ) *
          (1 - Real.logb x (p : ℝ) - Real.logb x (q : ℝ)))⁻¹
  have hS : Filter.Tendsto S Filter.atTop (nhds I) :=
    three_prime_weighted_prime_kernel_tendsto
  obtain ⟨C, c, hC, hc, N0, hN0, hExp⟩ :=
    exists_abs_chebyshevPsi_sub_natCast_le_exp_neg_sqrtLog
  obtain ⟨hK, hNat⟩ :=
    abs_psi_nat_sub_self_le_mul_div_log_of_exp_bound
      C c N0 hC hc hN0 hExp
  have hReal := abs_psi_sub_self_le_mul_div_log_of_nat_bound
    (2 * C / c ^ 2) N0 hK hN0 hNat
  obtain ⟨CP, Y0, hCP, _, hpi⟩ :=
    exists_primeCounting_real_logSquare_error_of_psi_bound
      (2 * (2 * C / c ^ 2) + 1) (N0 : ℝ)
      (by positivity) (by exact_mod_cast hN0) hReal
  obtain ⟨H, hH, hband⟩ :=
    eventually_prime_reciprocal_band_bounded
      ((9519 : ℝ) / 50000) ((40481 : ℝ) / 100000) (by norm_num) (by norm_num)
  obtain ⟨CS, hCS, hstrip⟩ := primeCounting_sqrt_strip_le
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 hstrip
  let b : ℝ := 59519 / 100000
  let K : ℝ := 16 * (CP + 1) / b ^ 2
  have hb : 0 < b := by norm_num [b]
  have hK0 : 0 < K := by dsimp [K]; positivity
  have hdev : Filter.Tendsto (fun x : ℝ => |S x - I|) Filter.atTop (nhds 0) := by
    simpa only [sub_self, abs_zero] using (hS.sub_const I).abs
  have herror : Filter.Tendsto
      (fun x : ℝ => (K * H ^ 2 + CS / b ^ 2 * H) / Real.log x +
        Real.log x / x * (x ^ ((40481 : ℝ) / 100000) + 1) ^ 2 + |S x - I|)
      Filter.atTop (nhds 0) := by
    simpa only [zero_add] using
      ((Real.tendsto_log_atTop.const_div_atTop (K * H ^ 2 + CS / b ^ 2 * H)).add
        theta3_endpoint_envelope_tendsto).add hdev
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ), hband,
    (tendsto_rpow_atTop hb).eventually_ge_atTop (max (Y0 ^ 2) T),
    herror.eventually_lt_const hepsilon] with x hx hxband hxlarge hxerror
  intro u v hu huv hv
  let P := (Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000)))).filter
    (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ))
  let Q (p : ℕ) := (Nat.primesLE (Nat.floor (Real.sqrt (x / (p : ℝ))))).filter
    (fun q : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (q : ℝ))
  let M : ℝ := ∑ n ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x)),
    if ArithmeticFunction.cardFactors n = 3 then
      siftedTheta x (1 : Fin 6) (fun _ => 1) n else 0
  let B : ℝ := ∑ p ∈ P, ∑ q ∈ Q p,
    (((Finset.Icc (Nat.ceil (u * x / ((p : ℝ) * (q : ℝ))))
      (Nat.floor (v * x / ((p : ℝ) * (q : ℝ))))).filter Nat.Prime).card : ℝ)
  let E : ℝ := ∑ p ∈ P,
    ∑ q ∈ (Nat.primesLE (Nat.floor (Real.sqrt (2 * (x / (p : ℝ)))))).filter
        (fun q : ℕ => Real.sqrt (x / (p : ℝ)) < (q : ℝ)),
      (Nat.primeCounting (Nat.floor (2 * (x / (p : ℝ)) / (q : ℝ))) : ℝ)
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos hx
  have hscale : 0 ≤ Real.log x / x := by positivity
  have hPx : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ H := by
    apply le_trans _ hxband
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset_filter _
        (Nat.primesBelow_mono (Nat.ceil_le_floor_add_one _))
    · intro p _ _
      positivity
  have hpoint (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ Q p) :
      |Real.log x / x *
          (((Finset.Icc (Nat.ceil (u * x / ((p : ℝ) * (q : ℝ))))
            (Nat.floor (v * x / ((p : ℝ) * (q : ℝ))))).filter Nat.Prime).card : ℝ) -
          (v - u) * ((p : ℝ) * (q : ℝ) *
            (1 - Real.logb x (p : ℝ) - Real.logb x (q : ℝ)))⁻¹| ≤
        K / ((p : ℝ) * (q : ℝ) * Real.log x) + Real.log x / x := by
    have hg := theta2_named_prime_geometry x hx p hp
    have hX : 1 < x / (p : ℝ) :=
      (Real.one_lt_rpow hx hb).trans_le hg.2.1
    have hY : Y0 ^ 2 ≤ x / (p : ℝ) :=
      ((le_max_left _ _).trans hxlarge).trans hg.2.1
    obtain ⟨hqP, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqhi, hqprime⟩ := Nat.mem_primesLE.mp hqP
    have hq0 : 0 < (q : ℝ) := by exact_mod_cast hqprime.pos
    have hqS : (q : ℝ) ≤ Real.sqrt (x / (p : ℝ)) :=
      (Nat.le_floor_iff (Real.sqrt_nonneg _)).mp hqhi
    have hpq := three_prime_bulk_pair_error CP Y0 b x p q u v hCP hpi
      hb hx hg.1 hX hY hq0 hqS hg.2.2.1 hu huv hv
    calc
      _ ≤ 16 * (CP + 1) / (b ^ 2 * (p : ℝ) * (q : ℝ) * Real.log x) +
          Real.log x / x := hpq
      _ = _ := by
        dsimp [K]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
  have hbulk : |Real.log x / x * B - (v - u) * S x| ≤
      K / Real.log x * H ^ 2 +
        Real.log x / x * (x ^ ((40481 : ℝ) / 100000) + 1) ^ 2 :=
    theta3_sum_prime_count_error_le x u v K H hx hK0.le hH.le hxband hpoint
  have hE : Real.log x / x * E ≤ CS / (b ^ 2 * Real.log x) * H := by
    apply theta3_sum_sqrt_strip_le x CS H hx hCS.le hPx
    intro p hp
    have hg := theta2_named_prime_geometry x hx p hp
    exact hT (x / (p : ℝ)) (((le_max_right _ _).trans hxlarge).trans hg.2.1)
  have hfinite := theta2_three_prime_interval_bulk_strip x u v hx hu huv hv
  have hrem0 : 0 ≤ M - B := hfinite.1
  have hrem : M - B ≤ E := by
    apply hfinite.2.trans
    apply Finset.sum_le_sum
    intro p _
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.monotone_filter_right _ (fun _ _ h => h.2)
    · intro q _ _
      positivity
  have hremScale : |Real.log x / x * M - Real.log x / x * B| ≤
      CS / (b ^ 2 * Real.log x) * H := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hscale, abs_of_nonneg hrem0]
    exact (mul_le_mul_of_nonneg_left hrem hscale).trans hE
  have hprod : |(v - u) * (S x - I)| ≤ |S x - I| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith : v - u ≤ 1)
  change |Real.log x / x * M - (v - u) * I| ≤ epsilon
  calc
    _ ≤ |Real.log x / x * M - Real.log x / x * B| +
        |Real.log x / x * B - (v - u) * S x| +
        |(v - u) * (S x - I)| := by
      simpa only [Real.dist_eq, ← mul_sub] using
        dist_triangle4 (Real.log x / x * M) (Real.log x / x * B)
          ((v - u) * S x) ((v - u) * I)
    _ ≤ CS / (b ^ 2 * Real.log x) * H +
        (K / Real.log x * H ^ 2 +
          Real.log x / x * (x ^ ((40481 : ℝ) / 100000) + 1) ^ 2) + |S x - I| :=
      (add_le_add) (add_le_add hremScale hbulk) hprod
    _ = (K * H ^ 2 + CS / b ^ 2 * H) / Real.log x +
        Real.log x / x * (x ^ ((40481 : ℝ) / 100000) + 1) ^ 2 + |S x - I| := by ring
    _ ≤ epsilon := hxerror.le

section

theorem exceptionalExponentLower_pos : 0 < exceptionalExponentLower := by
  norm_num [exceptionalExponentLower]

theorem exceptionalExponentLower_lt_upper :
    exceptionalExponentLower < exceptionalExponentUpper := by
  norm_num [exceptionalExponentLower, exceptionalExponentUpper]

noncomputable def exceptionalPrimeBand (x : ℝ) : Finset ℕ :=
  (Finset.Icc (Nat.ceil (x ^ exceptionalExponentLower))
    (Nat.floor (x ^ exceptionalExponentUpper))).filter Nat.Prime

noncomputable def exceptionalPrimeQuadruples (x : ℝ) : Finset (Fin 4 → ℕ) :=
  Fintype.piFinset (fun _ => exceptionalPrimeBand x)

noncomputable def reciprocalQuadrupleWeight (p : Fin 4 → ℕ) : ℝ := ∏ i, (p i : ℝ)⁻¹

theorem reciprocalQuadrupleWeight_nonneg (p : Fin 4 → ℕ) : 0 ≤ reciprocalQuadrupleWeight p := by
  dsimp [reciprocalQuadrupleWeight]
  exact Finset.prod_nonneg (by intro i _; exact inv_nonneg.mpr (Nat.cast_nonneg _))

noncomputable def primeQuadrupleExponentMeasure (x : ℝ) : FiniteMeasure (Fin 4 → ℝ) := by
  let d (p : Fin 4 → ℕ) : FiniteMeasure (Fin 4 → ℝ) :=
    ⟨Measure.dirac (primeQuadrupleExponents x p), by infer_instance⟩
  exact ∑ p ∈ exceptionalPrimeQuadruples x, Real.toNNReal (reciprocalQuadrupleWeight p) • d p

theorem mem_prime_rpow_interval_iff_logb_bounds {x : ℝ} (hx : 1 < x)
    {q : ℕ} (hq : q.Prime) (a b : ℝ) :
    q ∈ (Finset.Icc (Nat.ceil (x ^ a)) (Nat.floor (x ^ b))).filter Nat.Prime ↔
       a ≤ Real.logb x (q : ℝ) ∧ Real.logb x (q : ℝ) ≤ b := by
  have hx0 : 0 < x := by linarith
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  rw [Finset.mem_filter, Finset.mem_Icc, and_iff_left hq,
    Nat.ceil_le, Nat.le_floor_iff (Real.rpow_nonneg hx0.le _),
    Real.le_logb_iff_rpow_le hx hq0, Real.logb_le_iff_le_rpow hx hq0]

theorem primeQuadrupleExponents_mem_box {x : ℝ} (hx : 1 < x) {p : Fin 4 → ℕ}
    (hp : p ∈ exceptionalPrimeQuadruples x) : primeQuadrupleExponents x p ∈ (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper)) := by
  have common (i : Fin 4) :
      exceptionalExponentLower ≤ primeQuadrupleExponents x p i ∧
        primeQuadrupleExponents x p i ≤ exceptionalExponentUpper := by
    have m := Fintype.mem_piFinset.mp hp i
    exact (mem_prime_rpow_interval_iff_logb_bounds hx (Finset.mem_filter.mp m).2
      exceptionalExponentLower exceptionalExponentUpper).mp m
  exact ⟨fun i => (common i).1, fun i => (common i).2⟩

theorem integral_primeQuadrupleExponentMeasure (x : ℝ) (f : (Fin 4 → ℝ) → ℝ) :
    (∫ t, f t ∂(primeQuadrupleExponentMeasure x : Measure (Fin 4 → ℝ))) =
      ∑ p ∈ exceptionalPrimeQuadruples x,
        f (primeQuadrupleExponents x p) * reciprocalQuadrupleWeight p := by
  rw [primeQuadrupleExponentMeasure, FiniteMeasure.toMeasure_sum, integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro p _
    change (∫ a, f a ∂(Real.toNNReal (reciprocalQuadrupleWeight p) •
      Measure.dirac (primeQuadrupleExponents x p))) = _
    rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def,
      Real.coe_toNNReal _ (reciprocalQuadrupleWeight_nonneg p)]
    exact mul_comm _ _
  · intro p hp
    change Integrable f
      (Real.toNNReal (reciprocalQuadrupleWeight p) • Measure.dirac (primeQuadrupleExponents x p))
    apply Integrable.smul_measure_nnreal
    exact integrable_dirac (by finiteness)

open Classical in
theorem primeQuadrupleExponentMeasure_real (x : ℝ) (s : Set (Fin 4 → ℝ)) (hs : MeasurableSet s) :
    (primeQuadrupleExponentMeasure x : Measure (Fin 4 → ℝ)).real s =
      ∑ p ∈ exceptionalPrimeQuadruples x,
        if primeQuadrupleExponents x p ∈ s then reciprocalQuadrupleWeight p else 0 := by
  rw [← integral_indicator_one hs, integral_primeQuadrupleExponentMeasure]
  simp only [Set.indicator_apply, Pi.one_apply, ite_mul, one_mul, zero_mul]

theorem reciprocal_exponent_density_nonneg {t : Fin 4 → ℝ} (ht : t ∈ (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper))) : 0 ≤ (∏ i, t i)⁻¹ := by
  apply inv_nonneg.mpr
  exact Finset.prod_nonneg (by intro i _; exact exceptionalExponentLower_pos.le.trans (ht.1 i))

theorem continuousOn_reciprocal_exponent_density :
    ContinuousOn (fun t : Fin 4 → ℝ => (∏ i, t i)⁻¹) (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper)) := by
  apply (continuousOn_finsetProd (Finset.univ : Finset (Fin 4))
    (by intro i _; exact (continuous_apply i).continuousOn)).inv₀
  intro t ht
  exact Finset.prod_ne_zero_iff.mpr (by
    intro i _
    exact (exceptionalExponentLower_pos.trans_le (ht.1 i)).ne')

noncomputable def reciprocalExponentMeasure : FiniteMeasure (Fin 4 → ℝ) :=
  ⟨(volume.restrict (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper))).withDensity (fun t : Fin 4 → ℝ => ENNReal.ofReal ((∏ i, t i)⁻¹)), by
    apply isFiniteMeasure_withDensity_ofReal
    exact (continuousOn_reciprocal_exponent_density.integrableOn_compact isCompact_Icc).2⟩

theorem measurable_reciprocal_exponent_density :
    Measurable (fun t : Fin 4 → ℝ => ENNReal.ofReal ((∏ i, t i)⁻¹)) := by
  fun_prop

theorem setIntegral_reciprocalExponentMeasure (g : (Fin 4 → ℝ) → ℝ) (s : Set (Fin 4 → ℝ))
    (hs : MeasurableSet s) :
    (∫ t in s, g t ∂(reciprocalExponentMeasure : Measure (Fin 4 → ℝ))) =
      ∫ t in s ∩ (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper)), g t * (∏ i, t i)⁻¹ := by
  change (∫ t in s, g t ∂(volume.restrict (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper))).withDensity
    (fun t : Fin 4 → ℝ => ENNReal.ofReal ((∏ i, t i)⁻¹))) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul measurable_reciprocal_exponent_density
    (.of_forall (by intro t; exact ENNReal.ofReal_lt_top)) g hs,
    Measure.restrict_restrict hs]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (hs.inter measurableSet_Icc)] with t ht
  simp [ENNReal.toReal_ofReal (reciprocal_exponent_density_nonneg ht.2), smul_eq_mul, mul_comm]

theorem reciprocalExponentMeasure_real (s : Set (Fin 4 → ℝ)) (hs : MeasurableSet s) :
    (reciprocalExponentMeasure : Measure (Fin 4 → ℝ)).real s = ∫ t in s ∩ (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper)), (∏ i, t i)⁻¹ := by
  rw [← setIntegral_one_eq_measureReal, setIntegral_reciprocalExponentMeasure (fun _ => 1) s hs]
  simp

theorem reciprocalExponentMeasure_absolutelyContinuous_volume :
    (reciprocalExponentMeasure : Measure (Fin 4 → ℝ)) ≪ volume :=
  (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict

theorem integral_Icc_reciprocal_prod (a b : Fin 4 → ℝ) (hab : a ≤ b)
    (hapos : ∀ i, 0 < a i) :
    (∫ t : Fin 4 → ℝ in Set.Icc a b, (∏ i, t i)⁻¹) = ∏ i, Real.log (b i / a i) := by
  simp_rw [← Finset.prod_inv_distrib]
  rw [← Set.pi_univ_Icc, volume_pi,
    Measure.restrict_pi_pi (fun _ : Fin 4 => (volume : Measure ℝ))]
  rw [integral_fin_nat_prod_eq_prod (fun (_ : Fin 4) (r : ℝ) => r⁻¹)]
  apply Finset.prod_congr rfl
  intro i _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hab i)]
  exact integral_inv_of_pos (hapos i) ((hapos i).trans_le (hab i))

theorem tendsto_primeQuadrupleExponentMeasure_Icc (a b : Fin 4 → ℝ) :
    Filter.Tendsto (fun x : ℝ => (primeQuadrupleExponentMeasure x) (Set.Icc a b)) Filter.atTop
      (nhds (reciprocalExponentMeasure (Set.Icc a b))) := by
  apply NNReal.tendsto_coe.mp
  classical
  have hs : MeasurableSet (Set.Icc a b) := measurableSet_Icc
  let L : Fin 4 → ℝ := a ⊔ (fun _ => exceptionalExponentLower)
  let U : Fin 4 → ℝ := b ⊓ (fun _ => exceptionalExponentUpper)
  have hI : Set.Icc a b ∩ (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper)) = Set.Icc L U := by simp [L, U, Set.Icc_inter_Icc]
  by_cases good : L ≤ U
  · have hapos : ∀ i, 0 < L i := fun i =>
      exceptionalExponentLower_pos.trans_le (le_sup_right : exceptionalExponentLower ≤ L i)
    have hbup : ∀ i, U i ≤ exceptionalExponentUpper := fun i => inf_le_right
    have hlim : Filter.Tendsto
        (fun x : ℝ => ∑ p ∈ Fintype.piFinset (fun i : Fin 4 =>
          (Finset.Icc (Nat.ceil (x ^ L i)) (Nat.floor (x ^ U i))).filter Nat.Prime),
            ∏ i, (p i : ℝ)⁻¹) Filter.atTop (nhds (∏ i, Real.log (U i / L i))) :=
      reciprocal_four_box_tendsto _ _ (fun i => le_sup_right) good hbup
    have eqx : ∀ᶠ x : ℝ in Filter.atTop,
        (primeQuadrupleExponentMeasure x : Measure (Fin 4 → ℝ)).real (Set.Icc a b) =
        ∑ p ∈ Fintype.piFinset (fun i : Fin 4 =>
          (Finset.Icc (Nat.ceil (x ^ L i)) (Nat.floor (x ^ U i))).filter Nat.Prime),
            reciprocalQuadrupleWeight p := by
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
      have heq : (exceptionalPrimeQuadruples x).filter
          (fun p => primeQuadrupleExponents x p ∈ Set.Icc a b) =
          Fintype.piFinset (fun i : Fin 4 =>
            (Finset.Icc (Nat.ceil (x ^ L i)) (Nat.floor (x ^ U i))).filter Nat.Prime) := by
        ext p
        rw [Finset.mem_filter]
        simp only [exceptionalPrimeQuadruples, Fintype.mem_piFinset]
        by_cases hp : ∀ i, (p i).Prime
        · have hmem (i : Fin 4) (A B : ℝ) := mem_prime_rpow_interval_iff_logb_bounds hx (hp i) A B
          simp only [exceptionalPrimeBand, hmem, Set.mem_Icc, Pi.le_def,
            primeQuadrupleExponents, L, U,
            Pi.sup_apply, Pi.inf_apply, sup_le_iff, le_inf_iff, forall_and]
          tauto
        · simp only [exceptionalPrimeBand, Finset.mem_filter, forall_and, hp, and_false, false_and]
      rw [primeQuadrupleExponentMeasure_real x _ hs, ← heq]
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ => ite_cond_congr rfl
    have Hν := reciprocalExponentMeasure_real (Set.Icc a b) hs
    rw [hI, integral_Icc_reciprocal_prod L U good hapos] at Hν
    simp only [FiniteMeasure.measureReal_eq_coe_coeFn] at eqx Hν
    rw [← Hν] at hlim
    refine Filter.Tendsto.congr' ?_ hlim
    exact eqx.mono (fun _ e => e.symm)
  · have empty : Set.Icc a b ∩ (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper)) = ∅ := by
      rw [hI, Set.Icc_eq_empty_iff]
      exact good
    have eqx : ∀ᶠ x : ℝ in Filter.atTop,
        (primeQuadrupleExponentMeasure x : Measure (Fin 4 → ℝ)).real (Set.Icc a b) = 0 := by
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
      rw [primeQuadrupleExponentMeasure_real x _ hs]
      apply Finset.sum_eq_zero
      intro p hp
      rw [ite_eq_right]
      intro ht
      have : primeQuadrupleExponents x p ∈ Set.Icc a b ∩ (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper)) :=
        ⟨ht, primeQuadrupleExponents_mem_box hx hp⟩
      rw [empty] at this
      exact this
    have eqn : (reciprocalExponentMeasure : Measure (Fin 4 → ℝ)).real (Set.Icc a b) = 0 := by
      rw [reciprocalExponentMeasure_real (Set.Icc a b) hs, empty]
      simp
    simp only [FiniteMeasure.measureReal_eq_coe_coeFn] at eqx eqn
    simpa only [eqn] using
      (Filter.Tendsto.congr' (eqx.mono (fun _ hh => hh.symm))
        (tendsto_const_nhds (x := (0 : ℝ))))

theorem primeQuadrupleExponentMeasure_box {x : ℝ} (hx : 1 < x) :
    (primeQuadrupleExponentMeasure x) (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper)) = (primeQuadrupleExponentMeasure x).mass := by
  apply NNReal.coe_injective
  simp only [← FiniteMeasure.measureReal_eq_coe_coeFn, FiniteMeasure.mass]
  rw [primeQuadrupleExponentMeasure_real x (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper)) measurableSet_Icc,
    primeQuadrupleExponentMeasure_real x Set.univ MeasurableSet.univ]
  apply Finset.sum_congr rfl
  intro p hp
  simp [primeQuadrupleExponents_mem_box hx hp]

theorem reciprocalExponentMeasure_box :
    reciprocalExponentMeasure (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper)) = reciprocalExponentMeasure.mass := by
  apply NNReal.coe_injective
  simp only [← FiniteMeasure.measureReal_eq_coe_coeFn, FiniteMeasure.mass]
  rw [reciprocalExponentMeasure_real (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper)) measurableSet_Icc,
    reciprocalExponentMeasure_real Set.univ MeasurableSet.univ]
  simp

theorem reciprocalExponentMeasure_ne_zero : reciprocalExponentMeasure ≠ 0 := by
  apply (FiniteMeasure.mass_ne_zero_iff _).mp
  apply ne_of_gt
  apply (NNReal.coe_pos.mp ?_)
  have W := reciprocalExponentMeasure_real (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper)) measurableSet_Icc
  rw [Set.inter_self] at W
  have P := integral_Icc_reciprocal_prod (fun _ : Fin 4 => exceptionalExponentLower)
    (fun _ => exceptionalExponentUpper)
    (by intro i; exact exceptionalExponentLower_lt_upper.le) (fun _ => exceptionalExponentLower_pos)
  have hz : 0 < Real.log (exceptionalExponentUpper / exceptionalExponentLower) :=
    Real.log_pos ((lt_div_iff₀ exceptionalExponentLower_pos).mpr
      (by simpa using exceptionalExponentLower_lt_upper))
  rw [← reciprocalExponentMeasure_box]
  change 0 < (reciprocalExponentMeasure : Measure (Fin 4 → ℝ)).real (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper))
  rw [W, P]
  positivity

theorem tendsto_primeQuadrupleExponentMeasure :
    Filter.Tendsto primeQuadrupleExponentMeasure Filter.atTop (nhds reciprocalExponentMeasure) := by
  have hmass : Filter.Tendsto (fun x : ℝ => (primeQuadrupleExponentMeasure x).mass) Filter.atTop
      (nhds reciprocalExponentMeasure.mass) := by
    have h := tendsto_primeQuadrupleExponentMeasure_Icc (fun _ => exceptionalExponentLower)
      (fun _ => exceptionalExponentUpper)
    change Filter.Tendsto (fun x => (primeQuadrupleExponentMeasure x) (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper))) Filter.atTop
      (nhds (reciprocalExponentMeasure (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper)))) at h
    rw [reciprocalExponentMeasure_box] at h
    refine Filter.Tendsto.congr' ?_ h
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    exact (primeQuadrupleExponentMeasure_box hx)
  have nn := (FiniteMeasure.mass_ne_zero_iff reciprocalExponentMeasure).mpr
    reciprocalExponentMeasure_ne_zero
  have ev := (hmass.eventually_ne nn).mono fun x h =>
    (FiniteMeasure.mass_ne_zero_iff (primeQuadrupleExponentMeasure x)).mp h
  let S : Set (Set (Fin 4 → ℝ)) :=
    {s | ∃ a b : Fin 4 → ℝ, a ≤ b ∧ Set.Icc a b = s}
  have spi : IsPiSystem S := by
    rintro _ ⟨a, b, hab, rfl⟩ _ ⟨d, e, hde, rfl⟩ hne
    rw [Set.Icc_inter_Icc] at hne ⊢
    exact ⟨_, _, Set.nonempty_Icc.mp hne, rfl⟩
  have normals := spi.tendsto_probabilityMeasure_of_tendsto_of_mem
    (μ := fun x : ℝ => (primeQuadrupleExponentMeasure x).normalize)
    (ν := reciprocalExponentMeasure.normalize)
    (l := Filter.atTop)
    (by rintro _ ⟨a, b, _, rfl⟩; exact measurableSet_Icc)
    (by
      intro u hu x hx
      obtain ⟨r, hr, hru⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hx)
      refine ⟨Set.Icc (fun i => x i - r) (fun i => x i + r),
        ⟨_, _, by intro i; linarith, rfl⟩, ?_, ?_⟩
      · apply pi_Icc_mem_nhds <;> intro i <;> linarith
      · simpa [closedBall_pi x hr.le, Real.closedBall_eq_Icc, Set.pi_univ_Icc] using hru)
    (by
      rintro _ ⟨a, b, _, rfl⟩
      have key : Filter.Tendsto
          (fun x : ℝ => (primeQuadrupleExponentMeasure x).mass⁻¹ *
            ((primeQuadrupleExponentMeasure x) (Set.Icc a b)))
          Filter.atTop
            (nhds (reciprocalExponentMeasure.mass⁻¹ * reciprocalExponentMeasure (Set.Icc a b))) :=
        (hmass.inv₀ nn).mul (tendsto_primeQuadrupleExponentMeasure_Icc a b)
      rw [← FiniteMeasure.normalize_eq_of_ne_zero reciprocalExponentMeasure
        reciprocalExponentMeasure_ne_zero] at key
      refine Filter.Tendsto.congr' ?_ key
      filter_upwards [ev] with x hx
      exact ((primeQuadrupleExponentMeasure x).normalize_eq_of_ne_zero hx _).symm)
  exact FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass normals hmass

theorem tendsto_finiteMeasure_apply_of_null_frontier {Ω γ : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω] [Nonempty Ω]
    {l : Filter γ} {μs : γ → FiniteMeasure Ω} {ν : FiniteMeasure Ω}
    (h : Filter.Tendsto μs l (nhds ν)) {A : Set Ω}
    (hnul : (ν : Measure Ω) (frontier A) = 0) :
    Filter.Tendsto (fun i => μs i A) l (nhds (ν A)) := by
  classical
  by_cases hnz : ν = 0
  · subst ν
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_const_nhds (x := (0 : ℝ≥0))) (show Filter.Tendsto
          (fun i => (μs i).mass) l (nhds (0 : ℝ≥0)) by simpa using h.mass)
        (.of_forall (by intro i; exact bot_le))
        (.of_forall (by intro i; exact (μs i).apply_le_mass A))
  · have evp : Filter.Tendsto (fun i => (μs i).normalize) l (nhds ν.normalize) :=
        FiniteMeasure.tendsto_normalize_of_tendsto h hnz
    have he : (ν.normalize : Measure Ω) (frontier A) = 0 := by
      rw [ν.toMeasure_normalize_eq_of_ne_zero hnz, smul_apply, hnul]
      simp
    have evA := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto evp
      ((ν.normalize.null_iff_toMeasure_null _).mpr he)
    simpa only [← FiniteMeasure.self_eq_mass_mul_normalize] using (h.mass.mul evA)

noncomputable def exceptionalExponentClamp (t : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => max exceptionalExponentLower (min exceptionalExponentUpper (t i))

theorem exceptionalExponentClamp_mem_box (t : Fin 4 → ℝ) : exceptionalExponentClamp t ∈ (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper)) :=
  ⟨by intro i; exact le_max_left _ _,
         by intro i; exact max_le exceptionalExponentLower_lt_upper.le (min_le_left _ _)⟩

theorem continuous_exceptionalExponentClamp : Continuous exceptionalExponentClamp := by
  apply continuous_pi
  intro i
  exact continuous_const.max (continuous_const.min (continuous_apply i))

theorem exceptionalExponentClamp_eq_self_of_mem_box {t : Fin 4 → ℝ} (ht : t ∈ (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper))) :
    exceptionalExponentClamp t = t := by
  funext i
  dsimp [exceptionalExponentClamp]
  rw [min_eq_right (ht.2 i), max_eq_right (ht.1 i)]

noncomputable def extendFromExceptionalExponentBox (f : (Fin 4 → ℝ) → ℝ) (hf : ContinuousOn f (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper))) :
    (Fin 4 → ℝ) →ᵇ ℝ where
  toFun t := f (exceptionalExponentClamp t)
  continuous_toFun := hf.comp_continuous continuous_exceptionalExponentClamp
    exceptionalExponentClamp_mem_box
  map_bounded' := by
    apply Metric.isBounded_range_iff.mp
    apply ((isCompact_Icc.image_of_continuousOn hf).isBounded).subset
    rintro z ⟨t, rfl⟩
    exact ⟨exceptionalExponentClamp t, exceptionalExponentClamp_mem_box t, rfl⟩

open Classical in
theorem reciprocal_four_continuous_tendsto
    (f : (Fin 4 → ℝ) → ℝ)
    (hf : ContinuousOn f
      (Set.Icc (fun _ : Fin 4 => (9519 : ℝ) / 50000)
        (fun _ : Fin 4 => (6 : ℝ) / 25))) :
    Filter.Tendsto
      (fun x : ℝ =>
        let P : Finset ℕ :=
          (Finset.Icc (Nat.ceil (x ^ ((9519 : ℝ) / 50000)))
            (Nat.floor (x ^ ((6 : ℝ) / 25)))).filter Nat.Prime
        ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => P),
          f (fun i => Real.logb x (p i : ℝ)) * ∏ i, (p i : ℝ)⁻¹)
      Filter.atTop
      (nhds (∫ t in Set.Icc (fun _ : Fin 4 => (9519 : ℝ) / 50000)
          (fun _ : Fin 4 => (6 : ℝ) / 25), f t * (∏ i, t i)⁻¹)) := by
  change ContinuousOn f (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper)) at hf
  let F := extendFromExceptionalExponentBox f hf
  have hlim := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    tendsto_primeQuadrupleExponentMeasure F
  have hv : (∫ t, F t ∂(reciprocalExponentMeasure : Measure (Fin 4 → ℝ))) =
      ∫ t in Set.Icc (fun _ : Fin 4 => (9519 : ℝ) / 50000)
          (fun _ : Fin 4 => (6 : ℝ) / 25), f t * (∏ i, t i)⁻¹ := by
    rw [← setIntegral_univ]
    rw [setIntegral_reciprocalExponentMeasure F Set.univ MeasurableSet.univ, Set.univ_inter]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp [F, extendFromExceptionalExponentBox, exceptionalExponentClamp_eq_self_of_mem_box ht]
  rw [hv] at hlim
  refine Filter.Tendsto.congr' ?_ hlim
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
  rw [integral_primeQuadrupleExponentMeasure]
  simp only [exceptionalPrimeQuadruples, exceptionalPrimeBand, exceptionalExponentLower,
    exceptionalExponentUpper, reciprocalQuadrupleWeight]
  apply Finset.sum_congr rfl
  intro p hp
  rw [show F (primeQuadrupleExponents x p) = f (primeQuadrupleExponents x p) from by
    simp [F, extendFromExceptionalExponentBox,
      exceptionalExponentClamp_eq_self_of_mem_box (primeQuadrupleExponents_mem_box hx hp)]]
  rfl

theorem one_sub_sum_ge_of_mem_exceptional_exponent_box {t : Fin 4 → ℝ} (ht : t ∈ (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper))) :
    1 / 25 ≤ 1 - ∑ i, t i := by
  have hbnd : (∑ i, t i) ≤ 4 * exceptionalExponentUpper := by
    calc
      (∑ i : Fin 4, t i) ≤ ∑ _i : Fin 4, exceptionalExponentUpper :=
        Finset.sum_le_sum (by intro i _; exact ht.2 i)
      _ = 4 * exceptionalExponentUpper := by simp
  norm_num [exceptionalExponentUpper] at hbnd ⊢
  linarith

set_option maxHeartbeats 4000000 in

theorem continuousOn_inv_one_sub_sum_exceptional_exponent_box :
    ContinuousOn (fun t : Fin 4 → ℝ => (1 - ∑ i, t i)⁻¹) (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper)) := by
  apply ((continuousOn_const (c := (1 : ℝ))).sub (continuousOn_finsetSum Finset.univ
      (by intro i _; exact (continuous_apply i).continuousOn))).inv₀
  intro t ht
  exact (by norm_num : (0 : ℝ) < 1 / 25).trans_le
    (one_sub_sum_ge_of_mem_exceptional_exponent_box ht) |>.ne'

noncomputable def reciprocalResidualExponent : (Fin 4 → ℝ) →ᵇ ℝ :=
  extendFromExceptionalExponentBox (fun t => (1 - ∑ i, t i)⁻¹)
    continuousOn_inv_one_sub_sum_exceptional_exponent_box

theorem reciprocalResidualExponent_pos (t : Fin 4 → ℝ) : 0 < reciprocalResidualExponent t := by
  change 0 < (1 - ∑ i, exceptionalExponentClamp t i)⁻¹
  exact inv_pos.mpr (((by norm_num : (0 : ℝ) < 1 / 25).trans_le
    (one_sub_sum_ge_of_mem_exceptional_exponent_box (exceptionalExponentClamp_mem_box t))))

theorem reciprocalResidualExponent_eq_inv_one_sub_sum_of_mem_box {t : Fin 4 → ℝ} (ht : t ∈ (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper))) :
    reciprocalResidualExponent t = (1 - ∑ i, t i)⁻¹ := by
  simp [reciprocalResidualExponent, extendFromExceptionalExponentBox,
    exceptionalExponentClamp_eq_self_of_mem_box ht]

noncomputable def finiteMeasureWithContinuousDensity {Ω : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] (μ : FiniteMeasure Ω) (g : Ω →ᵇ ℝ) : FiniteMeasure Ω :=
  ⟨(μ : Measure Ω).withDensity (fun t => ENNReal.ofReal (g t)),
    isFiniteMeasure_withDensity_ofReal (g.integrable (μ : Measure Ω)).2⟩

theorem tendsto_finiteMeasureWithContinuousDensity {Ω γ : Type*}
    [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω]
    {l : Filter γ} {ms : γ → FiniteMeasure Ω} {m : FiniteMeasure Ω}
    (g : Ω →ᵇ ℝ) (hg : ∀ t, 0 ≤ g t) (hl : Filter.Tendsto ms l (nhds m)) :
    Filter.Tendsto (fun i => finiteMeasureWithContinuousDensity (ms i) g) l
      (nhds (finiteMeasureWithContinuousDensity m g)) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have T := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hl (g * f)
  have eqi (u : FiniteMeasure Ω) :
      (∫ x, f x ∂(finiteMeasureWithContinuousDensity u g : Measure Ω)) =
        ∫ x, (g * f) x ∂(u : Measure Ω) := by
    change (∫ x, f x ∂(u : Measure Ω).withDensity (fun x => ENNReal.ofReal (g x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall (by intro t; apply ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    filter_upwards [] with t
    simp [ENNReal.toReal_ofReal (hg t), smul_eq_mul]
  simpa only [eqi] using T

theorem finiteMeasureWithContinuousDensity_real {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] (μ : FiniteMeasure Ω) (g : Ω →ᵇ ℝ) (hg : ∀ t, 0 ≤ g t)
    (s : Set Ω) (hs : MeasurableSet s) :
    (finiteMeasureWithContinuousDensity μ g : Measure Ω).real s =
      ∫ t in s, g t ∂(μ : Measure Ω) := by
  rw [← setIntegral_one_eq_measureReal]
  change (∫ t in s, (1 : ℝ) ∂(μ : Measure Ω).withDensity (fun t => ENNReal.ofReal (g t))) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    (by fun_prop) (.of_forall (by intro t; apply ENNReal.ofReal_lt_top)) (fun _ => (1 : ℝ)) hs]
  apply integral_congr_ae
  filter_upwards [] with t
  simp [ENNReal.toReal_ofReal (hg t), smul_eq_mul]

theorem finiteMeasureWithContinuousDensity_absolutelyContinuous {Ω : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω]
    (m : FiniteMeasure Ω) (g : Ω →ᵇ ℝ) :
    (finiteMeasureWithContinuousDensity m g : Measure Ω) ≪ (m : Measure Ω) :=
  withDensity_absolutelyContinuous _ _

open Classical in
theorem weighted_primeQuadrupleExponentMeasure_real (x : ℝ) (hx : 1 < x)
    (s : Set (Fin 4 → ℝ)) (hs : MeasurableSet s) :
    (finiteMeasureWithContinuousDensity (primeQuadrupleExponentMeasure x)
      reciprocalResidualExponent : Measure (Fin 4 → ℝ)).real s =
      ∑ p ∈ exceptionalPrimeQuadruples x,
        if primeQuadrupleExponents x p ∈ s then
          ((∏ i, (p i : ℝ)) * (1 - ∑ i, primeQuadrupleExponents x p i))⁻¹ else 0 := by
  rw [finiteMeasureWithContinuousDensity_real (primeQuadrupleExponentMeasure x)
      reciprocalResidualExponent (fun t => (reciprocalResidualExponent_pos t).le) s hs,
      ← integral_indicator hs, integral_primeQuadrupleExponentMeasure]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [Set.indicator_apply, ite_mul, zero_mul,
    reciprocalResidualExponent_eq_inv_one_sub_sum_of_mem_box
      (primeQuadrupleExponents_mem_box hx hp), mul_inv_rev, reciprocalQuadrupleWeight,
    Finset.prod_inv_distrib]

theorem strip_frontier_null (c : Fin 4 → ℝ) (b r : ℝ) (hc : ∃ i, c i ≠ 0) :
    (finiteMeasureWithContinuousDensity reciprocalExponentMeasure
      reciprocalResidualExponent : Measure (Fin 4 → ℝ))
      (frontier {t : Fin 4 → ℝ | |(∑ i, c i * t i) - b| ≤ r}) = 0 := by
  have hf : Continuous (fun t : Fin 4 → ℝ => |(∑ i, c i * t i) - b|) := by fun_prop
  apply ((finiteMeasureWithContinuousDensity_absolutelyContinuous _ _).trans
    reciprocalExponentMeasure_absolutelyContinuous_volume)
  refine measure_mono_null ?_ (measure_union_null
    (affine_hyperplane_null c (b + r) hc) (affine_hyperplane_null c (b - r) hc))
  intro t ht
  have h := eq_or_eq_neg_of_abs_eq (frontier_le_subset_eq hf continuous_const ht)
  simp only [sub_eq_iff_eq_add] at h
  simpa only [Set.mem_union, Set.mem_ofPred_eq, sub_eq_add_neg, add_comm] using h

open Classical in
theorem reciprocal_four_weighted_affine_strip_uniform
    (c : Fin 4 → ℝ) (hc : c ≠ 0) (b : ℝ) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ delta : ℝ, 0 < delta ∧
        ∀ᶠ x : ℝ in Filter.atTop,
          ∀ s : ℝ, 0 ≤ s → s ≤ delta →
            (let P : Finset ℕ :=
              (Finset.Icc (Nat.ceil (x ^ ((9519 : ℝ) / 50000)))
                (Nat.floor (x ^ ((6 : ℝ) / 25)))).filter Nat.Prime
             ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => P),
               let t : Fin 4 → ℝ := fun i => Real.logb x (p i : ℝ)
               if |(∑ i, c i * t i) - b| ≤ s
               then ((∏ i, (p i : ℝ)) * (1 - ∑ i, t i))⁻¹ else 0) ≤ epsilon := by
  intro epsilon he
  have hc' : ∃ i, c i ≠ 0 := Function.ne_iff.mp hc
  let strip (d : ℝ) : Set (Fin 4 → ℝ) := {t | |(∑ i, c i * t i)-b| ≤ d}
  have sm (d : ℝ) : MeasurableSet (strip d) := by
    apply measurableSet_le <;> fun_prop
  let d : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hd (n) : 0 < d n := by dsimp [d]; positivity
  have hd_antitone : Antitone d := by
    intro n m hnm
    change ((m : ℝ) + 1)⁻¹ ≤ ((n : ℝ) + 1)⁻¹
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  have A := fun r => strip_frontier_null c b r hc'
  have hint : (⋂ n, strip (d n)) = {t : Fin 4 → ℝ | (∑ i, c i * t i) = b} := by
    ext t
    constructor
    · intro h
      have hd_lim : Filter.Tendsto d Filter.atTop (nhds 0) := by
        simpa only [d, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hle : |(∑ i, c i * t i) - b| ≤ (0 : ℝ) :=
        ge_of_tendsto hd_lim (.of_forall (fun n : ℕ => Set.mem_iInter.mp h n))
      simp only [Set.mem_ofPred_eq]
      exact sub_eq_zero.mp (abs_eq_zero.mp ((le_antisymm hle (abs_nonneg _))))
    · intro h
      simp only [Set.mem_ofPred_eq] at h
      simp only [Set.mem_iInter, strip, Set.mem_ofPred_eq, h, sub_self, abs_zero]
      intro n
      exact (hd n).le
  have hlim : Filter.Tendsto (fun n : ℕ =>
      (finiteMeasureWithContinuousDensity reciprocalExponentMeasure
        reciprocalResidualExponent) (strip (d n)))
      Filter.atTop (nhds (0 : ℝ≥0)) := by
    have HE : Filter.Tendsto
        (fun n : ℕ =>
          (finiteMeasureWithContinuousDensity reciprocalExponentMeasure
            reciprocalResidualExponent : Measure (Fin 4 → ℝ)) (strip (d n)))
        Filter.atTop (nhds (0 : ENNReal)) := by
      rw [← ((finiteMeasureWithContinuousDensity_absolutelyContinuous _ _).trans
        reciprocalExponentMeasure_absolutelyContinuous_volume)
        (affine_hyperplane_null c b hc'), ← hint]
      apply tendsto_measure_iInter_atTop
      · intro n; exact (sm (d n)).nullMeasurableSet
      · intro n m hnm t ht; exact le_trans ht (hd_antitone hnm)
      · exact ⟨0, measure_ne_top _ _⟩
    exact (ENNReal.tendsto_toNNReal (by simp)).comp HE
  have hr : ∃ n : ℕ,
    (finiteMeasureWithContinuousDensity reciprocalExponentMeasure
      reciprocalResidualExponent : Measure (Fin 4 → ℝ)).real
      (strip (d n)) < epsilon := by
    obtain ⟨n, hn⟩ := ((NNReal.tendsto_coe.mpr hlim).eventually_lt_const he).exists
    exact ⟨n, hn⟩
  obtain ⟨n, hn⟩ := hr
  refine ⟨d n, hd n, ?_⟩
  have hw := tendsto_finiteMeasureWithContinuousDensity reciprocalResidualExponent
    (fun t => (reciprocalResidualExponent_pos t).le)
    tendsto_primeQuadrupleExponentMeasure
  have B := tendsto_finiteMeasure_apply_of_null_frontier hw (A (d n))
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
    (NNReal.tendsto_coe.mpr B).eventually_le_const hn] with x hx hxlim
  intro s _ sdn
  calc
    _ = (finiteMeasureWithContinuousDensity (primeQuadrupleExponentMeasure x)
      reciprocalResidualExponent : Measure (Fin 4 → ℝ)).real (strip s) := by
      symm
      simpa [exceptionalPrimeQuadruples, exceptionalPrimeBand, exceptionalExponentLower,
        exceptionalExponentUpper, primeQuadrupleExponents, strip] using
        (weighted_primeQuadrupleExponentMeasure_real x hx (strip s) (sm s))
    _ ≤ (finiteMeasureWithContinuousDensity (primeQuadrupleExponentMeasure x)
      reciprocalResidualExponent : Measure (Fin 4 → ℝ)).real (strip (d n)) := by
      apply measureReal_mono (fun _ ht => le_trans ht sdn)
    _ ≤ epsilon := hxlim

noncomputable def exceptionalRegionHalfspaces (j : Fin 2) : List ((Fin 4 → ℝ) × ℝ) :=
  [(![1,0,0,0], exceptionalExponentLower), (![0,1,0,0], exceptionalExponentLower),
    (![0,0,1,0], exceptionalExponentLower), (![0,0,0,1], exceptionalExponentLower),
   (![-1,-1,-1,-1], exceptionalExponentLower-1)] ++
  if j.val = 0 then
    [(![0,0,1,-1], 0), (![0,1,-1,0], 0), (![1,-1,0,0], 0),
     (![-1,-1,-1,-2], -1), (![-1,-1,0,0], -(40481 / 100000 : ℝ)),
     (![0,1,1,1], (59519 / 100000 : ℝ))]
  else
    [(![1,-1,0,0], 0), (![0,-1,1,0], 0),
     (![-1,-1,-1,-2], -1), (![-1,0,-1,0], -(40481 / 100000 : ℝ)),
     (![1,1,0,1], (59519 / 100000 : ℝ))]

theorem exceptionalRegionHalfspaces_normals_ne_zero (j : Fin 2) (v : (Fin 4 → ℝ) × ℝ)
    (hv : v ∈ exceptionalRegionHalfspaces j) :
    ∃ i, v.1 i ≠ 0 := by
  have h : ∀ v ∈ exceptionalRegionHalfspaces j, ∃ i : Fin 4, v.1 i ≠ 0 := by
    fin_cases j <;> simp [exceptionalRegionHalfspaces, Fin.exists_fin_succ]
  exact h v hv

theorem volume_frontier_finite_halfspace_intersection (s : List ((Fin 4 → ℝ) × ℝ))
    (nondeg : ∀ v ∈ s, ∃ i, v.1 i ≠ 0) :
    volume (frontier (⋂ v ∈ s.toFinset, {t : Fin 4 → ℝ | v.2 ≤ ∑ i, v.1 i * t i})) = 0 := by
  classical
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.toFinset_cons, Finset.set_biInter_insert]
    refine null_frontier_inter ?_ (ih (List.forall_mem_of_forall_mem_cons nondeg))
    refine measure_mono_null ?_ (affine_hyperplane_null a.1 a.2
      (nondeg a List.mem_cons_self))
    intro t ht
    exact (frontier_le_subset_eq continuous_const (by fun_prop) ht).symm

theorem snoc_exponent_lower_bounds_iff (t : Fin 4 → ℝ) :
    (∀ i : Fin 5, exceptionalExponentLower ≤ (Fin.snoc t (1 - ∑ k, t k) : Fin 5 → ℝ) i) ↔
    exceptionalExponentLower ≤ t 0 ∧ exceptionalExponentLower ≤ t 1 ∧
      exceptionalExponentLower ≤ t 2 ∧ exceptionalExponentLower ≤ t 3 ∧
      exceptionalExponentLower ≤ 1 - ∑ k, t k := by
  simp [Fin.forall_fin_succ, Fin.snoc, Fin.castLT]

theorem exceptional_region_eq_halfspace_intersection (j : Fin 2) :
    {t : Fin 4 → ℝ |
      let alpha : Fin 5 → ℝ := Fin.snoc t (1 - ∑ k, t k)
      (∀ i, (9519 : ℝ) / 50000 ≤ alpha i) ∧
        (if j.val = 0 then
          alpha 3 ≤ alpha 2 ∧ alpha 2 ≤ alpha 1 ∧ alpha 1 ≤ alpha 0 ∧
          alpha 3 ≤ alpha 4 ∧ alpha 0 + alpha 1 ≤ (40481 : ℝ) / 100000 ∧
          (59519 : ℝ) / 100000 ≤ alpha 1 + alpha 2 + alpha 3
        else
          alpha 1 ≤ alpha 0 ∧ alpha 1 ≤ alpha 2 ∧ alpha 3 ≤ alpha 4 ∧
          alpha 0 + alpha 2 ≤ (40481 : ℝ) / 100000 ∧
          (59519 : ℝ) / 100000 ≤ alpha 0 + alpha 1 + alpha 3)} =
    ⋂ v ∈ (exceptionalRegionHalfspaces j).toFinset, {t | v.2 ≤ ∑ i, v.1 i * t i} := by
  classical
  ext t
  rw [Set.mem_ofPred_eq]
  change ((∀ i : Fin 5, exceptionalExponentLower ≤
    (Fin.snoc t (1 - ∑ k, t k) : Fin 5 → ℝ) i) ∧ _) ↔ _
  rw [snoc_exponent_lower_bounds_iff t]
  by_cases hj : j.val = 0 <;>
    simp [hj, exceptionalRegionHalfspaces, Fin.sum_univ_four, Fin.snoc, Fin.castPred,
      Fin.castLT] <;>
    grind

theorem mem_exceptional_exponent_box_of_snoc_lower_bounds {t : Fin 4 → ℝ}
    (h : ∀ i : Fin 5, (9519 : ℝ) / 50000 ≤ (Fin.snoc t (1 - ∑ k, t k) : Fin 5 → ℝ) i) :
    t ∈ (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper)) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := (snoc_exponent_lower_bounds_iff t).mp h
  simp only [exceptionalExponentLower, Fin.sum_univ_four] at h0 h1 h2 h3 h4
  constructor
  · intro i
    fin_cases i <;> assumption
  · intro i
    fin_cases i <;> dsimp [exceptionalExponentUpper] <;> linarith

open Classical in
theorem exceptionalMassCoefficient_reciprocal_region_tendsto (j : Fin 2) :
    Filter.Tendsto
      (fun x : ℝ =>
        let a : ℝ := 40481 / 100000
        let b : ℝ := 59519 / 100000
        let xi : ℝ := 9519 / 50000
        let P : Finset ℕ :=
          (Finset.Icc (Nat.ceil (x ^ xi))
            (Nat.floor (x ^ ((6 : ℝ) / 25)))).filter Nat.Prime
        ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => P),
          let t : Fin 4 → ℝ := fun i => Real.logb x (p i : ℝ)
          let alpha : Fin 5 → ℝ := Fin.snoc t (1 - ∑ i, t i)
          if (∀ i, xi ≤ alpha i) ∧
              (if j.val = 0 then
                alpha 3 ≤ alpha 2 ∧ alpha 2 ≤ alpha 1 ∧ alpha 1 ≤ alpha 0 ∧
                alpha 3 ≤ alpha 4 ∧ alpha 0 + alpha 1 ≤ a ∧
                b ≤ alpha 1 + alpha 2 + alpha 3
              else
                alpha 1 ≤ alpha 0 ∧ alpha 1 ≤ alpha 2 ∧ alpha 3 ≤ alpha 4 ∧
                alpha 0 + alpha 2 ≤ a ∧ b ≤ alpha 0 + alpha 1 + alpha 3)
          then ((∏ i, (p i : ℝ)) * (1 - ∑ i, t i))⁻¹ else 0)
      Filter.atTop (nhds (exceptionalMassCoefficient j)) := by
  let R : Set (Fin 4 → ℝ) := {t |
      let alpha : Fin 5 → ℝ := Fin.snoc t (1 - ∑ k, t k)
      (∀ i, (9519 : ℝ) / 50000 ≤ alpha i) ∧
        (if j.val = 0 then
          alpha 3 ≤ alpha 2 ∧ alpha 2 ≤ alpha 1 ∧ alpha 1 ≤ alpha 0 ∧
          alpha 3 ≤ alpha 4 ∧ alpha 0 + alpha 1 ≤ (40481 : ℝ) / 100000 ∧
          (59519 : ℝ) / 100000 ≤ alpha 1 + alpha 2 + alpha 3
        else
          alpha 1 ≤ alpha 0 ∧ alpha 1 ≤ alpha 2 ∧ alpha 3 ≤ alpha 4 ∧
          alpha 0 + alpha 2 ≤ (40481 : ℝ) / 100000 ∧
          (59519 : ℝ) / 100000 ≤ alpha 0 + alpha 1 + alpha 3)}
  have hr : MeasurableSet R := exceptionalCut_measurable j
  let F : (Fin 4 → ℝ) → ℝ := fun t =>
    if t ∈ R then (∏ i : Fin 5, (Fin.snoc t (1-∑ i, t i) : Fin 5 → ℝ) i)⁻¹ else 0
  have Fi : Integrable F volume := exceptional_density_integrable j
  have Fx : ∀ t, t ∉ (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper)) → F t = 0 := by
    intro t ht
    by_cases htR : t ∈ R
    · exact (ht (mem_exceptional_exponent_box_of_snoc_lower_bounds htR.1)).elim
    · simp [F, htR]
  have Feq : exceptionalMassCoefficient j =
      (finiteMeasureWithContinuousDensity reciprocalExponentMeasure
        reciprocalResidualExponent : Measure (Fin 4 → ℝ)).real R := by
    have hlim :
        (finiteMeasureWithContinuousDensity reciprocalExponentMeasure
          reciprocalResidualExponent : Measure (Fin 4 → ℝ)).real R =
        ∫ t in R ∩ (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper)), (1-∑ i, t i)⁻¹ * (∏ i, t i)⁻¹ := by
      rw [finiteMeasureWithContinuousDensity_real reciprocalExponentMeasure
          reciprocalResidualExponent (fun t => (reciprocalResidualExponent_pos t).le) R hr,
          setIntegral_reciprocalExponentMeasure reciprocalResidualExponent R hr]
      apply setIntegral_congr_fun (hr.inter measurableSet_Icc)
      intro t ht
      change reciprocalResidualExponent t * (∏ i, t i)⁻¹ = (1-∑ i, t i)⁻¹ * (∏ i, t i)⁻¹
      rw [reciprocalResidualExponent_eq_inv_one_sub_sum_of_mem_box ht.2]
    have hadd := integral_add_compl (s := (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper))) measurableSet_Icc Fi
    have hz : (∫ t in (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper))ᶜ, F t) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero (fun t ht => Fx t ht)
    rw [hz, add_zero] at hadd
    symm
    rw [hlim]
    change _ = ∫ t, F t
    rw [← hadd, Set.inter_comm R (Set.Icc (fun _ : Fin 4 => exceptionalExponentLower) (fun _ : Fin 4 => exceptionalExponentUpper)), ← setIntegral_indicator hr]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp only [F, Set.indicator_apply, Fin.prod_snoc, mul_inv_rev]
  have hn :
      (finiteMeasureWithContinuousDensity reciprocalExponentMeasure
        reciprocalResidualExponent : Measure (Fin 4 → ℝ)) (frontier R) = 0 := by
    apply ((finiteMeasureWithContinuousDensity_absolutelyContinuous _ _).trans
      reciprocalExponentMeasure_absolutelyContinuous_volume)
    change volume (frontier R) = 0
    rw [show R = _ from exceptional_region_eq_halfspace_intersection j]
    exact volume_frontier_finite_halfspace_intersection (exceptionalRegionHalfspaces j)
      (exceptionalRegionHalfspaces_normals_ne_zero j)
  have T := tendsto_finiteMeasure_apply_of_null_frontier
    (tendsto_finiteMeasureWithContinuousDensity reciprocalResidualExponent
      (fun t => (reciprocalResidualExponent_pos t).le)
      tendsto_primeQuadrupleExponentMeasure) hn
  have Tr := NNReal.tendsto_coe.mpr T
  rw [← FiniteMeasure.measureReal_eq_coe_coeFn, ← Feq] at Tr
  refine Filter.Tendsto.congr' ?_ Tr
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
  change (finiteMeasureWithContinuousDensity (primeQuadrupleExponentMeasure x)
    reciprocalResidualExponent : Measure (Fin 4 → ℝ)).real R = _
  rw [weighted_primeQuadrupleExponentMeasure_real x hx R hr]
  simp only [exceptionalPrimeQuadruples, exceptionalPrimeBand, exceptionalExponentLower,
    exceptionalExponentUpper]
  exact Finset.sum_congr rfl fun _ _ => ite_cond_congr rfl

end

theorem reciprocal_primeQuadruple_strip_sum_nonneg
    (x : ℝ) (hx : 1 < x) (c : Fin 4 → ℝ) (b s : ℝ) :
    0 ≤ ∑ p ∈ exceptionalPrimeQuadruples x,
      if |(∑ i, c i * primeQuadrupleExponents x p i) - b| ≤ s
      then ((∏ i, (p i : ℝ)) * (1 - ∑ i, primeQuadrupleExponents x p i))⁻¹ else 0 := by
  classical
  refine Finset.sum_nonneg fun p hp => ite_nonneg (inv_nonneg.mpr ?_) le_rfl
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    ((by norm_num : (0 : ℝ) ≤ 1 / 25).trans
      (one_sub_sum_ge_of_mem_exceptional_exponent_box
        (primeQuadrupleExponents_mem_box hx hp)))

open Classical in
theorem reciprocal_four_weighted_affine_moving_strip_tendsto
    (c : Fin 4 → ℝ) (hc : c ≠ 0) (b r : ℝ) (hr : 0 ≤ r) :
    Filter.Tendsto
      (fun x : ℝ =>
        let P : Finset ℕ :=
          (Finset.Icc (Nat.ceil (x ^ ((9519 : ℝ) / 50000)))
            (Nat.floor (x ^ ((6 : ℝ) / 25)))).filter Nat.Prime
        ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => P),
          let t : Fin 4 → ℝ := fun i => Real.logb x (p i : ℝ)
          if |(∑ i, c i * t i) - b| ≤ r * Real.log 2 / Real.log x
          then ((∏ i, (p i : ℝ)) * (1 - ∑ i, t i))⁻¹ else 0)
      Filter.atTop (nhds 0) := by
  change Filter.Tendsto
    (fun x : ℝ => ∑ p ∈ exceptionalPrimeQuadruples x,
      if |(∑ i, c i * primeQuadrupleExponents x p i) - b| ≤ r * Real.log 2 / Real.log x
      then ((∏ i, (p i : ℝ)) * (1 - ∑ i, primeQuadrupleExponents x p i))⁻¹ else 0)
    Filter.atTop (nhds 0)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    exact lt_of_lt_of_le ha
      (reciprocal_primeQuadruple_strip_sum_nonneg x hx c b (r * Real.log 2 / Real.log x))
  · intro epsilon he
    obtain ⟨delta, hd, H⟩ :=
      reciprocal_four_weighted_affine_strip_uniform c hc b (epsilon / 2) (half_pos he)
    have hscale : Filter.Tendsto
        (fun x : ℝ => r * Real.log 2 / Real.log x) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ), H,
      hscale.eventually_le_const hd] with x hx hxstrip hxscale
    have hnonneg : 0 ≤ r * Real.log 2 / Real.log x :=
      div_nonneg (mul_nonneg hr (Real.log_nonneg (by norm_num)))
        (Real.log_nonneg hx.le)
    have hmass : (∑ p ∈ exceptionalPrimeQuadruples x,
        if |(∑ i, c i * primeQuadrupleExponents x p i) - b| ≤ r * Real.log 2 / Real.log x
        then ((∏ i, (p i : ℝ)) * (1 - ∑ i, primeQuadrupleExponents x p i))⁻¹
        else 0) ≤ epsilon / 2 :=
      hxstrip (r * Real.log 2 / Real.log x) hnonneg hxscale
    exact lt_of_le_of_lt hmass (half_lt_self he)

open Classical in
theorem reciprocal_four_weighted_affine_moving_strip_finset_tendsto
    {ι : Type*} (S : Finset ι) (c : ι → Fin 4 → ℝ) (b r : ι → ℝ)
    (hc : ∀ a ∈ S, c a ≠ 0) (hr : ∀ a ∈ S, 0 ≤ r a) :
    Filter.Tendsto
      (fun x : ℝ => ∑ a ∈ S,
        let P : Finset ℕ :=
          (Finset.Icc (Nat.ceil (x ^ ((9519 : ℝ) / 50000)))
            (Nat.floor (x ^ ((6 : ℝ) / 25)))).filter Nat.Prime
        ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => P),
          let t : Fin 4 → ℝ := fun i => Real.logb x (p i : ℝ)
          if |(∑ i, c a i * t i) - b a| ≤ r a * Real.log 2 / Real.log x
          then ((∏ i, (p i : ℝ)) * (1 - ∑ i, t i))⁻¹ else 0)
      Filter.atTop (nhds 0) := by
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum S (fun a ha =>
      reciprocal_four_weighted_affine_moving_strip_tendsto
        (c a) (hc a ha) (b a) (r a) (hr a ha)))

theorem sum_piFinset_snoc {α β : Type*} [AddCommMonoid β]
    (n : ℕ) (s : Finset α) (F : (Fin (n + 1) → α) → β) :
    (∑ p ∈ Fintype.piFinset (fun _ : Fin (n + 1) => s), F p) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin n => s), ∑ q ∈ s, F (Fin.snoc p q) := by
  classical
  have h := Finset.filter_piFinset_eq_map_snocEquiv
    (fun _ : Fin (n + 1) => s) (fun _ => True)
  simp only [Finset.filter_true] at h
  rw [h, Finset.sum_map, Finset.sum_product, Finset.sum_comm]
  rfl

theorem mul_mem_closed_nat_interval_iff
    (m q : ℕ) (hm : 0 < m) (A B : ℝ) (hB : 0 ≤ B) :
    m * q ∈ Finset.Icc (Nat.ceil A) (Nat.floor B) ↔
      q ∈ Finset.Icc (Nat.ceil (A / (m : ℝ))) (Nat.floor (B / (m : ℝ))) := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [Finset.mem_Icc, Finset.mem_Icc, Nat.ceil_le, Nat.ceil_le,
    Nat.le_floor_iff hB, Nat.le_floor_iff (div_nonneg hB hmR.le),
    Nat.cast_mul, div_le_iff₀ hmR, le_div_iff₀ hmR, mul_comm (m : ℝ) (q : ℝ)]

theorem sum_prime_band_closed_division {β : Type*} [AddCommMonoid β]
    (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime)
    (m : ℕ) (hm : 0 < m) (A B : ℝ) (hB : 0 ≤ B) (F : ℕ → β) :
    (∑ q ∈ s, if m * q ∈ Finset.Icc (Nat.ceil A) (Nat.floor B) then F q else 0) =
      ∑ q ∈ (Finset.Icc (Nat.ceil (A / (m : ℝ)))
          (Nat.floor (B / (m : ℝ)))).filter Nat.Prime,
        if q ∈ s then F q else 0 := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_congr
  · ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hqs, hprod⟩
      exact ⟨⟨(mul_mem_closed_nat_interval_iff m q hm A B hB).mp hprod, hs q hqs⟩, hqs⟩
    · rintro ⟨⟨hq, _⟩, hqs⟩
      exact ⟨hqs, (mul_mem_closed_nat_interval_iff m q hm A B hB).mpr hq⟩
  · intro q _
    rfl

open Classical in
theorem sum_primeTuples_closed_prefix
    (n : ℕ) (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime)
    (A B : ℝ) (hB : 0 ≤ B) (cut : (Fin (n + 1) → ℕ) → Prop) :
    (∑ p ∈ Fintype.piFinset (fun _ : Fin (n + 1) => s),
      if (∏ i, p i) ∈ Finset.Icc (Nat.ceil A) (Nat.floor B) ∧ cut p
      then (1 : ℝ) else 0) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin n => s),
        let M : ℕ := ∏ i, p i
        ∑ q ∈ (Finset.Icc (Nat.ceil (A / (M : ℝ)))
            (Nat.floor (B / (M : ℝ)))).filter Nat.Prime,
          if q ∈ s ∧ cut (Fin.snoc p q) then (1 : ℝ) else 0 := by
  rw [sum_piFinset_snoc]
  apply Finset.sum_congr rfl
  intro p hp
  have hm : 0 < ∏ i, p i :=
    Finset.prod_pos (fun i _ => (hs (p i) (Fintype.mem_piFinset.mp hp i)).pos)
  simpa only [Fin.prod_snoc, ite_and] using
    sum_prime_band_closed_division s hs (∏ i, p i) hm A B hB
      (fun q => if cut (Fin.snoc p q) then (1 : ℝ) else 0)

open Classical in
theorem exceptionalPrimeDefect_interval_as_prefix_slice :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ j : Fin 2, ∀ u v : ℝ, 1 ≤ u → u ≤ v → v ≤ 2 →
        (∑ n ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x)),
          exceptionalPrimeDefect x j n) =
        let P : Finset ℕ :=
          (Finset.Icc (Nat.ceil (x ^ ((9519 : ℝ) / 50000)))
            (Nat.floor (x ^ ((6 : ℝ) / 25)))).filter Nat.Prime
        ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => P),
          let M : ℕ := ∏ i, p i
          ∑ q ∈ (Finset.Icc (Nat.ceil (u * x / (M : ℝ)))
              (Nat.floor (v * x / (M : ℝ)))).filter Nat.Prime,
            let p5 : Fin 5 → ℕ := Fin.snoc p q
            let alpha : Fin 5 → ℝ := fun i => Real.logb x (p5 i : ℝ)
            if q ∈ P ∧
                (if j.val = 0 then
                  (9519 : ℝ) / 50000 ≤ alpha 3 ∧
                  alpha 3 < alpha 2 ∧ alpha 2 < alpha 1 ∧ alpha 1 < alpha 0 ∧
                  alpha 0 < (40481 : ℝ) / 100000 ∧
                  alpha 0 + alpha 1 < (40481 : ℝ) / 100000 ∧
                  (59519 : ℝ) / 100000 < alpha 1 + alpha 2 + alpha 3 ∧
                  (p5 3 : ℝ) ≤ (p5 4 : ℝ)
                else
                  (∀ i, (9519 : ℝ) / 50000 ≤ alpha i ∧
                    alpha i ≤ 1 - 4 * ((9519 : ℝ) / 50000)) ∧
                  alpha 1 < alpha 0 ∧ alpha 1 < alpha 2 ∧
                  alpha 0 + alpha 2 < (40481 : ℝ) / 100000 ∧
                  (59519 : ℝ) / 100000 < alpha 0 + alpha 1 + alpha 3 ∧
                  alpha 3 ≤ alpha 4)
            then (1 : ℝ) else 0 := by
  filter_upwards [exceptionalPrimeDefect_interval_as_compact_tuple,
    Filter.eventually_gt_atTop (1 : ℝ)] with x hcompact hx
  intro j u v hu huv hv
  rw [hcompact j u v hu huv hv]
  let P : Finset ℕ :=
    (Finset.Icc (Nat.ceil (x ^ ((9519 : ℝ) / 50000)))
      (Nat.floor (x ^ ((6 : ℝ) / 25)))).filter Nat.Prime
  let cut (p5 : Fin 5 → ℕ) : Prop :=
    let alpha : Fin 5 → ℝ := fun i => Real.logb x (p5 i : ℝ)
    if j.val = 0 then
      (9519 : ℝ) / 50000 ≤ alpha 3 ∧
      alpha 3 < alpha 2 ∧ alpha 2 < alpha 1 ∧ alpha 1 < alpha 0 ∧
      alpha 0 < (40481 : ℝ) / 100000 ∧
      alpha 0 + alpha 1 < (40481 : ℝ) / 100000 ∧
      (59519 : ℝ) / 100000 < alpha 1 + alpha 2 + alpha 3 ∧
      (p5 3 : ℝ) ≤ (p5 4 : ℝ)
    else
      (∀ i, (9519 : ℝ) / 50000 ≤ alpha i ∧
        alpha i ≤ 1 - 4 * ((9519 : ℝ) / 50000)) ∧
      alpha 1 < alpha 0 ∧ alpha 1 < alpha 2 ∧
      alpha 0 + alpha 2 < (40481 : ℝ) / 100000 ∧
      (59519 : ℝ) / 100000 < alpha 0 + alpha 1 + alpha 3 ∧ alpha 3 ≤ alpha 4
  have hprime : ∀ q ∈ P, q.Prime := fun _ hq => (Finset.mem_filter.mp hq).2
  have hvx : 0 ≤ v * x := mul_nonneg (by linarith) (by linarith)
  simpa only [P, cut] using
    sum_primeTuples_closed_prefix 4 P hprime (u * x) (v * x) hvx cut

section
variable {n : ℕ} {α ι : Type*}

theorem snoc_affine_expand (c : Fin (n + 1) → ℝ) (b : ℝ)
    (t : Fin n → ℝ) (z : ℝ) :
    (∑ i, c i * Fin.snoc (α := fun _ => ℝ) t z i) - b =
      (∑ i, c i.castSucc * t i) + c (Fin.last n) * z - b := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem snoc_affine_sub (c : Fin (n + 1) → ℝ) (b : ℝ)
    (t : Fin n → ℝ) (z z₀ : ℝ) :
    ((∑ i, c i * Fin.snoc (α := fun _ => ℝ) t z i) - b) -
        ((∑ i, c i * Fin.snoc (α := fun _ => ℝ) t z₀ i) - b) =
      c (Fin.last n) * (z - z₀) := by
  rw [snoc_affine_expand, snoc_affine_expand]
  ring

theorem snoc_affine_sub_abs_le (c : Fin (n + 1) → ℝ) (b : ℝ)
    (t : Fin n → ℝ) {z z₀ δ : ℝ} (h : |z - z₀| ≤ δ) :
    |((∑ i, c i * Fin.snoc (α := fun _ => ℝ) t z i) - b) -
        ((∑ i, c i * Fin.snoc (α := fun _ => ℝ) t z₀ i) - b)| ≤
      |c (Fin.last n)| * δ := by
  rw [snoc_affine_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem snoc_affine_limit_eq (c : Fin (n + 1) → ℝ) (b : ℝ)
    (t : Fin n → ℝ) :
    (∑ i, c i * Fin.snoc (α := fun _ => ℝ) t (1 - ∑ k, t k) i) - b =
      (∑ i, (c i.castSucc - c (Fin.last n)) * t i) -
        (b - c (Fin.last n)) := by
  rw [snoc_affine_expand]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem eliminated_coefficients_ne_zero_iff (c : Fin (n + 1) → ℝ) :
    (fun i : Fin n => c i.castSucc - c (Fin.last n)) ≠ 0 ↔
      ∃ i : Fin n, c i.castSucc ≠ c (Fin.last n) := by
  simp only [Function.ne_iff, Pi.zero_apply, sub_ne_zero]

theorem strict_closed_disagreement_abs_le {a b δ : ℝ}
    (h : |a - b| ≤ δ) (hdis : ¬ ((0 < a) ↔ (0 ≤ b))) :
    |b| ≤ δ := by
  rcases abs_le.mp h with ⟨hlo, hhi⟩
  by_cases ha : 0 < a
  · have hb : ¬ 0 ≤ b := fun hb => hdis ⟨fun _ => hb, fun _ => ha⟩
    rw [abs_of_neg (lt_of_not_ge hb)]
    linarith
  · have hb : 0 ≤ b := by
      by_contra hb
      exact hdis ⟨fun h => (ha h).elim, fun h => (hb h).elim⟩
    rw [abs_of_nonneg hb]
    have ha' : a ≤ 0 := le_of_not_gt ha
    linarith

theorem closed_closed_disagreement_abs_le {a b δ : ℝ}
    (h : |a - b| ≤ δ) (hdis : ¬ ((0 ≤ a) ↔ (0 ≤ b))) :
    |b| ≤ δ := by
  rcases abs_le.mp h with ⟨hlo, hhi⟩
  by_cases ha : 0 ≤ a
  · have hb : ¬ 0 ≤ b := fun hb => hdis ⟨fun _ => hb, fun _ => ha⟩
    rw [abs_of_neg (lt_of_not_ge hb)]
    linarith
  · have hb : 0 ≤ b := by
      by_contra hb
      exact hdis ⟨fun h => (ha h).elim, fun h => (hb h).elim⟩
    rw [abs_of_nonneg hb]
    have ha' : a < 0 := lt_of_not_ge ha
    linarith

open Classical in
theorem mixed_closed_disagreement_abs_le (strict : Bool) {a b δ : ℝ}
    (h : |a - b| ≤ δ)
    (hdis : ¬ ((if strict then 0 < a else 0 ≤ a) ↔ 0 ≤ b)) :
    |b| ≤ δ := by
  cases strict with
  | false => exact closed_closed_disagreement_abs_le h (by simpa using hdis)
  | true => exact strict_closed_disagreement_abs_le h (by simpa using hdis)

open Classical in
theorem mixed_closed_iff_of_outside_strip (strict : Bool) {a b δ : ℝ}
    (h : |a - b| ≤ δ) (hout : δ < |b|) :
    (if strict then 0 < a else 0 ≤ a) ↔ 0 ≤ b := by
  by_contra hdis
  exact (not_le_of_gt hout) (mixed_closed_disagreement_abs_le strict h hdis)

open Classical in
theorem finite_cuts_iff_of_outside_strips
    (faces : Finset ι) (strict : ι → Bool) (a b δ : ι → ℝ)
    (hmove : ∀ k ∈ faces, |a k - b k| ≤ δ k)
    (hout : ∀ k ∈ faces, δ k < |b k|) :
    (∀ k ∈ faces, if strict k then 0 < a k else 0 ≤ a k) ↔
      ∀ k ∈ faces, 0 ≤ b k :=
  forall₂_congr fun k hk =>
    mixed_closed_iff_of_outside_strip (strict k) (hmove k hk) (hout k hk)

open Classical in
theorem finite_cuts_disagreement_exists_strip
    (faces : Finset ι) (strict : ι → Bool) (a b δ : ι → ℝ)
    (hmove : ∀ k ∈ faces, |a k - b k| ≤ δ k)
    (hdis : ¬ ((∀ k ∈ faces, if strict k then 0 < a k else 0 ≤ a k) ↔
      ∀ k ∈ faces, 0 ≤ b k)) :
    ∃ k ∈ faces, |b k| ≤ δ k := by
  by_contra hn
  apply hdis
  apply finite_cuts_iff_of_outside_strips faces strict a b δ hmove
  intro k hk
  exact lt_of_not_ge (fun h => hn ⟨k, hk, h⟩)

open Classical in
theorem strict_closed_indicator_error_at_zero (a w : ℝ) :
    |(if 0 < a then w else 0) - (if 0 ≤ a then w else 0)| =
      if a = 0 then |w| else 0 := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · simp [not_lt_of_ge ha.le, not_le_of_gt ha, ha.ne]
  · simp [ha]
  · simp [ha, ha.le, ha.ne']

open Classical in
theorem weighted_indicator_error_le_boundary_sum
    (faces : Finset ι) (P Q : Prop) (boundary : ι → Prop)
    (w : ℝ) (hw : 0 ≤ w)
    (hcover : ¬ (P ↔ Q) → ∃ k ∈ faces, boundary k) :
    |(if P then w else 0) - (if Q then w else 0)| ≤
      ∑ k ∈ faces, if boundary k then w else 0 := by
  have hnonneg : ∀ k ∈ faces, 0 ≤ (if boundary k then w else 0) :=
    fun _ _ => ite_nonneg hw le_rfl
  by_cases hpq : P ↔ Q
  · simp only [hpq, sub_self, abs_zero]
    exact Finset.sum_nonneg hnonneg
  · obtain ⟨k, hk, hb⟩ := hcover hpq
    calc
      _ ≤ w := by
        by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq, abs_of_nonneg hw, hw]
      _ ≤ ∑ k ∈ faces, if boundary k then w else 0 := by
        simpa only [hb, ↓reduceIte] using Finset.single_le_sum hnonneg hk

open Classical in
theorem weighted_indicator_sum_error_le_boundary_mass
    (points : Finset α) (faces : Finset ι)
    (P Q : α → Prop) (boundary : ι → α → Prop) (w : α → ℝ)
    (hw : ∀ p ∈ points, 0 ≤ w p)
    (hcover : ∀ p ∈ points, ¬ (P p ↔ Q p) →
      ∃ k ∈ faces, boundary k p) :
    |(∑ p ∈ points, if P p then w p else 0) -
        (∑ p ∈ points, if Q p then w p else 0)| ≤
      ∑ k ∈ faces, ∑ p ∈ points, if boundary k p then w p else 0 := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ points,
        |(if P p then w p else 0) - (if Q p then w p else 0)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ points, ∑ k ∈ faces, if boundary k p then w p else 0 := by
      apply Finset.sum_le_sum
      intro p hp
      exact weighted_indicator_error_le_boundary_sum faces (P p) (Q p)
        (fun k => boundary k p) (w p) (hw p hp) (hcover p hp)
    _ = _ := Finset.sum_comm

open Classical in
theorem weighted_finite_cuts_error_le_strip_mass
    (points : Finset α) (faces : Finset ι) (strict : ι → Bool)
    (a b δ : α → ι → ℝ) (w : α → ℝ)
    (hmove : ∀ p ∈ points, ∀ k ∈ faces, |a p k - b p k| ≤ δ p k)
    (hw : ∀ p ∈ points, 0 ≤ w p) :
    |(∑ p ∈ points,
        if ∀ k ∈ faces, if strict k then 0 < a p k else 0 ≤ a p k
        then w p else 0) -
      (∑ p ∈ points, if ∀ k ∈ faces, 0 ≤ b p k then w p else 0)| ≤
      ∑ k ∈ faces, ∑ p ∈ points, if |b p k| ≤ δ p k then w p else 0 := by
  convert weighted_indicator_sum_error_le_boundary_mass points faces
    (fun p => ∀ k ∈ faces, if strict k then 0 < a p k else 0 ≤ a p k)
    (fun p => ∀ k ∈ faces, 0 ≤ b p k)
    (fun k p => |b p k| ≤ δ p k) w hw
    (fun p hp hdis => finite_cuts_disagreement_exists_strip faces strict
      (a p) (b p) (δ p) (hmove p hp) hdis) using 1
  congr
  all_goals
    funext p
    split_ifs <;> rfl

open Classical in
theorem weighted_snoc_affine_cut_error
    (points : Finset α) (faces : Finset ι) (strict : ι → Bool)
    (c : ι → Fin (n + 1) → ℝ) (b : ι → ℝ)
    (t : α → Fin n → ℝ) (z z₀ δ w : α → ℝ)
    (hmove : ∀ p ∈ points, |z p - z₀ p| ≤ δ p)
    (hw : ∀ p ∈ points, 0 ≤ w p) :
    |(∑ p ∈ points,
        if ∀ k ∈ faces,
            if strict k then 0 < (∑ i, c k i * Fin.snoc (α := fun _ => ℝ) (t p) (z p) i) - b k
            else 0 ≤ (∑ i, c k i * Fin.snoc (α := fun _ => ℝ) (t p) (z p) i) - b k
        then w p else 0) -
      (∑ p ∈ points,
        if ∀ k ∈ faces, 0 ≤ (∑ i, c k i * Fin.snoc (α := fun _ => ℝ) (t p) (z₀ p) i) - b k
        then w p else 0)| ≤
      ∑ k ∈ faces, ∑ p ∈ points,
        if |(∑ i, c k i * Fin.snoc (α := fun _ => ℝ) (t p) (z₀ p) i) - b k| ≤
            |c k (Fin.last n)| * δ p
        then w p else 0 :=
  weighted_finite_cuts_error_le_strip_mass points faces strict
    (fun p k => (∑ i, c k i * Fin.snoc (α := fun _ => ℝ) (t p) (z p) i) - b k)
    (fun p k => (∑ i, c k i * Fin.snoc (α := fun _ => ℝ) (t p) (z₀ p) i) - b k)
    (fun p k => |c k (Fin.last n)| * δ p) w
    (fun p hp k _ => snoc_affine_sub_abs_le (c k) (b k) (t p) (hmove p hp)) hw

open Classical in
theorem weighted_snoc_limit_cut_error
    (points : Finset α) (faces : Finset ι) (strict : ι → Bool)
    (c : ι → Fin (n + 1) → ℝ) (b : ι → ℝ)
    (t : α → Fin n → ℝ) (z w : α → ℝ) (δ : ℝ)
    (hmove : ∀ p ∈ points, |z p - (1 - ∑ i, t p i)| ≤ δ)
    (hw : ∀ p ∈ points, 0 ≤ w p) :
    |(∑ p ∈ points,
        if ∀ k ∈ faces,
            if strict k then 0 < (∑ i, c k i * Fin.snoc (α := fun _ => ℝ) (t p) (z p) i) - b k
            else 0 ≤ (∑ i, c k i * Fin.snoc (α := fun _ => ℝ) (t p) (z p) i) - b k
        then w p else 0) -
      (∑ p ∈ points,
        if ∀ k ∈ faces,
            0 ≤ (∑ i, (c k i.castSucc - c k (Fin.last n)) * t p i) -
              (b k - c k (Fin.last n))
        then w p else 0)| ≤
      ∑ k ∈ faces, ∑ p ∈ points,
        if |(∑ i, (c k i.castSucc - c k (Fin.last n)) * t p i) -
            (b k - c k (Fin.last n))| ≤ |c k (Fin.last n)| * δ
        then w p else 0 := by
  simpa only [snoc_affine_limit_eq] using
    weighted_snoc_affine_cut_error points faces strict c b t z
      (fun p => 1 - ∑ i, t p i) (fun _ => δ) w hmove hw

end

theorem source_strict_order_iff_closed_of_outside_strip
    (a b δ : ℝ) (hδ : 0 ≤ δ) (hout : δ < |b - a|) :
    a < b ↔ a ≤ b := by
  have hzero : |(b - a) - (b - a)| ≤ δ := by simpa using hδ
  simpa [sub_pos, sub_nonneg] using
    mixed_closed_iff_of_outside_strip true hzero hout

theorem source_last_order_iff_closed_of_outside_strip
    (t : Fin 4 → ℝ) (γ δ : ℝ)
    (hmove0 : 0 ≤ γ - (1 - ∑ i, t i))
    (hmove : γ - (1 - ∑ i, t i) ≤ δ)
    (hout : δ < |t 0 + t 1 + t 2 + 2 * t 3 - 1|) :
    t 3 ≤ γ ↔ t 3 ≤ 1 - ∑ i, t i := by
  let β : ℝ := 1 - ∑ i, t i
  have hdiff : |(γ - t 3) - (β - t 3)| ≤ δ := by
    simpa only [sub_sub_sub_cancel_right, β, abs_of_nonneg hmove0] using hmove
  have hface : |β - t 3| = |t 0 + t 1 + t 2 + 2 * t 3 - 1| := by
    rw [← abs_neg (β - t 3)]
    congr 1
    dsimp only [β]
    rw [Fin.sum_univ_four]
    ring
  have hout' : δ < |β - t 3| := by rwa [hface]
  simpa [sub_nonneg, β] using
    mixed_closed_iff_of_outside_strip false hdiff hout'

theorem family_zero_finite_cuts_iff_closed_of_outside_strips
    (t : Fin 4 → ℝ) (γ δ : ℝ)
    (ht : ∀ i, (9519 : ℝ) / 50000 ≤ t i ∧ t i ≤ (6 : ℝ) / 25)
    (hmove0 : 0 ≤ γ - (1 - ∑ i, t i))
    (hmove : γ - (1 - ∑ i, t i) ≤ δ)
    (hδ : 0 ≤ δ)
    (hδsmall : δ < min ((19 : ℝ) / 12500) ((481 : ℝ) / 20000))
    (h01 : δ < |t 0 - t 1|)
    (h12 : δ < |t 1 - t 2|)
    (h23 : δ < |t 2 - t 3|)
    (hpair : δ < |t 0 + t 1 - (40481 : ℝ) / 100000|)
    (htriple : δ < |t 1 + t 2 + t 3 - (59519 : ℝ) / 100000|)
    (hlast : δ < |t 0 + t 1 + t 2 + 2 * t 3 - 1|) :
    (((9519 : ℝ) / 50000 ≤ γ ∧ γ ≤ (6 : ℝ) / 25) ∧
      (9519 : ℝ) / 50000 ≤ t 3 ∧
      t 3 < t 2 ∧ t 2 < t 1 ∧ t 1 < t 0 ∧
      t 0 < (40481 : ℝ) / 100000 ∧
      t 0 + t 1 < (40481 : ℝ) / 100000 ∧
      (59519 : ℝ) / 100000 < t 1 + t 2 + t 3 ∧ t 3 ≤ γ) ↔
    (let α : Fin 5 → ℝ := Fin.snoc (α := fun _ => ℝ) t (1 - ∑ i, t i)
     (∀ i, (9519 : ℝ) / 50000 ≤ α i) ∧
       α 3 ≤ α 2 ∧ α 2 ≤ α 1 ∧ α 1 ≤ α 0 ∧ α 3 ≤ α 4 ∧
       α 0 + α 1 ≤ (40481 : ℝ) / 100000 ∧
       (59519 : ℝ) / 100000 ≤ α 1 + α 2 + α 3) := by
  have hlastIff := source_last_order_iff_closed_of_outside_strip
    t γ δ hmove0 hmove hlast
  have h01Iff := source_strict_order_iff_closed_of_outside_strip
    (t 1) (t 0) δ hδ h01
  have h12Iff := source_strict_order_iff_closed_of_outside_strip
    (t 2) (t 1) δ hδ h12
  have h23Iff := source_strict_order_iff_closed_of_outside_strip
    (t 3) (t 2) δ hδ h23
  have hpairIff := source_strict_order_iff_closed_of_outside_strip
    (t 0 + t 1) ((40481 : ℝ) / 100000) δ hδ
    (by simpa only [abs_sub_comm] using hpair)
  have htripleIff := source_strict_order_iff_closed_of_outside_strip
    ((59519 : ℝ) / 100000) (t 1 + t 2 + t 3) δ hδ htriple
  constructor
  · rintro ⟨_, h3, h32, h21, h10, _, hp, hb, hg⟩
    have hβ := hlastIff.mp hg
    have hlower : ∀ i : Fin 5, (9519 : ℝ) / 50000 ≤
        (Fin.snoc (α := fun _ => ℝ) t (1 - ∑ k, t k)) i := by
      rw [Fin.forall_fin_succ']
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using
        And.intro (fun i => (ht i).1) (h3.trans hβ)
    exact ⟨hlower, h32.le, h21.le, h10.le, hβ, hp.le, hb.le⟩
  · rintro ⟨_, h32, h21, h10, hβ, hp, hb⟩
    have hband := source_final_exponent_mem_compact_band t γ δ
      (fun i => (ht i).1) hmove0 hmove
      (hδsmall.trans_le (min_le_left _ _)) hβ
    have ha : t 0 < (40481 : ℝ) / 100000 := by
      have hp' : t 0 + t 1 ≤ (40481 : ℝ) / 100000 := hp
      linarith only [hp', (ht 1).1]
    exact ⟨hband, (ht 3).1, h23Iff.mpr h32, h12Iff.mpr h21,
      h01Iff.mpr h10, ha, hpairIff.mpr hp, htripleIff.mpr hb, hlastIff.mpr hβ⟩

theorem family_one_finite_cuts_iff_closed_of_outside_strips
    (t : Fin 4 → ℝ) (γ δ : ℝ)
    (ht : ∀ i, (9519 : ℝ) / 50000 ≤ t i ∧ t i ≤ (6 : ℝ) / 25)
    (hmove0 : 0 ≤ γ - (1 - ∑ i, t i))
    (hmove : γ - (1 - ∑ i, t i) ≤ δ)
    (hδ : 0 ≤ δ)
    (hδsmall : δ < min ((19 : ℝ) / 12500) ((481 : ℝ) / 20000))
    (h01 : δ < |t 0 - t 1|)
    (h21 : δ < |t 2 - t 1|)
    (hpair : δ < |t 0 + t 2 - (40481 : ℝ) / 100000|)
    (htriple : δ < |t 0 + t 1 + t 3 - (59519 : ℝ) / 100000|)
    (hlast : δ < |t 0 + t 1 + t 2 + 2 * t 3 - 1|) :
    (let α : Fin 5 → ℝ := Fin.snoc (α := fun _ => ℝ) t γ
     ((9519 : ℝ) / 50000 ≤ γ ∧ γ ≤ (6 : ℝ) / 25) ∧
       (∀ i, (9519 : ℝ) / 50000 ≤ α i ∧
         α i ≤ 1 - 4 * ((9519 : ℝ) / 50000)) ∧
       α 1 < α 0 ∧ α 1 < α 2 ∧ α 0 + α 2 < (40481 : ℝ) / 100000 ∧
       (59519 : ℝ) / 100000 < α 0 + α 1 + α 3 ∧ α 3 ≤ α 4) ↔
    (let α : Fin 5 → ℝ := Fin.snoc (α := fun _ => ℝ) t (1 - ∑ i, t i)
     (∀ i, (9519 : ℝ) / 50000 ≤ α i) ∧
       α 1 ≤ α 0 ∧ α 1 ≤ α 2 ∧ α 3 ≤ α 4 ∧
       α 0 + α 2 ≤ (40481 : ℝ) / 100000 ∧
       (59519 : ℝ) / 100000 ≤ α 0 + α 1 + α 3) := by
  have hlastIff := source_last_order_iff_closed_of_outside_strip
    t γ δ hmove0 hmove hlast
  have h01Iff := source_strict_order_iff_closed_of_outside_strip
    (t 1) (t 0) δ hδ h01
  have h21Iff := source_strict_order_iff_closed_of_outside_strip
    (t 1) (t 2) δ hδ h21
  have hpairIff := source_strict_order_iff_closed_of_outside_strip
    (t 0 + t 2) ((40481 : ℝ) / 100000) δ hδ
    (by simpa only [abs_sub_comm] using hpair)
  have htripleIff := source_strict_order_iff_closed_of_outside_strip
    ((59519 : ℝ) / 100000) (t 0 + t 1 + t 3) δ hδ htriple
  constructor
  · rintro ⟨_, _, h10, h12, hp, hb, hg⟩
    have hβ := hlastIff.mp hg
    have hlower : ∀ i : Fin 5, (9519 : ℝ) / 50000 ≤
        (Fin.snoc (α := fun _ => ℝ) t (1 - ∑ k, t k)) i := by
      rw [Fin.forall_fin_succ']
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using
        And.intro (fun i => (ht i).1) ((ht 3).1.trans hβ)
    exact ⟨hlower, h10.le, h12.le, hβ, hp.le, hb.le⟩
  · rintro ⟨_, h10, h12, hβ, hp, hb⟩
    have hband := source_final_exponent_mem_compact_band t γ δ
      (fun i => (ht i).1) hmove0 hmove
      (hδsmall.trans_le (min_le_left _ _)) hβ
    have hg := hlastIff.mpr hβ
    have h10' := h01Iff.mpr h10
    have h12' := h21Iff.mpr h12
    have hp' := hpairIff.mpr hp
    have hb' := htripleIff.mpr hb
    have hlower : ∀ i : Fin 5, (9519 : ℝ) / 50000 ≤
        (Fin.snoc (α := fun _ => ℝ) t γ) i := by
      rw [Fin.forall_fin_succ']
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using
        And.intro (fun i => (ht i).1) hband.1
    have htotal : (∑ i : Fin 5, (Fin.snoc (α := fun _ => ℝ) t γ) i) ≤ 1 + δ := by
      rw [Fin.sum_snoc]
      linarith only [hmove]
    have hupper := family_one_upper_cuts_of_small_total
      (Fin.snoc (α := fun _ => ℝ) t γ) δ hδ
      (hδsmall.trans_le (min_le_right _ _)) hlower htotal h10' h12' hp' hb' hg
    exact ⟨hband, (fun i => ⟨hlower i, (hupper i).le⟩), h10', h12', hp', hb', hg⟩

section
variable {α β ι : Type*}
open Classical in
theorem finite_slice_cut_error
    (slice : Finset β) (P : β → Prop) (R B : Prop)
    (hstable : ¬ B → ∀ q ∈ slice, P q ↔ R) :
    |(∑ q ∈ slice, if P q then (1 : ℝ) else 0) -
        (if R then (slice.card : ℝ) else 0)| ≤
      if B then (slice.card : ℝ) else 0 := by
  have hnonneg : 0 ≤ ∑ q ∈ slice, if P q then (1 : ℝ) else 0 := by
    apply Finset.sum_nonneg
    intro q _
    split_ifs <;> norm_num
  have hupper : (∑ q ∈ slice, if P q then (1 : ℝ) else 0) ≤ slice.card := by
    calc
      _ ≤ ∑ _q ∈ slice, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro q _
        split_ifs <;> norm_num
      _ = _ := by simp
  by_cases hb : B
  · rw [ite_eq_left hb]
    by_cases hr : R
    · rw [ite_eq_left hr]
      rw [abs_le]
      constructor <;> linarith
    · rw [ite_eq_right hr, sub_zero, abs_of_nonneg hnonneg]
      exact hupper
  · have heq : (∑ q ∈ slice, if P q then (1 : ℝ) else 0) =
        (if R then (slice.card : ℝ) else 0) := by
      calc
        _ = ∑ _q ∈ slice, if R then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro q hq
          simp only [hstable hb q hq]
        _ = _ := by split_ifs <;> simp
    rw [heq, sub_self, abs_zero, ite_eq_right hb]

open Classical in
theorem count_approximation_with_cut_error
    (A C w E L s : ℝ) (R B : Prop)
    (hL : 0 ≤ L) (hw : 0 ≤ w) (hs : s ≤ 1)
    (hcount : |L * C - s * w| ≤ E)
    (hcut : |A - (if R then C else 0)| ≤ if B then C else 0) :
    |L * A - s * (if R then w else 0)| ≤
      2 * E + (if B then w else 0) := by
  have hE : 0 ≤ E := (abs_nonneg _).trans hcount
  have hupper : L * C ≤ w + E := by
    have hcount_upper := (abs_le.mp hcount).2
    have hsw : s * w ≤ w := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hs hw
    linarith
  have hleft : |L * A - L * (if R then C else 0)| ≤
      if B then L * C else 0 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hL]
    calc
      _ ≤ L * (if B then C else 0) := mul_le_mul_of_nonneg_left hcut hL
      _ = _ := by split_ifs <;> simp
  have hright : |L * (if R then C else 0) - s * (if R then w else 0)| ≤ E := by
    by_cases hr : R
    · simpa only [ite_eq_left hr] using hcount
    · simpa only [ite_eq_right hr, mul_zero, sub_self, abs_zero] using hE
  calc
    _ ≤ |L * A - L * (if R then C else 0)| +
        |L * (if R then C else 0) - s * (if R then w else 0)| :=
      abs_sub_le _ _ _
    _ ≤ (if B then L * C else 0) + E := add_le_add hleft hright
    _ ≤ _ := by split_ifs <;> linarith

open Classical in
theorem finite_count_error_by_boundary_mass
    (points : Finset α) (faces : Finset ι)
    (A C w E : α → ℝ) (R B : α → Prop) (boundary : ι → α → Prop)
    (L s : ℝ) (hL : 0 ≤ L) (hs : s ≤ 1)
    (hw : ∀ p ∈ points, 0 ≤ w p)
    (hcount : ∀ p ∈ points, |L * C p - s * w p| ≤ E p)
    (hcut : ∀ p ∈ points,
      |A p - (if R p then C p else 0)| ≤ if B p then C p else 0)
    (hcover : ∀ p ∈ points, B p → ∃ k ∈ faces, boundary k p) :
    |L * (∑ p ∈ points, A p) - s * (∑ p ∈ points, if R p then w p else 0)| ≤
      2 * (∑ p ∈ points, E p) +
        ∑ k ∈ faces, ∑ p ∈ points, if boundary k p then w p else 0 := by
  have hboundary : ∀ p ∈ points,
      (if B p then w p else 0) ≤ ∑ k ∈ faces, if boundary k p then w p else 0 := by
    intro p hp
    have hnonneg : ∀ k ∈ faces, 0 ≤ (if boundary k p then w p else 0) := by
      intro k _
      split_ifs
      · exact hw p hp
      · exact le_refl 0
    by_cases hb : B p
    · obtain ⟨k, hk, hbnd⟩ := hcover p hp hb
      rw [ite_eq_left hb]
      calc
        w p = (if boundary k p then w p else 0) := (ite_eq_left hbnd).symm
        _ ≤ _ := Finset.single_le_sum hnonneg hk
    · rw [ite_eq_right hb]
      exact Finset.sum_nonneg hnonneg
  calc
    _ = |∑ p ∈ points, (L * A p - s * (if R p then w p else 0))| := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ∑ p ∈ points, |L * A p - s * (if R p then w p else 0)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ points, (2 * E p + ∑ k ∈ faces, if boundary k p then w p else 0) := by
      apply Finset.sum_le_sum
      intro p hp
      exact (count_approximation_with_cut_error (A p) (C p) (w p) (E p) L s
        (R p) (B p) hL (hw p hp) hs (hcount p hp) (hcut p hp)).trans
          (add_le_add (le_refl (2 * E p)) (hboundary p hp))
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]

open Classical in
theorem finite_slice_count_error_by_boundary_mass
    (points : Finset α) (slice : α → Finset β) (faces : Finset ι)
    (P : α → β → Prop) (R : α → Prop) (boundary : ι → α → Prop)
    (w E : α → ℝ) (L s : ℝ) (hL : 0 ≤ L) (hs : s ≤ 1)
    (hw : ∀ p ∈ points, 0 ≤ w p)
    (hcount : ∀ p ∈ points, |L * ((slice p).card : ℝ) - s * w p| ≤ E p)
    (hstable : ∀ p ∈ points, (∀ k ∈ faces, ¬ boundary k p) →
      ∀ q ∈ slice p, P p q ↔ R p) :
    |L * (∑ p ∈ points, ∑ q ∈ slice p, if P p q then (1 : ℝ) else 0) -
        s * (∑ p ∈ points, if R p then w p else 0)| ≤
      2 * (∑ p ∈ points, E p) +
        ∑ k ∈ faces, ∑ p ∈ points, if boundary k p then w p else 0 := by
  apply finite_count_error_by_boundary_mass points faces
    (fun p => ∑ q ∈ slice p, if P p q then (1 : ℝ) else 0)
    (fun p => ((slice p).card : ℝ)) w E R
    (fun p => ∃ k ∈ faces, boundary k p) boundary L s hL hs hw hcount
  · intro p hp
    apply finite_slice_cut_error
    intro hbad
    apply hstable p hp
    intro k hk hb
    exact hbad ⟨k, hk, hb⟩
  · intro p _ hb
    exact hb

end

noncomputable def exceptionalBoundaryNormals : Fin 8 → Fin 4 → ℝ :=
  ![![1, -1, 0, 0], ![0, 1, -1, 0], ![0, 0, 1, -1], ![1, 1, 0, 0],
    ![0, 1, 1, 1], ![1, 1, 1, 2], ![1, 0, 1, 0], ![1, 1, 0, 1]]

noncomputable def exceptionalBoundaryOffsets : Fin 8 → ℝ :=
  ![0, 0, 0, 40481 / 100000, 59519 / 100000, 1, 40481 / 100000, 59519 / 100000]

theorem exceptionalBoundaryNormals_ne_zero (i : Fin 8) :
    exceptionalBoundaryNormals i ≠ 0 := by
  intro h
  have hi : exceptionalBoundaryNormals i
      ((![(0 : Fin 4), 1, 2, 0, 1, 0, 0, 0] : Fin 8 → Fin 4) i) = 1 := by
    fin_cases i <;> rfl
  have hz := congrFun h ((![(0 : Fin 4), 1, 2, 0, 1, 0, 0, 0] : Fin 8 → Fin 4) i)
  rw [hi] at hz
  exact one_ne_zero hz

theorem exceptionalBoundaryValues (t : Fin 4 → ℝ) :
    (fun i : Fin 8 => (∑ k, exceptionalBoundaryNormals i k * t k) -
      exceptionalBoundaryOffsets i) =
    ![t 0 - t 1, t 1 - t 2, t 2 - t 3,
      t 0 + t 1 - 40481 / 100000,
      t 1 + t 2 + t 3 - 59519 / 100000,
      t 0 + t 1 + t 2 + 2 * t 3 - 1,
      t 0 + t 2 - 40481 / 100000,
      t 0 + t 1 + t 3 - 59519 / 100000] := by
  funext i
  fin_cases i <;>
    simp [exceptionalBoundaryNormals, exceptionalBoundaryOffsets, Fin.sum_univ_four,
      sub_eq_add_neg]

open Classical in
theorem prime_slice_finite_cuts_iff_closed_of_outside_strips
    (x u v : ℝ) (hx : 1 < x) (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ 2)
    (hsmall : Real.log 2 / Real.log x <
      min ((19 : ℝ) / 12500) ((481 : ℝ) / 20000))
    (j : Fin 2) (p : Fin 4 → ℕ)
    (hp : ∀ i, p i ∈
      (Finset.Icc (Nat.ceil (x ^ ((9519 : ℝ) / 50000)))
        (Nat.floor (x ^ ((6 : ℝ) / 25)))).filter Nat.Prime)
    (hout : ∀ i : Fin 8, Real.log 2 / Real.log x <
      |(∑ k, exceptionalBoundaryNormals i k * Real.logb x (p k : ℝ)) -
        exceptionalBoundaryOffsets i|)
    (q : ℕ)
    (hq : q ∈ (Finset.Icc (Nat.ceil (u * x / ((∏ i, p i : ℕ) : ℝ)))
      (Nat.floor (v * x / ((∏ i, p i : ℕ) : ℝ)))).filter Nat.Prime) :
    (let P : Finset ℕ :=
       (Finset.Icc (Nat.ceil (x ^ ((9519 : ℝ) / 50000)))
         (Nat.floor (x ^ ((6 : ℝ) / 25)))).filter Nat.Prime
     let p5 : Fin 5 → ℕ := Fin.snoc p q
     let alpha : Fin 5 → ℝ := fun i => Real.logb x (p5 i : ℝ)
     q ∈ P ∧
       (if j.val = 0 then
         (9519 : ℝ) / 50000 ≤ alpha 3 ∧
         alpha 3 < alpha 2 ∧ alpha 2 < alpha 1 ∧ alpha 1 < alpha 0 ∧
         alpha 0 < (40481 : ℝ) / 100000 ∧
         alpha 0 + alpha 1 < (40481 : ℝ) / 100000 ∧
         (59519 : ℝ) / 100000 < alpha 1 + alpha 2 + alpha 3 ∧
         (p5 3 : ℝ) ≤ (p5 4 : ℝ)
       else
         (∀ i, (9519 : ℝ) / 50000 ≤ alpha i ∧
           alpha i ≤ 1 - 4 * ((9519 : ℝ) / 50000)) ∧
         alpha 1 < alpha 0 ∧ alpha 1 < alpha 2 ∧
         alpha 0 + alpha 2 < (40481 : ℝ) / 100000 ∧
         (59519 : ℝ) / 100000 < alpha 0 + alpha 1 + alpha 3 ∧
         alpha 3 ≤ alpha 4)) ↔
    (let t : Fin 4 → ℝ := fun i => Real.logb x (p i : ℝ)
     let alpha : Fin 5 → ℝ := Fin.snoc t (1 - ∑ i, t i)
     (∀ i, (9519 : ℝ) / 50000 ≤ alpha i) ∧
       (if j.val = 0 then
         alpha 3 ≤ alpha 2 ∧ alpha 2 ≤ alpha 1 ∧ alpha 1 ≤ alpha 0 ∧
         alpha 3 ≤ alpha 4 ∧ alpha 0 + alpha 1 ≤ (40481 : ℝ) / 100000 ∧
         (59519 : ℝ) / 100000 ≤ alpha 1 + alpha 2 + alpha 3
       else
         alpha 1 ≤ alpha 0 ∧ alpha 1 ≤ alpha 2 ∧ alpha 3 ≤ alpha 4 ∧
         alpha 0 + alpha 2 ≤ (40481 : ℝ) / 100000 ∧
         (59519 : ℝ) / 100000 ≤ alpha 0 + alpha 1 + alpha 3)) := by
  let t : Fin 4 → ℝ := fun i => Real.logb x (p i : ℝ)
  let gamma : ℝ := Real.logb x (q : ℝ)
  let delta : ℝ := Real.log 2 / Real.log x
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hpos (i : Fin 4) : 0 < (p i : ℝ) :=
    Nat.cast_pos.mpr (Finset.mem_filter.mp (hp i)).2.pos
  have hqprime : q.Prime := (Finset.mem_filter.mp hq).2
  have hqpos : 0 < (q : ℝ) := Nat.cast_pos.mpr hqprime.pos
  have hm : 0 < ∏ i, p i :=
    Finset.prod_pos (fun i _ => (Finset.mem_filter.mp (hp i)).2.pos)
  have hvx : 0 ≤ v * x := mul_nonneg (by linarith) hx0.le
  have hprod : (∏ i, p i) * q ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x)) :=
    (mul_mem_closed_nat_interval_iff (∏ i, p i) q hm (u * x) (v * x) hvx).mpr
      (Finset.mem_filter.mp hq).1
  obtain ⟨ht, _, _, _, _, _, _, _, _, hlast, hlo, hhi⟩ :=
    prime_prefix_interval_log_geometry x u v hx hu hv p hp q hprod
  have hmove0 : 0 ≤ gamma - (1 - ∑ i, t i) := by
    dsimp only [gamma, t]
    linarith only [hlast, hlo]
  have hmove : gamma - (1 - ∑ i, t i) ≤ delta := by
    dsimp only [gamma, t, delta]
    linarith only [hlast, hhi]
  have hdelta : 0 ≤ delta :=
    div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos hx).le
  have hfaces : ∀ i : Fin 8, delta <
      |(![t 0 - t 1, t 1 - t 2, t 2 - t 3,
          t 0 + t 1 - 40481 / 100000,
          t 1 + t 2 + t 3 - 59519 / 100000,
          t 0 + t 1 + t 2 + 2 * t 3 - 1,
          t 0 + t 2 - 40481 / 100000,
          t 0 + t 1 + t 3 - 59519 / 100000] : Fin 8 → ℝ) i| := by
    rw [← exceptionalBoundaryValues t]
    exact hout
  have hband : q ∈
      (Finset.Icc (Nat.ceil (x ^ ((9519 : ℝ) / 50000)))
        (Nat.floor (x ^ ((6 : ℝ) / 25)))).filter Nat.Prime ↔
      (9519 : ℝ) / 50000 ≤ gamma ∧ gamma ≤ (6 : ℝ) / 25 := by
    rw [Finset.mem_filter, Finset.mem_Icc, and_iff_left hqprime,
      Nat.ceil_le, Nat.le_floor_iff (Real.rpow_nonneg hx0.le _),
      Real.le_logb_iff_rpow_le hx hqpos, Real.logb_le_iff_le_rpow hx hqpos]
  have halpha (i : Fin 5) : Real.logb x
      ((Fin.snoc (α := fun _ => ℕ) p q i : ℕ) : ℝ) =
      (Fin.snoc (α := fun _ => ℝ) t gamma) i :=
    congrFun (Fin.comp_snoc (fun n : ℕ => Real.logb x (n : ℝ)) p q) i
  dsimp only
  simp_rw [halpha]
  rw [hband]
  by_cases hj : j.val = 0
  · simp only [ite_eq_left hj]
    change (((9519 : ℝ) / 50000 ≤ gamma ∧ gamma ≤ (6 : ℝ) / 25) ∧
      (9519 : ℝ) / 50000 ≤ t 3 ∧ t 3 < t 2 ∧ t 2 < t 1 ∧ t 1 < t 0 ∧
      t 0 < (40481 : ℝ) / 100000 ∧ t 0 + t 1 < (40481 : ℝ) / 100000 ∧
      (59519 : ℝ) / 100000 < t 1 + t 2 + t 3 ∧ (p 3 : ℝ) ≤ (q : ℝ)) ↔ _
    rw [← Real.logb_le_logb hx (hpos 3) hqpos]
    exact family_zero_finite_cuts_iff_closed_of_outside_strips t gamma delta
      ht hmove0 hmove hdelta hsmall (hfaces 0) (hfaces 1) (hfaces 2)
      (hfaces 3) (hfaces 4) (hfaces 5)
  · simp only [ite_eq_right hj]
    exact family_one_finite_cuts_iff_closed_of_outside_strips t gamma delta
      ht hmove0 hmove hdelta hsmall (hfaces 0)
      (by
        have h12 : delta < |t 1 - t 2| := hfaces 1
        simpa only [abs_sub_comm] using h12) (hfaces 6) (hfaces 7) (hfaces 5)

section
open Real Topology
open Classical in
theorem prime_prefix_compact_geometry
    (x : ℝ) (hx : 1 < x) (p : Fin 4 → ℕ)
    (hp : ∀ i, p i ∈
      (Finset.Icc (Nat.ceil (x ^ ((9519 : ℝ) / 50000)))
        (Nat.floor (x ^ ((6 : ℝ) / 25)))).filter Nat.Prime) :
    let t : Fin 4 → ℝ := fun i => Real.logb x (p i : ℝ)
    let M : ℝ := ∏ i, (p i : ℝ)
    (∀ i, (9519 : ℝ) / 50000 ≤ t i ∧ t i ≤ (6 : ℝ) / 25) ∧
      0 < M ∧ M ≤ x ^ ((24 : ℝ) / 25) ∧
      (1 : ℝ) / 25 ≤ 1 - ∑ i, t i ∧ Real.logb x M = ∑ i, t i := by
  let t : Fin 4 → ℝ := fun i => Real.logb x (p i : ℝ)
  let M : ℝ := ∏ i, (p i : ℝ)
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hpos (i : Fin 4) : 0 < (p i : ℝ) :=
    Nat.cast_pos.mpr (Finset.mem_filter.mp (hp i)).2.pos
  have ht : ∀ i, (9519 : ℝ) / 50000 ≤ t i ∧ t i ≤ (6 : ℝ) / 25 := by
    intro i
    have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp (hp i)).1
    constructor
    · exact (Real.le_logb_iff_rpow_le hx (hpos i)).mpr (Nat.ceil_le.mp hi.1)
    · exact (Real.logb_le_iff_le_rpow hx (hpos i)).mpr
        ((Nat.le_floor_iff (Real.rpow_pos_of_pos hx0 _).le).mp hi.2)
  have hMpos : 0 < M := Finset.prod_pos (fun i _ => hpos i)
  have hlog : Real.logb x M = ∑ i, t i :=
    Real.logb_prod Finset.univ (fun i : Fin 4 => (p i : ℝ))
      (fun i _ => (hpos i).ne')
  have hsum : (∑ i, t i) ≤ (24 : ℝ) / 25 := by
    simp only [Fin.sum_univ_four]
    linarith [(ht 0).2, (ht 1).2, (ht 2).2, (ht 3).2]
  have hMhi : M ≤ x ^ ((24 : ℝ) / 25) :=
    (Real.logb_le_iff_le_rpow hx hMpos).mp (by rw [hlog]; exact hsum)
  have hbeta : (1 : ℝ) / 25 ≤ 1 - ∑ i, t i := by linarith
  exact ⟨ht, hMpos, hMhi, hbeta, hlog⟩

open Classical in
theorem exists_closed_final_prime_prefix_error_control :
    ∃ K : ℝ, 0 < K ∧
      ∀ᶠ x : ℝ in Filter.atTop,
        ∀ u v : ℝ, 1 ≤ u → u ≤ v → v ≤ 2 →
          let P : Finset ℕ :=
            (Finset.Icc (Nat.ceil (x ^ ((9519 : ℝ) / 50000)))
              (Nat.floor (x ^ ((6 : ℝ) / 25)))).filter Nat.Prime
          let E : (Fin 4 → ℕ) → ℝ := fun p =>
            let M : ℝ := ∏ i, (p i : ℝ)
            let beta : ℝ := 1 - ∑ i, Real.logb x (p i : ℝ)
            Real.log x / x *
                (((Finset.Icc (Nat.ceil (u * x / M)) (Nat.floor (v * x / M))).filter
                  Nat.Prime).card : ℝ) -
              (v - u) * (M * beta)⁻¹
          (∀ p ∈ Fintype.piFinset (fun _ : Fin 4 => P),
            |E p| ≤ K / ((∏ i, (p i : ℝ)) * ((1 : ℝ) / 25) ^ 2 * Real.log x) +
              Real.log x / x) ∧
          (∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => P), |E p|) ≤
            625 * K / Real.log x * (∑ q ∈ P, (q : ℝ)⁻¹) ^ 4 +
              Real.log x / x * (Nat.floor (x ^ ((6 : ℝ) / 25)) : ℝ) ^ 4 := by
  obtain ⟨K, Y, hK, _, hcount⟩ := exists_closed_final_prime_uniform
  refine ⟨K, hK, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 25)).eventually_ge_atTop Y]
      with x hx hYx
  intro u v hu huv hv
  let P : Finset ℕ :=
    (Finset.Icc (Nat.ceil (x ^ ((9519 : ℝ) / 50000)))
      (Nat.floor (x ^ ((6 : ℝ) / 25)))).filter Nat.Prime
  let E : (Fin 4 → ℕ) → ℝ := fun p =>
    let M : ℝ := ∏ i, (p i : ℝ)
    let beta : ℝ := 1 - ∑ i, Real.logb x (p i : ℝ)
    Real.log x / x *
        (((Finset.Icc (Nat.ceil (u * x / M)) (Nat.floor (v * x / M))).filter
          Nat.Prime).card : ℝ) -
      (v - u) * (M * beta)⁻¹
  have hpoint : ∀ p ∈ Fintype.piFinset (fun _ : Fin 4 => P),
      |E p| ≤ K / ((∏ i, (p i : ℝ)) * ((1 : ℝ) / 25) ^ 2 * Real.log x) +
        Real.log x / x := by
    intro p hp
    obtain ⟨_, hMpos, hMhi, _, hlog⟩ :=
      prime_prefix_compact_geometry x hx p (Fintype.mem_piFinset.mp hp)
    have hscale : (∏ i, (p i : ℝ)) ≤ x ^ (1 - (1 : ℝ) / 25) := by
      norm_num
      exact hMhi
    simpa only [E, hlog] using
      hcount ((1 : ℝ) / 25) x (∏ i, (p i : ℝ)) u v (by norm_num) hx hYx
        hMpos hscale hu huv hv
  refine ⟨hpoint, ?_⟩
  have hterm (p : Fin 4 → ℕ) :
      K / ((∏ i, (p i : ℝ)) * ((1 : ℝ) / 25) ^ 2 * Real.log x) =
        (625 * K / Real.log x) * (∏ i, (p i : ℝ))⁻¹ := by
    norm_num [div_eq_mul_inv, mul_inv_rev]
    ring
  have hrecip :
      (∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => P), (∏ i, (p i : ℝ))⁻¹) =
        (∑ q ∈ P, (q : ℝ)⁻¹) ^ 4 := by
    simpa only [Finset.prod_inv_distrib] using
      (Finset.sum_pow' P (fun q : ℕ => (q : ℝ)⁻¹) 4).symm
  have hcard : P.card ≤ Nat.floor (x ^ ((6 : ℝ) / 25)) := by
    calc
      P.card ≤ (Finset.Icc 1 (Nat.floor (x ^ ((6 : ℝ) / 25)))).card := by
        apply Finset.card_le_card
        intro q hq
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hq).2.pos,
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2⟩
      _ = Nat.floor (x ^ ((6 : ℝ) / 25)) := by simp
  have hcardR : (P.card : ℝ) ≤ (Nat.floor (x ^ ((6 : ℝ) / 25)) : ℝ) := by
    exact_mod_cast hcard
  have hlogpos : 0 < Real.log x := Real.log_pos hx
  have hxpos : 0 < x := zero_lt_one.trans hx
  calc
    _ ≤ ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => P),
        ((625 * K / Real.log x) * (∏ i, (p i : ℝ))⁻¹ + Real.log x / x) := by
      change (∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => P), |E p|) ≤ _
      apply Finset.sum_le_sum
      intro p hp
      rw [← hterm p]
      exact hpoint p hp
    _ = 625 * K / Real.log x * (∑ q ∈ P, (q : ℝ)⁻¹) ^ 4 +
        Real.log x / x * (P.card : ℝ) ^ 4 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hrecip]
      simp [mul_comm]
    _ ≤ _ := add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardR 4)
        (div_nonneg hlogpos.le hxpos.le))

open Classical in
theorem closed_final_prime_prefix_error_uniform :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∀ᶠ x : ℝ in Filter.atTop,
        ∀ u v : ℝ, 1 ≤ u → u ≤ v → v ≤ 2 →
          let P : Finset ℕ :=
            (Finset.Icc (Nat.ceil (x ^ ((9519 : ℝ) / 50000)))
              (Nat.floor (x ^ ((6 : ℝ) / 25)))).filter Nat.Prime
          (∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => P),
            |let M : ℝ := ∏ i, (p i : ℝ)
             let beta : ℝ := 1 - ∑ i, Real.logb x (p i : ℝ)
             Real.log x / x *
                 (((Finset.Icc (Nat.ceil (u * x / M)) (Nat.floor (v * x / M))).filter
                   Nat.Prime).card : ℝ) -
               (v - u) * (M * beta)⁻¹|) ≤ epsilon := by
  intro epsilon hepsilon
  obtain ⟨K, _, hcontrol⟩ := exists_closed_final_prime_prefix_error_control
  have hlimit := five_prime_error_envelope (625 * K)
  filter_upwards [hcontrol, hlimit.eventually_le_const hepsilon] with x hx hsmall
  intro u v hu huv hv
  exact ((hx u v hu huv hv).2).trans hsmall

end

section
open Topology

theorem exceptionalPrimeDefect_interval_mass_coefficient :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∀ᶠ x : ℝ in Filter.atTop,
        ∀ (j : Fin 2) (u v : ℝ),
          1 ≤ u → u ≤ v → v ≤ 2 →
            |Real.log x / x *
                (∑ n ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x)),
                  exceptionalPrimeDefect x j n) -
              (v - u) * exceptionalMassCoefficient j| ≤ epsilon := by
  classical
  intro epsilon hepsilon
  have he4 : 0 < epsilon / 4 := by positivity
  let P (x : ℝ) : Finset ℕ :=
    (Finset.Icc (Nat.ceil (x ^ ((9519 : ℝ) / 50000)))
      (Nat.floor (x ^ ((6 : ℝ) / 25)))).filter Nat.Prime
  let w (x : ℝ) (p : Fin 4 → ℕ) : ℝ :=
    ((∏ i, (p i : ℝ)) * (1 - ∑ i, Real.logb x (p i : ℝ)))⁻¹
  let R (j : Fin 2) (x : ℝ) (p : Fin 4 → ℕ) : Prop :=
    let t : Fin 4 → ℝ := fun i => Real.logb x (p i : ℝ)
    let alpha : Fin 5 → ℝ := Fin.snoc t (1 - ∑ i, t i)
    (∀ i, (9519 : ℝ) / 50000 ≤ alpha i) ∧
      (if j.val = 0 then
        alpha 3 ≤ alpha 2 ∧ alpha 2 ≤ alpha 1 ∧ alpha 1 ≤ alpha 0 ∧
        alpha 3 ≤ alpha 4 ∧ alpha 0 + alpha 1 ≤ (40481 : ℝ) / 100000 ∧
        (59519 : ℝ) / 100000 ≤ alpha 1 + alpha 2 + alpha 3
      else
        alpha 1 ≤ alpha 0 ∧ alpha 1 ≤ alpha 2 ∧ alpha 3 ≤ alpha 4 ∧
        alpha 0 + alpha 2 ≤ (40481 : ℝ) / 100000 ∧
        (59519 : ℝ) / 100000 ≤ alpha 0 + alpha 1 + alpha 3)
  let S (j : Fin 2) (x : ℝ) : ℝ :=
    ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => P x), if R j x p then w x p else 0
  let B (x : ℝ) (i : Fin 8) (p : Fin 4 → ℕ) : Prop :=
    |(∑ k, exceptionalBoundaryNormals i k * Real.logb x (p k : ℝ)) -
      exceptionalBoundaryOffsets i| ≤ Real.log 2 / Real.log x
  let H (x : ℝ) : ℝ := ∑ i : Fin 8,
    ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => P x), if B x i p then w x p else 0
  have hSlimit (j : Fin 2) : Tendsto (S j) atTop (nhds (exceptionalMassCoefficient j)) := by
    simpa only [S, R, P, w] using exceptionalMassCoefficient_reciprocal_region_tendsto j
  have hHlimit : Tendsto H atTop (nhds 0) := by
    simpa only [H, B, P, w, one_mul] using
      reciprocal_four_weighted_affine_moving_strip_finset_tendsto
        (Finset.univ : Finset (Fin 8)) exceptionalBoundaryNormals
        exceptionalBoundaryOffsets (fun _ => (1 : ℝ))
        (fun i _ => exceptionalBoundaryNormals_ne_zero i) (by intro i _; norm_num)
  have hSsmall : ∀ᶠ x : ℝ in atTop,
      ∀ j : Fin 2, |S j x - exceptionalMassCoefficient j| ≤ epsilon / 4 := by
    apply Filter.eventually_all.mpr
    intro j
    have hdiff : Tendsto (fun x => |S j x - exceptionalMassCoefficient j|)
        atTop (nhds 0) := by
      simpa only [sub_self, abs_zero] using
        ((hSlimit j).sub_const (exceptionalMassCoefficient j)).abs
    exact hdiff.eventually_le_const he4
  have hdelta : Tendsto (fun x : ℝ => Real.log 2 / Real.log x) atTop (nhds 0) :=
    Real.tendsto_log_atTop.const_div_atTop (Real.log 2)
  have hsmall : ∀ᶠ x : ℝ in atTop, Real.log 2 / Real.log x <
      min ((19 : ℝ) / 12500) ((481 : ℝ) / 20000) := by
    filter_upwards [hdelta.eventually_le_const (by norm_num : (0 : ℝ) < 19 / 25000)]
      with x hx
    exact hx.trans_lt (by norm_num)
  filter_upwards [closed_final_prime_prefix_error_uniform (epsilon / 4) he4,
    hHlimit.eventually_le_const he4, hSsmall, hsmall,
    exceptionalPrimeDefect_interval_as_prefix_slice,
    Filter.eventually_gt_atTop (1 : ℝ)] with x hcount hstrip hregion hsmall hslice hx
  intro j u v hu huv hv
  let slice (p : Fin 4 → ℕ) : Finset ℕ :=
    (Finset.Icc (Nat.ceil (u * x / (∏ i, (p i : ℝ))))
      (Nat.floor (v * x / (∏ i, (p i : ℝ))))).filter Nat.Prime
  let E (p : Fin 4 → ℕ) : ℝ :=
    |Real.log x / x * ((slice p).card : ℝ) - (v - u) * w x p|
  let cut (p : Fin 4 → ℕ) (q : ℕ) : Prop :=
    let p5 : Fin 5 → ℕ := Fin.snoc p q
    let alpha : Fin 5 → ℝ := fun i => Real.logb x (p5 i : ℝ)
    q ∈ P x ∧
      (if j.val = 0 then
        (9519 : ℝ) / 50000 ≤ alpha 3 ∧
        alpha 3 < alpha 2 ∧ alpha 2 < alpha 1 ∧ alpha 1 < alpha 0 ∧
        alpha 0 < (40481 : ℝ) / 100000 ∧
        alpha 0 + alpha 1 < (40481 : ℝ) / 100000 ∧
        (59519 : ℝ) / 100000 < alpha 1 + alpha 2 + alpha 3 ∧
        (p5 3 : ℝ) ≤ (p5 4 : ℝ)
      else
        (∀ i, (9519 : ℝ) / 50000 ≤ alpha i ∧
          alpha i ≤ 1 - 4 * ((9519 : ℝ) / 50000)) ∧
        alpha 1 < alpha 0 ∧ alpha 1 < alpha 2 ∧
        alpha 0 + alpha 2 < (40481 : ℝ) / 100000 ∧
        (59519 : ℝ) / 100000 < alpha 0 + alpha 1 + alpha 3 ∧
        alpha 3 ≤ alpha 4)
  have hE : (∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => P x), E p) ≤ epsilon / 4 := by
    simpa only [E, slice, P, w] using hcount u v hu huv hv
  have hw : ∀ p ∈ Fintype.piFinset (fun _ : Fin 4 => P x), 0 ≤ w x p := by
    intro p hp
    obtain ⟨_, hM, _, hbeta, _⟩ :=
      prime_prefix_compact_geometry x hx p (Fintype.mem_piFinset.mp hp)
    exact inv_nonneg.mpr (mul_nonneg hM.le (by linarith))
  have hstable : ∀ p ∈ Fintype.piFinset (fun _ : Fin 4 => P x),
      (∀ i ∈ (Finset.univ : Finset (Fin 8)), ¬ B x i p) →
      ∀ q ∈ slice p, cut p q ↔ R j x p := by
    intro p hp hout q hq
    have hq' : q ∈ (Finset.Icc (Nat.ceil (u * x / ((∏ i, p i : ℕ) : ℝ)))
        (Nat.floor (v * x / ((∏ i, p i : ℕ) : ℝ)))).filter Nat.Prime := by
      simpa only [slice, Nat.cast_prod] using hq
    simpa only [cut, R, P] using
      prime_slice_finite_cuts_iff_closed_of_outside_strips x u v hx hu huv hv hsmall j p
        (Fintype.mem_piFinset.mp hp)
        (fun i => lt_of_not_ge (hout i (Finset.mem_univ i))) q hq'
  have hidentity :
      (∑ n ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x)),
        exceptionalPrimeDefect x j n) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => P x),
        ∑ q ∈ slice p, if cut p q then (1 : ℝ) else 0 := by
    simpa only [P, slice, cut, Nat.cast_prod] using hslice j u v hu huv hv
  have hL : 0 ≤ Real.log x / x :=
    div_nonneg (Real.log_nonneg hx.le) (zero_lt_one.trans hx).le
  have hbound :
      |Real.log x / x *
          (∑ n ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x)),
            exceptionalPrimeDefect x j n) - (v - u) * S j x| ≤
        2 * (∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => P x), E p) + H x := by
    rw [hidentity]
    convert! finite_slice_count_error_by_boundary_mass
      (Fintype.piFinset (fun _ : Fin 4 => P x)) slice
      (Finset.univ : Finset (Fin 8)) cut (R j x) (B x) (w x) E
      (Real.log x / x) (v - u) hL (by linarith) hw (fun p _ => le_rfl) hstable
  have hscaled : |(v - u) * S j x - (v - u) * exceptionalMassCoefficient j| ≤
      epsilon / 4 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr huv)]
    calc
      _ ≤ (v - u) * (epsilon / 4) :=
        mul_le_mul_of_nonneg_left (hregion j) (sub_nonneg.mpr huv)
      _ ≤ 1 * (epsilon / 4) := mul_le_mul_of_nonneg_right (by linarith) he4.le
      _ = epsilon / 4 := one_mul _
  calc
    _ ≤ |Real.log x / x *
          (∑ n ∈ Finset.Icc (Nat.ceil (u * x)) (Nat.floor (v * x)),
            exceptionalPrimeDefect x j n) - (v - u) * S j x| +
        |(v - u) * S j x - (v - u) * exceptionalMassCoefficient j| := abs_sub_le _ _ _
    _ ≤ (2 * (∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => P x), E p) + H x) +
        epsilon / 4 := add_le_add hbound hscaled
    _ ≤ epsilon := by linarith

theorem closed_dyadic_prime_count_tendsto :
    Tendsto (fun x : ℝ => Real.log x / x *
      (((Finset.Icc (Nat.ceil x) (Nat.floor (2 * x))).filter Nat.Prime).card : ℝ))
      atTop (nhds 1) := by
  obtain ⟨K, Y, _, _, hcount⟩ := exists_closed_final_prime_uniform
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have herr : Tendsto (fun x : ℝ => K / Real.log x + Real.log x / x)
      atTop (nhds 0) := by
    simpa only [zero_add] using (Real.tendsto_log_atTop.const_div_atTop K).add hlog
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
    Filter.eventually_ge_atTop Y, herr.eventually_le_const (half_pos hepsilon)]
      with x hx hY herror
  have h := hcount 1 x 1 1 2 (by norm_num) hx
    (by simpa only [Real.rpow_one] using hY) (by norm_num)
    (by simp) (by norm_num) (by norm_num) (by norm_num)
  have hbound : |Real.log x / x *
      (((Finset.Icc (Nat.ceil x) (Nat.floor (2 * x))).filter Nat.Prime).card : ℝ) - 1| ≤
      K / Real.log x + Real.log x / x := by
    norm_num at h ⊢
    exact h
  simpa only [Real.dist_eq] using hbound.trans_lt (herror.trans_lt (half_lt_self hepsilon))

theorem exceptionalPrimeDefect_dyadic_mass_tendsto (j : Fin 2) :
    Tendsto (fun x : ℝ => Real.log x / x *
      (∑ n ∈ Finset.Icc (Nat.ceil x) (Nat.floor (2 * x)), exceptionalPrimeDefect x j n))
      atTop (nhds (exceptionalMassCoefficient j)) := by
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  filter_upwards [exceptionalPrimeDefect_interval_mass_coefficient
    (epsilon / 2) (half_pos hepsilon)] with x hx
  have h := hx j 1 2 (by norm_num) (by norm_num) (by norm_num)
  have hbound : |Real.log x / x *
      (∑ n ∈ Finset.Icc (Nat.ceil x) (Nat.floor (2 * x)), exceptionalPrimeDefect x j n) -
        exceptionalMassCoefficient j| ≤ epsilon / 2 := by
    norm_num at h ⊢
    exact h
  simpa only [Real.dist_eq] using hbound.trans_lt (half_lt_self hepsilon)

open Classical in
theorem literal_minorant_signed_mean :
    Tendsto
      (fun x : ℝ => Real.log x / x *
        (∑ n ∈ Finset.Icc (Nat.ceil x) (Nat.floor (2 * x)),
          ((if n.Prime then (1 : ℝ) else 0) -
            exceptionalPrimeDefect x 0 n - exceptionalPrimeDefect x 1 n)))
      atTop (nhds (1 - (exceptionalMassCoefficient 0 + exceptionalMassCoefficient 1))) := by
  have hprime : Tendsto (fun x : ℝ => Real.log x / x *
      (∑ n ∈ Finset.Icc (Nat.ceil x) (Nat.floor (2 * x)),
        if n.Prime then (1 : ℝ) else 0)) atTop (nhds 1) := by
    simpa only [Finset.sum_boole] using closed_dyadic_prime_count_tendsto
  convert (hprime.sub (exceptionalPrimeDefect_dyadic_mass_tendsto 0)).sub
    (exceptionalPrimeDefect_dyadic_mass_tendsto 1) using 1
  · funext x
    simp only [Finset.sum_sub_distrib, mul_sub]
  · congr 1
    ring

end

section
open Set

theorem standardFourSimplex_volume :
    volume {x : Fin 4 → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} =
      ENNReal.ofReal (1 / 24 : ℝ) := by
  have hnull : volume {x : Fin 4 → ℝ | ∑ i, x i = 1} = 0 := by
    simpa only [one_mul] using
      affine_hyperplane_null (fun _ => 1) 1 ⟨0, one_ne_zero⟩
  have hne : ∀ᵐ x : Fin 4 → ℝ ∂volume, ∑ i, x i ≠ 1 := by
    simpa only [ae_iff, not_not] using hnull
  have hset :
      {x : Fin 4 → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} =ᵐ[volume]
        (Icc (fun _ : Fin 4 => (0 : ℝ)) (fun _ => (1 : ℝ)) ∩
          {x | (0 : ℝ) ≤ ∑ i, x i ∧ ∑ i, x i < 1} : Set (Fin 4 → ℝ)) := by
    filter_upwards [hne] with x hx
    constructor
    · intro h
      refine ⟨⟨h.1, ?_⟩, Finset.sum_nonneg (fun i _ => h.1 i),
        lt_of_le_of_ne h.2 hx⟩
      intro i
      exact (Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)).trans h.2
    · intro h
      exact ⟨h.1.1, h.2.2.le⟩
  rw [measure_congr hset]
  have hcarry := unitCube_carry_eq_forwardDifference 4 0 (by norm_num)
  norm_num [Function.iterate_succ_apply', fwdDiff] at hcarry
  exact hcarry

open scoped Matrix

noncomputable def minorantVertices1 : Fin 7 → (Fin 4 → ℝ) :=
  ![![-1/3, -1/3, -1/3, -1/3],
    ![0, 0, 0, 0],
    ![1/2, 1/2, -3/4, -3/4],
    ![1/2, 1/2, -1/3, -1/3],
    ![1/2, 1/2, 1/2, -2],
    ![1/2, 1/2, 1/2, -3/4],
    ![4/3, -1/3, -1/3, -1/3]]

noncomputable def minorantVertices2 : Fin 7 → (Fin 4 → ℝ) :=
  ![![-2, -2, -2, 3],
    ![-1/3, -1/3, 4/3, -1/3],
    ![1/2, -2, 1/2, 1/2],
    ![1/2, 1/2, 1/2, -2],
    ![1/2, 1/2, 1/2, -3/4],
    ![3, -2, -2, -2],
    ![3, -2, -2, 1/2]]

def minorantSimplexIndices1 : Fin 3 → (Fin 5 → Fin 7) :=
  ![![0, 1, 3, 5, 6], ![0, 2, 3, 5, 6], ![0, 2, 4, 5, 6]]

def minorantSimplexIndices2 : Fin 3 → (Fin 5 → Fin 7) :=
  ![![0, 1, 2, 5, 6], ![0, 1, 3, 4, 6], ![0, 1, 3, 5, 6]]

theorem convexHull_five_eq_affine_image (v : Fin 5 → (Fin 4 → ℝ)) :
    convexHull ℝ (Set.range v) =
      (fun u : Fin 4 → ℝ =>
        v 0 + (fun r c : Fin 4 => v c.succ r - v 0 r) *ᵥ u) ''
        {u | (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ 1} := by
  classical
  let M : Matrix (Fin 4) (Fin 4) ℝ := fun r c => v c.succ r - v 0 r
  let D : Set (Fin 4 → ℝ) := {u | (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ 1}
  let f : (Fin 4 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ) :=
    AffineMap.const ℝ (Fin 4 → ℝ) (v 0) + (Matrix.toLin' M).toAffineMap
  have hD : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => ?_, ?_⟩
    · change 0 ≤ a * x i + b * y i
      exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · change (∑ i, (a * x i + b * y i)) ≤ 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      calc
        a * (∑ i, x i) + b * (∑ i, y i) ≤ a * 1 + b * 1 :=
          (add_le_add) (mul_le_mul_of_nonneg_left hx.2 ha)
            (mul_le_mul_of_nonneg_left hy.2 hb)
        _ = 1 := by simpa using hab
  change convexHull ℝ (Set.range v) = f '' D
  refine Set.Subset.antisymm (convexHull_min ?_ (hD.affine_image f)) ?_
  · rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨0, ⟨fun _ => le_rfl, by simp⟩, ?_⟩
      simp [f]
    · refine ⟨Pi.single j 1, ⟨?_, ?_⟩, ?_⟩
      · exact (Pi.single_nonneg (α := fun _ : Fin 4 => ℝ) (i := j)
          (a := (1 : ℝ))).2 (zero_le_one : (0 : ℝ) ≤ 1)
      · simpa only [Fintype.sum_pi_single'] using (le_rfl : (1 : ℝ) ≤ 1)
      · change v 0 + M *ᵥ Pi.single j 1 = v j.succ
        rw [Matrix.mulVec_single_one]
        ext r
        change v 0 r + (v j.succ r - v 0 r) = v j.succ r
        ring
  · rintro _ ⟨u, hu, rfl⟩
    refine mem_convexHull_of_exists_fintype
      (Fin.cons (1 - ∑ i, u i) u) v ?_ ?_ (fun i => Set.mem_range_self i) ?_
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact sub_nonneg.mpr hu.2
      · exact hu.1 j
    · simp
    · change
        (∑ i : Fin 5, (Fin.cons (1 - ∑ j, u j) u : Fin 5 → ℝ) i • v i) =
          v 0 + (Matrix.toLin' M) u
      rw [Matrix.toLin'_apply]
      ext r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
      change
        (∑ i : Fin 5, (Fin.cons (1 - ∑ j, u j) u : Fin 5 → ℝ) i * v i r) =
          v 0 r + ∑ j : Fin 4, (v j.succ r - v 0 r) * u j
      simp [Fin.sum_univ_succ]
      ring

theorem volume_convexHull_five (v : Fin 5 → (Fin 4 → ℝ)) :
    volume (convexHull ℝ (Set.range v)) =
      ENNReal.ofReal |Matrix.det (fun r c : Fin 4 => v c.succ r - v 0 r)| / 24 := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := fun r c => v c.succ r - v 0 r
  let D : Set (Fin 4 → ℝ) := {u | (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ 1}
  rw [convexHull_five_eq_affine_image]
  change volume ((fun u : Fin 4 → ℝ => v 0 + M *ᵥ u) '' D) =
    ENNReal.ofReal |Matrix.det M| / 24
  calc
    volume ((fun u : Fin 4 → ℝ => v 0 + M *ᵥ u) '' D) =
        volume ((fun y : Fin 4 → ℝ => v 0 + y) '' ((Matrix.toLin' M) '' D)) := by
      rw [← Set.image_comp]
      rfl
    _ = volume ((Matrix.toLin' M) '' D) := by
      rw [Set.image_add_left, measure_preimage_add]
    _ = ENNReal.ofReal |Matrix.det M| * volume D := by
      simpa only [LinearMap.det_toLin'] using
        (Measure.addHaar_image_linearMap (volume : Measure (Fin 4 → ℝ))
          (Matrix.toLin' M) D)
    _ = ENNReal.ofReal |Matrix.det M| / 24 := by
      have hD : volume D = (1 : ℝ≥0∞) / 24 := by
        simpa only [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (24 : ℝ)),
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using
          standardFourSimplex_volume
      rw [hD]
      simp [div_eq_mul_inv]

theorem minorantSimplex1_edge_det (j : Fin 3) :
    let v : Fin 5 → (Fin 4 → ℝ) := fun k =>
      minorantVertices1 (minorantSimplexIndices1 j k)
    Matrix.det (fun r c : Fin 4 => v c.succ r - v 0 r) =
      (![-125/216, 625/864, -625/288] : Fin 3 → ℝ) j := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r c =>
    minorantVertices1 (minorantSimplexIndices1 j c.succ) r -
      minorantVertices1 (minorantSimplexIndices1 j 0) r
  change Matrix.det M = _
  rw [Matrix.det_succ_column M (3 : Fin 4)]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply]
  fin_cases j <;> norm_num [M, minorantVertices1, minorantSimplexIndices1,
    Matrix.of_apply, Fin.succAbove, Fin.lt_def, Fin.succ, Fin.castSucc, Fin.castAdd,
    Fin.castLE]

theorem minorantSimplex2_edge_det (j : Fin 3) :
    let v : Fin 5 → (Fin 4 → ℝ) := fun k =>
      minorantVertices2 (minorantSimplexIndices2 j k)
    Matrix.det (fun r c : Fin 4 => v c.succ r - v 0 r) =
      (![625/12, 625/24, -625/12] : Fin 3 → ℝ) j := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r c =>
    minorantVertices2 (minorantSimplexIndices2 j c.succ) r -
      minorantVertices2 (minorantSimplexIndices2 j 0) r
  change Matrix.det M = _
  rw [Matrix.det_succ_column M (3 : Fin 4)]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply]
  fin_cases j <;> norm_num [M, minorantVertices2, minorantSimplexIndices2,
    Matrix.of_apply, Fin.succAbove, Fin.lt_def, Fin.succ, Fin.castSucc, Fin.castAdd,
    Fin.castLE]

theorem minorantSimplex1_volume (j : Fin 3) :
    volume (convexHull ℝ (Set.range fun k : Fin 5 =>
      minorantVertices1 (minorantSimplexIndices1 j k))) =
      (![125/5184, 625/20736, 625/6912] : Fin 3 → ℝ≥0∞) j := by
  rw [volume_convexHull_five]
  have hd := minorantSimplex1_edge_det j
  dsimp only at hd
  rw [hd]
  fin_cases j <;> simp only [Matrix.cons_val, Fin.reduceFinMk]
  all_goals
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num

theorem minorantSimplex2_volume (j : Fin 3) :
    volume (convexHull ℝ (Set.range fun k : Fin 5 =>
      minorantVertices2 (minorantSimplexIndices2 j k))) =
      (![625/288, 625/576, 625/288] : Fin 3 → ℝ≥0∞) j := by
  rw [volume_convexHull_five]
  have hd := minorantSimplex2_edge_det j
  dsimp only at hd
  rw [hd]
  fin_cases j <;> simp only [Matrix.cons_val, Fin.reduceFinMk]
  all_goals
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num

end

section
open Set

theorem volume_affine_rescale_four (b : Fin 4 → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (S : Set (Fin 4 → ℝ)) :
    volume ((fun z => b + c • z) '' S) = ENNReal.ofReal (c ^ 4) * volume S := by
  have himage : (fun z => b + c • z) '' S = (fun y => b + y) '' (c • S) := by
    rw [← Set.image_smul, Set.image_image]
  rw [himage, Set.image_add_left, measure_preimage_add]
  simpa using Measure.addHaar_smul_of_nonneg
    (volume : Measure (Fin 4 → ℝ)) hc S

theorem volume_sourceAlpha_image (S : Set (Fin 4 → ℝ)) :
    volume ((fun z : Fin 4 → ℝ => fun i =>
      (1 / 5 : ℝ) + (481 / 100000 : ℝ) * z i) '' S) =
        ENNReal.ofReal ((481 / 100000 : ℝ) ^ 4) * volume S := by
  have hfun : (fun z : Fin 4 → ℝ =>
      (fun _ => (1 / 5 : ℝ)) + (481 / 100000 : ℝ) • z) =
      (fun z : Fin 4 → ℝ => fun i => (1 / 5 : ℝ) + (481 / 100000 : ℝ) * z i) := by
    funext z i
    rfl
  rw [← hfun]
  exact volume_affine_rescale_four (fun _ => (1 / 5 : ℝ))
    (481 / 100000) (by norm_num) S

theorem volume_real_sourceAlpha_image (S : Set (Fin 4 → ℝ)) :
    volume.real ((fun z : Fin 4 → ℝ => fun i =>
      (1 / 5 : ℝ) + (481 / 100000 : ℝ) * z i) '' S) =
        (481 / 100000 : ℝ) ^ 4 * volume.real S := by
  simp only [measureReal_def, volume_sourceAlpha_image, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (481 / 100000 : ℝ) ^ 4)]

theorem convex_minorant_halfspaces1 :
    Convex ℝ {z : Fin 4 → ℝ | (∀ j, -2 ≤ z j) ∧ -2 ≤ -(∑ j, z j) ∧
      z 1 ≤ z 0 ∧ z 2 ≤ z 1 ∧ z 3 ≤ z 2 ∧
      z 3 ≤ -(∑ j, z j) ∧ z 0 + z 1 ≤ 1 ∧
      -1 ≤ z 1 + z 2 + z 3} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hx hy ⊢
  rcases hx with ⟨hx, hxsum, hx10, hx21, hx32, hx3, hx01, hx123⟩
  rcases hy with ⟨hy, hysum, hy10, hy21, hy32, hy3, hy01, hy123⟩
  have hmix {p q r s : ℝ} (hp : p ≤ q) (hr : r ≤ s) :
      a * p + b * r ≤ a * q + b * s :=
    (add_le_add) (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hr hb)
  refine ⟨?_, ?_, hmix hx10 hy10, hmix hx21 hy21, hmix hx32 hy32, ?_, ?_, ?_⟩
  · intro j
    have h := hmix (hx j) (hy j)
    nlinarith only [h, hab]
  · have h := hmix hxsum hysum
    simp [Fin.sum_univ_succ] at h ⊢
    nlinarith only [h, hab]
  · have h := hmix hx3 hy3
    simp [Fin.sum_univ_succ] at h ⊢
    nlinarith only [h, hab]
  · have h := hmix hx01 hy01
    nlinarith only [h, hab]
  · have h := hmix hx123 hy123
    nlinarith only [h, hab]

theorem minorantVertices1_mem_halfspaces (i : Fin 7) :
    minorantVertices1 i ∈ {z : Fin 4 → ℝ | (∀ j, -2 ≤ z j) ∧ -2 ≤ -(∑ j, z j) ∧
      z 1 ≤ z 0 ∧ z 2 ≤ z 1 ∧ z 3 ≤ z 2 ∧
      z 3 ≤ -(∑ j, z j) ∧ z 0 + z 1 ≤ 1 ∧
      -1 ≤ z 1 + z 2 + z 3} := by
  fin_cases i
  all_goals
    norm_num [minorantVertices1, Fin.forall_fin_succ, Fin.sum_univ_succ,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

theorem minorant_simplex1_subset_halfspaces (j : Fin 3) :
    convexHull ℝ (Set.range fun k : Fin 5 =>
      minorantVertices1 (minorantSimplexIndices1 j k)) ⊆
      {z : Fin 4 → ℝ | (∀ j, -2 ≤ z j) ∧ -2 ≤ -(∑ j, z j) ∧
      z 1 ≤ z 0 ∧ z 2 ≤ z 1 ∧ z 3 ≤ z 2 ∧
      z 3 ≤ -(∑ j, z j) ∧ z 0 + z 1 ≤ 1 ∧
      -1 ≤ z 1 + z 2 + z 3} := by
  refine convexHull_min ?_ convex_minorant_halfspaces1
  rintro _ ⟨k, rfl⟩
  exact minorantVertices1_mem_halfspaces _

theorem minorant_halfspaces1_eq_iUnion :
    {z : Fin 4 → ℝ | (∀ j, -2 ≤ z j) ∧ -2 ≤ -(∑ j, z j) ∧
      z 1 ≤ z 0 ∧ z 2 ≤ z 1 ∧ z 3 ≤ z 2 ∧
      z 3 ≤ -(∑ j, z j) ∧ z 0 + z 1 ≤ 1 ∧
      -1 ≤ z 1 + z 2 + z 3} =
      ⋃ j : Fin 3, convexHull ℝ (Set.range fun k : Fin 5 =>
      minorantVertices1 (minorantSimplexIndices1 j k)) := by
  apply Set.Subset.antisymm
  · intro z hz
    simp only [Set.mem_iUnion]
    rcases hz with ⟨_, _, h10, h21, h32, h3, h01, h123⟩
    have hL : 0 ≤ -z 0 - z 1 - z 2 - 2 * z 3 := by
      have h := h3
      simp [Fin.sum_univ_succ] at h
      linarith
    have hR : 0 ≤ 1 - z 0 - z 1 := by linarith
    have hT : 0 ≤ 1 + z 1 + z 2 + z 3 := by linarith
    by_cases hA : 0 ≤ 1 + z 2 + 2 * z 3
    · refine ⟨0, ?_⟩
      apply mem_convexHull_of_exists_fintype
        (![3 * (-z 0 - z 1 - z 2 - 2 * z 3) / 5,
          1 + z 2 + 2 * z 3, 6 * (z 1 - z 2) / 5,
          4 * (z 2 - z 3) / 5, 3 * (z 0 - z 1) / 5] : Fin 5 → ℝ)
        (fun k => minorantVertices1 (minorantSimplexIndices1 0 k))
      · intro k
        fin_cases k <;> norm_num <;> linarith
      · norm_num [Fin.sum_univ_succ]
        ring
      · intro k
        exact Set.mem_range_self k
      · ext r
        fin_cases r
        all_goals
          simp [Fin.sum_univ_succ, minorantVertices1, minorantSimplexIndices1,
            Pi.smul_apply, smul_eq_mul]
          ring
    · have hA' : 1 + z 2 + 2 * z 3 ≤ 0 := le_of_lt (lt_of_not_ge hA)
      by_cases hB : 0 ≤ 1 + z 1 + 2 * z 3
      · refine ⟨1, ?_⟩
        apply mem_convexHull_of_exists_fintype
          (![3 * (1 - z 0 - z 1) / 5, -4 * (1 + z 2 + 2 * z 3) / 5,
            6 * (1 + z 1 + 2 * z 3) / 5, 4 * (z 2 - z 3) / 5,
            3 * (z 0 - z 1) / 5] : Fin 5 → ℝ)
          (fun k => minorantVertices1 (minorantSimplexIndices1 1 k))
        · intro k
          fin_cases k <;> norm_num <;> linarith
        · norm_num [Fin.sum_univ_succ]
          ring
        · intro k
          exact Set.mem_range_self k
        · ext r
          fin_cases r
          all_goals
            simp [Fin.sum_univ_succ, minorantVertices1, minorantSimplexIndices1,
              Pi.smul_apply, smul_eq_mul]
            ring
      · have hB' : 1 + z 1 + 2 * z 3 ≤ 0 := le_of_lt (lt_of_not_ge hB)
        refine ⟨2, ?_⟩
        apply mem_convexHull_of_exists_fintype
          (![3 * (1 - z 0 - z 1) / 5, 4 * (z 1 - z 2) / 5,
            -2 * (1 + z 1 + 2 * z 3) / 5, 4 * (1 + z 1 + z 2 + z 3) / 5,
            3 * (z 0 - z 1) / 5] : Fin 5 → ℝ)
          (fun k => minorantVertices1 (minorantSimplexIndices1 2 k))
        · intro k
          fin_cases k <;> norm_num <;> linarith
        · norm_num [Fin.sum_univ_succ]
          ring
        · intro k
          exact Set.mem_range_self k
        · ext r
          fin_cases r
          all_goals
            simp [Fin.sum_univ_succ, minorantVertices1, minorantSimplexIndices1,
              Pi.smul_apply, smul_eq_mul]
            ring
  · intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨j, hj⟩
    exact minorant_simplex1_subset_halfspaces j hj

theorem convex_minorant_halfspaces2 :
    Convex ℝ {z : Fin 4 → ℝ | (∀ j, -2 ≤ z j) ∧ -2 ≤ -(∑ j, z j) ∧
      z 1 ≤ z 0 ∧ z 1 ≤ z 2 ∧ z 3 ≤ -(∑ j, z j) ∧
      z 0 + z 2 ≤ 1 ∧ -1 ≤ z 0 + z 1 + z 3} := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hxl, hxe, hx01, hx12, hxd, hx02, hx013⟩
  rcases hy with ⟨hyl, hye, hy01, hy12, hyd, hy02, hy013⟩
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    nlinarith only [hab, mul_le_mul_of_nonneg_left (hxl j) ha,
      mul_le_mul_of_nonneg_left (hyl j) hb]
  · nlinarith only [hab, mul_le_mul_of_nonneg_left hxe ha,
      mul_le_mul_of_nonneg_left hye hb]
  · nlinarith only [mul_le_mul_of_nonneg_left hx01 ha,
      mul_le_mul_of_nonneg_left hy01 hb]
  · nlinarith only [mul_le_mul_of_nonneg_left hx12 ha,
      mul_le_mul_of_nonneg_left hy12 hb]
  · nlinarith only [mul_le_mul_of_nonneg_left hxd ha,
      mul_le_mul_of_nonneg_left hyd hb]
  · nlinarith only [hab, mul_le_mul_of_nonneg_left hx02 ha,
      mul_le_mul_of_nonneg_left hy02 hb]
  · nlinarith only [hab, mul_le_mul_of_nonneg_left hx013 ha,
      mul_le_mul_of_nonneg_left hy013 hb]

theorem minorantVertices2_mem_halfspaces (i : Fin 7) :
    minorantVertices2 i ∈ {z : Fin 4 → ℝ | (∀ j, -2 ≤ z j) ∧ -2 ≤ -(∑ j, z j) ∧
      z 1 ≤ z 0 ∧ z 1 ≤ z 2 ∧ z 3 ≤ -(∑ j, z j) ∧
      z 0 + z 2 ≤ 1 ∧ -1 ≤ z 0 + z 1 + z 3} := by
  fin_cases i
  all_goals
    norm_num [minorantVertices2, Fin.forall_fin_succ, Fin.sum_univ_succ,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

theorem minorant_simplex2_subset_halfspaces (j : Fin 3) :
    convexHull ℝ (Set.range fun k : Fin 5 =>
      minorantVertices2 (minorantSimplexIndices2 j k)) ⊆
      {z : Fin 4 → ℝ | (∀ j, -2 ≤ z j) ∧ -2 ≤ -(∑ j, z j) ∧
      z 1 ≤ z 0 ∧ z 1 ≤ z 2 ∧ z 3 ≤ -(∑ j, z j) ∧
      z 0 + z 2 ≤ 1 ∧ -1 ≤ z 0 + z 1 + z 3} := by
  refine convexHull_min ?_ convex_minorant_halfspaces2
  rintro _ ⟨k, rfl⟩
  exact minorantVertices2_mem_halfspaces _

theorem minorant_halfspaces2_eq_iUnion :
    {z : Fin 4 → ℝ | (∀ j, -2 ≤ z j) ∧ -2 ≤ -(∑ j, z j) ∧
      z 1 ≤ z 0 ∧ z 1 ≤ z 2 ∧ z 3 ≤ -(∑ j, z j) ∧
      z 0 + z 2 ≤ 1 ∧ -1 ≤ z 0 + z 1 + z 3} =
      ⋃ j : Fin 3, convexHull ℝ (Set.range fun k : Fin 5 =>
      minorantVertices2 (minorantSimplexIndices2 j k)) := by
  classical
  apply Set.Subset.antisymm
  · intro z hz
    rcases hz with ⟨hzl, _, hz01, hz12, hzd, hz02, hz013⟩
    have hL : 0 ≤ -z 0 - z 1 - z 2 - 2 * z 3 := by
      simp [Fin.sum_univ_succ] at hzd
      linarith
    have hR : 0 ≤ 1 - z 0 - z 2 := by linarith
    have hT : 0 ≤ 1 + z 0 + z 1 + z 3 := by linarith
    have hb : 0 ≤ z 1 + 2 := by linarith [hzl 1]
    have hab : 0 ≤ z 0 - z 1 := by linarith
    have hcb : 0 ≤ z 2 - z 1 := by linarith
    by_cases hU : 0 ≤ z 2 - 2 * z 1 - 2
    · apply Set.mem_iUnion.mpr
      refine ⟨0, ?_⟩
      refine mem_convexHull_of_exists_fintype
        (![(1 - z 0 - z 2) / 5, 3 * (z 1 + 2) / 5,
          2 * (z 2 - 2 * z 1 - 2) / 5,
          (-z 0 - z 1 - z 2 - 2 * z 3) / 5,
          2 * (1 + z 0 + z 1 + z 3) / 5] : Fin 5 → ℝ)
        (fun k => minorantVertices2 (minorantSimplexIndices2 0 k)) ?_ ?_ ?_ ?_
      · intro k
        fin_cases k <;> dsimp <;> linarith
      · simp [Fin.sum_univ_succ]
        ring
      · intro k
        exact Set.mem_range_self k
      · ext k
        fin_cases k <;>
          simp [Fin.sum_univ_succ, minorantVertices2, minorantSimplexIndices2,
            Pi.smul_apply, smul_eq_mul] <;> ring
    · by_cases hV : 0 ≤ 2 + z 0 + 3 * z 1 + 2 * z 3
      · apply Set.mem_iUnion.mpr
        refine ⟨1, ?_⟩
        refine mem_convexHull_of_exists_fintype
          (![(1 - z 0 - z 2) / 5, 3 * (z 2 - z 1) / 5,
            2 * (-z 0 - z 1 - z 2 - 2 * z 3) / 5,
            2 * (2 + z 0 + 3 * z 1 + 2 * z 3) / 5,
            (z 0 - z 1) / 5] : Fin 5 → ℝ)
          (fun k => minorantVertices2 (minorantSimplexIndices2 1 k)) ?_ ?_ ?_ ?_
        · intro k
          fin_cases k <;> dsimp <;> linarith
        · simp [Fin.sum_univ_succ]
          ring
        · intro k
          exact Set.mem_range_self k
        · ext k
          fin_cases k <;>
            simp [Fin.sum_univ_succ, minorantVertices2, minorantSimplexIndices2,
              Pi.smul_apply, smul_eq_mul] <;> ring
      · have hUn : z 2 - 2 * z 1 - 2 ≤ 0 := le_of_lt (lt_of_not_ge hU)
        have hVn : 2 + z 0 + 3 * z 1 + 2 * z 3 ≤ 0 := le_of_lt (lt_of_not_ge hV)
        apply Set.mem_iUnion.mpr
        refine ⟨2, ?_⟩
        refine mem_convexHull_of_exists_fintype
          (![(1 - z 0 - z 2) / 5, 3 * (z 2 - z 1) / 5,
            -2 * (z 2 - 2 * z 1 - 2) / 5,
            -(2 + z 0 + 3 * z 1 + 2 * z 3) / 5,
            2 * (1 + z 0 + z 1 + z 3) / 5] : Fin 5 → ℝ)
          (fun k => minorantVertices2 (minorantSimplexIndices2 2 k)) ?_ ?_ ?_ ?_
        · intro k
          fin_cases k <;> dsimp <;> linarith
        · simp [Fin.sum_univ_succ]
          ring
        · intro k
          exact Set.mem_range_self k
        · ext k
          fin_cases k <;>
            simp [Fin.sum_univ_succ, minorantVertices2, minorantSimplexIndices2,
              Pi.smul_apply, smul_eq_mul] <;> ring
  · intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨j, hj⟩
    exact minorant_simplex2_subset_halfspaces j hj

theorem minorant_simplex1_pairwise_aedisjoint :
    Pairwise (fun i j : Fin 3 =>
      AEDisjoint (volume : Measure (Fin 4 → ℝ))
        (convexHull ℝ (Set.range fun k : Fin 5 =>
        minorantVertices1 (minorantSimplexIndices1 i k)))
        (convexHull ℝ (Set.range fun k : Fin 5 =>
        minorantVertices1 (minorantSimplexIndices1 j k)))) := by
  let S : Fin 3 → Set (Fin 4 → ℝ) := fun j =>
    convexHull ℝ (Set.range fun k : Fin 5 =>
        minorantVertices1 (minorantSimplexIndices1 j k))
  change Pairwise (fun i j : Fin 3 => AEDisjoint volume (S i) (S j))
  let A : (Fin 4 → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ (Fin 4 → ℝ) 1 +
    ((LinearMap.proj 2 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) +
      (2 : ℝ) • LinearMap.proj 3).toAffineMap
  let B : (Fin 4 → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ (Fin 4 → ℝ) 1 +
    ((LinearMap.proj 1 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) +
      (2 : ℝ) • LinearMap.proj 3).toAffineMap
  have hA : volume {z : Fin 4 → ℝ | A z = 0} = 0 := by
    have hset : {z : Fin 4 → ℝ | A z = 0} =
        {z : Fin 4 → ℝ | (∑ i, (![0, 0, 1, 2] : Fin 4 → ℝ) i * z i) = -1} := by
      ext z
      change (1 + (z 2 + 2 * z 3) = 0) ↔ _
      norm_num [Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail]
      constructor <;> intro hz <;> linarith
    rw [hset]
    exact affine_hyperplane_null
      (![0, 0, 1, 2] : Fin 4 → ℝ) (-1)
      ⟨2, by change (1 : ℝ) ≠ 0; norm_num⟩
  have hB : volume {z : Fin 4 → ℝ | B z = 0} = 0 := by
    have hset : {z : Fin 4 → ℝ | B z = 0} =
        {z : Fin 4 → ℝ | (∑ i, (![0, 1, 0, 2] : Fin 4 → ℝ) i * z i) = -1} := by
      ext z
      change (1 + (z 1 + 2 * z 3) = 0) ↔ _
      norm_num [Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail]
      constructor <;> intro hz <;> linarith
    rw [hset]
    exact affine_hyperplane_null
      (![0, 1, 0, 2] : Fin 4 → ℝ) (-1)
      ⟨1, by change (1 : ℝ) ≠ 0; norm_num⟩
  have hA0 : S 0 ⊆ {z | 0 ≤ A z} := by
    refine convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage A)
    rintro _ ⟨k, rfl⟩
    fin_cases k
    all_goals
      simp only [minorantVertices1, minorantSimplexIndices1,
        Matrix.cons_val, Fin.reduceFinMk]
      norm_num [A, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail]
  have hA1 : S 1 ⊆ {z | A z ≤ 0} := by
    refine convexHull_min ?_ ((convex_Iic (0 : ℝ)).affine_preimage A)
    rintro _ ⟨k, rfl⟩
    fin_cases k
    all_goals
      simp only [minorantVertices1, minorantSimplexIndices1,
        Matrix.cons_val, Fin.reduceFinMk]
      norm_num [A, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail]
  have hA2 : S 2 ⊆ {z | A z ≤ 0} := by
    refine convexHull_min ?_ ((convex_Iic (0 : ℝ)).affine_preimage A)
    rintro _ ⟨k, rfl⟩
    fin_cases k
    all_goals
      simp only [minorantVertices1, minorantSimplexIndices1,
        Matrix.cons_val, Fin.reduceFinMk]
      norm_num [A, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail]
  have hB1 : S 1 ⊆ {z | 0 ≤ B z} := by
    refine convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage B)
    rintro _ ⟨k, rfl⟩
    fin_cases k
    all_goals
      simp only [minorantVertices1, minorantSimplexIndices1,
        Matrix.cons_val, Fin.reduceFinMk]
      norm_num [B, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail]
  have hB2 : S 2 ⊆ {z | B z ≤ 0} := by
    refine convexHull_min ?_ ((convex_Iic (0 : ℝ)).affine_preimage B)
    rintro _ ⟨k, rfl⟩
    fin_cases k
    all_goals
      simp only [minorantVertices1, minorantSimplexIndices1,
        Matrix.cons_val, Fin.reduceFinMk]
      norm_num [B, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail]
  have h01 : AEDisjoint volume (S 0) (S 1) := by
    apply measure_mono_null (t := {z | A z = 0}) ?_ hA
    intro z hz
    exact le_antisymm (hA1 hz.2) (hA0 hz.1)
  have h02 : AEDisjoint volume (S 0) (S 2) := by
    apply measure_mono_null (t := {z | A z = 0}) ?_ hA
    intro z hz
    exact le_antisymm (hA2 hz.2) (hA0 hz.1)
  have h12 : AEDisjoint volume (S 1) (S 2) := by
    apply measure_mono_null (t := {z | B z = 0}) ?_ hB
    intro z hz
    exact le_antisymm (hB2 hz.2) (hB1 hz.1)
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h01
  · exact h02
  · exact h01.symm
  · exact (hij rfl).elim
  · exact h12
  · exact h02.symm
  · exact h12.symm
  · exact (hij rfl).elim

theorem minorant_simplex2_pairwise_aedisjoint :
    Pairwise (fun i j : Fin 3 =>
      AEDisjoint (volume : Measure (Fin 4 → ℝ))
        (convexHull ℝ (Set.range fun k : Fin 5 =>
        minorantVertices2 (minorantSimplexIndices2 i k)))
        (convexHull ℝ (Set.range fun k : Fin 5 =>
        minorantVertices2 (minorantSimplexIndices2 j k)))) := by
  let S : Fin 3 → Set (Fin 4 → ℝ) := fun j =>
    convexHull ℝ (Set.range fun k : Fin 5 =>
        minorantVertices2 (minorantSimplexIndices2 j k))
  change Pairwise (fun i j : Fin 3 => AEDisjoint volume (S i) (S j))
  let A : (Fin 4 → ℝ) →ᵃ[ℝ] ℝ := ((LinearMap.proj 2 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) -
      (2 : ℝ) • LinearMap.proj 1).toAffineMap -
    AffineMap.const ℝ (Fin 4 → ℝ) 2
  let B : (Fin 4 → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ (Fin 4 → ℝ) 2 +
    ((LinearMap.proj 0 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) +
      (3 : ℝ) • LinearMap.proj 1 + (2 : ℝ) • LinearMap.proj 3).toAffineMap
  have hA : volume {z : Fin 4 → ℝ | A z = 0} = 0 := by
    have hset : {z : Fin 4 → ℝ | A z = 0} =
        {z : Fin 4 → ℝ | (∑ i, (![0, -2, 1, 0] : Fin 4 → ℝ) i * z i) = 2} := by
      ext z
      change (z 2 - 2 * z 1 - 2 = 0) ↔ _
      norm_num [Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail]
      constructor <;> intro hz <;> linarith
    rw [hset]
    exact affine_hyperplane_null
      (![0, -2, 1, 0] : Fin 4 → ℝ) (2)
      ⟨2, by change (1 : ℝ) ≠ 0; norm_num⟩
  have hB : volume {z : Fin 4 → ℝ | B z = 0} = 0 := by
    have hset : {z : Fin 4 → ℝ | B z = 0} =
        {z : Fin 4 → ℝ | (∑ i, (![1, 3, 0, 2] : Fin 4 → ℝ) i * z i) = -2} := by
      ext z
      change (2 + (z 0 + 3 * z 1 + 2 * z 3) = 0) ↔ _
      norm_num [Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail]
      constructor <;> intro hz <;> linarith
    rw [hset]
    exact affine_hyperplane_null
      (![1, 3, 0, 2] : Fin 4 → ℝ) (-2)
      ⟨0, by change (1 : ℝ) ≠ 0; norm_num⟩
  have hA0 : S 0 ⊆ {z | 0 ≤ A z} := by
    refine convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage A)
    rintro _ ⟨k, rfl⟩
    fin_cases k
    all_goals
      simp only [minorantVertices2, minorantSimplexIndices2,
        Matrix.cons_val, Fin.reduceFinMk]
      norm_num [A, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail]
  have hA1 : S 1 ⊆ {z | A z ≤ 0} := by
    refine convexHull_min ?_ ((convex_Iic (0 : ℝ)).affine_preimage A)
    rintro _ ⟨k, rfl⟩
    fin_cases k
    all_goals
      simp only [minorantVertices2, minorantSimplexIndices2,
        Matrix.cons_val, Fin.reduceFinMk]
      norm_num [A, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail]
  have hA2 : S 2 ⊆ {z | A z ≤ 0} := by
    refine convexHull_min ?_ ((convex_Iic (0 : ℝ)).affine_preimage A)
    rintro _ ⟨k, rfl⟩
    fin_cases k
    all_goals
      simp only [minorantVertices2, minorantSimplexIndices2,
        Matrix.cons_val, Fin.reduceFinMk]
      norm_num [A, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail]
  have hB1 : S 1 ⊆ {z | 0 ≤ B z} := by
    refine convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage B)
    rintro _ ⟨k, rfl⟩
    fin_cases k
    all_goals
      simp only [minorantVertices2, minorantSimplexIndices2,
        Matrix.cons_val, Fin.reduceFinMk]
      norm_num [B, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail]
  have hB2 : S 2 ⊆ {z | B z ≤ 0} := by
    refine convexHull_min ?_ ((convex_Iic (0 : ℝ)).affine_preimage B)
    rintro _ ⟨k, rfl⟩
    fin_cases k
    all_goals
      simp only [minorantVertices2, minorantSimplexIndices2,
        Matrix.cons_val, Fin.reduceFinMk]
      norm_num [B, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail]
  have h01 : AEDisjoint volume (S 0) (S 1) := by
    apply measure_mono_null (t := {z | A z = 0}) ?_ hA
    intro z hz
    exact le_antisymm (hA1 hz.2) (hA0 hz.1)
  have h02 : AEDisjoint volume (S 0) (S 2) := by
    apply measure_mono_null (t := {z | A z = 0}) ?_ hA
    intro z hz
    exact le_antisymm (hA2 hz.2) (hA0 hz.1)
  have h12 : AEDisjoint volume (S 1) (S 2) := by
    apply measure_mono_null (t := {z | B z = 0}) ?_ hB
    intro z hz
    exact le_antisymm (hB2 hz.2) (hB1 hz.1)
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h01
  · exact h02
  · exact h01.symm
  · exact (hij rfl).elim
  · exact h12
  · exact h02.symm
  · exact h12.symm
  · exact (hij rfl).elim

theorem minorant_halfspaces1_volume :
    volume {z : Fin 4 → ℝ | (∀ j, -2 ≤ z j) ∧ -2 ≤ -(∑ j, z j) ∧
      z 1 ≤ z 0 ∧ z 2 ≤ z 1 ∧ z 3 ≤ z 2 ∧
      z 3 ≤ -(∑ j, z j) ∧ z 0 + z 1 ≤ 1 ∧
      -1 ≤ z 1 + z 2 + z 3} = (125 : ℝ≥0∞) / 864 := by
  have hm (j : Fin 3) :
      MeasurableSet (convexHull ℝ (Set.range fun k : Fin 5 =>
        minorantVertices1 (minorantSimplexIndices1 j k))) :=
    ((Set.finite_range _).isCompact_convexHull ℝ).isClosed.measurableSet
  rw [minorant_halfspaces1_eq_iUnion,
    measure_iUnion₀ minorant_simplex1_pairwise_aedisjoint
      (fun j => (hm j).nullMeasurableSet), tsum_fintype]
  simp_rw [minorantSimplex1_volume]
  simp only [Fin.sum_univ_three, Matrix.cons_val]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

theorem minorant_halfspaces1_volume_real :
    volume.real {z : Fin 4 → ℝ | (∀ j, -2 ≤ z j) ∧ -2 ≤ -(∑ j, z j) ∧
      z 1 ≤ z 0 ∧ z 2 ≤ z 1 ∧ z 3 ≤ z 2 ∧
      z 3 ≤ -(∑ j, z j) ∧ z 0 + z 1 ≤ 1 ∧
      -1 ≤ z 1 + z 2 + z 3} = (125 : ℝ) / 864 := by
  rw [measureReal_def, minorant_halfspaces1_volume]
  norm_num

theorem minorant_halfspaces2_volume :
    volume {z : Fin 4 → ℝ | (∀ j, -2 ≤ z j) ∧ -2 ≤ -(∑ j, z j) ∧
      z 1 ≤ z 0 ∧ z 1 ≤ z 2 ∧ z 3 ≤ -(∑ j, z j) ∧
      z 0 + z 2 ≤ 1 ∧ -1 ≤ z 0 + z 1 + z 3} = (3125 : ℝ≥0∞) / 576 := by
  have hm (j : Fin 3) :
      MeasurableSet (convexHull ℝ (Set.range fun k : Fin 5 =>
        minorantVertices2 (minorantSimplexIndices2 j k))) :=
    ((Set.finite_range _).isCompact_convexHull ℝ).isClosed.measurableSet
  rw [minorant_halfspaces2_eq_iUnion,
    measure_iUnion₀ minorant_simplex2_pairwise_aedisjoint
      (fun j => (hm j).nullMeasurableSet), tsum_fintype]
  simp_rw [minorantSimplex2_volume]
  simp only [Fin.sum_univ_three, Matrix.cons_val]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

theorem minorant_halfspaces2_volume_real :
    volume.real {z : Fin 4 → ℝ | (∀ j, -2 ≤ z j) ∧ -2 ≤ -(∑ j, z j) ∧
      z 1 ≤ z 0 ∧ z 1 ≤ z 2 ∧ z 3 ≤ -(∑ j, z j) ∧
      z 0 + z 2 ≤ 1 ∧ -1 ≤ z 0 + z 1 + z 3} = (3125 : ℝ) / 576 := by
  rw [measureReal_def, minorant_halfspaces2_volume]
  norm_num

end

section
open Set

section
open Set

theorem coefficient_affine_snoc (z : Fin 4 → ℝ) :
    (Fin.snoc (fun i => (1 : ℝ) / 5 + (481 : ℝ) / 100000 * z i)
      (1 - ∑ i, ((1 : ℝ) / 5 + (481 : ℝ) / 100000 * z i)) : Fin 5 → ℝ) =
    fun i => (1 : ℝ) / 5 + (481 : ℝ) / 100000 *
      (Fin.snoc z (-(∑ k, z k)) : Fin 5 → ℝ) i := by
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [Fin.snoc_last, Fin.sum_univ_four]
    ring
  · simp only [Fin.snoc_castSucc]

theorem exceptionalCut_affine_normalized_iff (j : Fin 2) (z : Fin 4 → ℝ) :
    (let t : Fin 4 → ℝ := fun i => (1 : ℝ) / 5 + (481 : ℝ) / 100000 * z i
     let alpha : Fin 5 → ℝ := Fin.snoc t (1 - ∑ i, t i)
     (∀ i, (9519 : ℝ) / 50000 ≤ alpha i) ∧
       (if j.val = 0 then
         alpha 3 ≤ alpha 2 ∧ alpha 2 ≤ alpha 1 ∧ alpha 1 ≤ alpha 0 ∧
         alpha 3 ≤ alpha 4 ∧ alpha 0 + alpha 1 ≤ (40481 : ℝ) / 100000 ∧
         (59519 : ℝ) / 100000 ≤ alpha 1 + alpha 2 + alpha 3
       else
         alpha 1 ≤ alpha 0 ∧ alpha 1 ≤ alpha 2 ∧ alpha 3 ≤ alpha 4 ∧
         alpha 0 + alpha 2 ≤ (40481 : ℝ) / 100000 ∧
         (59519 : ℝ) / 100000 ≤ alpha 0 + alpha 1 + alpha 3)) ↔
    ((∀ i, (-2 : ℝ) ≤ z i) ∧ -2 ≤ -(∑ i, z i) ∧
      (if j.val = 0 then
        z 1 ≤ z 0 ∧ z 2 ≤ z 1 ∧ z 3 ≤ z 2 ∧
        z 3 ≤ -(∑ i, z i) ∧ z 0 + z 1 ≤ 1 ∧ -1 ≤ z 1 + z 2 + z 3
      else
        z 1 ≤ z 0 ∧ z 1 ≤ z 2 ∧ z 3 ≤ -(∑ i, z i) ∧
        z 0 + z 2 ≤ 1 ∧ -1 ≤ z 0 + z 1 + z 3)) := by
  have hlo (r : ℝ) :
      (9519 : ℝ) / 50000 ≤ (1 : ℝ) / 5 + (481 : ℝ) / 100000 * r ↔ -2 ≤ r := by
    constructor <;> intro h <;> linarith
  have hord (r s : ℝ) :
      (1 : ℝ) / 5 + (481 : ℝ) / 100000 * r ≤
        (1 : ℝ) / 5 + (481 : ℝ) / 100000 * s ↔ r ≤ s := by
    constructor <;> intro h <;> linarith
  have hpair (r s : ℝ) :
      ((1 : ℝ) / 5 + (481 : ℝ) / 100000 * r) +
        ((1 : ℝ) / 5 + (481 : ℝ) / 100000 * s) ≤ (40481 : ℝ) / 100000 ↔
      r + s ≤ 1 := by
    constructor <;> intro h <;> linarith
  have htriple (r s t : ℝ) :
      (59519 : ℝ) / 100000 ≤
        ((1 : ℝ) / 5 + (481 : ℝ) / 100000 * r) +
          ((1 : ℝ) / 5 + (481 : ℝ) / 100000 * s) +
          ((1 : ℝ) / 5 + (481 : ℝ) / 100000 * t) ↔ -1 ≤ r + s + t := by
    constructor <;> intro h <;> linarith
  dsimp only
  rw [coefficient_affine_snoc]
  simp only [hlo, hord, hpair, htriple]
  by_cases hj : j.val = 0 <;>
    simp only [hj, ↓reduceIte, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]
  all_goals tauto

theorem exceptionalCut_eq_affine_normalized_image (j : Fin 2) :
    {t : Fin 4 → ℝ |
      let alpha : Fin 5 → ℝ := Fin.snoc t (1 - ∑ i, t i)
      (∀ i, (9519 : ℝ) / 50000 ≤ alpha i) ∧
        (if j.val = 0 then
          alpha 3 ≤ alpha 2 ∧ alpha 2 ≤ alpha 1 ∧ alpha 1 ≤ alpha 0 ∧
          alpha 3 ≤ alpha 4 ∧ alpha 0 + alpha 1 ≤ (40481 : ℝ) / 100000 ∧
          (59519 : ℝ) / 100000 ≤ alpha 1 + alpha 2 + alpha 3
        else
          alpha 1 ≤ alpha 0 ∧ alpha 1 ≤ alpha 2 ∧ alpha 3 ≤ alpha 4 ∧
          alpha 0 + alpha 2 ≤ (40481 : ℝ) / 100000 ∧
          (59519 : ℝ) / 100000 ≤ alpha 0 + alpha 1 + alpha 3)} =
    (fun z : Fin 4 → ℝ => fun i => (1 : ℝ) / 5 + (481 : ℝ) / 100000 * z i) ''
      {z : Fin 4 → ℝ | (∀ i, (-2 : ℝ) ≤ z i) ∧ -2 ≤ -(∑ i, z i) ∧
        (if j.val = 0 then
          z 1 ≤ z 0 ∧ z 2 ≤ z 1 ∧ z 3 ≤ z 2 ∧
          z 3 ≤ -(∑ i, z i) ∧ z 0 + z 1 ≤ 1 ∧ -1 ≤ z 1 + z 2 + z 3
        else
          z 1 ≤ z 0 ∧ z 1 ≤ z 2 ∧ z 3 ≤ -(∑ i, z i) ∧
          z 0 + z 2 ≤ 1 ∧ -1 ≤ z 0 + z 1 + z 3)} := by
  ext t
  constructor
  · intro ht
    let z : Fin 4 → ℝ := fun i => (t i - (1 : ℝ) / 5) / ((481 : ℝ) / 100000)
    have hz : (fun i => (1 : ℝ) / 5 + (481 : ℝ) / 100000 * z i) = t := by
      funext i
      dsimp only [z]
      ring
    refine ⟨z, ?_, hz⟩
    apply (exceptionalCut_affine_normalized_iff j z).mp
    rw [hz]
    exact ht
  · rintro ⟨z, hz, rfl⟩
    exact (exceptionalCut_affine_normalized_iff j z).mpr hz

theorem exceptionalMassCoefficient_le_density_mul_volume (j : Fin 2) :
    exceptionalMassCoefficient j ≤
      (((9519 : ℝ) / 50000) ^ 4 * (1 - 4 * ((9519 : ℝ) / 50000)))⁻¹ *
        (volume : Measure (Fin 4 → ℝ)).real
          {t : Fin 4 → ℝ |
            let alpha : Fin 5 → ℝ := Fin.snoc t (1 - ∑ i, t i)
            (∀ i, (9519 : ℝ) / 50000 ≤ alpha i) ∧
              (if j.val = 0 then
                alpha 3 ≤ alpha 2 ∧ alpha 2 ≤ alpha 1 ∧ alpha 1 ≤ alpha 0 ∧
                alpha 3 ≤ alpha 4 ∧ alpha 0 + alpha 1 ≤ (40481 : ℝ) / 100000 ∧
                (59519 : ℝ) / 100000 ≤ alpha 1 + alpha 2 + alpha 3
              else
                alpha 1 ≤ alpha 0 ∧ alpha 1 ≤ alpha 2 ∧ alpha 3 ≤ alpha 4 ∧
                alpha 0 + alpha 2 ≤ (40481 : ℝ) / 100000 ∧
                (59519 : ℝ) / 100000 ≤ alpha 0 + alpha 1 + alpha 3)} := by
  classical
  let R : Set (Fin 4 → ℝ) := {t |
    let alpha : Fin 5 → ℝ := Fin.snoc t (1 - ∑ i, t i)
    (∀ i, (9519 : ℝ) / 50000 ≤ alpha i) ∧
      (if j.val = 0 then
        alpha 3 ≤ alpha 2 ∧ alpha 2 ≤ alpha 1 ∧ alpha 1 ≤ alpha 0 ∧
        alpha 3 ≤ alpha 4 ∧ alpha 0 + alpha 1 ≤ (40481 : ℝ) / 100000 ∧
        (59519 : ℝ) / 100000 ≤ alpha 1 + alpha 2 + alpha 3
      else
        alpha 1 ≤ alpha 0 ∧ alpha 1 ≤ alpha 2 ∧ alpha 3 ≤ alpha 4 ∧
        alpha 0 + alpha 2 ≤ (40481 : ℝ) / 100000 ∧
        (59519 : ℝ) / 100000 ≤ alpha 0 + alpha 1 + alpha 3)}
  let f : (Fin 4 → ℝ) → ℝ := fun t =>
    (∏ i, (Fin.snoc t (1 - ∑ k, t k) : Fin 5 → ℝ) i)⁻¹
  let D : ℝ := ((9519 : ℝ) / 50000) ^ 4 * (1 - 4 * ((9519 : ℝ) / 50000))
  change exceptionalMassCoefficient j ≤ D⁻¹ * volume.real R
  have hR : MeasurableSet R := exceptionalCut_measurable j
  have hfinite : volume R < ⊤ :=
    measure_lt_top_of_subset
      (fun t ht => mem_exceptional_exponent_box_of_snoc_lower_bounds ht.1)
      isCompact_Icc.measure_ne_top
  have hd : 0 < D := by norm_num [D]
  have hnorm (t : Fin 4 → ℝ) (ht : t ∈ R) : ‖f t‖ ≤ D⁻¹ := by
    have hl := density_product_lower ht.1 (coefficient_sum_one t)
    have hnonneg : 0 ≤ f t := inv_nonneg.mpr (hd.le.trans hl)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact inv_anti₀ hd hl
  have hidentity : exceptionalMassCoefficient j = ∫ t in R, f t := by
    rw [← integral_indicator hR]
    simp [exceptionalMassCoefficient, Set.indicator_apply, R, f]
  rw [hidentity]
  exact (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs] using norm_setIntegral_le_of_norm_le_const hfinite hnorm)

theorem exceptionalMassCoefficient_le_normalizedPolytope_volume (j : Fin 2) :
    exceptionalMassCoefficient j ≤
      ((481 : ℝ) / 100000) ^ 4 /
        (((9519 : ℝ) / 50000) ^ 4 * (1 - 4 * ((9519 : ℝ) / 50000))) *
          (volume : Measure (Fin 4 → ℝ)).real
            {z : Fin 4 → ℝ | (∀ i, (-2 : ℝ) ≤ z i) ∧ -2 ≤ -(∑ i, z i) ∧
              (if j.val = 0 then
                z 1 ≤ z 0 ∧ z 2 ≤ z 1 ∧ z 3 ≤ z 2 ∧
                z 3 ≤ -(∑ i, z i) ∧ z 0 + z 1 ≤ 1 ∧ -1 ≤ z 1 + z 2 + z 3
              else
                z 1 ≤ z 0 ∧ z 1 ≤ z 2 ∧ z 3 ≤ -(∑ i, z i) ∧
                z 0 + z 2 ≤ 1 ∧ -1 ≤ z 0 + z 1 + z 3)} := by
  have h := exceptionalMassCoefficient_le_density_mul_volume j
  rw [exceptionalCut_eq_affine_normalized_image j,
    volume_real_sourceAlpha_image] at h
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

end

theorem minorant_halfspaces1_volume_le :
    (volume : Measure (Fin 4 → ℝ)).real
      {z : Fin 4 → ℝ | (∀ j, -2 ≤ z j) ∧ -2 ≤ -(∑ j, z j) ∧
        z 1 ≤ z 0 ∧ z 2 ≤ z 1 ∧ z 3 ≤ z 2 ∧
        z 3 ≤ -(∑ j, z j) ∧ z 0 + z 1 ≤ 1 ∧ -1 ≤ z 1 + z 2 + z 3} ≤
      (125 : ℝ) / 864 := by
  rw [minorant_halfspaces1_eq_iUnion]
  calc
    _ ≤ ∑ j : Fin 3, (volume : Measure (Fin 4 → ℝ)).real
        (convexHull ℝ (Set.range fun k : Fin 5 =>
          minorantVertices1 (minorantSimplexIndices1 j k))) :=
      measureReal_iUnion_fintype_le _
    _ = (125 : ℝ) / 864 := by
      norm_num [measureReal_def, minorantSimplex1_volume, Fin.sum_univ_succ]

theorem minorant_halfspaces2_volume_le :
    (volume : Measure (Fin 4 → ℝ)).real
      {z : Fin 4 → ℝ | (∀ j, -2 ≤ z j) ∧ -2 ≤ -(∑ j, z j) ∧
        z 1 ≤ z 0 ∧ z 1 ≤ z 2 ∧ z 3 ≤ -(∑ j, z j) ∧
        z 0 + z 2 ≤ 1 ∧ -1 ≤ z 0 + z 1 + z 3} ≤
      (3125 : ℝ) / 576 := by
  rw [minorant_halfspaces2_eq_iUnion]
  calc
    _ ≤ ∑ j : Fin 3, (volume : Measure (Fin 4 → ℝ)).real
        (convexHull ℝ (Set.range fun k : Fin 5 =>
          minorantVertices2 (minorantSimplexIndices2 j k))) :=
      measureReal_iUnion_fintype_le _
    _ = (3125 : ℝ) / 576 := by
      norm_num [measureReal_def, minorantSimplex2_volume, Fin.sum_univ_succ]

end

section
open Set

theorem exceptionalMassCoefficient_sum_bound :
    0 ≤ exceptionalMassCoefficient 0 + exceptionalMassCoefficient 1 ∧
      exceptionalMassCoefficient 0 + exceptionalMassCoefficient 1 ≤
        (146365385252734375 : ℝ) / 15379362287924882625792 ∧
      (146365385252734375 : ℝ) / 15379362287924882625792 < (1 : ℝ) / 50000 := by
  have hc : 0 ≤ ((481 : ℝ) / 100000) ^ 4 /
      (((9519 : ℝ) / 50000) ^ 4 * (1 - 4 * ((9519 : ℝ) / 50000))) := by norm_num
  have hzero : exceptionalMassCoefficient 0 ≤
      ((481 : ℝ) / 100000) ^ 4 /
        (((9519 : ℝ) / 50000) ^ 4 * (1 - 4 * ((9519 : ℝ) / 50000))) *
          ((125 : ℝ) / 864) := by
    have h := exceptionalMassCoefficient_le_normalizedPolytope_volume 0
    simp only [Fin.val_zero, ↓reduceIte] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      minorant_halfspaces1_volume_le hc)
  have hone : exceptionalMassCoefficient 1 ≤
      ((481 : ℝ) / 100000) ^ 4 /
        (((9519 : ℝ) / 50000) ^ 4 * (1 - 4 * ((9519 : ℝ) / 50000))) *
          ((3125 : ℝ) / 576) := by
    have h := exceptionalMassCoefficient_le_normalizedPolytope_volume 1
    simp only [Fin.val_one, one_ne_zero, ↓reduceIte] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      minorant_halfspaces2_volume_le hc)
  refine ⟨add_nonneg (exceptionalMassCoefficient_nonneg 0)
    (exceptionalMassCoefficient_nonneg 1), ?_, ?_⟩
  · have h := add_le_add hzero hone
    norm_num at h ⊢
    exact h
  · norm_num

end

open Classical in
theorem literal_minorant_closed_true_mass :
    let kappa : ℝ :=
      exceptionalMassCoefficient 0 + exceptionalMassCoefficient 1
    0 ≤ kappa ∧
      kappa ≤ (146365385252734375 : ℝ) / 15379362287924882625792 ∧
      (146365385252734375 : ℝ) / 15379362287924882625792 <
        (1 : ℝ) / 50000 ∧
      Filter.Tendsto
        (fun x : ℝ =>
          Real.log x / x *
            (∑ n ∈ Finset.Icc (Nat.ceil x) (Nat.floor (2 * x)),
              ((if n.Prime then (1 : ℝ) else 0) -
                exceptionalPrimeDefect x 0 n - exceptionalPrimeDefect x 1 n)))
        Filter.atTop (nhds (1 - kappa)) := by
  obtain ⟨hnonneg, hupper, hstrict⟩ := exceptionalMassCoefficient_sum_bound
  exact ⟨hnonneg, hupper, hstrict, literal_minorant_signed_mean⟩

section
open Filter Asymptotics
open Classical in
theorem repeated_five_prime_tuple_mass_le (N r : ℕ) (hr : 2 ≤ r) :
    (∑ n ∈ Finset.Icc 1 N,
      ∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE n),
        if (∏ i, p i) = n ∧ (∀ i, r ≤ p i) ∧ ¬Function.Injective p
        then (1 : ℝ) else 0) ≤
      3125 * (N : ℝ) / ((r - 1 : ℕ) : ℝ) := by
  let D (n : ℕ) : Prop := ∃ m ∈ Finset.Icc r N, m ^ 2 ∣ n
  have hpoint (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      (∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE n),
        if (∏ i, p i) = n ∧ (∀ i, r ≤ p i) ∧ ¬Function.Injective p
        then (1 : ℝ) else 0) ≤ if D n then 3125 else 0 := by
    by_cases hd : D n
    · rw [ite_eq_left hd]
      exact sum_five_prime_tuple_indicator_le n _ (fun _ _ h => h.1)
    · rw [ite_eq_right hd]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro p hp
      apply ite_eq_right
      intro h
      rcases Function.not_injective_iff.mp h.2.2 with ⟨i, j, heq, hij⟩
      have hdiv : p i ^ 2 ∣ n := by
        have hpair := Finset.prod_dvd_prod_of_subset
          ({i, j} : Finset (Fin 5)) Finset.univ p (Finset.subset_univ _)
        rw [Finset.prod_pair hij, ← heq, ← pow_two, h.1] at hpair
        exact hpair
      apply hd
      refine ⟨p i, Finset.mem_Icc.mpr ⟨h.2.1 i, ?_⟩, hdiv⟩
      exact (Nat.le_of_mem_primesLE (Fintype.mem_piFinset.mp hp i)).trans
        (Finset.mem_Icc.mp hn).2
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, if D n then (3125 : ℝ) else 0 :=
      Finset.sum_le_sum hpoint
    _ = 3125 * (∑ n ∈ Finset.Icc 1 N, if D n then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      split_ifs <;> norm_num
    _ = 3125 * (((Finset.Icc 1 N).filter D).card : ℝ) := by
      rw [Finset.sum_boole]
    _ ≤ 3125 * ((N : ℝ) / ((r - 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (large_square_divisor_count_le N r hr) (by norm_num)
    _ = _ := by ring

open Classical in
theorem repeated_five_prime_tuple_mass_isBigO :
    (fun x : ℝ =>
      ∑ n ∈ Finset.Icc (Nat.ceil x) (Nat.floor (2 * x)),
        ∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE n),
          if (∏ i, p i) = n ∧
              (∀ i, x ^ ((9519 : ℝ) / 50000) ≤ (p i : ℝ)) ∧
              ¬Function.Injective p
          then (1 : ℝ) else 0) =O[atTop]
      (fun x : ℝ => x ^ (1 - (9519 : ℝ) / 50000)) := by
  apply Asymptotics.IsBigO.of_bound 12500
  have hpower := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9519 / 50000)
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
    hpower.eventually_ge_atTop 2] with x hx hY
  let Y : ℝ := x ^ ((9519 : ℝ) / 50000)
  let r : ℕ := Nat.ceil Y
  let N : ℕ := Nat.floor (2 * x)
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hY2 : 2 ≤ Y := hY
  have hYr : Y ≤ (r : ℝ) := Nat.le_ceil Y
  have hr : 2 ≤ r := by exact_mod_cast hY2.trans hYr
  have hr1 : 1 ≤ r := by omega
  have hden : Y / 2 ≤ ((r - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hr1, Nat.cast_one]
    linarith
  have hden0 : 0 < ((r - 1 : ℕ) : ℝ) := (half_pos hY0).trans_le hden
  have hN : (N : ℝ) ≤ 2 * x := Nat.floor_le (by positivity)
  have hceil : 1 ≤ Nat.ceil x := Nat.one_le_ceil_iff.mpr hx0
  have hnonneg : 0 ≤
      ∑ n ∈ Finset.Icc (Nat.ceil x) N,
        ∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE n),
          if (∏ i, p i) = n ∧ (∀ i, Y ≤ (p i : ℝ)) ∧ ¬Function.Injective p
          then (1 : ℝ) else 0 := by
    apply Finset.sum_nonneg
    intro n hn
    apply Finset.sum_nonneg
    intro p hp
    split_ifs <;> norm_num
  have hcompare :
      (∑ n ∈ Finset.Icc (Nat.ceil x) N,
        ∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE n),
          if (∏ i, p i) = n ∧ (∀ i, Y ≤ (p i : ℝ)) ∧ ¬Function.Injective p
          then (1 : ℝ) else 0) ≤
        3125 * (N : ℝ) / ((r - 1 : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 N,
          ∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE n),
            if (∏ i, p i) = n ∧ (∀ i, Y ≤ (p i : ℝ)) ∧ ¬Function.Injective p
            then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          exact Finset.mem_Icc.mpr
            ⟨hceil.trans (Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2⟩
        · intro n hn hnot
          apply Finset.sum_nonneg
          intro p hp
          split_ifs <;> norm_num
      _ = ∑ n ∈ Finset.Icc 1 N,
          ∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE n),
            if (∏ i, p i) = n ∧ (∀ i, r ≤ p i) ∧ ¬Function.Injective p
            then (1 : ℝ) else 0 := by
        simp only [r, Nat.ceil_le]
      _ ≤ _ := repeated_five_prime_tuple_mass_le N r hr
  have hbound : 3125 * (N : ℝ) / ((r - 1 : ℕ) : ℝ) ≤
      12500 * x ^ (1 - (9519 : ℝ) / 50000) := by
    calc
      _ ≤ 3125 * (2 * x) / ((r - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by norm_num)) hden0.le
      _ ≤ 3125 * (2 * x) / (Y / 2) :=
        div_le_div_of_nonneg_left (by positivity) (half_pos hY0) hden
      _ = 12500 * x ^ (1 - (9519 : ℝ) / 50000) := by
        rw [Real.rpow_sub hx0, Real.rpow_one]
        dsimp only [Y]
        ring
  have hpow0 : 0 ≤ x ^ (1 - (9519 : ℝ) / 50000) := Real.rpow_nonneg hx0.le _
  dsimp only [N, Y] at hnonneg hcompare
  simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg, abs_of_nonneg hpow0] using
    hcompare.trans hbound

theorem log_normalized_tendsto_zero_of_isBigO_rpow {f : ℝ → ℝ} {xi : ℝ}
    (hxi : 0 < xi) (hf : f =O[atTop] (fun x : ℝ => x ^ (1 - xi))) :
    Tendsto (fun x : ℝ => Real.log x / x * f x) atTop (nhds 0) := by
  apply ((isBigO_refl (fun x : ℝ => Real.log x / x) atTop).mul hf).trans_tendsto
  refine (isLittleO_log_rpow_atTop hxi).tendsto_div_nhds_zero.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_sub hx, Real.rpow_one, div_mul_div_cancel₀ hx.ne']

open Classical in
theorem repeated_five_prime_tuple_normalized_tendsto_zero :
    Tendsto
      (fun x : ℝ => Real.log x / x *
        (∑ n ∈ Finset.Icc (Nat.ceil x) (Nat.floor (2 * x)),
          ∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE n),
            if (∏ i, p i) = n ∧
                (∀ i, x ^ ((9519 : ℝ) / 50000) ≤ (p i : ℝ)) ∧
                ¬Function.Injective p
            then (1 : ℝ) else 0)) atTop (nhds 0) :=
  log_normalized_tendsto_zero_of_isBigO_rpow (by norm_num)
    repeated_five_prime_tuple_mass_isBigO

open Classical in
theorem literal_repeated_five_prime_tuple_mass_isBigO (j : Fin 2) :
    (fun x : ℝ =>
      ∑ n ∈ Finset.Icc (Nat.ceil x) (Nat.floor (2 * x)),
        ∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE n),
          let alpha : Fin 5 → ℝ := fun i => Real.logb x (p i : ℝ)
          if (∏ i, p i) = n ∧
              (if j.val = 0 then
                (9519 : ℝ) / 50000 ≤ alpha 3 ∧
                alpha 3 < alpha 2 ∧ alpha 2 < alpha 1 ∧ alpha 1 < alpha 0 ∧
                alpha 0 < (40481 : ℝ) / 100000 ∧
                alpha 0 + alpha 1 < (40481 : ℝ) / 100000 ∧
                (59519 : ℝ) / 100000 < alpha 1 + alpha 2 + alpha 3 ∧
                (p 3 : ℝ) ≤ (p 4 : ℝ)
              else
                (∀ i, (9519 : ℝ) / 50000 ≤ alpha i ∧
                  alpha i ≤ 1 - 4 * ((9519 : ℝ) / 50000)) ∧
                alpha 1 < alpha 0 ∧ alpha 1 < alpha 2 ∧
                alpha 0 + alpha 2 < (40481 : ℝ) / 100000 ∧
                (59519 : ℝ) / 100000 < alpha 0 + alpha 1 + alpha 3 ∧
                alpha 3 ≤ alpha 4) ∧ ¬Function.Injective p
          then (1 : ℝ) else 0) =O[atTop]
      (fun x : ℝ => x ^ (1 - (9519 : ℝ) / 50000)) := by
  refine Asymptotics.IsBigO.trans ?_ repeated_five_prime_tuple_mass_isBigO
  apply Asymptotics.IsBigO.of_norm_eventuallyLE
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply Finset.sum_le_sum
  intro n hn
  apply Finset.sum_le_sum
  intro p hp
  dsimp only
  have hpos (i : Fin 5) : 0 < (p i : ℝ) :=
    Nat.cast_pos.mpr
      (Nat.prime_of_mem_primesLE (Fintype.mem_piFinset.mp hp i)).pos
  by_cases hj : j.val = 0
  · simp only [ite_eq_left hj]
    split
    · rename_i h
      rcases h with ⟨hprod, ⟨hxi, h32, h21, h10, _, _, _, h34⟩, hrep⟩
      have h3 : x ^ ((9519 : ℝ) / 50000) ≤ (p 3 : ℝ) :=
        (Real.le_logb_iff_rpow_le hx (hpos 3)).mp hxi
      have hrough : ∀ i, x ^ ((9519 : ℝ) / 50000) ≤ (p i : ℝ) := by
        intro i
        fin_cases i
        · apply (Real.le_logb_iff_rpow_le hx (hpos 0)).mp
          linarith
        · apply (Real.le_logb_iff_rpow_le hx (hpos 1)).mp
          linarith
        · apply (Real.le_logb_iff_rpow_le hx (hpos 2)).mp
          linarith
        · exact h3
        · exact h3.trans h34
      rw [ite_eq_left ⟨hprod, hrough, hrep⟩]
    · positivity
  · simp only [ite_eq_right hj]
    split
    · rename_i h
      have hrough : ∀ i, x ^ ((9519 : ℝ) / 50000) ≤ (p i : ℝ) :=
        fun i => (Real.le_logb_iff_rpow_le hx (hpos i)).mp (h.2.1.1 i).1
      rw [ite_eq_left ⟨h.1, hrough, h.2.2⟩]
    · positivity

open Classical in
theorem literal_repeated_five_prime_tuple_normalized_tendsto_zero (j : Fin 2) :
    Tendsto (fun x : ℝ => Real.log x / x *
      (∑ n ∈ Finset.Icc (Nat.ceil x) (Nat.floor (2 * x)),
        ∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE n),
          let alpha : Fin 5 → ℝ := fun i => Real.logb x (p i : ℝ)
          if (∏ i, p i) = n ∧
              (if j.val = 0 then
                (9519 : ℝ) / 50000 ≤ alpha 3 ∧
                alpha 3 < alpha 2 ∧ alpha 2 < alpha 1 ∧ alpha 1 < alpha 0 ∧
                alpha 0 < (40481 : ℝ) / 100000 ∧
                alpha 0 + alpha 1 < (40481 : ℝ) / 100000 ∧
                (59519 : ℝ) / 100000 < alpha 1 + alpha 2 + alpha 3 ∧
                (p 3 : ℝ) ≤ (p 4 : ℝ)
              else
                (∀ i, (9519 : ℝ) / 50000 ≤ alpha i ∧
                  alpha i ≤ 1 - 4 * ((9519 : ℝ) / 50000)) ∧
                alpha 1 < alpha 0 ∧ alpha 1 < alpha 2 ∧
                alpha 0 + alpha 2 < (40481 : ℝ) / 100000 ∧
                (59519 : ℝ) / 100000 < alpha 0 + alpha 1 + alpha 3 ∧
                alpha 3 ≤ alpha 4) ∧ ¬Function.Injective p
          then (1 : ℝ) else 0)) atTop (nhds 0) :=
  log_normalized_tendsto_zero_of_isBigO_rpow (by norm_num)
    (literal_repeated_five_prime_tuple_mass_isBigO j)

end

section
open scoped Matrix

theorem minorant_halfspaces1_eq_convexHull :
    {z : Fin 4 → ℝ | (∀ j, -2 ≤ z j) ∧ -2 ≤ -(∑ j, z j) ∧
      z 1 ≤ z 0 ∧ z 2 ≤ z 1 ∧ z 3 ≤ z 2 ∧
      z 3 ≤ -(∑ j, z j) ∧ z 0 + z 1 ≤ 1 ∧
      -1 ≤ z 1 + z 2 + z 3} = convexHull ℝ (Set.range minorantVertices1) := by
  apply Set.Subset.antisymm
  · rw [minorant_halfspaces1_eq_iUnion]
    apply Set.iUnion_subset
    intro j
    exact convexHull_mono (Set.range_comp_subset_range _ _)
  · exact convexHull_min (Set.range_subset_iff.mpr minorantVertices1_mem_halfspaces)
      convex_minorant_halfspaces1

theorem minorantVertices1_mem_exposedPoints (i : Fin 7) :
    minorantVertices1 i ∈
      ({z : Fin 4 → ℝ | (∀ j, -2 ≤ z j) ∧ -2 ≤ -(∑ j, z j) ∧
        z 1 ≤ z 0 ∧ z 2 ≤ z 1 ∧ z 3 ≤ z 2 ∧
        z 3 ≤ -(∑ j, z j) ∧ z 0 + z 1 ≤ 1 ∧
        -1 ≤ z 1 + z 2 + z 3}).exposedPoints ℝ := by
  let a : Fin 7 → (Fin 4 → ℝ) :=
    ![![-1, -1, -1, 0], ![0, 1, 1, 3], ![0, 1, -2, 0],
      ![1, 3, 0, 3], ![0, 0, 0, -1], ![1, 2, 2, 2], ![1, 0, 0, 1]]
  refine exposed_point_def.mpr ⟨minorantVertices1_mem_halfspaces i,
    (dotProductBilin ℝ ℝ (a i)).toContinuousLinearMap, ?_⟩
  intro y hy
  rcases hy with ⟨_, _, hy10, hy21, hy32, hy3, hy01, hy123⟩
  simp only [Fin.sum_univ_four] at hy3
  change dotProduct (a i) y ≤ dotProduct (a i) (minorantVertices1 i) ∧
    (dotProduct (a i) (minorantVertices1 i) ≤ dotProduct (a i) y →
      y = minorantVertices1 i)
  fin_cases i
  all_goals
    norm_num [a, minorantVertices1, dotProduct, Fin.sum_univ_four, Fin.reduceFinMk,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
    constructor
    · linarith
    · intro h
      funext k
      fin_cases k <;>
        norm_num [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.vecHead, Matrix.vecTail] <;> linarith!

theorem minorant_halfspaces1_extremePoints :
    ({z : Fin 4 → ℝ | (∀ j, -2 ≤ z j) ∧ -2 ≤ -(∑ j, z j) ∧
      z 1 ≤ z 0 ∧ z 2 ≤ z 1 ∧ z 3 ≤ z 2 ∧
      z 3 ≤ -(∑ j, z j) ∧ z 0 + z 1 ≤ 1 ∧
      -1 ≤ z 1 + z 2 + z 3}).extremePoints ℝ = Set.range minorantVertices1 := by
  apply Set.Subset.antisymm
  · rw [minorant_halfspaces1_eq_convexHull]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨i, rfl⟩
    exact exposedPoints_subset_extremePoints (minorantVertices1_mem_exposedPoints i)

theorem minorantVertices1_injective : Function.Injective minorantVertices1 := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    norm_num [minorantVertices1, funext_iff, Fin.forall_fin_succ] at *

theorem minorant_halfspaces1_extremePoints_ncard :
    (({z : Fin 4 → ℝ | (∀ j, -2 ≤ z j) ∧ -2 ≤ -(∑ j, z j) ∧
      z 1 ≤ z 0 ∧ z 2 ≤ z 1 ∧ z 3 ≤ z 2 ∧
      z 3 ≤ -(∑ j, z j) ∧ z 0 + z 1 ≤ 1 ∧
      -1 ≤ z 1 + z 2 + z 3}).extremePoints ℝ).ncard = 7 := by
  rw [minorant_halfspaces1_extremePoints,
    Set.ncard_range_of_injective minorantVertices1_injective]
  simp

theorem minorant_halfspaces2_eq_convexHull :
    {z : Fin 4 → ℝ | (∀ j, -2 ≤ z j) ∧ -2 ≤ -(∑ j, z j) ∧
      z 1 ≤ z 0 ∧ z 1 ≤ z 2 ∧ z 3 ≤ -(∑ j, z j) ∧
      z 0 + z 2 ≤ 1 ∧ -1 ≤ z 0 + z 1 + z 3} =
      convexHull ℝ (Set.range minorantVertices2) := by
  apply Set.Subset.antisymm
  · rw [minorant_halfspaces2_eq_iUnion]
    exact Set.iUnion_subset fun j => convexHull_mono
      (Set.range_comp_subset_range (minorantSimplexIndices2 j) minorantVertices2)
  · exact convexHull_min (Set.range_subset_iff.mpr minorantVertices2_mem_halfspaces)
      convex_minorant_halfspaces2

theorem minorantVertices2_mem_exposedPoints (i : Fin 7) :
    minorantVertices2 i ∈
      ({z : Fin 4 → ℝ | (∀ j, -2 ≤ z j) ∧ -2 ≤ -(∑ j, z j) ∧
        z 1 ≤ z 0 ∧ z 1 ≤ z 2 ∧ z 3 ≤ -(∑ j, z j) ∧
        z 0 + z 2 ≤ 1 ∧ -1 ≤ z 0 + z 1 + z 3} : Set (Fin 4 → ℝ)).exposedPoints ℝ := by
  classical
  refine exposed_point_def.mpr ⟨minorantVertices2_mem_halfspaces i, ?_⟩
  let c : Fin 7 → Fin 4 → ℝ :=
    ![![0, 0, 0, 1], ![0, 1, 2, 1], ![1, -1, 2, 1], ![0, 2, 0, -1],
      ![1, 3, 1, 2], ![1, -1, 0, -1], ![2, 0, 1, 2]]
  refine ⟨(dotProductBilin ℝ ℝ (c i)).toContinuousLinearMap, ?_⟩
  intro y hy
  change (∑ k, c i k * y k) ≤ (∑ k, c i k * minorantVertices2 i k) ∧
    ((∑ k, c i k * minorantVertices2 i k) ≤ (∑ k, c i k * y k) →
      y = minorantVertices2 i)
  rcases hy with ⟨hyl, _, hy01, hy12, hyd, hy02, hy013⟩
  have hy0 := hyl 0
  have hy1 := hyl 1
  have hy2 := hyl 2
  have hy3 := hyl 3
  simp only [Fin.sum_univ_four] at hyd
  fin_cases i
  all_goals
    norm_num [c, minorantVertices2, Fin.sum_univ_four, Fin.reduceFinMk,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
    constructor
    · linarith
    · intro h
      ext k
      fin_cases k
      all_goals
        norm_num [minorantVertices2, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.vecHead, Matrix.vecTail]
        linarith!

theorem minorant_halfspaces2_extremePoints :
    ({z : Fin 4 → ℝ | (∀ j, -2 ≤ z j) ∧ -2 ≤ -(∑ j, z j) ∧
      z 1 ≤ z 0 ∧ z 1 ≤ z 2 ∧ z 3 ≤ -(∑ j, z j) ∧
      z 0 + z 2 ≤ 1 ∧ -1 ≤ z 0 + z 1 + z 3} : Set (Fin 4 → ℝ)).extremePoints ℝ =
      Set.range minorantVertices2 := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [minorant_halfspaces2_eq_convexHull]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨i, rfl⟩
    exact exposedPoints_subset_extremePoints (minorantVertices2_mem_exposedPoints i)

theorem minorant_halfspaces2_extremePoints_ncard :
    (({z : Fin 4 → ℝ | (∀ j, -2 ≤ z j) ∧ -2 ≤ -(∑ j, z j) ∧
      z 1 ≤ z 0 ∧ z 1 ≤ z 2 ∧ z 3 ≤ -(∑ j, z j) ∧
      z 0 + z 2 ≤ 1 ∧ -1 ≤ z 0 + z 1 + z 3} : Set (Fin 4 → ℝ)).extremePoints ℝ).ncard = 7 := by
  rw [minorant_halfspaces2_extremePoints, Set.ncard_range_of_injective]
  · simp
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals
      norm_num [minorantVertices2, funext_iff, Fin.forall_fin_succ,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at *

end

def exceptionalBinStep : ℚ :=
  ((40481 / 100000 : ℚ) - 2 * (9519 / 50000 : ℚ)) / 1024

def exceptionalBinRight (j : Fin 1024) : ℚ :=
  2 * (9519 / 50000 : ℚ) + ((j.val + 1 : ℕ) : ℚ) * exceptionalBinStep

theorem squarefree_five_prime_rank_model
    (n : ℕ) (hn : Squarefree n) (v : Fin 5 → ℕ)
    (hv : ∀ i, Nat.Prime (v i)) (hprod : (∏ i, v i) = n) :
    ∃ f : Fin 5 ↪o ℕ,
      (∀ i, Nat.Prime (f i)) ∧ (∏ i, f i) = n ∧
      (∀ i, ∃ j, f i = v j) ∧
      ∀ p : Fin 5 → ℕ, (∀ i, Nat.Prime (p i)) → (∏ i, p i) = n →
        ∃ σ : Equiv.Perm (Fin 5), p = fun i => f (σ i) := by
  classical
  have hinj (p : Fin 5 → ℕ) (hp : ∀ i, Nat.Prime (p i))
      (hpn : (∏ i, p i) = n) : Function.Injective p := by
    intro i j hij
    by_contra hne
    have hdiv := Finset.prod_dvd_prod_of_subset
      ({i, j} : Finset (Fin 5)) Finset.univ p (Finset.subset_univ _)
    rw [Finset.prod_pair hne, ← hij, hpn] at hdiv
    exact (Nat.squarefree_iff_prime_squarefree.mp hn (p i) (hp i)) hdiv
  let S : Finset ℕ := Finset.univ.image v
  have hcard : S.card = 5 := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ (hinj v hv hprod)]
    simp
  let f : Fin 5 ↪o ℕ := S.orderEmbOfFin hcard
  have hcover (i : Fin 5) : ∃ j, f i = v j := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hcard i)
    exact ⟨j, hj.symm⟩
  have hfprime (i : Fin 5) : Nat.Prime (f i) := by
    obtain ⟨j, hj⟩ := hcover i
    simpa only [hj] using hv j
  have hfprod : (∏ i, f i) = n := by
    have himage : Finset.univ.image f = S := S.image_orderEmbOfFin_univ hcard
    calc
      (∏ i, f i) = ∏ p ∈ Finset.univ.image f, p :=
        (Finset.prod_image (s := Finset.univ) (f := fun p : ℕ => p)
          f.injective.injOn).symm
      _ = ∏ p ∈ S, p := by rw [himage]
      _ = n := by
        dsimp only [S]
        rw [Finset.prod_image (hinj v hv hprod).injOn]
        exact hprod
  refine ⟨f, hfprime, hfprod, hcover, ?_⟩
  intro p hp hpn
  have hmem (i : Fin 5) : p i ∈ S := by
    have hdiv : p i ∣ ∏ j, v j := by
      rw [hprod, ← hpn]
      exact Finset.dvd_prod_of_mem p (Finset.mem_univ i)
    obtain ⟨j, hj, hd⟩ := (hp i).prime.exists_mem_finset_dvd hdiv
    exact Finset.mem_image.mpr
      ⟨j, hj, ((Nat.prime_dvd_prime_iff_eq (hp i) (hv j)).mp hd).symm⟩
  let e : Fin 5 ≃o S := S.orderIsoOfFin hcard
  let g : Fin 5 → Fin 5 := fun i => e.symm ⟨p i, hmem i⟩
  have hfg (i : Fin 5) : f (g i) = p i := by
    change ((e (e.symm ⟨p i, hmem i⟩) : S) : ℕ) = p i
    exact congrArg Subtype.val (e.apply_symm_apply ⟨p i, hmem i⟩)
  have hg : Function.Injective g := by
    intro i j hij
    apply hinj p hp hpn
    rw [← hfg i, ← hfg j, hij]
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective g hg.bijective_of_finite
  refine ⟨σ, ?_⟩
  funext i
  exact (hfg i).symm

theorem eventually_exceptionalPrimeDefect_pair_majorant :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ n : ℕ,
      x ≤ (n : ℝ) → (n : ℝ) ≤ 2 * x → Squarefree n →
      exceptionalPrimeDefect x 0 n + exceptionalPrimeDefect x 1 n ≤
        (12 / 5 : ℝ) *
          ((((Nat.primesLE n) ×ˢ (Nat.primesLE n)).filter
            (fun pq => pq.1 < pq.2 ∧ pq.1 * pq.2 ∣ n ∧
              x ^ ((9519 : ℝ) / 50000) ≤ (pq.1 : ℝ) ∧
              x ^ ((9519 : ℝ) / 50000) ≤ (pq.2 : ℝ) ∧
              ((pq.1 * pq.2 : ℕ) : ℝ) < x ^ ((40481 : ℝ) / 100000))).card : ℝ) := by
  classical
  filter_upwards [eventually_exceptional_large] with x hx
  intro n hlo hhi hsf
  have hx0 : 0 < x := zero_lt_one.trans hx.1
  have hn0 : 0 < n := Nat.cast_pos.mp (hx0.trans_le hlo)
  let a : ℝ := 40481 / 100000
  let b : ℝ := 59519 / 100000
  let xi : ℝ := 9519 / 50000
  let alpha : ℕ → ℝ := fun p => Real.logb x (p : ℝ)
  let T := Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE n)
  let P0 : (Fin 5 → ℕ) → Prop := fun p =>
    (∏ i, p i) = n ∧ xi ≤ alpha (p 3) ∧
      alpha (p 3) < alpha (p 2) ∧ alpha (p 2) < alpha (p 1) ∧
      alpha (p 1) < alpha (p 0) ∧ alpha (p 0) < a ∧
      alpha (p 0) + alpha (p 1) < a ∧
      b < alpha (p 1) + alpha (p 2) + alpha (p 3) ∧
      (p 3 : ℝ) ≤ (p 4 : ℝ)
  let P1 : (Fin 5 → ℕ) → Prop := fun p =>
    (∏ i, p i) = n ∧
      (∀ i, xi ≤ alpha (p i) ∧ alpha (p i) ≤ 1 - 4 * xi) ∧
      alpha (p 1) < alpha (p 0) ∧ alpha (p 1) < alpha (p 2) ∧
      alpha (p 0) + alpha (p 2) < a ∧
      b < alpha (p 0) + alpha (p 1) + alpha (p 3) ∧
      alpha (p 3) ≤ alpha (p 4)
  let S0 := T.filter P0
  let S1 := T.filter P1
  let N2 := ((Nat.primesLE n) ×ˢ (Nat.primesLE n)).filter
    (fun pq => pq.1 < pq.2 ∧ pq.1 * pq.2 ∣ n ∧
      x ^ xi ≤ (pq.1 : ℝ) ∧ x ^ xi ≤ (pq.2 : ℝ) ∧
      ((pq.1 * pq.2 : ℕ) : ℝ) < x ^ a)
  have hb0 : exceptionalPrimeDefect x 0 n = (S0.card : ℝ) := by
    rw [exceptionalPrimeDefect_zero_eq_five hx.1 hx.2 hlo hhi]
    change (∑ p ∈ T, if P0 p then (1 : ℝ) else 0) = _
    rw [Finset.sum_boole]
  have hb1 : exceptionalPrimeDefect x 1 n = (S1.card : ℝ) := by
    change (∑ p ∈ T, if P1 p then (1 : ℝ) else 0) = _
    rw [Finset.sum_boole]
  have hprime (p : Fin 5 → ℕ) (hp : p ∈ T) (i : Fin 5) : Nat.Prime (p i) :=
    Nat.prime_of_mem_primesLE (Fintype.mem_piFinset.mp hp i)
  have hpos (p : Fin 5 → ℕ) (hp : p ∈ T) (i : Fin 5) : 0 < (p i : ℝ) :=
    Nat.cast_pos.mpr (hprime p hp i).pos
  have hproduct (p : Fin 5 → ℕ) (hp : p ∈ T) (r s : Fin 5)
      (h : alpha (p r) + alpha (p s) < a) :
      (p r : ℝ) * (p s : ℝ) < x ^ a := by
    apply (Real.logb_lt_iff_lt_rpow hx.1
      (mul_pos (hpos p hp r) (hpos p hp s))).mp
    rw [Real.logb_mul (hpos p hp r).ne' (hpos p hp s).ne']
    exact h
  have hrough0 (p : Fin 5 → ℕ) (hp : p ∈ T) (h : P0 p) :
      ∀ i, x ^ xi ≤ (p i : ℝ) := by
    rcases h with ⟨_, hxi, h32, h21, h10, _, _, _, h34⟩
    have h3 : x ^ xi ≤ (p 3 : ℝ) :=
      (Real.le_logb_iff_rpow_le hx.1 (hpos p hp 3)).mp hxi
    intro i
    fin_cases i
    · apply (Real.le_logb_iff_rpow_le hx.1 (hpos p hp 0)).mp
      change xi ≤ alpha (p 0)
      linarith
    · apply (Real.le_logb_iff_rpow_le hx.1 (hpos p hp 1)).mp
      change xi ≤ alpha (p 1)
      linarith
    · apply (Real.le_logb_iff_rpow_le hx.1 (hpos p hp 2)).mp
      change xi ≤ alpha (p 2)
      linarith
    · exact h3
    · exact h3.trans h34
  have hrough1 (p : Fin 5 → ℕ) (hp : p ∈ T) (h : P1 p) :
      ∀ i, x ^ xi ≤ (p i : ℝ) := by
    intro i
    exact (Real.le_logb_iff_rpow_le hx.1 (hpos p hp i)).mp (h.2.1 i).1
  by_cases hex : ∃ v ∈ T, P0 v ∨ P1 v
  · obtain ⟨v, hvT, hv⟩ := hex
    have hvprod : (∏ i, v i) = n := hv.elim And.left And.left
    have hvrough : ∀ i, x ^ xi ≤ (v i : ℝ) :=
      hv.elim (hrough0 v hvT) (hrough1 v hvT)
    obtain ⟨f, hfprime, hfprod, hfcover, hperm⟩ :=
      squarefree_five_prime_rank_model n hsf v (hprime v hvT) hvprod
    have hfpos (i : Fin 5) : 0 < (f i : ℝ) := Nat.cast_pos.mpr (hfprime i).pos
    have hfrough (i : Fin 5) : x ^ xi ≤ (f i : ℝ) := by
      obtain ⟨j, hj⟩ := hfcover i
      simpa only [hj] using hvrough j
    have hfdvd (i : Fin 5) : f i ∣ n := by
      rw [← hfprod]
      exact Finset.dvd_prod_of_mem f (Finset.mem_univ i)
    have hfloglt (r s : Fin 5) : alpha (f r) < alpha (f s) ↔ r < s := by
      dsimp only [alpha]
      rw [Real.logb_lt_logb_iff hx.1 (hfpos r) (hfpos s)]
      exact_mod_cast (f.lt_iff_lt : f r < f s ↔ r < s)
    have hflogle (r s : Fin 5) : alpha (f r) ≤ alpha (f s) ↔ r ≤ s := by
      dsimp only [alpha]
      rw [Real.logb_le_logb hx.1 (hfpos r) (hfpos s)]
      exact_mod_cast (f.le_iff_le : f r ≤ f s ↔ r ≤ s)
    let E : Finset (Fin 5 × Fin 5) := Finset.univ.filter
      (fun t => t.1 < t.2 ∧ ((f t.1 * f t.2 : ℕ) : ℝ) < x ^ a)
    have hE (t : Fin 5 × Fin 5) (ht : t ∈ E) : t.1 < t.2 :=
      (Finset.mem_filter.mp ht).2.1
    have hlower : ∀ t ∈ E, ∀ r s : Fin 5,
        r < s → r ≤ t.1 → s ≤ t.2 → (r, s) ∈ E := by
      intro t ht r s hrs hr hs
      have hmul : ((f r * f s : ℕ) : ℝ) ≤ ((f t.1 * f t.2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul (f.monotone hr) (f.monotone hs)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hrs, hmul.trans_lt (Finset.mem_filter.mp ht).2.2⟩
    have hcardE : E.card ≤ N2.card := by
      apply Finset.card_le_card_of_injOn
        (fun t : Fin 5 × Fin 5 => (f t.1, f t.2))
      · intro t ht
        have htlt := hE t ht
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr
            ⟨Nat.mem_primesLE.mpr ⟨Nat.le_of_dvd hn0 (hfdvd t.1), hfprime t.1⟩,
              Nat.mem_primesLE.mpr ⟨Nat.le_of_dvd hn0 (hfdvd t.2), hfprime t.2⟩⟩,
            f.strictMono htlt,
            Nat.Prime.dvd_mul_of_dvd_ne (f.strictMono htlt).ne
              (hfprime t.1) (hfprime t.2) (hfdvd t.1) (hfdvd t.2),
            hfrough t.1, hfrough t.2,
            (Finset.mem_filter.mp ht).2.2⟩
      · exact (f.injective.prodMap f.injective).injOn
    let R0 := (Finset.univ : Finset (Equiv.Perm (Fin 5))).filter
      (fun σ => σ 3 < σ 2 ∧ σ 2 < σ 1 ∧ σ 1 < σ 0 ∧
        σ 3 ≤ σ 4 ∧ (σ 1, σ 0) ∈ E)
    let R1 := (Finset.univ : Finset (Equiv.Perm (Fin 5))).filter
      (fun σ => σ 1 < σ 0 ∧ σ 1 < σ 2 ∧ σ 3 ≤ σ 4 ∧
        (min (σ 0) (σ 2), max (σ 0) (σ 2)) ∈ E)
    have hS0 : S0 ⊆ R0.image (fun σ : Equiv.Perm (Fin 5) => fun i => f (σ i)) := by
      intro p hp
      obtain ⟨hpT, hp0⟩ := Finset.mem_filter.mp hp
      obtain ⟨σ, hσ⟩ := hperm p (hprime p hpT) hp0.1
      rcases hp0 with ⟨_, _, h32, h21, h10, _, hsum, _, h34⟩
      have h32' : σ 3 < σ 2 := (hfloglt _ _).mp (by simpa only [hσ] using h32)
      have h21' : σ 2 < σ 1 := (hfloglt _ _).mp (by simpa only [hσ] using h21)
      have h10' : σ 1 < σ 0 := (hfloglt _ _).mp (by simpa only [hσ] using h10)
      have h34' : σ 3 ≤ σ 4 := by
        apply f.le_iff_le.mp
        have hn : p 3 ≤ p 4 := by exact_mod_cast h34
        simpa only [hσ] using hn
      have hpair : (σ 1, σ 0) ∈ E := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, h10', ?_⟩
        simpa only [hσ, Nat.cast_mul, mul_comm] using hproduct p hpT 0 1 hsum
      exact Finset.mem_image.mpr
        ⟨σ, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h32', h21', h10', h34', hpair⟩, hσ.symm⟩
    have hS1 : S1 ⊆ R1.image (fun σ : Equiv.Perm (Fin 5) => fun i => f (σ i)) := by
      intro p hp
      obtain ⟨hpT, hp1⟩ := Finset.mem_filter.mp hp
      obtain ⟨σ, hσ⟩ := hperm p (hprime p hpT) hp1.1
      rcases hp1 with ⟨_, _, h10, h12, hsum, _, h34⟩
      have h10' : σ 1 < σ 0 := (hfloglt _ _).mp (by simpa only [hσ] using h10)
      have h12' : σ 1 < σ 2 := (hfloglt _ _).mp (by simpa only [hσ] using h12)
      have h34' : σ 3 ≤ σ 4 := (hflogle _ _).mp (by simpa only [hσ] using h34)
      have h02 : σ 0 ≠ σ 2 := fun h => (by decide : (0 : Fin 5) ≠ 2) (σ.injective h)
      have hpair : (min (σ 0) (σ 2), max (σ 0) (σ 2)) ∈ E := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, min_lt_max.mpr h02, ?_⟩
        rw [fn_min_mul_fn_max f]
        simpa only [hσ, Nat.cast_mul] using hproduct p hpT 0 2 hsum
      exact Finset.mem_image.mpr
        ⟨σ, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h10', h12', h34', hpair⟩, hσ.symm⟩
    have hcard0 : S0.card ≤ R0.card :=
      (Finset.card_le_card hS0).trans Finset.card_image_le
    have hcard1 : S1.card ≤ R1.card :=
      (Finset.card_le_card hS1).trans Finset.card_image_le
    have hcounts := exceptional_rank_permutation_counts E hE
    have hbound := exceptional_rank_lower_set_bound E hE hlower
    have hnat : 5 * (S0.card + S1.card) ≤ 12 * N2.card := by
      calc
        _ ≤ 5 * (R0.card + R1.card) := Nat.mul_le_mul_left 5 (Nat.add_le_add hcard0 hcard1)
        _ = 5 * ((if (3, 4) ∈ E then 2 else 0) +
            (if (2, 4) ∈ E then 1 else 0) +
            (if (2, 3) ∈ E then 1 else 0) + 2 * ∑ t ∈ E, t.1.val) := by
          rw [hcounts.1, hcounts.2]
        _ ≤ 12 * E.card := hbound
        _ ≤ 12 * N2.card := Nat.mul_le_mul_left 12 hcardE
    have hreal : (5 : ℝ) * ((S0.card : ℝ) + (S1.card : ℝ)) ≤
        12 * (N2.card : ℝ) := by exact_mod_cast hnat
    rw [hb0, hb1]
    change (S0.card : ℝ) + (S1.card : ℝ) ≤ (12 / 5 : ℝ) * (N2.card : ℝ)
    linarith
  · have hempty0 : S0 = ∅ := Finset.filter_eq_empty_iff.mpr
      (fun p hp h => hex ⟨p, hp, Or.inl h⟩)
    have hempty1 : S1 = ∅ := Finset.filter_eq_empty_iff.mpr
      (fun p hp h => hex ⟨p, hp, Or.inr h⟩)
    rw [hb0, hb1, hempty0, hempty1]
    simpa only [Finset.card_empty, Nat.cast_zero, zero_add] using
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12 / 5) (Nat.cast_nonneg N2.card))

open Real Finset Filter Asymptotics

theorem exceptionalPrimeDefect_le_divisors_fifth (x : ℝ) (j : Fin 2) (n : ℕ) :
    exceptionalPrimeDefect x j n ≤ (n.divisors.card : ℝ) ^ 5 := by
  classical
  by_cases hn : n = 0
  · simp only [hn, ArithmeticFunction.map_zero, Nat.divisors_zero, Finset.card_empty,
      Nat.cast_zero, zero_pow (by decide : (5 : ℕ) ≠ 0), le_refl]
  have hcount {k : ℕ} (S : Finset (Fin k → ℕ)) :
      (∑ p ∈ S, if (∏ i, p i) = n then (1 : ℝ) else 0) ≤
        (n.divisors.card : ℝ) ^ k := by
    rw [Finset.sum_boole]
    have hsub : S.filter (fun p => (∏ i, p i) = n) ⊆
        Fintype.piFinset (fun _ : Fin k => n.divisors) := by
      intro p hp
      apply Fintype.mem_piFinset.mpr
      intro i
      refine Nat.mem_divisors.mpr ⟨?_, hn⟩
      rw [← (Finset.mem_filter.mp hp).2]
      exact Finset.dvd_prod_of_mem p (Finset.mem_univ i)
    have hcard := Finset.card_le_card hsub
    rw [Fintype.card_piFinset_const] at hcard
    exact_mod_cast hcard
  have hrough (z : ℝ) (r : ℕ) : roughWeight z r ≤ 1 := by
    change (if r ≠ 0 ∧ ∀ p ∈ r.primeFactors, z ≤ (p : ℝ) then (1 : ℝ) else 0) ≤ 1
    split_ifs <;> norm_num
  dsimp only [exceptionalPrimeDefect, ArithmeticFunction.coe_mk]
  split_ifs
  · let P := Fintype.piFinset (fun _ : Fin 4 => Nat.primesLE n)
    let T := P ×ˢ Finset.Icc 1 n
    let f : ((Fin 4 → ℕ) × ℕ) → (Fin 5 → ℕ) := fun v => Fin.snoc v.1 v.2
    have hf : Function.Injective f := fun _ _ he => Prod.ext_iff.mpr (Fin.snoc_inj.mp he)
    calc
      _ ≤ ∑ p ∈ P, ∑ r ∈ Finset.Icc 1 n,
          if (∏ i, p i) * r = n then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro p hp
        apply Finset.sum_le_sum
        intro r hr
        by_cases he : (∏ i, p i) * r = n
        · rw [ite_eq_left he]
          split_ifs
          · exact hrough _ _
          · norm_num
        · simp only [he, false_and, ite_false, le_refl]
      _ = ∑ v ∈ T, if (∏ i, f v i) = n then (1 : ℝ) else 0 := by
        simp only [T, Finset.sum_product, f, Fin.prod_snoc]
      _ = ∑ p ∈ T.image f, if (∏ i, p i) = n then (1 : ℝ) else 0 := by
        rw [Finset.sum_image hf.injOn]
      _ ≤ _ := hcount (T.image f)
  · calc
      _ ≤ ∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => Nat.primesLE n),
          if (∏ i, p i) = n then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro p hp
        by_cases he : (∏ i, p i) = n
        · rw [ite_eq_left he]
          split_ifs <;> norm_num
        · simp only [he, false_and, ite_false, le_refl]
      _ ≤ _ := hcount _

theorem exceptionalPrimeDefect_uniform_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, ∀ j : Fin 2, ∀ n : ℕ, n ≠ 0 →
      exceptionalPrimeDefect x j n ≤ D * (n : ℝ) ^ ε := by
  obtain ⟨D, hD, hbound⟩ := exists_divisorPower_bound 5 hε
  exact ⟨D, hD, fun x j n hn =>
    (exceptionalPrimeDefect_le_divisors_fifth x j n).trans (hbound n hn)⟩

open Classical in
theorem exceptionalPrimeDefect_shifted_endpoint_error
    (h : ℕ) (w : ℝ → ℕ → ℝ)
    (hw : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊, |w x n| ≤ C * x ^ (1 / 8 : ℝ)) :
    (fun x : ℝ => ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
      if 2 * x < ((n + h : ℕ) : ℝ) then
        (exceptionalPrimeDefect x 0 (n + h) + exceptionalPrimeDefect x 1 (n + h)) *
          w x n ^ 2 else 0) =O[atTop] (fun x : ℝ => x ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hw⟩ := hw
  obtain ⟨D, hD, hd⟩ := exceptionalPrimeDefect_uniform_subpower (1 / 4 : ℝ) (by norm_num)
  let F : ℝ := 2 * D * (3 : ℝ) ^ (1 / 4 : ℝ) * C ^ 2
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  apply Asymptotics.IsBigO.of_bound ((h : ℝ) * F)
  filter_upwards [hw, Filter.eventually_ge_atTop (max (1 : ℝ) (h : ℝ))] with x hwx hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hh : (h : ℝ) ≤ x := (le_max_right _ _).trans hx
  let I := Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊
  let T := I.filter (fun n => 2 * x < ((n + h : ℕ) : ℝ))
  let b : ℕ → ℝ := fun n =>
    exceptionalPrimeDefect x 0 (n + h) + exceptionalPrimeDefect x 1 (n + h)
  have hb0 (n : ℕ) : 0 ≤ b n :=
    (add_nonneg) (exceptionalPrimeDefect_nonneg x 0 _) (exceptionalPrimeDefect_nonneg x 1 _)
  have hsum : (∑ n ∈ I, if 2 * x < ((n + h : ℕ) : ℝ) then b n * w x n ^ 2 else 0) =
      ∑ n ∈ T, b n * w x n ^ 2 := (Finset.sum_filter _ _).symm
  have hsum0 : 0 ≤ ∑ n ∈ T, b n * w x n ^ 2 :=
    Finset.sum_nonneg fun n _ => mul_nonneg (hb0 n) (sq_nonneg _)
  have hmap : Set.MapsTo (fun n : ℕ => n + h) T
      (Finset.Ioc ⌊2 * x⌋₊ (⌊2 * x⌋₊ + h)) := by
    intro n hn
    obtain ⟨hnI, htail⟩ := Finset.mem_filter.mp hn
    apply Finset.mem_Ioc.mpr
    refine ⟨?_, Nat.add_le_add_right (Finset.mem_Icc.mp hnI).2 h⟩
    have hfloor : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by positivity)
    exact_mod_cast hfloor.trans_lt htail
  have hcard : T.card ≤ h := by
    have ht := Finset.card_le_card_of_injOn (fun n : ℕ => n + h) hmap
      (fun _ _ _ _ he => Nat.add_right_cancel he)
    simpa only [Nat.card_Ioc, Nat.add_sub_cancel_left] using ht
  have hbound (n : ℕ) (hn : n ∈ T) : b n * w x n ^ 2 ≤ F * x ^ (1 / 2 : ℝ) := by
    have hnI := (Finset.mem_filter.mp hn).1
    have hnx : x ≤ (n : ℝ) := Nat.le_of_ceil_le (Finset.mem_Icc.mp hnI).1
    have hn2 : (n : ℝ) ≤ 2 * x :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hnI).2
    have hnh0 : n + h ≠ 0 := by
      have hn0 : 0 < n := Nat.cast_pos.mp (hx0.trans_le hnx)
      exact (Nat.add_pos_left hn0 h).ne'
    have hnh3 : ((n + h : ℕ) : ℝ) ≤ 3 * x := by
      push_cast
      linarith
    have hb : b n ≤ 2 * D * (3 : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
      calc
        _ ≤ D * ((n + h : ℕ) : ℝ) ^ (1 / 4 : ℝ) +
            D * ((n + h : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
          (add_le_add) (hd x 0 (n + h) hnh0) (hd x 1 (n + h) hnh0)
        _ = 2 * D * ((n + h : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by ring
        _ ≤ 2 * D * (3 * x) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hnh3 (by norm_num)) (by positivity)
        _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hx0.le]; ring
    have hw2 : w x n ^ 2 ≤ C ^ 2 * x ^ (1 / 4 : ℝ) := by
      have ht := pow_le_pow_left₀ (abs_nonneg (w x n)) (hwx n hnI) 2
      rw [sq_abs, mul_pow, ← Real.rpow_mul_natCast hx0.le] at ht
      norm_num at ht
      exact ht
    calc
      _ ≤ (2 * D * (3 : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) *
          (C ^ 2 * x ^ (1 / 4 : ℝ)) := mul_le_mul hb hw2 (sq_nonneg _) (by positivity)
      _ = F * (x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) := by dsimp only [F]; ring
      _ = F * x ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
  have htotal : (∑ n ∈ T, b n * w x n ^ 2) ≤ (h : ℝ) * F * x ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ ∑ _n ∈ T, F * x ^ (1 / 2 : ℝ) := Finset.sum_le_sum hbound
      _ = (T.card : ℝ) * (F * x ^ (1 / 2 : ℝ)) := by simp
      _ ≤ (h : ℝ) * (F * x ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
      _ = _ := by ring
  change ‖∑ n ∈ I, if 2 * x < ((n + h : ℕ) : ℝ) then b n * w x n ^ 2 else 0‖ ≤
    (h : ℝ) * F * ‖x ^ (1 / 2 : ℝ)‖
  rw [hsum, Real.norm_of_nonneg hsum0, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
  exact htotal

end PrimeGap186
