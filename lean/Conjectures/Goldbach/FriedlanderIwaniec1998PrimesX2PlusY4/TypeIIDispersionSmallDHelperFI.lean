import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSmallDSmoothFI

/-!
# Type II Dispersion Small-d CRT Zero-Mean & Off-superGood Re-Insertion (FI 1998)
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 4: CRT Zero-Mean Criterion and One-Prime Exact Zero-Mean Identities -/

/-- Canonical ring-level projection from `GMod (M : GaussianInt)` to `ZMod M × ZMod M`. -/
noncomputable def gModNatToPair (M : ℕ) :
    GaussianChen.GMod (M : GaussianInt) → ZMod M × ZMod M :=
  Quotient.lift (fun z : GaussianInt => ((z.re : ZMod M), (z.im : ZMod M))) (by
    intro a b hab
    have hdvd : (M : GaussianInt) ∣ a - b := by
      have : GaussianChen.gModMk (M : GaussianInt) a = GaussianChen.gModMk (M : GaussianInt) b :=
        Quotient.sound hab
      exact GaussianChen.gModMk_eq_iff.mp this
    rcases hdvd with ⟨w, hw⟩
    have hre : (M : ℤ) ∣ a.re - b.re := ⟨w.re, by have := congrArg Zsqrtd.re hw; simpa using this⟩
    have him : (M : ℤ) ∣ a.im - b.im := ⟨w.im, by have := congrArg Zsqrtd.im hw; simpa using this⟩
    exact Prod.ext
      (sub_eq_zero.mp (by rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hre))
      (sub_eq_zero.mp (by rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact him)))

lemma gModNatToPair_gModMk (M : ℕ) (z : GaussianInt) :
    gModNatToPair M (GaussianChen.gModMk (M : GaussianInt) z) = ((z.re : ZMod M), (z.im : ZMod M)) :=
  rfl

lemma gModNatToPair_bijective (M : ℕ) : Function.Bijective (gModNatToPair M) := by
  constructor
  · intro x y hxy
    obtain ⟨a, rfl⟩ := GaussianChen.gModMk_surjective (M : GaussianInt) x
    obtain ⟨b, rfl⟩ := GaussianChen.gModMk_surjective (M : GaussianInt) y
    rw [gModNatToPair_gModMk, gModNatToPair_gModMk] at hxy
    have h1 := (Prod.mk.inj hxy).1
    have h2 := (Prod.mk.inj hxy).2
    have hre : (M : ℤ) ∣ a.re - b.re := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; exact h1
    have him : (M : ℤ) ∣ a.im - b.im := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; exact h2
    rcases hre with ⟨u, hu⟩; rcases him with ⟨v, hv⟩
    rw [GaussianChen.gModMk_eq_iff]
    refine ⟨⟨u, v⟩, ?_⟩
    ext <;> simp [hu, hv]
  · rintro ⟨a, b⟩
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · refine ⟨GaussianChen.gModMk ((0 : ℕ) : GaussianInt) ⟨a, b⟩, ?_⟩
      rw [gModNatToPair_gModMk]; rfl
    · haveI : NeZero M := ⟨hM.ne'⟩
      refine ⟨GaussianChen.gModMk (M : GaussianInt) ⟨a.val, b.val⟩, ?_⟩
      rw [gModNatToPair_gModMk]
      exact Prod.ext (by dsimp only; rw [Int.cast_natCast, ZMod.natCast_zmod_val])
        (by dsimp only; rw [Int.cast_natCast, ZMod.natCast_zmod_val])

/-- Natural quotient projection `GMod (M₁ * M₂) →+* GMod M₁`. -/
noncomputable def gModProjOfDvd {a b : ℕ} (h : a ∣ b) :
    GaussianChen.GMod (b : GaussianInt) →+* GaussianChen.GMod (a : GaussianInt) :=
  Ideal.Quotient.lift (Ideal.span {(b : GaussianInt)}) (GaussianChen.gModMk (a : GaussianInt)) (by
    intro z hz
    rw [Ideal.mem_span_singleton] at hz
    rw [GaussianChen.gModMk_eq_zero_iff]
    rcases h with ⟨k, rfl⟩
    exact dvd_trans ⟨(k : GaussianInt), by push_cast; rfl⟩ hz)

lemma gModProjOfDvd_gModMk {a b : ℕ} (h : a ∣ b) (z : GaussianInt) :
    gModProjOfDvd h (GaussianChen.gModMk (b : GaussianInt) z) = GaussianChen.gModMk (a : GaussianInt) z :=
  rfl

/-- **CRT Zero-Mean Transfer**: if `M = M₁ * M₂` with `Nat.Coprime M₁ M₂`, and `f : GMod M → ℂ`
factors as `f₁ (proj₁ r) * f₂ (proj₂ r)` with zero unit-group sum for `f₂ (γ * r₂)` on `GMod M₂`,
then the unit-group sum of `f (γ * r)` on `GMod M` is ZERO! -/
theorem sum_gMod_units_eq_zero_of_coprime_factor {M₁ M₂ : ℕ} (h1 : 0 < M₁) (h2 : 0 < M₂)
    (hcop : Nat.Coprime M₁ M₂)
    [Fintype (GaussianChen.GMod ((M₁ * M₂ : ℕ) : GaussianInt))]
    [Fintype (GaussianChen.GMod (M₁ : GaussianInt))]
    [Fintype (GaussianChen.GMod (M₂ : GaussianInt))]
    (f : GaussianChen.GMod ((M₁ * M₂ : ℕ) : GaussianInt) → ℂ)
    (f₁ : GaussianChen.GMod (M₁ : GaussianInt) → ℂ)
    (f₂ : GaussianChen.GMod (M₂ : GaussianInt) → ℂ)
    (hfac : ∀ r, f r = f₁ (gModProjOfDvd (dvd_mul_right M₁ M₂) r) *
                       f₂ (gModProjOfDvd (dvd_mul_left M₂ M₁) r))
    (γ : GaussianInt)
    (hzero₂ : (∑ r₂ ∈ (Finset.univ : Finset (GaussianChen.GMod (M₂ : GaussianInt))).filter IsUnit,
        f₂ (GaussianChen.gModMk (M₂ : GaussianInt) γ * r₂)) = 0) :
    (∑ r ∈ (Finset.univ : Finset (GaussianChen.GMod ((M₁ * M₂ : ℕ) : GaussianInt))).filter IsUnit,
        f (GaussianChen.gModMk ((M₁ * M₂ : ℕ) : GaussianInt) γ * r)) = 0 := by
  let π₁ := gModProjOfDvd (dvd_mul_right M₁ M₂)
  let π₂ := gModProjOfDvd (dvd_mul_left M₂ M₁)
  -- Bijection `U_{M₁*M₂} ↔ U_{M₁} ×ˢ U_{M₂}` via `r ↦ (π₁ r, π₂ r)`!
  set U := (Finset.univ : Finset (GaussianChen.GMod ((M₁ * M₂ : ℕ) : GaussianInt))).filter IsUnit
  set U₁ := (Finset.univ : Finset (GaussianChen.GMod (M₁ : GaussianInt))).filter IsUnit
  set U₂ := (Finset.univ : Finset (GaussianChen.GMod (M₂ : GaussianInt))).filter IsUnit
  have hbij : ∑ r ∈ U, f (GaussianChen.gModMk ((M₁ * M₂ : ℕ) : GaussianInt) γ * r) =
      ∑ p ∈ U₁ ×ˢ U₂, f₁ (GaussianChen.gModMk (M₁ : GaussianInt) γ * p.1) *
                       f₂ (GaussianChen.gModMk (M₂ : GaussianInt) γ * p.2) := by
    refine Finset.sum_bij (fun r _ => (π₁ r, π₂ r)) ?_ ?_ ?_ ?_
    · intro r hr
      have hu : IsUnit r := (Finset.mem_filter.mp hr).2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.map π₁⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.map π₂⟩⟩
    · intro r₁ _ r₂ _ heq
      obtain ⟨z₁, rfl⟩ := GaussianChen.gModMk_surjective _ r₁
      obtain ⟨z₂, rfl⟩ := GaussianChen.gModMk_surjective _ r₂
      have h1' : (M₁ : GaussianInt) ∣ z₁ - z₂ := GaussianChen.gModMk_eq_iff.mp (Prod.mk.inj heq).1
      have h2' : (M₂ : GaussianInt) ∣ z₁ - z₂ := GaussianChen.gModMk_eq_iff.mp (Prod.mk.inj heq).2
      have hcopG : IsCoprime (M₁ : GaussianInt) (M₂ : GaussianInt) := by
        have hZ : IsCoprime (M₁ : ℤ) (M₂ : ℤ) := by
          rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def]; simpa using hcop
        rcases hZ with ⟨a, b, hab⟩
        exact ⟨(a : GaussianInt), (b : GaussianInt), by
          have := congrArg (fun k : ℤ => (k : GaussianInt)) hab; simpa using this⟩
      rw [GaussianChen.gModMk_eq_iff, Nat.cast_mul]
      exact hcopG.mul_dvd h1' h2'
    · rintro ⟨r₁, r₂⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hr₁, hr₂⟩
      obtain ⟨z₁, rfl⟩ := GaussianChen.gModMk_surjective _ r₁
      obtain ⟨z₂, rfl⟩ := GaussianChen.gModMk_surjective _ r₂
      have hZ : IsCoprime (M₁ : ℤ) (M₂ : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def]; simpa using hcop
      rcases hZ with ⟨a, b, hab⟩
      set z : GaussianInt := (b : GaussianInt) * (M₂ : GaussianInt) * z₁ +
                             (a : GaussianInt) * (M₁ : GaussianInt) * z₂
      have hπ1 : π₁ (GaussianChen.gModMk _ z) = GaussianChen.gModMk _ z₁ := by
        rw [gModProjOfDvd_gModMk, GaussianChen.gModMk_eq_iff]
        refine ⟨(a : GaussianInt) * (z₂ - z₁), ?_⟩
        have h1' : (b : GaussianInt) * (M₂ : GaussianInt) = 1 - (a : GaussianInt) * (M₁ : GaussianInt) := by
          have := congrArg (fun k : ℤ => (k : GaussianInt)) hab
          simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] at this
          linear_combination this
        dsimp only [z]; rw [h1']; ring
      have hπ2 : π₂ (GaussianChen.gModMk _ z) = GaussianChen.gModMk _ z₂ := by
        rw [gModProjOfDvd_gModMk, GaussianChen.gModMk_eq_iff]
        refine ⟨(b : GaussianInt) * (z₁ - z₂), ?_⟩
        have h2' : (a : GaussianInt) * (M₁ : GaussianInt) = 1 - (b : GaussianInt) * (M₂ : GaussianInt) := by
          have := congrArg (fun k : ℤ => (k : GaussianInt)) hab
          simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] at this
          linear_combination this
        dsimp only [z]; rw [h2']; ring
      have hu1 : IsCoprime z₁ (M₁ : GaussianInt) := GaussianChen.isUnit_gModMk_iff.mp (Finset.mem_filter.mp hr₁).2
      have hu2 : IsCoprime z₂ (M₂ : GaussianInt) := GaussianChen.isUnit_gModMk_iff.mp (Finset.mem_filter.mp hr₂).2
      have huz1 : IsCoprime z (M₁ : GaussianInt) := GaussianChen.isUnit_gModMk_iff.mp (by rw [← gModProjOfDvd_gModMk (dvd_mul_right M₁ M₂), hπ1]; exact (Finset.mem_filter.mp hr₁).2)
      have huz2 : IsCoprime z (M₂ : GaussianInt) := GaussianChen.isUnit_gModMk_iff.mp (by rw [← gModProjOfDvd_gModMk (dvd_mul_left M₂ M₁), hπ2]; exact (Finset.mem_filter.mp hr₂).2)
      have huz : IsUnit (GaussianChen.gModMk ((M₁ * M₂ : ℕ) : GaussianInt) z) := by
        rw [GaussianChen.isUnit_gModMk_iff, Nat.cast_mul]
        exact huz1.mul_right huz2
      exact ⟨GaussianChen.gModMk _ z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩, Prod.ext hπ1 hπ2⟩
    · intro r _
      rw [hfac, map_mul, map_mul, gModProjOfDvd_gModMk, gModProjOfDvd_gModMk]
  rw [hbij, Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum, hzero₂, mul_zero]

/-- **One-Prime Exact Zero-Mean for Jacobi Symbol (`d > 1` or subtracting `jac` in `d = 1`)**:
for any odd prime `p`, `e ≥ 2`, `z₁` with `¬ (p : ℤ) ∣ z₁.re`, and ANY `γ`, the unit-group sum
over `GMod (p^e)` of `1_{p ∥ gCross(z₁, γ r)} * (z₁.re * (γ r).re / p)` is IDENTICALLY ZERO! -/
theorem sum_gMod_units_jacobi_eq_zero {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : 2 ≤ e)
    [NeZero (p ^ e)] [Fintype (GaussianChen.GMod ((p ^ e : ℕ) : GaussianInt))]
    (z₁ γ : GaussianInt) :
    (∑ r ∈ (Finset.univ : Finset (GaussianChen.GMod ((p ^ e : ℕ) : GaussianInt))).filter IsUnit,
      let u := gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)
      let Δm := (z₁.re : ZMod (p ^ e)) * u.2 - (z₁.im : ZMod (p ^ e)) * u.1
      if p ∣ Δm.val ∧ ¬ p ^ 2 ∣ Δm.val then
        (jacobiSym (z₁.re * (u.1.val : ℤ)) p : ℂ)
      else 0) = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  -- Pick a quadratic non-residue `c₀ : ℕ` modulo `p` via cardinality of squares in `(ZMod p)ˣ`!
  have hnonres : ∃ c₀ : ℕ, Nat.Coprime c₀ p ∧ jacobiSym (c₀ : ℤ) p = -1 := by
    have hp_ne2 : p ≠ 2 := by rcases hodd with ⟨m, hm⟩; omega
    have hex_nsq : ∃ a : ZMod p, a ≠ 0 ∧ ¬ IsSquare a := by
      -- Map `u ↦ u * u` on `(ZMod p)ˣ` is 2-to-1 since `-1 ≠ 1` in `(ZMod p)ˣ`, so its image has card `< |(ZMod p)ˣ|`!
      set U_p := (Finset.univ : Finset (ZMod p)ˣ)
      set Sq_p := U_p.image (fun u => u * u)
      have hcard_lt : Sq_p.card < U_p.card := by
        have hneg1_ne : (-1 : (ZMod p)ˣ) ≠ 1 := by
          intro h; have h2 : (2 : ZMod p) = 0 := by
            have := congrArg Units.val h; simp at this; linear_combination -this
          have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
          have hle := Nat.le_of_dvd (by norm_num) hd; have := hp.two_le; omega
        -- Every fiber `{u ∈ U_p | u * u = s}` for `s ∈ Sq_p` has size `≥ 2` (`u` and `-u`)!
        have h2le : 2 * Sq_p.card ≤ U_p.card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := fun u : (ZMod p)ˣ => u * u) (t := Sq_p)
            (fun u hu => Finset.mem_image.mpr ⟨u, hu, rfl⟩)]
          calc 2 * Sq_p.card = ∑ _s ∈ Sq_p, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ s ∈ Sq_p, (U_p.filter (fun u => u * u = s)).card := by
              refine Finset.sum_le_sum fun s hs => ?_
              rcases Finset.mem_image.mp hs with ⟨u, _, rfl⟩
              have hne : u ≠ -u := fun h => hneg1_ne (by
                have h1 : (-1 : (ZMod p)ˣ) * u = 1 * u := by simp [← h]
                exact mul_right_cancel h1)
              have hsub : ({u, -u} : Finset (ZMod p)ˣ) ⊆ U_p.filter (fun v => v * v = u * u) := by
                intro v hv
                rcases Finset.mem_insert.mp hv with rfl | hv'
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
                · rw [Finset.mem_singleton.mp hv']
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_mul_neg u u⟩
              calc 2 = ({u, -u} : Finset (ZMod p)ˣ).card := (Finset.card_pair hne).symm
                _ ≤ (U_p.filter (fun v => v * v = u * u)).card := Finset.card_le_card hsub
        have hSq_pos : 0 < Sq_p.card := Finset.card_pos.mpr ⟨1, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, mul_one 1⟩⟩
        omega
      obtain ⟨u, huU, huNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      refine ⟨(u : ZMod p), u.ne_zero, ?_⟩
      rintro ⟨x, hx⟩
      have hx0 : x ≠ 0 := fun h0 => u.ne_zero (by rw [hx, h0, mul_zero])
      have hxu : IsUnit x := isUnit_iff_ne_zero.mpr hx0
      rcases hxu with ⟨ux, hux⟩
      apply huNot
      refine Finset.mem_image.mpr ⟨ux, Finset.mem_univ _, Units.val_injective ?_⟩
      simp [hux, ← hx]
    rcases hex_nsq with ⟨a, ha0, ha⟩
    have hcop : Nat.Coprime a.val p := by
      refine (hp.coprime_iff_not_dvd.mpr ?_).symm
      intro hd
      have : (a.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a.val p).mpr hd
      rw [ZMod.natCast_zmod_val] at this; exact ha0 this
    refine ⟨a.val, hcop, ?_⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
    simpa [ZMod.natCast_zmod_val] using ha
  rcases hnonres with ⟨c₀, hc₀_cop, hc₀_jac⟩
  set U := (Finset.univ : Finset (GaussianChen.GMod ((p ^ e : ℕ) : GaussianInt))).filter IsUnit
  set cG : GaussianChen.GMod ((p ^ e : ℕ) : GaussianInt) :=
    GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) (c₀ : GaussianInt)
  have hcG_unit : IsUnit cG := by
    rw [GaussianChen.isUnit_gModMk_iff]
    exact isCoprime_natCast_of_coprime_gnorm (by
      rw [GaussianChen.gnorm_natCast]; exact (hc₀_cop.pow_left 2).pow_right e)
  rcases hcG_unit with ⟨uc, huc⟩
  set S : ℂ := ∑ r ∈ U,
      let u := gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)
      let Δm := (z₁.re : ZMod (p ^ e)) * u.2 - (z₁.im : ZMod (p ^ e)) * u.1
      if p ∣ Δm.val ∧ ¬ p ^ 2 ∣ Δm.val then (jacobiSym (z₁.re * (u.1.val : ℤ)) p : ℂ) else 0
  -- Reindex `r ↦ cG * r`: `S = -S`, hence `S = 0`!
  have hneg : S = -S := by
    have hbij : S = ∑ r ∈ U,
        let u := gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * (cG * r))
        let Δm := (z₁.re : ZMod (p ^ e)) * u.2 - (z₁.im : ZMod (p ^ e)) * u.1
        if p ∣ Δm.val ∧ ¬ p ^ 2 ∣ Δm.val then (jacobiSym (z₁.re * (u.1.val : ℤ)) p : ℂ) else 0 := by
      symm
      refine Finset.sum_bij (fun r _ => cG * r) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro r hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (huc ▸ uc.isUnit).mul (Finset.mem_filter.mp hr).2⟩
      · intro r₁ _ r₂ _ h
        rw [← huc] at h; exact uc.isUnit.mul_right_inj.mp h
      · intro r hr
        refine ⟨(uc⁻¹ : (GaussianChen.GMod ((p ^ e : ℕ) : GaussianInt))ˣ) * r,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, uc⁻¹.isUnit.mul (Finset.mem_filter.mp hr).2⟩, ?_⟩
        rw [← huc, ← mul_assoc, Units.mul_inv, one_mul]
    conv_lhs => rw [hbij]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    obtain ⟨z, hz⟩ := GaussianChen.gModMk_surjective ((p ^ e : ℕ) : GaussianInt)
      (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)
    have hmul_eq : GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * (cG * r) =
        GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) ((c₀ : GaussianInt) * z) := by
      calc _ = cG * (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r) := by ring
        _ = cG * GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) z := by rw [hz]
        _ = GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) ((c₀ : GaussianInt) * z) := by
            dsimp only [cG]; rw [← map_mul]
    set u := gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)
    set uc' := gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * (cG * r))
    have hu_eq : u = ((z.re : ZMod (p ^ e)), (z.im : ZMod (p ^ e))) := by
      dsimp only [u]; rw [← hz, gModNatToPair_gModMk]
    have huc'_eq : uc' = ((c₀ : ZMod (p ^ e)) * u.1, (c₀ : ZMod (p ^ e)) * u.2) := by
      dsimp only [uc']; rw [hmul_eq, gModNatToPair_gModMk, hu_eq]
      simp [gmul_re, gmul_im]
    set Δm := (z₁.re : ZMod (p ^ e)) * u.2 - (z₁.im : ZMod (p ^ e)) * u.1
    set Δm' := (z₁.re : ZMod (p ^ e)) * uc'.2 - (z₁.im : ZMod (p ^ e)) * uc'.1
    have hΔ_eq : Δm' = (c₀ : ZMod (p ^ e)) * Δm := by
      dsimp only [Δm', Δm]; rw [huc'_eq]; ring
    -- `p^k ∣ Δm'.val ↔ p^k ∣ Δm.val` for `k ∈ {1, 2}` since `p^2 ∣ p^e` and `Nat.Coprime c₀ p`!
    have hdvd_k : ∀ k : ℕ, k ≤ e → (p ^ k ∣ Δm'.val ↔ p ^ k ∣ Δm.val) := by
      intro k hk
      have hpk_pe : p ^ k ∣ p ^ e := Nat.pow_dvd_pow p hk
      have h1 : ∀ x : ZMod (p ^ e), p ^ k ∣ x.val ↔ ((ZMod.castHom hpk_pe (ZMod (p ^ k)) x) = 0) := fun x => by
        have hcast : ZMod.castHom hpk_pe (ZMod (p ^ k)) x = (x.val : ZMod (p ^ k)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val x]
          exact map_natCast (ZMod.castHom hpk_pe (ZMod (p ^ k))) x.val
        rw [hcast, ZMod.natCast_eq_zero_iff]
      rw [h1 Δm', h1 Δm, hΔ_eq, map_mul, map_natCast]
      have hcu : IsUnit (c₀ : ZMod (p ^ k)) := by
        rw [ZMod.isUnit_iff_coprime]; exact hc₀_cop.pow_right k
      exact ⟨fun h => hcu.mul_right_eq_zero.mp h, fun h => by rw [h, mul_zero]⟩
    have hcond : (p ∣ Δm'.val ∧ ¬ p ^ 2 ∣ Δm'.val) ↔ (p ∣ Δm.val ∧ ¬ p ^ 2 ∣ Δm.val) := by
      have h1 := hdvd_k 1 (by omega); rw [pow_one] at h1
      have h2 := hdvd_k 2 he
      rw [h1, h2]
    dsimp only
    by_cases hc : p ∣ Δm.val ∧ ¬ p ^ 2 ∣ Δm.val
    · rw [if_pos (hcond.mpr hc), if_pos hc]
      -- Show `(uc'.1.val : ℤ) ≡ c₀ * u.1.val [ZMOD p]`!
      have hcong : (uc'.1.val : ℤ) ≡ (c₀ : ℤ) * (u.1.val : ℤ) [ZMOD (p : ℤ)] := by
        rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hp_pe : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
        have hmap := congrArg (ZMod.castHom hp_pe (ZMod p)) (congrArg Prod.fst huc'_eq)
        simp only [map_mul, map_natCast] at hmap
        have hval_cast : ∀ x : ZMod (p ^ e), (x.val : ZMod p) = ZMod.castHom hp_pe (ZMod p) x := fun x => by
          conv_rhs => rw [← ZMod.natCast_zmod_val x]
          exact (map_natCast (ZMod.castHom hp_pe (ZMod p)) x.val).symm
        push_cast; rw [hval_cast uc'.1, hval_cast u.1, hmap, sub_self]
      have hjac_eq : jacobiSym (z₁.re * (uc'.1.val : ℤ)) p = -jacobiSym (z₁.re * (u.1.val : ℤ)) p := by
        have h1 : jacobiSym (z₁.re * (uc'.1.val : ℤ)) p = jacobiSym (z₁.re * ((c₀ : ℤ) * (u.1.val : ℤ))) p :=
          jacobiSym.mod_left' (hcong.mul_left z₁.re)
        rw [h1, show z₁.re * ((c₀ : ℤ) * (u.1.val : ℤ)) = (c₀ : ℤ) * (z₁.re * (u.1.val : ℤ)) by ring,
            jacobiSym.mul_left, hc₀_jac]; ring
      rw [hjac_eq]; push_cast; ring
    · rw [if_neg (mt hcond.mp hc), if_neg hc, neg_zero]
  -- `S = -S` implies `S = 0`!
  have h2S : (2 : ℂ) * S = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp h2S).resolve_left (by norm_num)

set_option maxHeartbeats 600000 in
/-- **One-Prime Exact Zero-Mean for `localS2Mod - localS0Mod` (`d = 1`)**:
for any odd prime `p`, `e ≥ 1`, primitive `z₁`, and ANY primitive `γ` of odd norm,
`∑_{r ∈ U_{p^e}} (localS2Mod p e u₁ (γ r) - localS0Mod p e u₁ (γ r)) = 0`! -/
theorem sum_gMod_units_localS2Mod_sub_S0_eq_zero {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : 1 ≤ e)
    [NeZero (p ^ e)] [Fintype (GaussianChen.GMod ((p ^ e : ℕ) : GaussianInt))]
    {z₁ γ : GaussianInt} (hz₁ : IsPrimitive z₁) (hγ : IsPrimitive γ) :
    (∑ r ∈ (Finset.univ : Finset (GaussianChen.GMod ((p ^ e : ℕ) : GaussianInt))).filter IsUnit,
      (localS2Mod p e (zToModPair p e z₁)
        (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)) -
       localS0Mod p e (zToModPair p e z₁)
        (gModNatToPair (p ^ e) (GaussianChen.gModMk ((p ^ e : ℕ) : GaussianInt) γ * r)))) = 0 := by
  let q : GaussianInt := ((p ^ e : ℕ) : GaussianInt)
  let U := (Finset.univ : Finset (GaussianChen.GMod q)).filter IsUnit
  set u₁ := zToModPair p e z₁
  have hp_pe : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
  have hcast_val : ∀ x : ZMod (p ^ e), ZMod.castHom hp_pe (ZMod p) x = (x.val : ZMod p) := fun x => by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact map_natCast (ZMod.castHom hp_pe (ZMod p)) x.val
  have hp_dvd_iff : ∀ x : ZMod (p ^ e), p ∣ x.val ↔ ZMod.castHom hp_pe (ZMod p) x = 0 := fun x => by
    rw [hcast_val x, ZMod.natCast_eq_zero_iff]
  have hz₁_not_p : ¬ ((p : ℤ) ∣ z₁.re ∧ (p : ℤ) ∣ z₁.im) := fun ⟨h1, h2⟩ => by
    have hg : p ∣ Int.gcd z₁.re z₁.im := Nat.dvd_gcd (Int.natCast_dvd.mp h1) (Int.natCast_dvd.mp h2)
    rw [hz₁] at hg; exact hp.not_dvd_one hg
  have hu₁ : isPrimModP p e u₁ := by
    rintro ⟨h1, h2⟩; apply hz₁_not_p
    constructor
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have := (hp_dvd_iff (z₁.re : ZMod (p ^ e))).mp h1; simpa [map_intCast] using this
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have := (hp_dvd_iff (z₁.im : ZMod (p ^ e))).mp h2; simpa [map_intCast] using this
  have hisPrim_scale : ∀ (c : (ZMod (p ^ e))ˣ) (v : ZMod (p ^ e) × ZMod (p ^ e)),
      isPrimModP p e ((c : ZMod (p ^ e)) * v.1, (c : ZMod (p ^ e)) * v.2) ↔ isPrimModP p e v := by
    intro c v
    have hcu : IsUnit (ZMod.castHom hp_pe (ZMod p) (c : ZMod (p ^ e))) := c.isUnit.map _
    simp only [isPrimModP, hp_dvd_iff, map_mul, hcu.mul_right_eq_zero]
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  by_cases hdiv : (p : ℤ) ∣ γ.norm
  · -- Case `p ∣ N(γ)`:
    -- Step 1: Average `r ↦ c * r` (`c ∈ (ZMod (p^e))ˣ`) to turn `sqCountMod (Im(w u₂))` into `1` (since `p ∣ N(u₂)` forces `Im(w u₂)` to be a unit on `validWModPair`)!
    -- Step 2: For each `r ∈ U`, apply `sum_sqCountMod_eq_card_of_mod_p_invariant` to `validWModPair p e u₁ u₂` to turn `∑_w sqCountMod (Im(w u₁))` into `|validWModPair|` = `localS0Mod`!
    have hU_card_pos : (0 : ℤ) < ((Finset.univ : Finset (ZMod (p ^ e))ˣ).card : ℤ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Finset.mem_univ _⟩
    have hper_r : ∀ r ∈ U,
        (∑ c : (ZMod (p ^ e))ˣ,
          localS2Mod p e u₁ (gModNatToPair (p ^ e)
            (GaussianChen.gModMk q γ * (GaussianChen.gModMk q ((c.val.val : ℕ) : GaussianInt) * r)))) =
        ((Finset.univ : Finset (ZMod (p ^ e))ˣ).card : ℤ) *
          localS0Mod p e u₁ (gModNatToPair (p ^ e) (GaussianChen.gModMk q γ * r)) := by
      intro r hr
      obtain ⟨z, hz⟩ := GaussianChen.gModMk_surjective q r
      have hγz_norm : (p : ℤ) ∣ (γ * z).norm := by rw [Zsqrtd.norm_mul]; exact dvd_mul_of_dvd_left hdiv _
      have hu2_eq : gModNatToPair (p ^ e) (GaussianChen.gModMk q γ * r) = zToModPair p e (γ * z) := by
        rw [← hz, ← map_mul, gModNatToPair_gModMk]; rfl
      have hcu2_eq : ∀ c : (ZMod (p ^ e))ˣ,
          gModNatToPair (p ^ e) (GaussianChen.gModMk q γ * (GaussianChen.gModMk q ((c.val.val : ℕ) : GaussianInt) * r)) =
          ((c : ZMod (p ^ e)) * (zToModPair p e (γ * z)).1, (c : ZMod (p ^ e)) * (zToModPair p e (γ * z)).2) := by
        intro c
        have h1 : GaussianChen.gModMk q γ * (GaussianChen.gModMk q ((c.val.val : ℕ) : GaussianInt) * r) =
            GaussianChen.gModMk q (((c.val.val : ℕ) : GaussianInt) * (γ * z)) := by
          rw [← hz, map_mul, map_mul]; ring
        rw [h1, gModNatToPair_gModMk]
        refine Prod.ext ?_ ?_
        · simp only [zToModPair, gmul_re, Zsqrtd.re_natCast, Zsqrtd.im_natCast, Int.cast_sub, Int.cast_mul,
            Int.cast_natCast, Int.cast_zero, zero_mul, sub_zero, ZMod.natCast_zmod_val]
        · simp only [zToModPair, gmul_im, Zsqrtd.re_natCast, Zsqrtd.im_natCast, Int.cast_add, Int.cast_mul,
            Int.cast_natCast, Int.cast_zero, zero_mul, add_zero, ZMod.natCast_zmod_val]
      set u₂ := zToModPair p e (γ * z)
      have hW_same : ∀ c : (ZMod (p ^ e))ˣ,
          validWModPair p e u₁ ((c : ZMod (p ^ e)) * u₂.1, (c : ZMod (p ^ e)) * u₂.2) =
          validWModPair p e u₁ u₂ := by
        intro c; ext w
        simp only [validWModPair, Finset.mem_filter, Finset.mem_univ, true_and]
        have hscale : gMulModPair p e w ((c : ZMod (p ^ e)) * u₂.1, (c : ZMod (p ^ e)) * u₂.2) =
            ((c : ZMod (p ^ e)) * (gMulModPair p e w u₂).1, (c : ZMod (p ^ e)) * (gMulModPair p e w u₂).2) := by
          unfold gMulModPair; ext <;> dsimp only <;> ring
        rw [hscale, hisPrim_scale c]
      simp_rw [hcu2_eq, hu2_eq]
      unfold localS2Mod localS0Mod
      simp_rw [hW_same]
      rw [Finset.sum_comm]
      have hinner : ∀ w ∈ validWModPair p e u₁ u₂,
          (∑ c : (ZMod (p ^ e))ˣ,
            (sqCountMod (p ^ e) (gMulModPair p e w u₁).2 : ℤ) *
            (sqCountMod (p ^ e) (gMulModPair p e w ((c : ZMod (p ^ e)) * u₂.1, (c : ZMod (p ^ e)) * u₂.2)).2 : ℤ)) =
          ((Finset.univ : Finset (ZMod (p ^ e))ˣ).card : ℤ) *
            (sqCountMod (p ^ e) (gMulModPair p e w u₁).2 : ℤ) := by
        intro w hw
        have hprim_w : isPrimModP p e (gMulModP p e w (γ * z)) := by
          have := (Finset.mem_filter.mp hw).2.2.2
          rwa [gMulModPair_zToModPair] at this
        have hnd_y : ¬ p ∣ (gMulModP p e w (γ * z)).2.val :=
          (isPrimModP_gMulModP_iff_of_dvd_norm hp he hγz_norm w).mp hprim_w
        have hy_unit : IsUnit (gMulModPair p e w u₂).2 := by
          rw [gMulModPair_zToModPair]
          have h1 : ((gMulModP p e w (γ * z)).2.val : ZMod (p ^ e)) = (gMulModP p e w (γ * z)).2 :=
            ZMod.natCast_zmod_val _
          rw [← h1, ZMod.isUnit_iff_coprime]
          exact (hp.coprime_iff_not_dvd.mpr hnd_y).symm.pow_right e
        rcases hy_unit with ⟨uy, huy⟩
        rw [← Finset.mul_sum]
        have hsum_sq : (∑ c : (ZMod (p ^ e))ˣ,
            (sqCountMod (p ^ e) (gMulModPair p e w ((c : ZMod (p ^ e)) * u₂.1, (c : ZMod (p ^ e)) * u₂.2)).2 : ℤ)) =
            ((Finset.univ : Finset (ZMod (p ^ e))ˣ).card : ℤ) := by
          have hrew : ∀ c : (ZMod (p ^ e))ˣ,
              (gMulModPair p e w ((c : ZMod (p ^ e)) * u₂.1, (c : ZMod (p ^ e)) * u₂.2)).2 =
              ((c * uy : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) := by
            intro c; rw [Units.val_mul, huy]; unfold gMulModPair; dsimp only; ring
          simp_rw [hrew]
          have hshift : (∑ c : (ZMod (p ^ e))ˣ, (sqCountMod (p ^ e) ((c * uy : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) : ℤ)) =
              ∑ t : (ZMod (p ^ e))ˣ, (sqCountMod (p ^ e) (t : ZMod (p ^ e)) : ℤ) :=
            Equiv.sum_comp (Equiv.mulRight uy) (fun t : (ZMod (p ^ e))ˣ => (sqCountMod (p ^ e) (t : ZMod (p ^ e)) : ℤ))
          rw [hshift]
          have hnat : ∑ t : (ZMod (p ^ e))ˣ, sqCountMod (p ^ e) (t : ZMod (p ^ e)) =
              (Finset.univ : Finset (ZMod (p ^ e))ˣ).card := by
            unfold sqCountMod
            have hbi : ∑ t : (ZMod (p ^ e))ˣ, ((Finset.univ : Finset (ZMod (p ^ e))).filter (fun x : ZMod (p ^ e) => x * x = (t : ZMod (p ^ e)))).card =
                ((Finset.univ : Finset (ZMod (p ^ e))ˣ).biUnion (fun t =>
                  (Finset.univ : Finset (ZMod (p ^ e))).filter (fun x : ZMod (p ^ e) => x * x = (t : ZMod (p ^ e))))).card :=
              (Finset.card_biUnion (fun a _ b _ hab => Finset.disjoint_left.mpr fun x hxa hxb =>
                hab (Units.val_injective ((Finset.mem_filter.mp hxa).2.symm.trans (Finset.mem_filter.mp hxb).2)))).symm
            rw [hbi]
            refine Finset.card_bij (fun x hx => by
              have hx_u : IsUnit x := by
                rcases Finset.mem_biUnion.mp hx with ⟨t, _, hxt⟩
                exact isUnit_of_mul_isUnit_left ((Finset.mem_filter.mp hxt).2.symm ▸ t.isUnit)
              exact hx_u.unit) (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro a ha b hb h
              have hv := congrArg Units.val h
              simpa [IsUnit.unit_spec] using hv
            · intro u _
              refine ⟨(u : ZMod (p ^ e)), Finset.mem_biUnion.mpr ⟨u * u, Finset.mem_univ _,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩, Units.val_injective (by simp [IsUnit.unit_spec])⟩
          exact_mod_cast hnat
        rw [hsum_sq, mul_comm]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      congr 1
      -- Step 2: `∑_{w ∈ validWModPair p e u₁ u₂} sqCountMod (p^e) (gMulModPair w u₁).2 = |validWModPair p e u₁ u₂|`!
      have hrew1 : (∑ w ∈ validWModPair p e u₁ u₂, (sqCountMod (p ^ e) (gMulModPair p e w u₁).2 : ℤ)) =
          ∑ w ∈ validWModPair p e u₁ u₂, (sqCountMod (p ^ e) (gMulModP p e w z₁).2 : ℤ) :=
        Finset.sum_congr rfl fun w _ => by rw [gMulModPair_zToModPair]
      rw [hrew1]
      refine sum_sqCountMod_eq_card_of_mod_p_invariant hp hodd he hz₁_not_p (validWModPair p e u₁ u₂) ?_ ?_
      · intro t w hw
        rcases Finset.mem_filter.mp hw with ⟨_, h1, h2, h3⟩
        have hsc : ∀ v : ZMod (p ^ e) × ZMod (p ^ e),
            gMulModPair p e ((t : ZMod (p ^ e)) * w.1, (t : ZMod (p ^ e)) * w.2) v =
            ((t : ZMod (p ^ e)) * (gMulModPair p e w v).1, (t : ZMod (p ^ e)) * (gMulModPair p e w v).2) := fun v => by
          unfold gMulModPair; ext <;> dsimp only <;> ring
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hisPrim_scale t w).mpr h1,
          by rw [hsc u₁]; exact (hisPrim_scale t _).mpr h2,
          by rw [hsc u₂]; exact (hisPrim_scale t _).mpr h3⟩
      · intro w w' hw1 hw2
        have hproj : ∀ x y : ZMod (p ^ e), x.val % p = y.val % p →
            ZMod.castHom hp_pe (ZMod p) x = ZMod.castHom hp_pe (ZMod p) y := fun x y hxy => by
          rw [hcast_val x, hcast_val y, ZMod.natCast_eq_natCast_iff']; exact hxy
        have hp1 := hproj w.1 w'.1 hw1
        have hp2 := hproj w.2 w'.2 hw2
        simp only [validWModPair, Finset.mem_filter, Finset.mem_univ, true_and,
          isPrimModP, hp_dvd_iff, gMulModPair, map_sub, map_add, map_mul, hp1, hp2]
    have hsum_all := Finset.sum_congr rfl hper_r
    rw [Finset.sum_comm, ← Finset.mul_sum] at hsum_all
    have hshift_c : ∀ c : (ZMod (p ^ e))ˣ,
        (∑ r ∈ U, localS2Mod p e u₁ (gModNatToPair (p ^ e)
          (GaussianChen.gModMk q γ * (GaussianChen.gModMk q ((c.val.val : ℕ) : GaussianInt) * r)))) =
        ∑ r ∈ U, localS2Mod p e u₁ (gModNatToPair (p ^ e) (GaussianChen.gModMk q γ * r)) := by
      intro c
      have hc_cop : Nat.Coprime c.val.val (p ^ e) := by
        have h1 : IsUnit ((c.val.val : ℕ) : ZMod (p ^ e)) := by rw [ZMod.natCast_zmod_val]; exact c.isUnit
        exact (ZMod.isUnit_iff_coprime _ _).mp h1
      have hcG_u : IsUnit (GaussianChen.gModMk q ((c.val.val : ℕ) : GaussianInt)) := by
        rw [GaussianChen.isUnit_gModMk_iff]
        exact isCoprime_natCast_of_coprime_gnorm (by rw [GaussianChen.gnorm_natCast]; exact hc_cop.pow_left 2)
      rcases hcG_u with ⟨uc, huc⟩
      refine Finset.sum_bij (fun r _ => GaussianChen.gModMk q ((c.val.val : ℕ) : GaussianInt) * r) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (huc ▸ uc.isUnit).mul (Finset.mem_filter.mp hr).2⟩
      · intro r₁ _ r₂ _ h; rw [← huc] at h; exact uc.isUnit.mul_right_inj.mp h
      · intro r hr
        exact ⟨(uc⁻¹ : (GaussianChen.GMod q)ˣ) * r,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, uc⁻¹.isUnit.mul (Finset.mem_filter.mp hr).2⟩,
          by rw [← huc, ← mul_assoc, Units.mul_inv, one_mul]⟩
    rw [Finset.sum_congr rfl (fun c _ => hshift_c c), Finset.sum_const, nsmul_eq_mul] at hsum_all
    exact mul_left_cancel₀ hU_card_pos.ne' hsum_all
  · -- Case `¬ p ∣ N(γ)`: `gModMk q γ` is a UNIT in `GMod q`, so `r ↦ gModNatToPair (γ * r)` bijects `U` onto `P_unit`!
    have hγ_u : IsUnit (GaussianChen.gModMk q γ) := by
      rw [GaussianChen.isUnit_gModMk_iff]
      refine isCoprime_natCast_of_coprime_gnorm ?_
      have hnd : ¬ p ∣ GaussianChen.gnorm γ := fun h => hdiv (by
        have h1 := GaussianChen.gnorm_coe_int γ; rw [← h1]; exact Int.natCast_dvd_natCast.mpr h)
      exact (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right e
    rcases hγ_u with ⟨uγ, huγ⟩
    set P_unit := (Finset.univ : Finset (ZMod (p ^ e) × ZMod (p ^ e))).filter
      (fun u => ¬ p ∣ (u.1 * u.1 + u.2 * u.2).val)
    have hbij_to_P : ∀ (G : ZMod (p ^ e) × ZMod (p ^ e) → ℤ),
        (∑ r ∈ U, G (gModNatToPair (p ^ e) (GaussianChen.gModMk q γ * r))) =
        ∑ u₂ ∈ P_unit, G u₂ := by
      intro G
      refine Finset.sum_bij (fun r _ => gModNatToPair (p ^ e) (GaussianChen.gModMk q γ * r)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro r hr
        have hu : IsUnit (GaussianChen.gModMk q γ * r) := (huγ ▸ uγ.isUnit).mul (Finset.mem_filter.mp hr).2
        obtain ⟨z, hz⟩ := GaussianChen.gModMk_surjective q (GaussianChen.gModMk q γ * r)
        rw [← hz, gModNatToPair_gModMk]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hz_cop : Nat.Coprime (GaussianChen.gnorm z) (p ^ e) :=
          coprime_gnorm_of_isCoprime_natCast (GaussianChen.isUnit_gModMk_iff.mp (hz ▸ hu))
        have hnd : ¬ p ∣ GaussianChen.gnorm z := fun h =>
          hp.not_dvd_one (hz_cop ▸ Nat.dvd_gcd h (dvd_pow_self p (by omega)))
        intro hd
        apply hnd
        have hp_pe : p ∣ p ^ e := dvd_pow_self p (by omega)
        have h0 : ((GaussianChen.gnorm z : ℕ) : ZMod p) = 0 := by
          have h1 : ((z.re : ZMod (p ^ e)) * (z.re : ZMod (p ^ e)) + (z.im : ZMod (p ^ e)) * (z.im : ZMod (p ^ e))) =
              ((GaussianChen.gnorm z : ℕ) : ZMod (p ^ e)) := by
            have hgn := GaussianChen.gnorm_eq_int z
            have := congrArg (fun k : ℤ => (k : ZMod (p ^ e))) hgn
            push_cast at this; rw [this]; ring
          rw [h1] at hd
          have h2 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
          have hcast := congrArg (ZMod.castHom hp_pe (ZMod p)) (ZMod.natCast_zmod_val ((GaussianChen.gnorm z : ℕ) : ZMod (p ^ e)))
          rw [map_natCast, h2] at hcast
          simpa [map_natCast] using hcast.symm
        exact (ZMod.natCast_eq_zero_iff _ p).mp h0
      · intro r₁ _ r₂ _ h
        have h1 := (gModNatToPair_bijective (p ^ e)).1 h
        rw [← huγ] at h1; exact uγ.isUnit.mul_right_inj.mp h1
      · intro u₂ hu₂
        obtain ⟨x, hx⟩ := (gModNatToPair_bijective (p ^ e)).2 u₂
        obtain ⟨z, rfl⟩ := GaussianChen.gModMk_surjective q x
        have hnd_u : ¬ p ∣ (u₂.1 * u₂.1 + u₂.2 * u₂.2).val := (Finset.mem_filter.mp hu₂).2
        have hx_u : IsUnit (GaussianChen.gModMk q z) := by
          rw [GaussianChen.isUnit_gModMk_iff]
          refine isCoprime_natCast_of_coprime_gnorm ?_
          refine (hp.coprime_iff_not_dvd.mpr ?_).symm.pow_right e
          intro hd
          apply hnd_u
          rw [← hx, gModNatToPair_gModMk]
          have h1 : ((z.re : ZMod (p ^ e)) * (z.re : ZMod (p ^ e)) + (z.im : ZMod (p ^ e)) * (z.im : ZMod (p ^ e))) =
              ((GaussianChen.gnorm z : ℕ) : ZMod (p ^ e)) := by
            have hgn := GaussianChen.gnorm_eq_int z
            have := congrArg (fun k : ℤ => (k : ZMod (p ^ e))) hgn
            push_cast at this; rw [this]; ring
          rw [h1]
          have hval : ((GaussianChen.gnorm z : ℕ) : ZMod (p ^ e)).val = GaussianChen.gnorm z % p ^ e :=
            ZMod.val_natCast (n := p ^ e) (GaussianChen.gnorm z)
          rw [hval, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega)),
              ← Nat.dvd_iff_mod_eq_zero]
          exact hd
        refine ⟨(uγ⁻¹ : (GaussianChen.GMod q)ˣ) * GaussianChen.gModMk q z,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, uγ⁻¹.isUnit.mul hx_u⟩, ?_⟩
        rw [← huγ, ← mul_assoc, Units.mul_inv, one_mul, hx]
    rw [hbij_to_P (localS2Mod p e u₁), hbij_to_P (localS0Mod p e u₁)]
    refine sum_localS2Mod_eq_sum_localS0Mod_orbit hp hodd he u₁ hu₁ P_unit ?_ ?_ ?_
    · intro u hu
      have hnd := (Finset.mem_filter.mp hu).2
      rintro ⟨h1, h2⟩; apply hnd
      have hp_pe : p ∣ p ^ e := dvd_pow_self p (by omega)
      have h0 : ∀ x : ZMod (p ^ e), p ∣ x.val → ZMod.castHom hp_pe (ZMod p) x = 0 := fun x hx => by
        rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]; exact hx
      have hsum0 : ZMod.castHom hp_pe (ZMod p) (u.1 * u.1 + u.2 * u.2) = 0 := by
        rw [map_add, map_mul, map_mul, h0 u.1 h1, h0 u.2 h2]; ring
      rw [← ZMod.natCast_zmod_val (u.1 * u.1 + u.2 * u.2), map_natCast, ZMod.natCast_eq_zero_iff] at hsum0
      exact hsum0
    · intro t u hu
      have hnd := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hd; apply hnd
      have hp_pe : p ∣ p ^ e := dvd_pow_self p (by omega)
      have h0 : ZMod.castHom hp_pe (ZMod p)
          (((t : ZMod (p ^ e)) * u.1) * ((t : ZMod (p ^ e)) * u.1) +
           ((t : ZMod (p ^ e)) * u.2) * ((t : ZMod (p ^ e)) * u.2)) = 0 := by
        rw [← ZMod.natCast_zmod_val (((t : ZMod (p ^ e)) * u.1) * ((t : ZMod (p ^ e)) * u.1) +
            ((t : ZMod (p ^ e)) * u.2) * ((t : ZMod (p ^ e)) * u.2)), map_natCast, ZMod.natCast_eq_zero_iff]
        exact hd
      have hfac : ((t : ZMod (p ^ e)) * u.1) * ((t : ZMod (p ^ e)) * u.1) +
          ((t : ZMod (p ^ e)) * u.2) * ((t : ZMod (p ^ e)) * u.2) =
          ((t : ZMod (p ^ e)) * (t : ZMod (p ^ e))) * (u.1 * u.1 + u.2 * u.2) := by ring
      rw [hfac, map_mul, map_mul] at h0
      have htu : IsUnit (ZMod.castHom hp_pe (ZMod p) (t : ZMod (p ^ e))) := t.isUnit.map _
      have h0' : ZMod.castHom hp_pe (ZMod p) (u.1 * u.1 + u.2 * u.2) = 0 :=
        (htu.mul htu).mul_right_eq_zero.mp h0
      rw [← ZMod.natCast_zmod_val (u.1 * u.1 + u.2 * u.2), map_natCast, ZMod.natCast_eq_zero_iff] at h0'
      exact h0'
    · intro u u' h1 h2
      have hp_pe : p ∣ p ^ e := dvd_pow_self p (by omega)
      have hproj_eq : ∀ x y : ZMod (p ^ e), x.val % p = y.val % p →
          ZMod.castHom hp_pe (ZMod p) x = ZMod.castHom hp_pe (ZMod p) y := fun x y hxy => by
        rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, map_natCast, map_natCast]
        exact (ZMod.natCast_eq_natCast_iff' _ _ p).mpr hxy
      have hp1 := hproj_eq u.1 u'.1 h1
      have hp2 := hproj_eq u.2 u'.2 h2
      have hiff : ∀ v : ZMod (p ^ e) × ZMod (p ^ e),
          p ∣ (v.1 * v.1 + v.2 * v.2).val ↔ ZMod.castHom hp_pe (ZMod p) (v.1 * v.1 + v.2 * v.2) = 0 := fun v => by
        rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom hp_pe (ZMod p)), ZMod.natCast_zmod_val]
      simp only [P_unit, Finset.mem_filter, Finset.mem_univ, true_and, hiff, map_add, map_mul, hp1, hp2]

/-! ### Section 5: Universal Off-`superGoodOffPos` `τ(|Δ|)^2` Re-Insertion Bound -/

private lemma sum_union_le_add_sh {ι : Type*} [DecidableEq ι] (s₁ s₂ : Finset ι) (f : ι → ℝ)
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s₁ ∪ s₂, f x ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma sum_biUnion_le_sum_sum_sh {α ι : Type*} [DecidableEq ι]
    (S : Finset α) (t : α → Finset ι) (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ S.biUnion t, f x ≤ ∑ a ∈ S, ∑ x ∈ t a, f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_add_sh _ _ f hf).trans (add_le_add le_rfl ih)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
/-- **Universal Off-`superGoodOffPos` Tail Bound**:
for any weight `W : GaussianInt × GaussianInt → ℝ` vanishing at `gCross = 0` and satisfying
`|W zz| ≤ 2 * τ(|gCross zz|)^2` whenever `gCross zz ≠ 0`, the total contribution of
`(gBoxAll ×ˢ gBoxAll) \ superGoodOffPos` is at most `(1 / 128) * Budget`! -/
theorem sum_off_superGood_tau_sq_le :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
      ∃ X₀ : ℝ, 16 ≤ X₀ ∧
        ∀ x : ℝ, X₀ ≤ x →
          ∀ (D₀ D₁ M₀ M₁ k : ℕ) (α : ℕ → ℝ) (W : GaussianInt × GaussianInt → ℝ),
            ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
            D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
            1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
            D₁ * M₁ ≤ ⌊x⌋₊ →
            x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ) →
            k ≤ twoAdicCutoffK x →
            (∀ d, |α d| ≤ 1) →
            (∀ zz, gCross zz.1 zz.2 = 0 → W zz = 0) →
            (∀ zz, gCross zz.1 zz.2 ≠ 0 →
              |W zz| ≤ 2 * (Real.log x) ^ 2 * ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2) →
            ∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁) \ superGoodOffPos x δ D₀ D₁,
              |α zz.1.norm.toNat * α zz.2.norm.toNat *
                archMain k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 * W zz| ≤
              (1 / 128 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) := by
  intro δ hδ0 hδ40
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      16 ≤ x ∧
      (10 ^ 6 : ℝ) ≤ Real.log x ∧
      2 ≤ ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ∧
      (1 / 2 : ℝ) * x ^ ((1 : ℝ) / 4 + δ) ≤ (⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ : ℝ) ∧
      2 * (Real.log x) ^ 100 ≤ x ^ (δ / 2) ∧
      10 ^ 14 * (Real.log x) ^ 60 ≤ x ^ (δ / 2) ∧
      Real.log (4 * x) + 1 ≤ 2 * Real.log x := by
    have hlog := Real.tendsto_log_atTop
    have h1 : ∀ᶠ x : ℝ in Filter.atTop, 16 ≤ x := Filter.eventually_ge_atTop 16
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, (10 ^ 6 : ℝ) ≤ Real.log x :=
      hlog.eventually (Filter.eventually_ge_atTop (10 ^ 6))
    have h3 : ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ := by
      filter_upwards [(tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 / 4 + δ)).eventually
        (Filter.eventually_ge_atTop 4)] with x hx
      exact Nat.le_floor (by linarith)
    have h4 : ∀ᶠ x : ℝ in Filter.atTop,
        (1 / 2 : ℝ) * x ^ ((1 : ℝ) / 4 + δ) ≤ (⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ : ℝ) := by
      filter_upwards [(tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 / 4 + δ)).eventually
        (Filter.eventually_ge_atTop 4)] with x hx
      linarith [Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 4 + δ))]
    have h5 : ∀ᶠ x : ℝ in Filter.atTop, 2 * (Real.log x) ^ 100 ≤ x ^ (δ / 2) := by
      have ho := isLittleO_log_rpow_rpow_atTop (100 : ℝ) (by positivity : (0 : ℝ) < δ / 2)
      filter_upwards [Filter.eventually_ge_atTop 16, ho.bound (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx hbd
      have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
          Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
          show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hbd
      linarith
    have h6 : ∀ᶠ x : ℝ in Filter.atTop, 10 ^ 14 * (Real.log x) ^ 60 ≤ x ^ (δ / 2) := by
      have ho := isLittleO_log_rpow_rpow_atTop (60 : ℝ) (by positivity : (0 : ℝ) < δ / 2)
      filter_upwards [Filter.eventually_ge_atTop 16, ho.bound (show (0 : ℝ) < 1 / 10 ^ 14 by norm_num)] with x hx hbd
      have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
          Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
          show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hbd
      linarith
    have h7 : ∀ᶠ x : ℝ in Filter.atTop, Real.log (4 * x) + 1 ≤ 2 * Real.log x := by
      filter_upwards [Filter.eventually_ge_atTop 16, hlog.eventually (Filter.eventually_ge_atTop 10)] with x hx hl
      rw [Real.log_mul (by norm_num) (by linarith)]
      have hlog4 : Real.log 4 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      linarith
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with x a1 a2 a3 a4 a5 a6 a7
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  obtain ⟨X₀, hX₀⟩ := hev.exists_forall_of_atTop
  refine ⟨max 16 X₀, le_max_left _ _, fun x hx D₀ D₁ M₀ M₁ k α W hD₀_lo hD₀₁ hD₁₂ hD₁_hi
      hM₀_ge1 hM₀₁ hM₁₂ hDM_hi hDM_lo hk hα hW0 hW_bd => ?_⟩
  obtain ⟨hx16, hlog_ge, hfl_ge2, hfl_lo, hL100_x, h1012_x, hlog4x⟩ := hX₀ x ((le_max_right 16 X₀).trans hx)
  set L : ℝ := Real.log x
  set δ_ang : ℝ := 1 / L ^ 44
  set P₀ : ℕ := P0Clean x
  set r : ℕ := rBonf x
  set T_τ : ℕ := ⌊L ^ 40⌋₊
  set Δ_min : ℕ := ⌊x ^ ((1 : ℝ) / 4 - δ / 2)⌋₊
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < L := by linarith
  have hD₀_ge2 : 2 ≤ D₀ := le_trans hfl_ge2 hD₀_lo
  have hD₀_ge1 : 1 ≤ D₀ := by omega
  have hD₁_ge1 : 1 ≤ D₁ := by omega
  have hD₁_le_x : (D₁ : ℝ) ≤ x := by
    have h1 : D₁ ≤ ⌊x⌋₊ := le_trans (Nat.le_mul_of_pos_right D₁ hM₀_ge1) (le_trans (Nat.mul_le_mul_left D₁ hM₀₁) hDM_hi)
    exact (by exact_mod_cast h1 : (D₁ : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx_pos.le)
  have hδ_pos : 0 < δ_ang := by positivity
  have hδ_le_half : δ_ang ≤ 1 / 2 := by
    dsimp only [δ_ang]
    have hL44 : (2 : ℝ) ≤ L ^ 44 := by
      have : (2 : ℝ) ≤ L := by linarith
      calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
        _ ≤ 2 ^ 44 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ L ^ 44 := pow_le_pow_left₀ (by norm_num) this 44
    rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  -- Universal `archMain` upper bound `≤ 200 * (√x / D₁) * L` on ALL of `gBoxAll ×ˢ gBoxAll`!
  have harch_bd : ∀ zz ∈ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁,
      archMain k δ_ang M₀ M₁ zz.1 zz.2 ≤ 200 * (Real.sqrt x / (D₁ : ℝ)) * L := by
    intro zz hzz
    rcases Finset.mem_product.mp hzz with ⟨hz1, hz2⟩
    rcases mem_gBoxAll_iff.mp hz1 with ⟨_, hz1_odd, h1lo, _⟩
    rcases mem_gBoxAll_iff.mp hz2 with ⟨_, hz2_odd, h2lo, _⟩
    have hle1 := archMain_le (k := k) (M₀ := M₀) (M₁ := M₁) hδ_pos hδ_le_half hD₀_ge1 hz1 hz2
    have hlog_ang : Real.log (2 / δ_ang) ≤ 50 * L := by
      dsimp only [δ_ang]
      rw [div_div_eq_mul_div, div_one, Real.log_mul two_ne_zero (pow_ne_zero 44 hlog_pos.ne'), Real.log_pow]
      have hll : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith only [hlog_pos])
      have hlog2 : Real.log 2 ≤ 2 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
      push_cast; linarith only [hll, hlog2, hlog_ge]
    have hratio : Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt (D₀ : ℝ) ≤ 2 * (Real.sqrt x / (D₁ : ℝ)) := by
      have hM1D1 : (M₁ : ℝ) * (D₁ : ℝ) ≤ x := by
        have h1 : ((D₁ * M₁ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hDM_hi
        have h2 := h1.trans (Nat.floor_le hx_pos.le)
        push_cast at h2; linarith
      have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁_ge1
      have hD0_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀_ge1
      have hM1_le : (M₁ : ℝ) ≤ x / (D₁ : ℝ) := (le_div_iff₀ hD1_pos).mpr hM1D1
      have hsqM : Real.sqrt (2 * (M₁ : ℝ)) ≤ Real.sqrt 2 * Real.sqrt x / Real.sqrt (D₁ : ℝ) := by
        calc Real.sqrt (2 * (M₁ : ℝ))
            ≤ Real.sqrt (2 * (x / (D₁ : ℝ))) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hM1_le zero_le_two)
          _ = Real.sqrt 2 * Real.sqrt x / Real.sqrt (D₁ : ℝ) := by
              rw [Real.sqrt_mul zero_le_two, Real.sqrt_div hx_pos.le, mul_div_assoc]
      calc Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt (D₀ : ℝ)
          ≤ (Real.sqrt 2 * Real.sqrt x / Real.sqrt (D₁ : ℝ)) / Real.sqrt (D₀ : ℝ) :=
            div_le_div_of_nonneg_right hsqM (Real.sqrt_nonneg _)
        _ ≤ 2 * (Real.sqrt x / (D₁ : ℝ)) := by
            rw [div_div, mul_div_assoc', div_le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr hD1_pos) (Real.sqrt_pos.mpr hD0_pos)) hD1_pos]
            have hD12R : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁₂
            have hsqD1 : (D₁ : ℝ) = Real.sqrt (D₁ : ℝ) * Real.sqrt (D₁ : ℝ) := (Real.mul_self_sqrt hD1_pos.le).symm
            have hD1_le_sq : Real.sqrt 2 * Real.sqrt (D₁ : ℝ) ≤ 2 * Real.sqrt (D₀ : ℝ) := by
              rw [← Real.sqrt_mul zero_le_two, show (2 : ℝ) * Real.sqrt (D₀ : ℝ) = Real.sqrt (4 * (D₀ : ℝ)) by
                rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]]
              exact Real.sqrt_le_sqrt (by linarith)
            calc Real.sqrt 2 * Real.sqrt x * (D₁ : ℝ)
                = Real.sqrt 2 * Real.sqrt x * (Real.sqrt (D₁ : ℝ) * Real.sqrt (D₁ : ℝ)) := by rw [← hsqD1]
              _ = (Real.sqrt 2 * Real.sqrt (D₁ : ℝ)) * Real.sqrt (D₁ : ℝ) * Real.sqrt x := by ring
              _ ≤ (2 * Real.sqrt (D₀ : ℝ)) * Real.sqrt (D₁ : ℝ) * Real.sqrt x := by gcongr
              _ = 2 * Real.sqrt x * (Real.sqrt (D₁ : ℝ) * Real.sqrt (D₀ : ℝ)) := by ring
    calc archMain k δ_ang M₀ M₁ zz.1 zz.2
        ≤ (Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt (D₀ : ℝ)) * Real.log (2 / δ_ang) := by
          linarith [show Real.sqrt (2 * (M₁ : ℝ)) * Real.log (2 / δ_ang) / Real.sqrt (D₀ : ℝ) =
            (Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt (D₀ : ℝ)) * Real.log (2 / δ_ang) by ring]
      _ ≤ (2 * (Real.sqrt x / (D₁ : ℝ))) * (50 * L) :=
          mul_le_mul hratio hlog_ang (Real.log_nonneg (by rw [le_div_iff₀ hδ_pos]; linarith)) (by positivity)
      _ = 100 * (Real.sqrt x / (D₁ : ℝ)) * L := by ring
      _ ≤ 200 * (Real.sqrt x / (D₁ : ℝ)) * L := by
          have hnn : (0 : ℝ) ≤ (Real.sqrt x / (D₁ : ℝ)) * L := by positivity
          linarith only [hnn]
  -- Decompose `(gBoxAll ×ˢ gBoxAll) \ superGoodOffPos` into 5 sets (plus zero-value sets `gCross = 0` and `dot ≤ 0`)!
  set All := gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁
  set Good := superGoodOffPos x δ D₀ D₁
  set OffPos := All.filter (fun zz => (Δ_min : ℤ) < |gCross zz.1 zz.2| ∧ 0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im)
  set B_small := All.filter (fun zz => gCross zz.1 zz.2 ≠ 0 ∧ (gCross zz.1 zz.2).natAbs ≤ Δ_min)
  set B_tau := All.filter (fun zz => gCross zz.1 zz.2 ≠ 0 ∧ T_τ < (gCross zz.1 zz.2).natAbs.divisors.card)
  set B_sq := All.filter (fun zz => gCross zz.1 zz.2 ≠ 0 ∧ ∃ s : ℕ, P₀ < s ∧ ((s ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2)
  set B_re := All.filter (fun zz => gCross zz.1 zz.2 ≠ 0 ∧ ∃ m : ℕ, P₀ < m ∧ (m : ℤ) ∣ zz.1.re ∧ (m : ℤ) ∣ zz.2.re)
  set B_om := OffPos.filter (fun zz => (gCross zz.1 zz.2).natAbs.divisors.card ≤ T_τ ∧
    (r < zz.1.norm.toNat.primeFactors.card ∨ r < zz.2.norm.toNat.primeFactors.card))
  set Active := (All \ Good).filter (fun zz => gCross zz.1 zz.2 ≠ 0 ∧ 0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im)
  have hdrop_zero : ∑ zz ∈ All \ Good,
        |α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k δ_ang M₀ M₁ zz.1 zz.2 * W zz| =
      ∑ zz ∈ Active,
        |α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k δ_ang M₀ M₁ zz.1 zz.2 * W zz| := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun zz hzz hnot => ?_
    have hneg : gCross zz.1 zz.2 = 0 ∨ zz.1.re * zz.2.re + zz.1.im * zz.2.im ≤ 0 := by
      by_contra h; push Not at h
      exact hnot (Finset.mem_filter.mpr ⟨hzz, h.1, h.2⟩)
    rcases hneg with h0 | hdot
    · rw [hW0 zz h0, mul_zero, abs_zero]
    · rcases Finset.mem_product.mp (Finset.mem_sdiff.mp hzz).1 with ⟨hz1, hz2⟩
      have hz1_ne : zz.1 ≠ 0 := fun h0 => by
        have hodd := (mem_gBoxAll_iff.mp hz1).2.1; rw [h0] at hodd; simp [Zsqrtd.norm] at hodd
      have hz2_ne : zz.2 ≠ 0 := fun h0 => by
        have hodd := (mem_gBoxAll_iff.mp hz2).2.1; rw [h0] at hodd; simp [Zsqrtd.norm] at hodd
      have hp0 : polarDispKernel δ_ang zz.1 zz.2 = 0 :=
        polarDispKernel_eq_zero_of_dot_nonpos hδ_pos (hδ_le_half.trans (by norm_num)) hz1_ne hz2_ne hdot
      unfold archMain; rw [hp0, mul_zero, mul_zero, zero_mul, abs_zero]
  have hsub_u : Active ⊆ B_small ∪ B_tau ∪ B_sq ∪ B_re ∪ B_om := by
    intro zz hzz
    rcases Finset.mem_filter.mp hzz with ⟨hsd, hne, hdot⟩
    rcases Finset.mem_sdiff.mp hsd with ⟨hAll, hnotGood⟩
    by_cases hsm : (gCross zz.1 zz.2).natAbs ≤ Δ_min
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hAll, hne, hsm⟩))))
    · have hgt_abs : (Δ_min : ℤ) < |gCross zz.1 zz.2| := by
        rw [← Int.natCast_natAbs]; exact_mod_cast (Nat.lt_of_not_ge hsm)
      have hOff : zz ∈ OffPos := Finset.mem_filter.mpr ⟨hAll, hgt_abs, hdot⟩
      by_cases hτ : T_τ < (gCross zz.1 zz.2).natAbs.divisors.card
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hAll, hne, hτ⟩))))
      · by_cases hsq : ∃ s : ℕ, P₀ < s ∧ ((s ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hAll, hne, hsq⟩)))
        · by_cases hre : ∃ m : ℕ, P₀ < m ∧ (m : ℤ) ∣ zz.1.re ∧ (m : ℤ) ∣ zz.2.re
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hAll, hne, hre⟩))
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hOff, Nat.le_of_not_lt hτ, ?_⟩)
            by_contra hom; push Not at hom
            apply hnotGood
            unfold Good superGoodOffPos
            refine Finset.mem_filter.mpr ⟨hOff, Nat.le_of_not_lt hτ, ?_, ?_, hom.1, hom.2⟩
            · intro s hs hd; exact hsq ⟨s, hs, hd⟩
            · intro m hm hd; exact hre ⟨m, hm, hd.1, hd.2⟩
  -- Pointwise upper bound on each of the 5 sets: `≤ 400 * (√x / D₁) * L ^ 3 * (τ(|Δ|)^2 + 1)`!
  have hpt : ∀ zz ∈ All, gCross zz.1 zz.2 ≠ 0 →
      |α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k δ_ang M₀ M₁ zz.1 zz.2 * W zz| ≤
      (400 * (Real.sqrt x / (D₁ : ℝ)) * L ^ 3) * (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) := by
    intro zz hzz hne
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (archMain_nonneg k δ_ang M₀ M₁ zz.1 zz.2)]
    have ha12 : |α zz.1.norm.toNat| * |α zz.2.norm.toNat| ≤ 1 := by
      have := mul_le_mul (hα zz.1.norm.toNat) (hα zz.2.norm.toNat) (abs_nonneg _) zero_le_one; linarith
    have h12 := mul_le_mul ha12 (harch_bd zz hzz) (archMain_nonneg _ _ _ _ _ _) zero_le_one
    rw [one_mul] at h12
    have hW2 : |W zz| ≤ 2 * L ^ 2 * (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) := by
      have hnn : (0 : ℝ) ≤ 2 * L ^ 2 := by positivity
      linarith only [hW_bd zz hne, hnn]
    exact (mul_le_mul h12 hW2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hlog4D_le : Real.log (4 * (D₁ : ℝ)) + 1 ≤ 2 * L := by
    have h1 : Real.log (4 * (D₁ : ℝ)) ≤ Real.log (4 * x) := Real.log_le_log (by positivity) (by linarith)
    linarith
  have hlogD_le : Real.log (D₁ : ℝ) + 1 ≤ 2 * L := by
    have h1 : Real.log (D₁ : ℝ) ≤ Real.log (4 * (D₁ : ℝ)) := Real.log_le_log (by positivity) (by linarith)
    linarith
  have hP0_lo : (1 / 2 : ℝ) * L ^ 100 ≤ (P₀ : ℝ) := by
    have hL100 : (2 : ℝ) ≤ L ^ 100 := by
      calc (2 : ℝ) ≤ 2 ^ 100 := by norm_num
        _ ≤ L ^ 100 := pow_le_pow_left₀ (by norm_num) (by linarith) 100
    have hgt : L ^ 100 - 1 < (P₀ : ℝ) := by
      have h1 := Nat.sub_one_lt_floor ((Real.log x ^ 10) ^ 10)
      have h2 : (Real.log x ^ 10) ^ 10 = L ^ 100 := by dsimp only [L]; rw [← pow_mul]
      change L ^ 100 - 1 < (⌊(Real.log x ^ 10) ^ 10⌋₊ : ℝ)
      linarith only [h1, h2]
    linarith only [hL100, hgt]
  have hP0_ge1 : 1 ≤ P₀ := by
    have : (1 : ℝ) ≤ (P₀ : ℝ) := by
      have : (2 : ℝ) ≤ L ^ 100 := by
        calc (2 : ℝ) ≤ 2 ^ 100 := by norm_num
          _ ≤ L ^ 100 := pow_le_pow_left₀ (by norm_num) (by linarith) 100
      linarith
    exact_mod_cast this
  have hTτ_lo : (1 / 2 : ℝ) * L ^ 40 ≤ (T_τ : ℝ) := by
    have hL40 : (2 : ℝ) ≤ L ^ 40 := by
      calc (2 : ℝ) ≤ 2 ^ 40 := by norm_num
        _ ≤ L ^ 40 := pow_le_pow_left₀ (by norm_num) (by linarith) 40
    linarith [Nat.sub_one_lt_floor (L ^ 40)]
  have hTτ_ge1 : 1 ≤ T_τ := by
    have : (1 : ℝ) ≤ (T_τ : ℝ) := by
      have : (2 : ℝ) ≤ L ^ 40 := by
        calc (2 : ℝ) ≤ 2 ^ 40 := by norm_num
          _ ≤ L ^ 40 := pow_le_pow_left₀ (by norm_num) (by linarith) 40
      linarith
    exact_mod_cast this
  -- Bound each of the 5 sums of `τ(|Δ|)^2 + 1` by `(D₁ : ℝ)^2 / (10^9 * L^45)`!
  have hS_small : ∑ zz ∈ B_small, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) ≤
      (D₁ : ℝ) ^ 2 / (10 ^ 9 * L ^ 45) := by
    by_cases hΔ0 : Δ_min = 0
    · have hemp : B_small = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro zz hzz
        rcases Finset.mem_filter.mp hzz with ⟨_, hne, hle⟩
        have := Int.natAbs_pos.mpr hne; omega
      rw [hemp, Finset.sum_empty]; positivity
    · have hΔ1 : 1 ≤ Δ_min := by omega
      -- Group `B_small` by `n = (gCross zz.1 zz.2).natAbs ∈ Icc 1 Δ_min`!
      have hfib : B_small ⊆ (Finset.Icc 1 Δ_min).biUnion (fun n =>
          All.filter (fun zz => gCross zz.1 zz.2 = (n : ℤ)) ∪
          All.filter (fun zz => gCross zz.1 zz.2 = -(n : ℤ))) := by
        intro zz hzz
        rcases Finset.mem_filter.mp hzz with ⟨hAll, hne, hle⟩
        have hpos := Int.natAbs_pos.mpr hne
        refine Finset.mem_biUnion.mpr ⟨(gCross zz.1 zz.2).natAbs, Finset.mem_Icc.mpr ⟨hpos, hle⟩, ?_⟩
        rcases Int.natAbs_eq (gCross zz.1 zz.2) with hp | hn
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hAll, hp⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hAll, by omega⟩)
      have hsum_le : ∑ zz ∈ B_small, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) ≤
          (180 * (D₁ : ℝ)) * ∑ n ∈ Finset.Icc 1 Δ_min, ((n.divisors.card : ℝ) ^ 2 + 1) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hfib (fun _ _ _ => by positivity)).trans ?_
        have hbi : ∑ zz ∈ (Finset.Icc 1 Δ_min).biUnion (fun n =>
              All.filter (fun zz => gCross zz.1 zz.2 = (n : ℤ)) ∪
              All.filter (fun zz => gCross zz.1 zz.2 = -(n : ℤ))),
            (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) ≤
            ∑ n ∈ Finset.Icc 1 Δ_min,
              ∑ zz ∈ All.filter (fun zz => gCross zz.1 zz.2 = (n : ℤ)) ∪
                     All.filter (fun zz => gCross zz.1 zz.2 = -(n : ℤ)),
                (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) :=
          sum_biUnion_le_sum_sum_sh (Finset.Icc 1 Δ_min) _ _ (fun _ => by positivity)
        refine hbi.trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        have hconst : ∀ zz ∈ All.filter (fun zz => gCross zz.1 zz.2 = (n : ℤ)) ∪
              All.filter (fun zz => gCross zz.1 zz.2 = -(n : ℤ)),
            (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) = (n.divisors.card : ℝ) ^ 2 + 1 := by
          intro zz hzz
          rcases Finset.mem_union.mp hzz with h1 | h2
          · rw [(Finset.mem_filter.mp h1).2, Int.natAbs_natCast]
          · rw [(Finset.mem_filter.mp h2).2, Int.natAbs_neg, Int.natAbs_natCast]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hcard1 := card_gCross_eq_le hD₀_ge1 hD₀₁ hD₁₂ (n : ℤ)
        have hcard2 := card_gCross_eq_le hD₀_ge1 hD₀₁ hD₁₂ (-(n : ℤ))
        have hcu : ((All.filter (fun zz => gCross zz.1 zz.2 = (n : ℤ)) ∪
            All.filter (fun zz => gCross zz.1 zz.2 = -(n : ℤ))).card : ℝ) ≤ 180 * (D₁ : ℝ) := by
          have hN := Finset.card_union_le (All.filter (fun zz => gCross zz.1 zz.2 = (n : ℤ)))
            (All.filter (fun zz => gCross zz.1 zz.2 = -(n : ℤ)))
          have hR : (((All.filter (fun zz => gCross zz.1 zz.2 = (n : ℤ)) ∪
              All.filter (fun zz => gCross zz.1 zz.2 = -(n : ℤ))).card : ℕ) : ℝ) ≤
              ((All.filter (fun zz => gCross zz.1 zz.2 = (n : ℤ))).card : ℝ) +
              ((All.filter (fun zz => gCross zz.1 zz.2 = -(n : ℤ))).card : ℝ) := by exact_mod_cast hN
          linarith only [hR, hcard1, hcard2]
        exact mul_le_mul_of_nonneg_right hcu (by positivity)
      have hdiv2 := sum_divisors_pow_le 2 hΔ1
      have hΔ_le_x : (Δ_min : ℝ) ≤ x ^ ((1 : ℝ) / 4 - δ / 2) := Nat.floor_le (by positivity)
      have hlogΔ : Real.log (Δ_min : ℝ) + 1 ≤ 2 * L := by
        have h1 : (Δ_min : ℝ) ≤ x := hΔ_le_x.trans (by
          calc x ^ ((1 : ℝ) / 4 - δ / 2) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            _ = x := Real.rpow_one x)
        have h2 : Real.log (Δ_min : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast hΔ1) h1
        linarith
      have hsum_n : ∑ n ∈ Finset.Icc 1 Δ_min, ((n.divisors.card : ℝ) ^ 2 + 1) ≤
          2 * x ^ ((1 : ℝ) / 4 - δ / 2) * (2 * L) ^ 4 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
        have h4 : (Real.log (Δ_min : ℝ) + 1) ^ (2 ^ 2) ≤ (2 * L) ^ 4 := by
          have hnn : 0 ≤ Real.log (Δ_min : ℝ) + 1 := add_nonneg (Real.log_nonneg (by exact_mod_cast hΔ1)) zero_le_one
          simpa [show (2 : ℕ) ^ 2 = 4 by norm_num] using pow_le_pow_left₀ hnn hlogΔ 4
        have h1 : ∑ n ∈ Finset.Icc 1 Δ_min, (n.divisors.card : ℝ) ^ 2 ≤ x ^ ((1 : ℝ) / 4 - δ / 2) * (2 * L) ^ 4 :=
          hdiv2.trans (mul_le_mul hΔ_le_x h4 (by positivity) (by positivity))
        have h2 : (Δ_min : ℝ) ≤ x ^ ((1 : ℝ) / 4 - δ / 2) * (2 * L) ^ 4 := by
          have h2L4 : (1 : ℝ) ≤ (2 * L) ^ 4 := one_le_pow₀ (by linarith)
          calc (Δ_min : ℝ) ≤ x ^ ((1 : ℝ) / 4 - δ / 2) := hΔ_le_x
            _ = x ^ ((1 : ℝ) / 4 - δ / 2) * 1 := (mul_one _).symm
            _ ≤ x ^ ((1 : ℝ) / 4 - δ / 2) * (2 * L) ^ 4 := mul_le_mul_of_nonneg_left h2L4 (by positivity)
        linarith
      have hD1_ge : (1 / 2 : ℝ) * x ^ ((1 : ℝ) / 4 + δ) ≤ (D₁ : ℝ) :=
        hfl_lo.trans (by exact_mod_cast le_trans hD₀_lo hD₀₁)
      have hpow_le : x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 2) ≤ x ^ ((1 : ℝ) / 4 + δ) := by
        rw [← Real.rpow_add hx_pos]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hcoef : 720 * (2 * L) ^ 4 * (10 ^ 9 * L ^ 45) ≤ x ^ (δ / 2) := by
        have h1 : 720 * (2 * L) ^ 4 * (10 ^ 9 * L ^ 45) = (720 * 16 * 10 ^ 9) * L ^ 49 := by ring
        rw [h1]
        have h2 : L ^ 49 ≤ L ^ 60 := pow_le_pow_right₀ (by linarith only [hlog_ge]) (by omega)
        have h3 : (720 * 16 * 10 ^ 9 : ℝ) ≤ 10 ^ 14 := by norm_num
        calc (720 * 16 * 10 ^ 9 : ℝ) * L ^ 49 ≤ 10 ^ 14 * L ^ 60 := mul_le_mul h3 h2 (by positivity) (by positivity)
          _ ≤ x ^ (δ / 2) := h1012_x
      calc ∑ zz ∈ B_small, _
          ≤ (180 * (D₁ : ℝ)) * (2 * x ^ ((1 : ℝ) / 4 - δ / 2) * (2 * L) ^ 4) :=
            hsum_le.trans (mul_le_mul_of_nonneg_left hsum_n (by positivity))
        _ = (D₁ : ℝ) * (360 * (2 * L) ^ 4 * x ^ ((1 : ℝ) / 4 - δ / 2)) := by ring
        _ ≤ (D₁ : ℝ) * ((D₁ : ℝ) / (10 ^ 9 * L ^ 45)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            rw [le_div_iff₀ (by positivity)]
            calc 360 * (2 * L) ^ 4 * x ^ ((1 : ℝ) / 4 - δ / 2) * (10 ^ 9 * L ^ 45)
                = (1 / 2 : ℝ) * (720 * (2 * L) ^ 4 * (10 ^ 9 * L ^ 45)) * x ^ ((1 : ℝ) / 4 - δ / 2) := by ring
              _ ≤ (1 / 2 : ℝ) * x ^ (δ / 2) * x ^ ((1 : ℝ) / 4 - δ / 2) := by gcongr
              _ = (1 / 2 : ℝ) * (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 2)) := by ring
              _ ≤ (1 / 2 : ℝ) * x ^ ((1 : ℝ) / 4 + δ) := by gcongr
              _ ≤ (D₁ : ℝ) := hD1_ge
        _ = (D₁ : ℝ) ^ 2 / (10 ^ 9 * L ^ 45) := by ring
  have hS_tau : ∑ zz ∈ B_tau, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) ≤
      (D₁ : ℝ) ^ 2 / (10 ^ 9 * L ^ 45) := by
    have h1 := sum_largeTau_divisors_sq_le hD₀_ge1 hD₀₁ hD₁₂ hTτ_ge1
    have hT2 : (1 / 4 : ℝ) * L ^ 80 ≤ (T_τ : ℝ) ^ 2 := by
      calc (1 / 4 : ℝ) * L ^ 80 = ((1 / 2 : ℝ) * L ^ 40) ^ 2 := by rw [mul_pow, ← pow_mul]; norm_num
        _ ≤ (T_τ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hTτ_lo 2
    have hlog16 : (Real.log (D₁ : ℝ) + 1) ^ 16 ≤ (2 * L) ^ 16 :=
      pow_le_pow_left₀ (add_nonneg (Real.log_nonneg (by exact_mod_cast hD₁_ge1)) zero_le_one) hlogD_le 16
    have hfrac : 576 * (2 * L) ^ 16 / ((1 / 4 : ℝ) * L ^ 80) ≤ 1 / (10 ^ 9 * L ^ 45) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hrew : 576 * (2 * L) ^ 16 * (10 ^ 9 * L ^ 45) = (576 * 2 ^ 16 * 10 ^ 9) * L ^ 61 := by
        rw [mul_pow, show 576 * (2 ^ 16 * L ^ 16) * (10 ^ 9 * L ^ 45) = (576 * 2 ^ 16 * 10 ^ 9) * (L ^ 16 * L ^ 45) by ring, ← pow_add]
      rw [hrew]
      have hc : (576 * 2 ^ 16 * 10 ^ 9 : ℝ) ≤ (1 / 4 : ℝ) * L ^ 3 := by
        have h3 : ((10 ^ 6 : ℝ)) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hlog_ge 3
        norm_num at h3 ⊢; linarith only [h3]
      have hp : L ^ 3 * L ^ 61 ≤ L ^ 80 := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [hlog_ge]) (by omega)
      calc (576 * 2 ^ 16 * 10 ^ 9 : ℝ) * L ^ 61 ≤ ((1 / 4 : ℝ) * L ^ 3) * L ^ 61 := by gcongr
        _ = (1 / 4 : ℝ) * (L ^ 3 * L ^ 61) := by ring
        _ ≤ (1 / 4 : ℝ) * L ^ 80 := by gcongr
    calc ∑ zz ∈ B_tau, _ ≤ 576 * (D₁ : ℝ) ^ 2 * (Real.log (D₁ : ℝ) + 1) ^ 16 / ((T_τ : ℝ) ^ 2) := h1
      _ ≤ 576 * (D₁ : ℝ) ^ 2 * (2 * L) ^ 16 / ((1 / 4 : ℝ) * L ^ 80) := by gcongr
      _ = (576 * (2 * L) ^ 16 / ((1 / 4 : ℝ) * L ^ 80)) * (D₁ : ℝ) ^ 2 := by ring
      _ ≤ (1 / (10 ^ 9 * L ^ 45)) * (D₁ : ℝ) ^ 2 := by gcongr
      _ = (D₁ : ℝ) ^ 2 / (10 ^ 9 * L ^ 45) := by ring
  have h4D1_ge1 : (1 : ℝ) ≤ 4 * (D₁ : ℝ) := by
    have hD1R : (1 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD₁_ge1
    linarith only [hD1R]
  have hS_sq : ∑ zz ∈ B_sq, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) ≤
      (D₁ : ℝ) ^ 2 / (10 ^ 9 * L ^ 45) := by
    have h1 := sum_badSq_divisors_sq_le hD₀_ge1 hD₀₁ hD₁₂ hP0_ge1
    have hlog20 : (Real.log (4 * (D₁ : ℝ)) + 1) ^ 20 ≤ (2 * L) ^ 20 :=
      pow_le_pow_left₀ (add_nonneg (Real.log_nonneg h4D1_ge1) zero_le_one) hlog4D_le 20
    have hfrac : 41472 * (2 * L) ^ 20 / ((1 / 2 : ℝ) * L ^ 100) ≤ 1 / (10 ^ 9 * L ^ 45) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hrew : 41472 * (2 * L) ^ 20 * (10 ^ 9 * L ^ 45) = (41472 * 2 ^ 20 * 10 ^ 9) * L ^ 65 := by
        rw [mul_pow, show 41472 * (2 ^ 20 * L ^ 20) * (10 ^ 9 * L ^ 45) = (41472 * 2 ^ 20 * 10 ^ 9) * (L ^ 20 * L ^ 45) by ring, ← pow_add]
      rw [hrew]
      have hc : (41472 * 2 ^ 20 * 10 ^ 9 : ℝ) ≤ (1 / 2 : ℝ) * L ^ 4 := by
        have h4 : ((10 ^ 6 : ℝ)) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hlog_ge 4
        norm_num at h4 ⊢; linarith only [h4]
      have hp : L ^ 4 * L ^ 65 ≤ L ^ 100 := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [hlog_ge]) (by omega)
      calc (41472 * 2 ^ 20 * 10 ^ 9 : ℝ) * L ^ 65 ≤ ((1 / 2 : ℝ) * L ^ 4) * L ^ 65 := by gcongr
        _ = (1 / 2 : ℝ) * (L ^ 4 * L ^ 65) := by ring
        _ ≤ (1 / 2 : ℝ) * L ^ 100 := by gcongr
    calc ∑ zz ∈ B_sq, _ ≤ 41472 * (D₁ : ℝ) ^ 2 * (Real.log (4 * (D₁ : ℝ)) + 1) ^ 20 / (P₀ : ℝ) := h1
      _ ≤ 41472 * (D₁ : ℝ) ^ 2 * (2 * L) ^ 20 / ((1 / 2 : ℝ) * L ^ 100) := by gcongr
      _ = (41472 * (2 * L) ^ 20 / ((1 / 2 : ℝ) * L ^ 100)) * (D₁ : ℝ) ^ 2 := by ring
      _ ≤ (1 / (10 ^ 9 * L ^ 45)) * (D₁ : ℝ) ^ 2 := by gcongr
      _ = (D₁ : ℝ) ^ 2 / (10 ^ 9 * L ^ 45) := by ring
  have hS_re : ∑ zz ∈ B_re, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) ≤
      (D₁ : ℝ) ^ 2 / (10 ^ 9 * L ^ 45) := by
    have h1 := sum_badRe_divisors_sq_le hD₀_ge2 hD₀₁ hD₁₂ hP0_ge1
    have hlog20 : (Real.log (4 * (D₁ : ℝ)) + 1) ^ 20 ≤ (2 * L) ^ 20 :=
      pow_le_pow_left₀ (add_nonneg (Real.log_nonneg h4D1_ge1) zero_le_one) hlog4D_le 20
    have hfrac : 36864 * (2 * L) ^ 20 / ((1 / 2 : ℝ) * L ^ 100) ≤ 1 / (10 ^ 9 * L ^ 45) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hrew : 36864 * (2 * L) ^ 20 * (10 ^ 9 * L ^ 45) = (36864 * 2 ^ 20 * 10 ^ 9) * L ^ 65 := by
        rw [mul_pow, show 36864 * (2 ^ 20 * L ^ 20) * (10 ^ 9 * L ^ 45) = (36864 * 2 ^ 20 * 10 ^ 9) * (L ^ 20 * L ^ 45) by ring, ← pow_add]
      rw [hrew]
      have hc : (36864 * 2 ^ 20 * 10 ^ 9 : ℝ) ≤ (1 / 2 : ℝ) * L ^ 4 := by
        have h4 : ((10 ^ 6 : ℝ)) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hlog_ge 4
        norm_num at h4 ⊢; linarith only [h4]
      have hp : L ^ 4 * L ^ 65 ≤ L ^ 100 := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [hlog_ge]) (by omega)
      calc (36864 * 2 ^ 20 * 10 ^ 9 : ℝ) * L ^ 65 ≤ ((1 / 2 : ℝ) * L ^ 4) * L ^ 65 := by gcongr
        _ = (1 / 2 : ℝ) * (L ^ 4 * L ^ 65) := by ring
        _ ≤ (1 / 2 : ℝ) * L ^ 100 := by gcongr
    calc ∑ zz ∈ B_re, _ ≤ 36864 * (D₁ : ℝ) ^ 2 * (Real.log (4 * (D₁ : ℝ)) + 1) ^ 20 / (P₀ : ℝ) := h1
      _ ≤ 36864 * (D₁ : ℝ) ^ 2 * (2 * L) ^ 20 / ((1 / 2 : ℝ) * L ^ 100) := by gcongr
      _ = (36864 * (2 * L) ^ 20 / ((1 / 2 : ℝ) * L ^ 100)) * (D₁ : ℝ) ^ 2 := by ring
      _ ≤ (1 / (10 ^ 9 * L ^ 45)) * (D₁ : ℝ) ^ 2 := by gcongr
      _ = (D₁ : ℝ) ^ 2 / (10 ^ 9 * L ^ 45) := by ring
  have hS_om : ∑ zz ∈ B_om, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) ≤
      (D₁ : ℝ) ^ 2 / (10 ^ 9 * L ^ 45) := by
    have hcard_om : (B_om.card : ℝ) ≤ 128 * (D₁ : ℝ) ^ 2 * (2 * L) ^ 3 / (2 ^ r : ℝ) := by
      set BadZ := (gBoxAll D₀ D₁).filter (fun z => r < z.norm.toNat.primeFactors.card)
      have hsub_om : B_om ⊆ (BadZ ×ˢ gBoxAll D₀ D₁) ∪ (gBoxAll D₀ D₁ ×ˢ BadZ) := by
        intro zz hzz
        rcases Finset.mem_filter.mp hzz with ⟨hOff, _, h1 | h2⟩
        · rcases Finset.mem_product.mp (Finset.mem_filter.mp hOff).1 with ⟨hz1, hz2⟩
          exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hz1, h1⟩, hz2⟩)
        · rcases Finset.mem_product.mp (Finset.mem_filter.mp hOff).1 with ⟨hz1, hz2⟩
          exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hz1, Finset.mem_filter.mpr ⟨hz2, h2⟩⟩)
      have hcN : B_om.card ≤ 2 * (BadZ.card * (gBoxAll D₀ D₁).card) := by
        have h1 := (Finset.card_le_card hsub_om).trans (Finset.card_union_le _ _)
        rw [Finset.card_product, Finset.card_product, mul_comm (gBoxAll D₀ D₁).card] at h1; omega
      have hcR : (B_om.card : ℝ) ≤ 2 * ((BadZ.card : ℝ) * ((gBoxAll D₀ D₁).card : ℝ)) := by exact_mod_cast hcN
      have hBadZ := card_gBoxAll_largeOmega_le (r := r) hD₀_ge1 hD₀₁
      have hBox : ((gBoxAll D₀ D₁).card : ℝ) ≤ 16 * (D₁ : ℝ) := by exact_mod_cast card_gBoxAll_le (D₀ := D₀) hD₁_ge1
      have hlog3 : (Real.log (D₁ : ℝ) + 1) ^ 3 ≤ (2 * L) ^ 3 :=
        pow_le_pow_left₀ (add_nonneg (Real.log_nonneg (by exact_mod_cast hD₁_ge1)) zero_le_one) hlogD_le 3
      calc (B_om.card : ℝ) ≤ 2 * ((4 * (D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1) ^ 3 / (2 ^ r : ℝ)) * (16 * (D₁ : ℝ))) :=
            hcR.trans (mul_le_mul_of_nonneg_left (mul_le_mul hBadZ hBox (Nat.cast_nonneg _) (by positivity)) zero_le_two)
        _ = 128 * (D₁ : ℝ) ^ 2 * (Real.log (D₁ : ℝ) + 1) ^ 3 / (2 ^ r : ℝ) := by ring
        _ ≤ 128 * (D₁ : ℝ) ^ 2 * (2 * L) ^ 3 / (2 ^ r : ℝ) := by gcongr
    have h2r_ge : L ^ 138 ≤ (2 ^ r : ℝ) := by
      have hr_lo : 200 * Real.log L ≤ (r : ℝ) := by
        unfold r rBonf; have := Nat.le_ceil (100 * Real.log L); push_cast; linarith
      have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      change L ^ 138 ≤ (2 : ℝ) ^ r
      rw [← Real.exp_log (pow_pos hlog_pos 138), Real.log_pow,
          ← Real.exp_log (pow_pos zero_lt_two r), Real.log_pow]
      apply Real.exp_le_exp.mpr
      have hll_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith only [hlog_ge])
      calc ((138 : ℕ) : ℝ) * Real.log L = 200 * Real.log L * (69 / 100 : ℝ) := by norm_num; ring
        _ ≤ (r : ℝ) * Real.log 2 := mul_le_mul hr_lo hlog2 (by norm_num) (Nat.cast_nonneg r)
    have hTτ_le : (T_τ : ℝ) ≤ L ^ 40 := Nat.floor_le (pow_nonneg hlog_pos.le 40)
    have hterm_om : ∀ zz ∈ B_om, ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1 ≤ 2 * L ^ 80 := by
      intro zz hzz
      have hle : ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ≤ L ^ 40 :=
        (by exact_mod_cast (Finset.mem_filter.mp hzz).2.1 : ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ≤ (T_τ : ℝ)).trans hTτ_le
      have hsq : ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 ≤ L ^ 80 := by
        calc _ ≤ (L ^ 40) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
          _ = L ^ 80 := by rw [← pow_mul]
      have hL80 : (1 : ℝ) ≤ L ^ 80 := one_le_pow₀ (by linarith only [hlog_ge])
      linarith only [hsq, hL80]
    have hfrac : 256 * (2 * L) ^ 3 * L ^ 80 / L ^ 138 ≤ 1 / (10 ^ 9 * L ^ 45) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hrew : 256 * (2 * L) ^ 3 * L ^ 80 * (10 ^ 9 * L ^ 45) = (256 * 8 * 10 ^ 9) * L ^ 128 := by
        have h1 : L ^ 3 * L ^ 80 * L ^ 45 = L ^ 128 := by rw [← pow_add, ← pow_add]
        calc 256 * (2 * L) ^ 3 * L ^ 80 * (10 ^ 9 * L ^ 45) = (256 * 8 * 10 ^ 9) * (L ^ 3 * L ^ 80 * L ^ 45) := by ring
          _ = (256 * 8 * 10 ^ 9) * L ^ 128 := by rw [h1]
      rw [hrew]
      have hc : (256 * 8 * 10 ^ 9 : ℝ) ≤ L ^ 4 := by
        have h4 : ((10 ^ 6 : ℝ)) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hlog_ge 4
        norm_num at h4 ⊢; linarith only [h4]
      have hp : L ^ 4 * L ^ 128 ≤ L ^ 138 := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [hlog_ge]) (by omega)
      calc (256 * 8 * 10 ^ 9 : ℝ) * L ^ 128 ≤ L ^ 4 * L ^ 128 := by gcongr
        _ ≤ L ^ 138 := hp
    have hcard_om2 : (B_om.card : ℝ) ≤ 128 * (D₁ : ℝ) ^ 2 * (2 * L) ^ 3 / L ^ 138 :=
      hcard_om.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h2r_ge)
    calc ∑ zz ∈ B_om, _
        ≤ ∑ _zz ∈ B_om, (2 * L ^ 80) := Finset.sum_le_sum hterm_om
      _ = (B_om.card : ℝ) * (2 * L ^ 80) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (128 * (D₁ : ℝ) ^ 2 * (2 * L) ^ 3 / L ^ 138) * (2 * L ^ 80) :=
          mul_le_mul_of_nonneg_right hcard_om2 (by positivity)
      _ = (256 * (2 * L) ^ 3 * L ^ 80 / L ^ 138) * (D₁ : ℝ) ^ 2 := by ring
      _ ≤ (1 / (10 ^ 9 * L ^ 45)) * (D₁ : ℝ) ^ 2 := by gcongr
      _ = (D₁ : ℝ) ^ 2 / (10 ^ 9 * L ^ 45) := by ring
  -- Combine all 5 bounds!
  rw [hdrop_zero]
  have hsum_active : ∑ zz ∈ Active,
        |α zz.1.norm.toNat * α zz.2.norm.toNat * archMain k δ_ang M₀ M₁ zz.1 zz.2 * W zz| ≤
      (400 * (Real.sqrt x / (D₁ : ℝ)) * L ^ 3) *
        ((∑ zz ∈ B_small, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1)) +
         (∑ zz ∈ B_tau, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1)) +
         (∑ zz ∈ B_sq, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1)) +
         (∑ zz ∈ B_re, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1)) +
         (∑ zz ∈ B_om, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1))) := by
    calc ∑ zz ∈ Active, _
        ≤ ∑ zz ∈ Active, (400 * (Real.sqrt x / (D₁ : ℝ)) * L ^ 3) * (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) :=
          Finset.sum_le_sum fun zz hzz => hpt zz (Finset.mem_sdiff.mp (Finset.mem_filter.mp hzz).1).1 (Finset.mem_filter.mp hzz).2.1
      _ = (400 * (Real.sqrt x / (D₁ : ℝ)) * L ^ 3) *
            ∑ zz ∈ Active, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ (400 * (Real.sqrt x / (D₁ : ℝ)) * L ^ 3) *
            ∑ zz ∈ B_small ∪ B_tau ∪ B_sq ∪ B_re ∪ B_om, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun _ _ _ => by positivity)) (by positivity)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 := sum_union_le_add_sh (B_small ∪ B_tau ∪ B_sq ∪ B_re) B_om (fun zz => ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) (fun _ => by positivity)
          have h2 := sum_union_le_add_sh (B_small ∪ B_tau ∪ B_sq) B_re (fun zz => ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) (fun _ => by positivity)
          have h3 := sum_union_le_add_sh (B_small ∪ B_tau) B_sq (fun zz => ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) (fun _ => by positivity)
          have h4 := sum_union_le_add_sh B_small B_tau (fun zz => ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) (fun _ => by positivity)
          linarith only [h1, h2, h3, h4]
  have hD1_ne : (D₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : D₁ ≠ 0)
  have hsum5 :
      (∑ zz ∈ B_small, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1)) +
      (∑ zz ∈ B_tau, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1)) +
      (∑ zz ∈ B_sq, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1)) +
      (∑ zz ∈ B_re, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1)) +
      (∑ zz ∈ B_om, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1)) ≤
      5 * ((D₁ : ℝ) ^ 2 / (10 ^ 9 * L ^ 45)) := by
    linarith only [hS_small, hS_tau, hS_sq, hS_re, hS_om]
  calc ∑ zz ∈ Active, _
      ≤ (400 * (Real.sqrt x / (D₁ : ℝ)) * L ^ 3) * (5 * ((D₁ : ℝ) ^ 2 / (10 ^ 9 * L ^ 45))) :=
        hsum_active.trans (mul_le_mul_of_nonneg_left hsum5 (by positivity))
    _ = (2000 / 10 ^ 9) * ((D₁ : ℝ) * Real.sqrt x / L ^ 42) := by
        have h45 : L ^ 45 = L ^ 3 * L ^ 42 := by rw [← pow_add]
        rw [h45]; field_simp [hD1_ne, hlog_pos.ne']; ring
    _ ≤ (1 / (128 * 576 : ℝ)) * ((D₁ : ℝ) * Real.sqrt x / L ^ 42) := by
        refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (1 / 128 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * L ^ 42)) := by ring

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
