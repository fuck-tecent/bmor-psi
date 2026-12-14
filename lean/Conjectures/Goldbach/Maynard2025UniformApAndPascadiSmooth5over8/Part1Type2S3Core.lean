import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1Type2S2Core

/-!
`Part1Type2S3Core`: Core arithmetic, twisted Kloosterman multiplicativity, 2D Poisson
in `(n₁, n₁')`, `V = 0` Diophantine count, and `(d, g)` gcd-sum lemmas for Part 1 Type II Stage 3.

Provides:
1. `norm_kloostermanSum_sqf_le`: unified twisted-multiplicativity Weil/Ramanujan bound for
   squarefree modulus `s`: `‖K(s; A, B)‖ ≤ τ(s)^2 * √s * (gcd(A.val, gcd(B.val, s)) / √(gcd(B.val, s)))`.
2. `gcd_ratio_eq_of_mul_eq`: for `s₂' * E₁ = s₂ * E₂`, `gcd(|E₂|, s₂') * s₂ = gcd(|E₁|, s₂) * s₂'`.
3. `type2_poisson_2d_n1_eq` & `type2_poisson_2d_n1_tail_bound`: 2D Poisson in `(n₁, n₁')`
   factoring into `K(dg; U, y_dg) * K(s₁; k₁ dg⁻¹, B₁) * K(s₁'; k₂ dg⁻¹, B₁')` + general-`K_dec` tail.
4. `sum_dg_sqrt_gcd_le`: `∑_{d, g} √(gcd(m, d g)) / (d g)^{3/2} ≤ 4 τ(m)^2 / √(D G)`.
5. `sum_inv_Icc_le_log`: `∑_{k=1}^M 1/k ≤ log M + 1`.
6. `card_V0_solutions_le`: exact count of `(s₁, s₁', s₂, s₂', h, h', h₂, h₂')` solving
   `s₂' (h s₁' - h' s₁) = s₂ (h₂ s₁' - h₂' s₁)`.
-/

namespace MaynardPascadi.Part1Type2S3

open Finset Filter MeasureTheory Set Real Complex
open scoped ContDiff SchwartzMap FourierTransform BigOperators Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Stage1A
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part1Type1
open MaynardPascadi.Part1Type2S1Core
open MaynardPascadi.Part1Type2S1
open MaynardPascadi.Part1Type2S2

noncomputable section

/-! ### 1. Twisted multiplicativity of Kloosterman sums and squarefree unified bound -/

/-- Twisted multiplicativity of `kloostermanSum` for coprime positive moduli `g, m`:
`K(g * m; A, B) = K(g; A m⁻¹, B m⁻¹) * K(m; A g⁻¹, B g⁻¹)`. -/
theorem kloostermanSum_mul_coprime {g m : ℕ} (hg : 1 ≤ g) (hm : 1 ≤ m) (hcop : g.Coprime m)
    [NeZero g] [NeZero m] [NeZero (g * m)] (A B : ZMod (g * m)) :
    kloostermanSum (g * m) A B =
      kloostermanSum g ((A.val : ZMod g) * (↑(ZMod.unitOfCoprime m hcop.symm)⁻¹ : ZMod g))
        ((B.val : ZMod g) * (↑(ZMod.unitOfCoprime m hcop.symm)⁻¹ : ZMod g)) *
      kloostermanSum m ((A.val : ZMod m) * (↑(ZMod.unitOfCoprime g hcop)⁻¹ : ZMod m))
        ((B.val : ZMod m) * (↑(ZMod.unitOfCoprime g hcop)⁻¹ : ZMod m)) := by
  -- Bijection `(ZMod g)ˣ × (ZMod m)ˣ → (ZMod (g * m))ˣ` via `Nat.chineseRemainder hcop`!
  let cr : (ZMod g)ˣ × (ZMod m)ˣ → ℕ := fun uv =>
    (Nat.chineseRemainder hcop ((uv.1 : ZMod g).val) ((uv.2 : ZMod m).val)).val
  have hcr_g : ∀ uv : (ZMod g)ˣ × (ZMod m)ˣ, (cr uv : ZMod g) = (uv.1 : ZMod g) := fun uv => by
    have h1 := (Nat.chineseRemainder hcop ((uv.1 : ZMod g).val) ((uv.2 : ZMod m).val)).property.1
    rw [(ZMod.natCast_eq_natCast_iff _ _ g).mpr h1, ZMod.natCast_zmod_val]
  have hcr_m : ∀ uv : (ZMod g)ˣ × (ZMod m)ˣ, (cr uv : ZMod m) = (uv.2 : ZMod m) := fun uv => by
    have h2 := (Nat.chineseRemainder hcop ((uv.1 : ZMod g).val) ((uv.2 : ZMod m).val)).property.2
    rw [(ZMod.natCast_eq_natCast_iff _ _ m).mpr h2, ZMod.natCast_zmod_val]
  have hcr_cop : ∀ uv : (ZMod g)ˣ × (ZMod m)ˣ, (cr uv).Coprime (g * m) := fun uv => by
    have hc1 : (cr uv).Coprime g := (ZMod.isUnit_iff_coprime _ _).mp (hcr_g uv ▸ uv.1.isUnit)
    have hc2 : (cr uv).Coprime m := (ZMod.isUnit_iff_coprime _ _).mp (hcr_m uv ▸ uv.2.isUnit)
    exact hc1.mul_right hc2
  let f : (ZMod g)ˣ × (ZMod m)ˣ → (ZMod (g * m))ˣ := fun uv =>
    ZMod.unitOfCoprime (cr uv) (hcr_cop uv)
  have hf_inj : Function.Injective f := by
    intro uv₁ uv₂ heq
    have hval : ((cr uv₁ : ℕ) : ZMod (g * m)) = ((cr uv₂ : ℕ) : ZMod (g * m)) := by
      simpa [f, ZMod.coe_unitOfCoprime] using congrArg Units.val heq
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ (g * m)).mp hval
    obtain ⟨hm1, hm2⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr hmod
    have hg_eq : (uv₁.1 : ZMod g) = (uv₂.1 : ZMod g) := by
      rw [← hcr_g uv₁, ← hcr_g uv₂]; exact (ZMod.natCast_eq_natCast_iff _ _ g).mpr hm1
    have hm_eq : (uv₁.2 : ZMod m) = (uv₂.2 : ZMod m) := by
      rw [← hcr_m uv₁, ← hcr_m uv₂]; exact (ZMod.natCast_eq_natCast_iff _ _ m).mpr hm2
    exact Prod.ext (Units.ext hg_eq) (Units.ext hm_eq)
  have hf_surj : Function.Surjective f := by
    intro w
    have hw_cop : (w : ZMod (g * m)).val.Coprime (g * m) :=
      (ZMod.isUnit_iff_coprime _ _).mp (by simpa using w.isUnit)
    have hwg : (w : ZMod (g * m)).val.Coprime g := hw_cop.coprime_dvd_right ⟨m, rfl⟩
    have hwm : (w : ZMod (g * m)).val.Coprime m := hw_cop.coprime_dvd_right ⟨g, mul_comm g m⟩
    refine ⟨(ZMod.unitOfCoprime _ hwg, ZMod.unitOfCoprime _ hwm), ?_⟩
    ext
    simp only [f, ZMod.coe_unitOfCoprime]
    have h1 : cr (ZMod.unitOfCoprime _ hwg, ZMod.unitOfCoprime _ hwm) ≡ (w : ZMod (g * m)).val [MOD g] := by
      rw [← ZMod.natCast_eq_natCast_iff, hcr_g, ZMod.coe_unitOfCoprime]
    have h2 : cr (ZMod.unitOfCoprime _ hwg, ZMod.unitOfCoprime _ hwm) ≡ (w : ZMod (g * m)).val [MOD m] := by
      rw [← ZMod.natCast_eq_natCast_iff, hcr_m, ZMod.coe_unitOfCoprime]
    have h12 := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    rw [(ZMod.natCast_eq_natCast_iff _ _ (g * m)).mpr h12, ZMod.natCast_zmod_val]
  unfold kloostermanSum
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun uv _ => f uv) (fun _ _ => Finset.mem_univ _)
    (fun uv₁ _ uv₂ _ h => hf_inj h) (fun w _ => let ⟨uv, huv⟩ := hf_surj w; ⟨uv, Finset.mem_univ _, huv⟩) ?_
  intro uv _
  set w : (ZMod (g * m))ˣ := f uv
  set x : ℕ := (w : ZMod (g * m)).val
  set y : ℕ := ((w⁻¹ : (ZMod (g * m))ˣ) : ZMod (g * m)).val
  have hx_eq : (x : ZMod (g * m)) = (w : ZMod (g * m)) := ZMod.natCast_zmod_val _
  have hy_eq : (y : ZMod (g * m)) = (↑w⁻¹ : ZMod (g * m)) := ZMod.natCast_zmod_val _
  have hxy_gm : (x : ZMod (g * m)) * (y : ZMod (g * m)) = 1 := by
    rw [hx_eq, hy_eq]; simpa using congrArg Units.val (Units.mul_inv w)
  have hx_g : (x : ZMod g) = (uv.1 : ZMod g) := by
    have hmod : x ≡ cr uv [MOD g * m] :=
      (ZMod.natCast_eq_natCast_iff _ _ (g * m)).mp (by rw [hx_eq]; simp [w, f, ZMod.coe_unitOfCoprime])
    exact ((ZMod.natCast_eq_natCast_iff _ _ g).mpr ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr hmod).1).trans (hcr_g uv)
  have hx_m : (x : ZMod m) = (uv.2 : ZMod m) := by
    have hmod : x ≡ cr uv [MOD g * m] :=
      (ZMod.natCast_eq_natCast_iff _ _ (g * m)).mp (by rw [hx_eq]; simp [w, f, ZMod.coe_unitOfCoprime])
    exact ((ZMod.natCast_eq_natCast_iff _ _ m).mpr ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr hmod).2).trans (hcr_m uv)
  have hy_g : (y : ZMod g) = (↑uv.1⁻¹ : ZMod g) := by
    have hdvd_gm : ((g * m : ℕ) : ℤ) ∣ (((x * y : ℕ) : ℤ) - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hxy_gm, sub_self]
    have hdvd_g : (g : ℤ) ∣ (((x * y : ℕ) : ℤ) - 1) := dvd_trans ⟨(m : ℤ), by push_cast; rfl⟩ hdvd_gm
    have hxy_g : (x : ZMod g) * (y : ZMod g) = 1 := by
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mpr hdvd_g
      push_cast at h0; exact sub_eq_zero.mp h0
    rw [hx_g] at hxy_g
    have hmul := congrArg ((↑uv.1⁻¹ : ZMod g) * ·) hxy_g
    have hu : (↑uv.1⁻¹ : ZMod g) * (uv.1 : ZMod g) = 1 := by
      simpa using congrArg Units.val (Units.inv_mul uv.1)
    rwa [← mul_assoc, hu, one_mul, mul_one] at hmul
  have hy_m : (y : ZMod m) = (↑uv.2⁻¹ : ZMod m) := by
    have hdvd_gm : ((g * m : ℕ) : ℤ) ∣ (((x * y : ℕ) : ℤ) - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hxy_gm, sub_self]
    have hdvd_m : (m : ℤ) ∣ (((x * y : ℕ) : ℤ) - 1) := dvd_trans ⟨(g : ℤ), by push_cast; ring⟩ hdvd_gm
    have hxy_m : (x : ZMod m) * (y : ZMod m) = 1 := by
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hdvd_m
      push_cast at h0; exact sub_eq_zero.mp h0
    rw [hx_m] at hxy_m
    have hmul := congrArg ((↑uv.2⁻¹ : ZMod m) * ·) hxy_m
    have hu : (↑uv.2⁻¹ : ZMod m) * (uv.2 : ZMod m) = 1 := by
      simpa using congrArg Units.val (Units.inv_mul uv.2)
    rwa [← mul_assoc, hu, one_mul, mul_one] at hmul
  -- Apply `crossCuspExp_reciprocity hcop` to `t := (A.val * x + B.val * y : ℤ)`!
  set t : ℤ := (A.val : ℤ) * (x : ℤ) + (B.val : ℤ) * (y : ℤ)
  have hgm_eq : A * (w : ZMod (g * m)) + B * (↑w⁻¹ : ZMod (g * m)) = (t : ZMod (g * m)) := by
    dsimp only [t]; push_cast; rw [hx_eq, hy_eq, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hgm_eq, stdAddChar_intCast_eq_e]
  have hcast : ((g * m : ℕ) : ℝ) = (g : ℝ) * (m : ℝ) := by push_cast; ring
  rw [hcast, ← crossCuspExp_reciprocity hcop t, mul_comm]
  congr 1
  · congr 1; dsimp only [t]; push_cast; rw [hx_m, hy_m]; ring
  · congr 1; dsimp only [t]; push_cast; rw [hx_g, hy_g]; ring

/-- Unified twisted-multiplicativity Weil/Ramanujan bound for squarefree modulus `s`:
`‖K(s; A, B)‖ ≤ τ(s)^2 * √s * (gcd(A.val, gcd(B.val, s)) / √(gcd(B.val, s)))`. -/
theorem norm_kloostermanSum_sqf_le {s : ℕ} (hs : 1 ≤ s) (hsq : Squarefree s) [NeZero s]
    (A B : ZMod s) :
    ‖kloostermanSum s A B‖ ≤
      (s.divisors.card : ℝ) ^ 2 * Real.sqrt (s : ℝ) *
        (((Nat.gcd A.val (Nat.gcd B.val s) : ℕ) : ℝ) / Real.sqrt ((Nat.gcd B.val s : ℕ) : ℝ)) := by
  set g := Nat.gcd B.val s
  set m := s / g
  have hg_dvd_B : g ∣ B.val := Nat.gcd_dvd_left B.val s
  have hg_dvd_s : g ∣ s := Nat.gcd_dvd_right B.val s
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_right _ hs
  have hgm : g * m = s := Nat.mul_div_cancel' hg_dvd_s
  have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hs hg_dvd_s) hg1
  have hcop_gm : g.Coprime m := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpp : p * p ∣ s := by
      rw [← hgm]; exact mul_dvd_mul (hpg.trans (Nat.gcd_dvd_left g m)) (hpg.trans (Nat.gcd_dvd_right g m))
    exact hp.not_isUnit (hsq p hpp)
  let : NeZero g := ⟨by omega⟩
  let : NeZero m := ⟨by omega⟩
  let : NeZero (g * m) := ⟨by omega⟩
  -- Transfer `A, B` along `hgm : g * m = s`
  have hK_eq : ‖kloostermanSum s A B‖ =
      ‖kloostermanSum g ((A.val : ZMod g) * (↑(ZMod.unitOfCoprime m hcop_gm.symm)⁻¹ : ZMod g))
        ((B.val : ZMod g) * (↑(ZMod.unitOfCoprime m hcop_gm.symm)⁻¹ : ZMod g))‖ *
      ‖kloostermanSum m ((A.val : ZMod m) * (↑(ZMod.unitOfCoprime g hcop_gm)⁻¹ : ZMod m))
        ((B.val : ZMod m) * (↑(ZMod.unitOfCoprime g hcop_gm)⁻¹ : ZMod m))‖ := by
    rw [← norm_mul]
    have htr : ∀ (s' : ℕ) [NeZero s'] (heq : g * m = s') (A' B' : ZMod s'),
        kloostermanSum s' A' B' =
          kloostermanSum (g * m) (A'.val : ZMod (g * m)) (B'.val : ZMod (g * m)) := by
      intro s' _ heq A' B'; subst heq; simp [ZMod.natCast_zmod_val]
    rw [htr s hgm A B, kloostermanSum_mul_coprime hg1 hm1 hcop_gm]
    have hAv_lt : A.val < g * m := by rw [hgm]; exact ZMod.val_lt A
    have hBv_lt : B.val < g * m := by rw [hgm]; exact ZMod.val_lt B
    have hAv : ((A.val : ZMod (g * m))).val = A.val := ZMod.val_natCast_of_lt hAv_lt
    have hBv : ((B.val : ZMod (g * m))).val = B.val := ZMod.val_natCast_of_lt hBv_lt
    rw [hAv, hBv]
  rw [hK_eq]
  -- Bound `g`-factor (Ramanujan sum since `g ∣ B.val`!)
  have hBg0 : (B.val : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff B.val g).mpr hg_dvd_B
  have hKg_bd : ‖kloostermanSum g ((A.val : ZMod g) * (↑(ZMod.unitOfCoprime m hcop_gm.symm)⁻¹ : ZMod g))
        ((B.val : ZMod g) * (↑(ZMod.unitOfCoprime m hcop_gm.symm)⁻¹ : ZMod g))‖ ≤
      (s.divisors.card : ℝ) * ((Nat.gcd A.val g : ℕ) : ℝ) := by
    rw [hBg0, zero_mul, kloostermanSum_comm, mul_comm,
      kloostermanSum_zero_mul_unit (ZMod.unitOfCoprime m hcop_gm.symm)⁻¹]
    have hcast : (A.val : ZMod g) = ((A.val : ℤ) : ZMod g) := by simp
    rw [hcast]
    refine (norm_kloostermanSum_zero_le_divisors (W := g) (A.val : ℤ)).trans ?_
    have hterm : ∀ e ∈ g.divisors,
        (if (e : ℤ) ∣ (A.val : ℤ) then (e : ℝ) else 0) ≤ ((Nat.gcd A.val g : ℕ) : ℝ) := by
      intro e he
      split_ifs with hdvd
      · have heA : e ∣ A.val := Int.natCast_dvd_natCast.mp hdvd
        have heg : e ∣ g := Nat.dvd_of_mem_divisors he
        have he_gcd : e ∣ Nat.gcd A.val g := Nat.dvd_gcd heA heg
        have hpos : 0 < Nat.gcd A.val g := Nat.gcd_pos_of_pos_right _ hg1
        exact_mod_cast Nat.le_of_dvd hpos he_gcd
      · positivity
    have hτg : (g.divisors.card : ℝ) ≤ (s.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hs) hg_dvd_s)
    calc _ ≤ ∑ _e ∈ g.divisors, ((Nat.gcd A.val g : ℕ) : ℝ) := Finset.sum_le_sum hterm
      _ = (g.divisors.card : ℝ) * ((Nat.gcd A.val g : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (s.divisors.card : ℝ) * ((Nat.gcd A.val g : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hτg (by positivity)
  -- Bound `m`-factor (Weil with `gcd(B_m, m) = 1`!)
  have hKm_bd : ‖kloostermanSum m ((A.val : ZMod m) * (↑(ZMod.unitOfCoprime g hcop_gm)⁻¹ : ZMod m))
        ((B.val : ZMod m) * (↑(ZMod.unitOfCoprime g hcop_gm)⁻¹ : ZMod m))‖ ≤
      (s.divisors.card : ℝ) * Real.sqrt (m : ℝ) := by
    refine (Smooth.norm_kloostermanSum_le_weil _ _).trans ?_
    have hBm_unit : IsUnit ((B.val : ZMod m) * (↑(ZMod.unitOfCoprime g hcop_gm)⁻¹ : ZMod m)) := by
      have hB_cop_m : B.val.Coprime m := by
        have h1 : (B.val / g).Coprime m := Nat.coprime_div_gcd_div_gcd hg1
        rw [← Nat.mul_div_cancel' hg_dvd_B]
        exact hcop_gm.mul_left h1
      exact ((ZMod.isUnit_iff_coprime _ _).mpr hB_cop_m).mul (ZMod.unitOfCoprime g hcop_gm)⁻¹.isUnit
    have hgcd_one : (((((A.val : ZMod m) * (↑(ZMod.unitOfCoprime g hcop_gm)⁻¹ : ZMod m)).val).gcd
        (((B.val : ZMod m) * (↑(ZMod.unitOfCoprime g hcop_gm)⁻¹ : ZMod m)).val)).gcd m) = 1 := by
      have hcopB : (((B.val : ZMod m) * (↑(ZMod.unitOfCoprime g hcop_gm)⁻¹ : ZMod m)).val).Coprime m :=
        (ZMod.isUnit_iff_coprime _ _).mp (by simpa using hBm_unit)
      exact Nat.eq_one_of_dvd_one (hcopB ▸ Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _))
    rw [hgcd_one, Nat.cast_one, Real.sqrt_one, mul_one]
    have hτm : (m.divisors.card : ℝ) ≤ (s.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hs) ⟨g, by rw [mul_comm, hgm]⟩)
    exact mul_le_mul_of_nonneg_right hτm (Real.sqrt_nonneg _)
  have hsqrt_rel : Real.sqrt (m : ℝ) = Real.sqrt (s : ℝ) / Real.sqrt (g : ℝ) := by
    have hsg : (s : ℝ) = (g : ℝ) * (m : ℝ) := by exact_mod_cast hgm.symm
    have hgpos : (0 : ℝ) < Real.sqrt (g : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hg1)
    rw [hsg, Real.sqrt_mul (Nat.cast_nonneg _)]
    field_simp [hgpos.ne']
  calc _ ≤ ((s.divisors.card : ℝ) * ((Nat.gcd A.val g : ℕ) : ℝ)) * ((s.divisors.card : ℝ) * Real.sqrt (m : ℝ)) :=
        mul_le_mul hKg_bd hKm_bd (norm_nonneg _) (by positivity)
    _ = (s.divisors.card : ℝ) ^ 2 * Real.sqrt (s : ℝ) * (((Nat.gcd A.val g : ℕ) : ℝ) / Real.sqrt (g : ℝ)) := by
        rw [hsqrt_rel]; ring

/-- Exact ratio identity for `V = 0`: whenever `s₂' * E₁ = s₂ * E₂` (`1 ≤ s₂, s₂'`),
`gcd(|E₂|, s₂') * s₂ = gcd(|E₁|, s₂) * s₂'`. -/
theorem gcd_ratio_eq_of_mul_eq {s₂ s₂' : ℕ} (hs2 : 1 ≤ s₂) (hs2' : 1 ≤ s₂') {E₁ E₂ : ℤ}
    (heq : (s₂' : ℤ) * E₁ = (s₂ : ℤ) * E₂) :
    Nat.gcd E₂.natAbs s₂' * s₂ = Nat.gcd E₁.natAbs s₂ * s₂' := by
  by_cases hE1 : E₁ = 0
  · subst hE1
    rw [mul_zero] at heq
    have hE2 : E₂ = 0 := (mul_eq_zero.mp heq.symm).resolve_left (by omega)
    subst hE2; simp [mul_comm]
  · have hE2 : E₂ ≠ 0 := by
      intro h0; subst h0; rw [mul_zero] at heq
      exact hE1 ((mul_eq_zero.mp heq).resolve_left (by omega))
    have hnat : s₂' * E₁.natAbs = s₂ * E₂.natAbs := by
      have h1 := congrArg Int.natAbs heq
      simpa [Int.natAbs_mul] using h1
    set g₁ := Nat.gcd E₁.natAbs s₂
    set g₂ := Nat.gcd E₂.natAbs s₂'
    set m₁ := s₂ / g₁
    set m₂ := s₂' / g₂
    set e₁ := E₁.natAbs / g₁
    set e₂ := E₂.natAbs / g₂
    have hg1_pos : 1 ≤ g₁ := Nat.gcd_pos_of_pos_right _ hs2
    have hg2_pos : 1 ≤ g₂ := Nat.gcd_pos_of_pos_right _ hs2'
    have h1s : g₁ * m₁ = s₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have h2s : g₂ * m₂ = s₂' := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have h1e : g₁ * e₁ = E₁.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h2e : g₂ * e₂ = E₂.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hcop1 : e₁.Coprime m₁ := Nat.coprime_div_gcd_div_gcd hg1_pos
    have hcop2 : e₂.Coprime m₂ := Nat.coprime_div_gcd_div_gcd hg2_pos
    have hred : m₂ * e₁ = m₁ * e₂ := by
      have hmul : (g₁ * g₂) * (m₂ * e₁) = (g₁ * g₂) * (m₁ * e₂) := by
        calc (g₁ * g₂) * (m₂ * e₁) = (g₂ * m₂) * (g₁ * e₁) := by ring
          _ = s₂' * E₁.natAbs := by rw [h2s, h1e]
          _ = s₂ * E₂.natAbs := hnat
          _ = (g₁ * m₁) * (g₂ * e₂) := by rw [h1s, h2e]
          _ = (g₁ * g₂) * (m₁ * e₂) := by ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg1_pos hg2_pos) hmul
    have hm1_dvd : m₁ ∣ m₂ := hcop1.symm.dvd_of_dvd_mul_right ⟨e₂, by rw [hred]⟩
    have hm2_dvd : m₂ ∣ m₁ := hcop2.symm.dvd_of_dvd_mul_right ⟨e₁, by rw [← hred]⟩
    have hm_eq : m₁ = m₂ := Nat.dvd_antisymm hm1_dvd hm2_dvd
    calc g₂ * s₂ = g₂ * (g₁ * m₁) := by rw [h1s]
      _ = g₁ * (g₂ * m₂) := by rw [hm_eq]; ring
      _ = g₁ * s₂' := by rw [h2s]

/-! ### 2. 2D Poisson summation in `(n₁, n₁')` via two calls to `type2_poisson_n2_eq` -/

/-- Exact 2D Poisson summation for `(n₁, n₁')` coupled by `(n₁' : ZMod dg) = r_ratio * (n₁ : ZMod dg)`:
factors into 3 independent 1D Kloosterman sums `K(dg; U(k₁, k₂), y_dg) * K(s₁; k₁ dg⁻¹, B₁) * K(s₁'; k₂ dg⁻¹, B₁')`! -/
theorem type2_poisson_2d_n1_eq {dg s₁ s₁' N_cap : ℕ} {N : ℝ}
    (hdg : 1 ≤ dg) (hs1 : 1 ≤ s₁) (hs1' : 1 ≤ s₁')
    (hcop1 : dg.Coprime s₁) (hcop1' : dg.Coprime s₁')
    (hN : 0 < N) (hNcap : ⌈3 * N⌉₊ ≤ N_cap)
    [NeZero dg] [NeZero s₁] [NeZero s₁']
    (r_ratio : (ZMod dg)ˣ) (x_dg y_dg : ZMod dg) (B₁ : ZMod s₁) (B₁' : ZMod s₁') :
    (∑ n₁ ∈ (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime (dg * s₁)),
      ∑ n₁' ∈ (Finset.Icc 1 N_cap).filter (fun n' : ℕ => n'.Coprime (dg * s₁') ∧
          (n' : ZMod dg) = (r_ratio : ZMod dg) * (n₁ : ZMod dg)),
        ((dispPhi ((n₁ : ℝ) / N) : ℝ) : ℂ) * ((dispPhi ((n₁' : ℝ) / N) : ℝ) : ℂ) *
          ZMod.stdAddChar (x_dg * (n₁ : ZMod dg) + y_dg * (n₁ : ZMod dg)⁻¹) *
          ZMod.stdAddChar (B₁ * (n₁ : ZMod s₁)⁻¹) *
          ZMod.stdAddChar (B₁' * (n₁' : ZMod s₁')⁻¹)) =
    (((N / ((dg * s₁ : ℕ) : ℝ) : ℝ) : ℂ)) * (((N / ((dg * s₁' : ℕ) : ℝ) : ℝ) : ℂ)) *
      ∑ u₁ : (ZMod dg)ˣ,
        ZMod.stdAddChar (x_dg * (u₁ : ZMod dg) + y_dg * (↑u₁⁻¹ : ZMod dg)) *
        (∑' k₁ : ℤ,
          𝓕 (dispPhiS : ℝ → ℂ) ((k₁ : ℝ) * N / ((dg * s₁ : ℕ) : ℝ)) *
            ZMod.stdAddChar (((u₁ : ZMod dg) * (k₁ : ZMod dg)) * (↑(ZMod.unitOfCoprime s₁ hcop1.symm)⁻¹ : ZMod dg)) *
            kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime dg hcop1)⁻¹ : ZMod s₁)) B₁) *
        (∑' k₂ : ℤ,
          𝓕 (dispPhiS : ℝ → ℂ) ((k₂ : ℝ) * N / ((dg * s₁' : ℕ) : ℝ)) *
            ZMod.stdAddChar ((((r_ratio : ZMod dg) * (u₁ : ZMod dg)) * (k₂ : ZMod dg)) *
              (↑(ZMod.unitOfCoprime s₁' hcop1'.symm)⁻¹ : ZMod dg)) *
            kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime dg hcop1')⁻¹ : ZMod s₁')) B₁') := by
  -- Partition `n₁` by `u₁ : (ZMod dg)ˣ`; for each `u₁`, `(n₁, n₁')` decouple completely!
  have hmaps : ∀ n₁ ∈ (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime (dg * s₁)),
      (if hc : n₁.Coprime dg then ZMod.unitOfCoprime n₁ hc else 1) ∈ (Finset.univ : Finset (ZMod dg)ˣ) :=
    fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  have hset1 : ((Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime (dg * s₁))).filter
        (fun n₁ => (if hc : n₁.Coprime dg then ZMod.unitOfCoprime n₁ hc else 1) = u₁) =
      (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime s₁ ∧ (n : ZMod dg) = (u₁ : ZMod dg)) := by
    ext n₁; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hnI, hnc⟩, hu⟩
      have hndg : n₁.Coprime dg := hnc.coprime_dvd_right ⟨s₁, rfl⟩
      have hns1 : n₁.Coprime s₁ := hnc.coprime_dvd_right ⟨dg, mul_comm dg s₁⟩
      rw [dite_eq_left hndg] at hu
      exact ⟨hnI, hns1, by rw [← hu, ZMod.coe_unitOfCoprime]⟩
    · rintro ⟨hnI, hns1, hu⟩
      have hndg : n₁.Coprime dg := (ZMod.isUnit_iff_coprime _ _).mp (hu ▸ u₁.isUnit)
      refine ⟨⟨hnI, hndg.mul_right hns1⟩, ?_⟩
      rw [dite_eq_left hndg]; ext; simp [ZMod.coe_unitOfCoprime, hu]
  rw [hset1]
  -- Factor `∑ n₁, ∑ n₁'` into `phase(u₁) * (∑ n₁, ...) * (∑ n₁', ...)` and apply `type2_poisson_n2_eq` to both!
  have hfact : (∑ n₁ ∈ (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime s₁ ∧ (n : ZMod dg) = (u₁ : ZMod dg)),
        ∑ n₁' ∈ (Finset.Icc 1 N_cap).filter (fun n' : ℕ => n'.Coprime (dg * s₁') ∧
            (n' : ZMod dg) = (r_ratio : ZMod dg) * (n₁ : ZMod dg)),
          ((dispPhi ((n₁ : ℝ) / N) : ℝ) : ℂ) * ((dispPhi ((n₁' : ℝ) / N) : ℝ) : ℂ) *
            ZMod.stdAddChar (x_dg * (n₁ : ZMod dg) + y_dg * (n₁ : ZMod dg)⁻¹) *
            ZMod.stdAddChar (B₁ * (n₁ : ZMod s₁)⁻¹) *
            ZMod.stdAddChar (B₁' * (n₁' : ZMod s₁')⁻¹)) =
      ZMod.stdAddChar (x_dg * (u₁ : ZMod dg) + y_dg * (↑u₁⁻¹ : ZMod dg)) *
        (∑ n₁ ∈ Finset.Icc 1 N_cap,
          if h : n₁.Coprime s₁ ∧ (n₁ : ZMod dg) = (u₁ : ZMod dg) then
            ((dispPhi ((n₁ : ℝ) / N) : ℝ) : ℂ) *
              ZMod.stdAddChar (B₁ * (↑(ZMod.unitOfCoprime n₁ h.1)⁻¹ : ZMod s₁))
          else 0) *
        (∑ n₁' ∈ Finset.Icc 1 N_cap,
          if h : n₁'.Coprime s₁' ∧ (n₁' : ZMod dg) = (r_ratio : ZMod dg) * (u₁ : ZMod dg) then
            ((dispPhi ((n₁' : ℝ) / N) : ℝ) : ℂ) *
              ZMod.stdAddChar (B₁' * (↑(ZMod.unitOfCoprime n₁' h.1)⁻¹ : ZMod s₁'))
          else 0) := by
    have hS1 : (∑ n₁ ∈ Finset.Icc 1 N_cap,
          if h : n₁.Coprime s₁ ∧ (n₁ : ZMod dg) = (u₁ : ZMod dg) then
            ((dispPhi ((n₁ : ℝ) / N) : ℝ) : ℂ) *
              ZMod.stdAddChar (B₁ * (↑(ZMod.unitOfCoprime n₁ h.1)⁻¹ : ZMod s₁))
          else 0) =
        ∑ n₁ ∈ (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime s₁ ∧ (n : ZMod dg) = (u₁ : ZMod dg)),
          ((dispPhi ((n₁ : ℝ) / N) : ℝ) : ℂ) * ZMod.stdAddChar (B₁ * (n₁ : ZMod s₁)⁻¹) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      by_cases h : n₁.Coprime s₁ ∧ (n₁ : ZMod dg) = (u₁ : ZMod dg)
      · rw [dite_eq_left h, ite_eq_left h]
        have hinv_eq : (↑(ZMod.unitOfCoprime n₁ h.1)⁻¹ : ZMod s₁) = (n₁ : ZMod s₁)⁻¹ := by
          have hmul : (n₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime n₁ h.1)⁻¹ : ZMod s₁) = 1 := by
            simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val (Units.mul_inv (ZMod.unitOfCoprime n₁ h.1))
          have hmul2 := congrArg ((n₁ : ZMod s₁)⁻¹ * ·) hmul
          rwa [← mul_assoc, ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr h.1), one_mul, mul_one] at hmul2
        rw [hinv_eq]
      · rw [dite_eq_right h, ite_eq_right h]
    have hS2 : (∑ n₁' ∈ Finset.Icc 1 N_cap,
          if h : n₁'.Coprime s₁' ∧ (n₁' : ZMod dg) = (r_ratio : ZMod dg) * (u₁ : ZMod dg) then
            ((dispPhi ((n₁' : ℝ) / N) : ℝ) : ℂ) *
              ZMod.stdAddChar (B₁' * (↑(ZMod.unitOfCoprime n₁' h.1)⁻¹ : ZMod s₁'))
          else 0) =
        ∑ n₁' ∈ (Finset.Icc 1 N_cap).filter (fun n' : ℕ => n'.Coprime (dg * s₁') ∧
            (n' : ZMod dg) = (r_ratio : ZMod dg) * (u₁ : ZMod dg)),
          ((dispPhi ((n₁' : ℝ) / N) : ℝ) : ℂ) * ZMod.stdAddChar (B₁' * (n₁' : ZMod s₁')⁻¹) := by
      have hfilt : (Finset.Icc 1 N_cap).filter (fun n' : ℕ => n'.Coprime (dg * s₁') ∧
            (n' : ZMod dg) = (r_ratio : ZMod dg) * (u₁ : ZMod dg)) =
          (Finset.Icc 1 N_cap).filter (fun n' : ℕ => n'.Coprime s₁' ∧
            (n' : ZMod dg) = (r_ratio : ZMod dg) * (u₁ : ZMod dg)) := by
        ext n'; simp only [Finset.mem_filter]; refine and_congr_right fun _ => ?_
        constructor
        · rintro ⟨hnc, heq⟩; exact ⟨hnc.coprime_dvd_right ⟨dg, mul_comm dg s₁'⟩, heq⟩
        · rintro ⟨hns, heq⟩
          have hndg : n'.Coprime dg := (ZMod.isUnit_iff_coprime _ _).mp (heq ▸ r_ratio.isUnit.mul u₁.isUnit)
          exact ⟨hndg.mul_right hns, heq⟩
      rw [hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n₁' _ => ?_
      by_cases h : n₁'.Coprime s₁' ∧ (n₁' : ZMod dg) = (r_ratio : ZMod dg) * (u₁ : ZMod dg)
      · rw [dite_eq_left h, ite_eq_left h]
        have hinv_eq : (↑(ZMod.unitOfCoprime n₁' h.1)⁻¹ : ZMod s₁') = (n₁' : ZMod s₁')⁻¹ := by
          have hmul : (n₁' : ZMod s₁') * (↑(ZMod.unitOfCoprime n₁' h.1)⁻¹ : ZMod s₁') = 1 := by
            simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val (Units.mul_inv (ZMod.unitOfCoprime n₁' h.1))
          have hmul2 := congrArg ((n₁' : ZMod s₁')⁻¹ * ·) hmul
          rwa [← mul_assoc, ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr h.1), one_mul, mul_one] at hmul2
        rw [hinv_eq]
      · rw [dite_eq_right h, ite_eq_right h]
    rw [hS1, hS2]
    rw [Finset.mul_sum (s := (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime s₁ ∧ (n : ZMod dg) = (u₁ : ZMod dg))),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
    have hu1 : (n₁ : ZMod dg) = (u₁ : ZMod dg) := (Finset.mem_filter.mp hn₁).2.2
    have hinv1 : (n₁ : ZMod dg)⁻¹ = (↑u₁⁻¹ : ZMod dg) := by
      rw [hu1]
      have hmul : (u₁ : ZMod dg) * (↑u₁⁻¹ : ZMod dg) = 1 := by
        simpa using congrArg Units.val (Units.mul_inv u₁)
      have hmul2 := congrArg ((u₁ : ZMod dg)⁻¹ * ·) hmul
      rw [← mul_assoc, ZMod.inv_mul_of_unit _ u₁.isUnit, one_mul, mul_one] at hmul2
      exact hmul2.symm
    rw [hinv1, hu1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₁' _ => by ring
  rw [hfact, (type2_poisson_n2_eq hdg hs1 hcop1 hN hNcap (u₁ : ZMod dg) B₁).2,
    (type2_poisson_n2_eq hdg hs1' hcop1' hN hNcap ((r_ratio : ZMod dg) * (u₁ : ZMod dg)) B₁').2]
  ring

/-- Exact 2D truncation bound (`|k₁|, |k₂| ≤ L_G`) for `type2_poisson_2d_n1_eq`, reducing the
sum over `u₁ : (ZMod dg)ˣ` to `kloostermanSum dg (U k₁ k₂) y_dg * K(s₁; ...) * K(s₁'; ...)`! -/
theorem type2_poisson_2d_n1_trunc_bound {K_dec : ℕ} (hK : 2 ≤ K_dec)
    {C0 C_tr : ℝ} (hC0 : 0 < C0) (hC_tr : 0 < C_tr)
    (hF0 : ∀ ξ : ℝ, ‖𝓕 (dispPhiS : ℝ → ℂ) ξ‖ ≤ C0)
    (hdec : ∀ ξ : ℝ, ‖𝓕 (dispPhiS : ℝ → ℂ) ξ‖ ≤ C_tr / (1 + |ξ|) ^ K_dec)
    {dg s₁ s₁' L_G N_cap : ℕ} {N T_trunc : ℝ}
    (hdg : 1 ≤ dg) (hs1 : 1 ≤ s₁) (hs1' : 1 ≤ s₁') (hLG : 1 ≤ L_G)
    (hcop1 : dg.Coprime s₁) (hcop1' : dg.Coprime s₁')
    (hN : 1 ≤ N) (hT : 1 ≤ T_trunc) (hNcap : ⌈3 * N⌉₊ ≤ N_cap)
    (hLG1 : ((dg * s₁ : ℕ) : ℝ) / N * T_trunc ≤ (L_G : ℝ))
    (hLG2 : ((dg * s₁' : ℕ) : ℝ) / N * T_trunc ≤ (L_G : ℝ))
    [NeZero dg] [NeZero s₁] [NeZero s₁']
    (r_ratio : (ZMod dg)ˣ) (x_dg y_dg : ZMod dg) (B₁ : ZMod s₁) (B₁' : ZMod s₁') :
    ‖(∑ n₁ ∈ (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime (dg * s₁)),
        ∑ n₁' ∈ (Finset.Icc 1 N_cap).filter (fun n' : ℕ => n'.Coprime (dg * s₁') ∧
            (n' : ZMod dg) = (r_ratio : ZMod dg) * (n₁ : ZMod dg)),
          ((dispPhi ((n₁ : ℝ) / N) : ℝ) : ℂ) * ((dispPhi ((n₁' : ℝ) / N) : ℝ) : ℂ) *
            ZMod.stdAddChar (x_dg * (n₁ : ZMod dg) + y_dg * (n₁ : ZMod dg)⁻¹) *
            ZMod.stdAddChar (B₁ * (n₁ : ZMod s₁)⁻¹) *
            ZMod.stdAddChar (B₁' * (n₁' : ZMod s₁')⁻¹)) -
      (((N / ((dg * s₁ : ℕ) : ℝ) : ℝ) : ℂ)) * (((N / ((dg * s₁' : ℕ) : ℝ) : ℝ) : ℂ)) *
        ∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
          ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
            𝓕 (dispPhiS : ℝ → ℂ) ((k₁ : ℝ) * N / ((dg * s₁ : ℕ) : ℝ)) *
              𝓕 (dispPhiS : ℝ → ℂ) ((k₂ : ℝ) * N / ((dg * s₁' : ℕ) : ℝ)) *
              kloostermanSum dg
                (x_dg + (k₁ : ZMod dg) * (↑(ZMod.unitOfCoprime s₁ hcop1.symm)⁻¹ : ZMod dg) +
                  (r_ratio : ZMod dg) * (k₂ : ZMod dg) * (↑(ZMod.unitOfCoprime s₁' hcop1'.symm)⁻¹ : ZMod dg))
                y_dg *
              kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime dg hcop1)⁻¹ : ZMod s₁)) B₁ *
              kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime dg hcop1')⁻¹ : ZMod s₁')) B₁'‖ ≤
      16 * (C0 + 1) * C_tr * (dg : ℝ) * (N / (dg : ℝ) + (L_G : ℝ) * N / (dg : ℝ) + 1) *
        ((s₁ : ℝ) + (s₁' : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1) := by
  have hNpos : (0 : ℝ) < N := by linarith
  have hdgpos : (0 : ℝ) < (dg : ℝ) := Nat.cast_pos.mpr hdg
  -- Rewrite the truncated `(k₁, k₂)` sum as `∑ u₁ : (ZMod dg)ˣ, phase(u₁) * T₁(u₁) * T₂(u₁)`!
  let S1 : (ZMod dg)ˣ → ℂ := fun u₁ =>
    (((N / ((dg * s₁ : ℕ) : ℝ) : ℝ) : ℂ)) *
      ∑' k₁ : ℤ,
        𝓕 (dispPhiS : ℝ → ℂ) ((k₁ : ℝ) * N / ((dg * s₁ : ℕ) : ℝ)) *
          ZMod.stdAddChar (((u₁ : ZMod dg) * (k₁ : ZMod dg)) * (↑(ZMod.unitOfCoprime s₁ hcop1.symm)⁻¹ : ZMod dg)) *
          kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime dg hcop1)⁻¹ : ZMod s₁)) B₁
  let S2 : (ZMod dg)ˣ → ℂ := fun u₁ =>
    (((N / ((dg * s₁' : ℕ) : ℝ) : ℝ) : ℂ)) *
      ∑' k₂ : ℤ,
        𝓕 (dispPhiS : ℝ → ℂ) ((k₂ : ℝ) * N / ((dg * s₁' : ℕ) : ℝ)) *
          ZMod.stdAddChar ((((r_ratio : ZMod dg) * (u₁ : ZMod dg)) * (k₂ : ZMod dg)) *
            (↑(ZMod.unitOfCoprime s₁' hcop1'.symm)⁻¹ : ZMod dg)) *
          kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime dg hcop1')⁻¹ : ZMod s₁')) B₁'
  let T1 : (ZMod dg)ˣ → ℂ := fun u₁ =>
    (((N / ((dg * s₁ : ℕ) : ℝ) : ℝ) : ℂ)) *
      ∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
        𝓕 (dispPhiS : ℝ → ℂ) ((k₁ : ℝ) * N / ((dg * s₁ : ℕ) : ℝ)) *
          ZMod.stdAddChar (((u₁ : ZMod dg) * (k₁ : ZMod dg)) * (↑(ZMod.unitOfCoprime s₁ hcop1.symm)⁻¹ : ZMod dg)) *
          kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime dg hcop1)⁻¹ : ZMod s₁)) B₁
  let T2 : (ZMod dg)ˣ → ℂ := fun u₁ =>
    (((N / ((dg * s₁' : ℕ) : ℝ) : ℝ) : ℂ)) *
      ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
        𝓕 (dispPhiS : ℝ → ℂ) ((k₂ : ℝ) * N / ((dg * s₁' : ℕ) : ℝ)) *
          ZMod.stdAddChar ((((r_ratio : ZMod dg) * (u₁ : ZMod dg)) * (k₂ : ZMod dg)) *
            (↑(ZMod.unitOfCoprime s₁' hcop1'.symm)⁻¹ : ZMod dg)) *
          kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime dg hcop1')⁻¹ : ZMod s₁')) B₁'
  have hLHS : (∑ n₁ ∈ (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime (dg * s₁)),
        ∑ n₁' ∈ (Finset.Icc 1 N_cap).filter (fun n' : ℕ => n'.Coprime (dg * s₁') ∧
            (n' : ZMod dg) = (r_ratio : ZMod dg) * (n₁ : ZMod dg)),
          ((dispPhi ((n₁ : ℝ) / N) : ℝ) : ℂ) * ((dispPhi ((n₁' : ℝ) / N) : ℝ) : ℂ) *
            ZMod.stdAddChar (x_dg * (n₁ : ZMod dg) + y_dg * (n₁ : ZMod dg)⁻¹) *
            ZMod.stdAddChar (B₁ * (n₁ : ZMod s₁)⁻¹) *
            ZMod.stdAddChar (B₁' * (n₁' : ZMod s₁')⁻¹)) =
      ∑ u₁ : (ZMod dg)ˣ, ZMod.stdAddChar (x_dg * (u₁ : ZMod dg) + y_dg * (↑u₁⁻¹ : ZMod dg)) * (S1 u₁ * S2 u₁) := by
    rw [type2_poisson_2d_n1_eq hdg hs1 hs1' hcop1 hcop1' hNpos hNcap r_ratio x_dg y_dg B₁ B₁', Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₁ _ => by dsimp only [S1, S2]; ring
  have hRHS : (((N / ((dg * s₁ : ℕ) : ℝ) : ℝ) : ℂ)) * (((N / ((dg * s₁' : ℕ) : ℝ) : ℝ) : ℂ)) *
        ∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
          ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
            𝓕 (dispPhiS : ℝ → ℂ) ((k₁ : ℝ) * N / ((dg * s₁ : ℕ) : ℝ)) *
              𝓕 (dispPhiS : ℝ → ℂ) ((k₂ : ℝ) * N / ((dg * s₁' : ℕ) : ℝ)) *
              kloostermanSum dg
                (x_dg + (k₁ : ZMod dg) * (↑(ZMod.unitOfCoprime s₁ hcop1.symm)⁻¹ : ZMod dg) +
                  (r_ratio : ZMod dg) * (k₂ : ZMod dg) * (↑(ZMod.unitOfCoprime s₁' hcop1'.symm)⁻¹ : ZMod dg))
                y_dg *
              kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime dg hcop1)⁻¹ : ZMod s₁)) B₁ *
              kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime dg hcop1')⁻¹ : ZMod s₁')) B₁' =
      ∑ u₁ : (ZMod dg)ˣ, ZMod.stdAddChar (x_dg * (u₁ : ZMod dg) + y_dg * (↑u₁⁻¹ : ZMod dg)) * (T1 u₁ * T2 u₁) := by
    symm
    have h1 : (∑ u₁ : (ZMod dg)ˣ, ZMod.stdAddChar (x_dg * (u₁ : ZMod dg) + y_dg * (↑u₁⁻¹ : ZMod dg)) * (T1 u₁ * T2 u₁)) =
        (((N / ((dg * s₁ : ℕ) : ℝ) : ℝ) : ℂ)) * (((N / ((dg * s₁' : ℕ) : ℝ) : ℝ) : ℂ)) *
          ∑ u₁ : (ZMod dg)ˣ, ∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ), ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
            ZMod.stdAddChar (x_dg * (u₁ : ZMod dg) + y_dg * (↑u₁⁻¹ : ZMod dg)) *
              (𝓕 (dispPhiS : ℝ → ℂ) ((k₁ : ℝ) * N / ((dg * s₁ : ℕ) : ℝ)) *
                ZMod.stdAddChar (((u₁ : ZMod dg) * (k₁ : ZMod dg)) * (↑(ZMod.unitOfCoprime s₁ hcop1.symm)⁻¹ : ZMod dg)) *
                kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime dg hcop1)⁻¹ : ZMod s₁)) B₁) *
              (𝓕 (dispPhiS : ℝ → ℂ) ((k₂ : ℝ) * N / ((dg * s₁' : ℕ) : ℝ)) *
                ZMod.stdAddChar ((((r_ratio : ZMod dg) * (u₁ : ZMod dg)) * (k₂ : ZMod dg)) *
                  (↑(ZMod.unitOfCoprime s₁' hcop1'.symm)⁻¹ : ZMod dg)) *
                kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime dg hcop1')⁻¹ : ZMod s₁')) B₁') := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      dsimp only [T1, T2]
      have hexp : ∀ (S : Finset ℤ) (a c₁ c₂ : ℂ) (f g : ℤ → ℂ),
          a * ((c₁ * ∑ k₁ ∈ S, f k₁) * (c₂ * ∑ k₂ ∈ S, g k₂)) =
          c₁ * c₂ * ∑ k₁ ∈ S, ∑ k₂ ∈ S, a * f k₁ * g k₂ := fun S a c₁ c₂ f g => by
        have h2 : ∑ k₁ ∈ S, ∑ k₂ ∈ S, a * f k₁ * g k₂ = a * ((∑ k₁ ∈ S, f k₁) * (∑ k₂ ∈ S, g k₂)) := by
          calc ∑ k₁ ∈ S, ∑ k₂ ∈ S, a * f k₁ * g k₂
              = ∑ k₁ ∈ S, (a * f k₁) * (∑ k₂ ∈ S, g k₂) := Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
            _ = (∑ k₁ ∈ S, a * f k₁) * (∑ k₂ ∈ S, g k₂) := (Finset.sum_mul _ _ _).symm
            _ = a * ((∑ k₁ ∈ S, f k₁) * (∑ k₂ ∈ S, g k₂)) := by rw [← Finset.mul_sum]; ring
        rw [h2]; ring
      exact hexp _ _ _ _ _ _
    rw [h1]; congr 1
    calc ∑ u₁ : (ZMod dg)ˣ, ∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ), ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ), _
        = ∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ), ∑ u₁ : (ZMod dg)ˣ, ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ), _ :=
          Finset.sum_comm
      _ = ∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ), ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ), ∑ u₁ : (ZMod dg)ˣ, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
          have hpull : ∀ (A B C : ℂ) (x_arg : ZMod dg),
              A * kloostermanSum dg x_arg y_dg * B * C =
                ∑ u₁ : (ZMod dg)ˣ, A * ZMod.stdAddChar (x_arg * (u₁ : ZMod dg) + y_dg * (↑u₁⁻¹ : ZMod dg)) * B * C :=
            fun A B C x_arg => by
              unfold kloostermanSum
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          rw [hpull]
          refine Finset.sum_congr rfl fun u₁ _ => ?_
          have hadd : ZMod.stdAddChar (x_dg * (u₁ : ZMod dg) + y_dg * (↑u₁⁻¹ : ZMod dg)) *
              ZMod.stdAddChar (((u₁ : ZMod dg) * (k₁ : ZMod dg)) * (↑(ZMod.unitOfCoprime s₁ hcop1.symm)⁻¹ : ZMod dg)) *
              ZMod.stdAddChar ((((r_ratio : ZMod dg) * (u₁ : ZMod dg)) * (k₂ : ZMod dg)) *
                (↑(ZMod.unitOfCoprime s₁' hcop1'.symm)⁻¹ : ZMod dg)) =
              ZMod.stdAddChar ((x_dg + (k₁ : ZMod dg) * (↑(ZMod.unitOfCoprime s₁ hcop1.symm)⁻¹ : ZMod dg) +
                (r_ratio : ZMod dg) * (k₂ : ZMod dg) * (↑(ZMod.unitOfCoprime s₁' hcop1'.symm)⁻¹ : ZMod dg)) *
                (u₁ : ZMod dg) + y_dg * (↑u₁⁻¹ : ZMod dg)) := by
            rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
          calc _ = (ZMod.stdAddChar (x_dg * (u₁ : ZMod dg) + y_dg * (↑u₁⁻¹ : ZMod dg)) *
                  ZMod.stdAddChar (((u₁ : ZMod dg) * (k₁ : ZMod dg)) * (↑(ZMod.unitOfCoprime s₁ hcop1.symm)⁻¹ : ZMod dg)) *
                  ZMod.stdAddChar ((((r_ratio : ZMod dg) * (u₁ : ZMod dg)) * (k₂ : ZMod dg)) *
                    (↑(ZMod.unitOfCoprime s₁' hcop1'.symm)⁻¹ : ZMod dg))) *
                (𝓕 (dispPhiS : ℝ → ℂ) ((k₁ : ℝ) * N / ((dg * s₁ : ℕ) : ℝ)) *
                  𝓕 (dispPhiS : ℝ → ℂ) ((k₂ : ℝ) * N / ((dg * s₁' : ℕ) : ℝ)) *
                  kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime dg hcop1)⁻¹ : ZMod s₁)) B₁ *
                  kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime dg hcop1')⁻¹ : ZMod s₁')) B₁') := by ring
            _ = _ := by rw [hadd]; ring
  rw [hLHS, hRHS, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  -- Bound each `u₁` term via `S1 * S2 - T1 * T2 = (S1 - T1) * S2 + T1 * (S2 - T2)`!
  have hS1_diff : ∀ u₁ : (ZMod dg)ˣ, ‖S1 u₁ - T1 u₁‖ ≤ 2 * C_tr * (s₁ : ℝ) * T_trunc⁻¹ ^ (K_dec - 1) := by
    intro u₁
    have hsplit : (∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
          𝓕 (dispPhiS : ℝ → ℂ) ((k₁ : ℝ) * N / ((dg * s₁ : ℕ) : ℝ)) *
            ZMod.stdAddChar (((u₁ : ZMod dg) * (k₁ : ZMod dg)) * (↑(ZMod.unitOfCoprime s₁ hcop1.symm)⁻¹ : ZMod dg)) *
            kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime dg hcop1)⁻¹ : ZMod s₁)) B₁) =
        𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSum s₁ 0 B₁ +
          ∑ k₁ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
            𝓕 (dispPhiS : ℝ → ℂ) ((k₁ : ℝ) * N / ((dg * s₁ : ℕ) : ℝ)) *
              ZMod.stdAddChar (((u₁ : ZMod dg) * (k₁ : ZMod dg)) * (↑(ZMod.unitOfCoprime s₁ hcop1.symm)⁻¹ : ZMod dg)) *
              kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime dg hcop1)⁻¹ : ZMod s₁)) B₁ := by
      have herase : (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0) =
          (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).erase 0 := by
        ext k; simp [Finset.mem_filter, Finset.mem_erase, and_comm]
      rw [herase]
      have h0 := (Finset.add_sum_erase (a := (0 : ℤ)) (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ))
        (fun k₁ => 𝓕 (dispPhiS : ℝ → ℂ) ((k₁ : ℝ) * N / ((dg * s₁ : ℕ) : ℝ)) *
          ZMod.stdAddChar (((u₁ : ZMod dg) * (k₁ : ZMod dg)) * (↑(ZMod.unitOfCoprime s₁ hcop1.symm)⁻¹ : ZMod dg)) *
          kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime dg hcop1)⁻¹ : ZMod s₁)) B₁)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).symm
      simpa using h0
    dsimp only [S1, T1]; rw [← mul_sub, hsplit]
    exact type2_poisson_n2_tail_bound hK hC_tr hdec hdg hs1 hcop1 hLG hNpos hT hLG1 (u₁ : ZMod dg) B₁
  have hS2_diff : ∀ u₁ : (ZMod dg)ˣ, ‖S2 u₁ - T2 u₁‖ ≤ 2 * C_tr * (s₁' : ℝ) * T_trunc⁻¹ ^ (K_dec - 1) := by
    intro u₁
    have hsplit : (∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
          𝓕 (dispPhiS : ℝ → ℂ) ((k₂ : ℝ) * N / ((dg * s₁' : ℕ) : ℝ)) *
            ZMod.stdAddChar ((((r_ratio : ZMod dg) * (u₁ : ZMod dg)) * (k₂ : ZMod dg)) *
              (↑(ZMod.unitOfCoprime s₁' hcop1'.symm)⁻¹ : ZMod dg)) *
            kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime dg hcop1')⁻¹ : ZMod s₁')) B₁') =
        𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSum s₁' 0 B₁' +
          ∑ k₂ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
            𝓕 (dispPhiS : ℝ → ℂ) ((k₂ : ℝ) * N / ((dg * s₁' : ℕ) : ℝ)) *
              ZMod.stdAddChar ((((r_ratio : ZMod dg) * (u₁ : ZMod dg)) * (k₂ : ZMod dg)) *
                (↑(ZMod.unitOfCoprime s₁' hcop1'.symm)⁻¹ : ZMod dg)) *
              kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime dg hcop1')⁻¹ : ZMod s₁')) B₁' := by
      have herase : (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0) =
          (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).erase 0 := by
        ext k; simp [Finset.mem_filter, Finset.mem_erase, and_comm]
      rw [herase]
      have h0 := (Finset.add_sum_erase (a := (0 : ℤ)) (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ))
        (fun k₂ => 𝓕 (dispPhiS : ℝ → ℂ) ((k₂ : ℝ) * N / ((dg * s₁' : ℕ) : ℝ)) *
          ZMod.stdAddChar ((((r_ratio : ZMod dg) * (u₁ : ZMod dg)) * (k₂ : ZMod dg)) *
            (↑(ZMod.unitOfCoprime s₁' hcop1'.symm)⁻¹ : ZMod dg)) *
          kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime dg hcop1')⁻¹ : ZMod s₁')) B₁')
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).symm
      simpa using h0
    dsimp only [S2, T2]; rw [← mul_sub, hsplit]
    exact type2_poisson_n2_tail_bound hK hC_tr hdec hdg hs1' hcop1' hLG hNpos hT hLG2
      ((r_ratio : ZMod dg) * (u₁ : ZMod dg)) B₁'
  -- Bound `‖T1 u₁‖ ≤ 3 * C0 * L_G * N / dg` and `‖S2 u₁‖ ≤ 4 * N / dg + 1` (via direct `n₁'` count in `[1, N_cap]`!)
  have hT1_bd : ∀ u₁ : (ZMod dg)ˣ, ‖T1 u₁‖ ≤ 3 * C0 * (L_G : ℝ) * N / (dg : ℝ) := by
    intro u₁
    dsimp only [T1]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hK_triv : ∀ k : ℤ, ‖kloostermanSum s₁ ((k : ZMod s₁) * (↑(ZMod.unitOfCoprime dg hcop1)⁻¹ : ZMod s₁)) B₁‖ ≤ (s₁ : ℝ) := fun k => by
      unfold kloostermanSum
      calc _ ≤ ∑ _x : (ZMod s₁)ˣ, (1 : ℝ) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_stdAddChar _).le)
        _ = (Nat.totient s₁ : ℝ) := by simp [ZMod.card_units_eq_totient]
        _ ≤ (s₁ : ℝ) := by exact_mod_cast Nat.totient_le s₁
    have hcard : ((Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).card : ℝ) ≤ 3 * (L_G : ℝ) := by
      have : (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).card ≤ 3 * L_G := by rw [Int.card_Icc]; omega
      exact_mod_cast this
    have hs1pos : (0 : ℝ) < (s₁ : ℝ) := Nat.cast_pos.mpr hs1
    calc (N / ((dg * s₁ : ℕ) : ℝ)) * ‖∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ), _‖
        ≤ (N / ((dg * s₁ : ℕ) : ℝ)) * (3 * (L_G : ℝ) * (C0 * (s₁ : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
          calc _ ≤ ∑ _k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ), (C0 * (s₁ : ℝ)) := by
                refine Finset.sum_le_sum fun k₁ _ => ?_
                rw [norm_mul, norm_mul, norm_stdAddChar, mul_one]
                exact mul_le_mul (hF0 _) (hK_triv k₁) (norm_nonneg _) hC0.le
            _ = ((Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).card : ℝ) * (C0 * (s₁ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 3 * C0 * (L_G : ℝ) * N / (dg : ℝ) := by push_cast; field_simp [hdgpos.ne', hs1pos.ne']
  have hS2_bd : ∀ u₁ : (ZMod dg)ˣ, ‖S2 u₁‖ ≤ 4 * N / (dg : ℝ) + 1 := by
    intro u₁
    have hback := (type2_poisson_n2_eq hdg hs1' hcop1' hNpos hNcap ((r_ratio : ZMod dg) * (u₁ : ZMod dg)) B₁').2
    dsimp only [S2]; rw [← hback]
    refine (norm_sum_le _ _).trans ?_
    set x0 : ZMod dg := (r_ratio : ZMod dg) * (u₁ : ZMod dg)
    have hpt' : ∀ n₂ ∈ Finset.Icc 1 N_cap,
        ‖if h : n₂.Coprime s₁' ∧ (n₂ : ZMod dg) = x0 then
            ((dispPhi ((n₂ : ℝ) / N) : ℝ) : ℂ) *
              ZMod.stdAddChar (B₁' * (↑(ZMod.unitOfCoprime n₂ h.1)⁻¹ : ZMod s₁'))
          else 0‖ ≤
        if (n₂ : ZMod dg) = x0 ∧ n₂ ≤ ⌊3 * N⌋₊ then (1 : ℝ) else 0 := fun n₂ _ => by
      by_cases h1 : n₂.Coprime s₁' ∧ (n₂ : ZMod dg) = x0
      · rw [dite_eq_left h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (dispPhi_nonneg _),
          norm_stdAddChar, mul_one]
        by_cases hle : n₂ ≤ ⌊3 * N⌋₊
        · rw [ite_eq_left ⟨h1.2, hle⟩]; exact dispPhi_le_one _
        · rw [ite_eq_right (fun h => hle h.2)]
          have hgt : 3 * N < (n₂ : ℝ) := by
            have : ⌊3 * N⌋₊ < n₂ := by omega
            have h1' : (⌊3 * N⌋₊ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast this
            linarith [Nat.lt_floor_add_one (3 * N)]
          have hnot : (n₂ : ℝ) / N ∉ Set.Icc (1 / 2 : ℝ) (5 / 2) := fun hm => by
            have := (div_le_iff₀ hNpos).mp hm.2; linarith
          rw [dispPhi_eq_zero_of_not_mem hnot]
      · rw [dite_eq_right h1, norm_zero]; split_ifs <;> norm_num
    refine (Finset.sum_le_sum hpt').trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : (Finset.Icc 1 N_cap).filter (fun n₂ : ℕ => (n₂ : ZMod dg) = x0 ∧ n₂ ≤ ⌊3 * N⌋₊) ⊆
        (Finset.Icc 0 (⌊3 * N⌋₊ / dg)).image (fun k => x0.val + dg * k) := by
      intro n₂ hn₂
      obtain ⟨_, heq, hle⟩ := Finset.mem_filter.mp hn₂
      have hmod : n₂ % dg = x0.val := by
        have := (ZMod.natCast_eq_natCast_iff' n₂ x0.val dg).mp (by simpa using heq)
        rwa [Nat.mod_eq_of_lt (ZMod.val_lt x0)] at this
      refine Finset.mem_image.mpr ⟨n₂ / dg, Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right hle⟩, ?_⟩
      rw [← hmod, add_comm]; exact Nat.div_add_mod n₂ dg
    have hc : ((Finset.Icc 1 N_cap).filter (fun n₂ : ℕ => (n₂ : ZMod dg) = x0 ∧ n₂ ≤ ⌊3 * N⌋₊)).card ≤
        ⌊3 * N⌋₊ / dg + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.sub_zero]))
    calc (((Finset.Icc 1 N_cap).filter (fun n₂ : ℕ => (n₂ : ZMod dg) = x0 ∧ n₂ ≤ ⌊3 * N⌋₊)).card : ℝ)
        ≤ ((⌊3 * N⌋₊ / dg : ℕ) : ℝ) + 1 := by exact_mod_cast hc
      _ ≤ (⌊3 * N⌋₊ : ℝ) / (dg : ℝ) + 1 := by linarith [Nat.cast_div_le (m := ⌊3 * N⌋₊) (n := dg) (α := ℝ)]
      _ ≤ 3 * N / (dg : ℝ) + 1 := by
          have := div_le_div_of_nonneg_right (Nat.floor_le (by positivity : (0 : ℝ) ≤ 3 * N)) hdgpos.le
          linarith only [this]
      _ ≤ 4 * N / (dg : ℝ) + 1 := by
          have hnn : 0 ≤ N / (dg : ℝ) := by positivity
          have hd : 4 * N / (dg : ℝ) - 3 * N / (dg : ℝ) = N / (dg : ℝ) := by ring
          linarith only [hnn, hd]
  have hper_u : ∀ u₁ : (ZMod dg)ˣ,
      ‖ZMod.stdAddChar (x_dg * (u₁ : ZMod dg) + y_dg * (↑u₁⁻¹ : ZMod dg)) * (S1 u₁ * S2 u₁) -
        ZMod.stdAddChar (x_dg * (u₁ : ZMod dg) + y_dg * (↑u₁⁻¹ : ZMod dg)) * (T1 u₁ * T2 u₁)‖ ≤
      16 * (C0 + 1) * C_tr * (N / (dg : ℝ) + (L_G : ℝ) * N / (dg : ℝ) + 1) *
        ((s₁ : ℝ) + (s₁' : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1) := by
    intro u₁
    have hfac : ZMod.stdAddChar (x_dg * (u₁ : ZMod dg) + y_dg * (↑u₁⁻¹ : ZMod dg)) * (S1 u₁ * S2 u₁) -
        ZMod.stdAddChar (x_dg * (u₁ : ZMod dg) + y_dg * (↑u₁⁻¹ : ZMod dg)) * (T1 u₁ * T2 u₁) =
        ZMod.stdAddChar (x_dg * (u₁ : ZMod dg) + y_dg * (↑u₁⁻¹ : ZMod dg)) *
          ((S1 u₁ - T1 u₁) * S2 u₁ + T1 u₁ * (S2 u₁ - T2 u₁)) := by ring
    rw [hfac, norm_mul, norm_stdAddChar, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul (S1 u₁ - T1 u₁) (S2 u₁), norm_mul (T1 u₁) (S2 u₁ - T2 u₁)]
    have hA : ‖S1 u₁ - T1 u₁‖ * ‖S2 u₁‖ ≤
        (2 * C_tr * (s₁ : ℝ) * T_trunc⁻¹ ^ (K_dec - 1)) * (4 * N / (dg : ℝ) + 1) :=
      mul_le_mul (hS1_diff u₁) (hS2_bd u₁) (norm_nonneg _) (by positivity)
    have hB : ‖T1 u₁‖ * ‖S2 u₁ - T2 u₁‖ ≤
        (3 * C0 * (L_G : ℝ) * N / (dg : ℝ)) * (2 * C_tr * (s₁' : ℝ) * T_trunc⁻¹ ^ (K_dec - 1)) :=
      mul_le_mul (hT1_bd u₁) (hS2_diff u₁) (norm_nonneg _) (by positivity)
    have h1 : (2 * C_tr * (s₁ : ℝ) * T_trunc⁻¹ ^ (K_dec - 1)) * (4 * N / (dg : ℝ) + 1) ≤
        8 * C_tr * (N / (dg : ℝ) + 1) * ((s₁ : ℝ) + (s₁' : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1) := by
      have hs1_le : (s₁ : ℝ) ≤ (s₁ : ℝ) + (s₁' : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s₁']
      have h4_le : 4 * N / (dg : ℝ) + 1 ≤ 4 * (N / (dg : ℝ) + 1) := by
        have : 4 * (N / (dg : ℝ) + 1) = 4 * N / (dg : ℝ) + 4 := by ring
        linarith only [this]
      calc _ ≤ (2 * C_tr * ((s₁ : ℝ) + (s₁' : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1)) * (4 * (N / (dg : ℝ) + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1_le (by positivity)) (by positivity))
              h4_le (by positivity) (by positivity)
        _ = _ := by ring
    have h2 : (3 * C0 * (L_G : ℝ) * N / (dg : ℝ)) * (2 * C_tr * (s₁' : ℝ) * T_trunc⁻¹ ^ (K_dec - 1)) ≤
        6 * C0 * C_tr * ((L_G : ℝ) * N / (dg : ℝ)) * ((s₁ : ℝ) + (s₁' : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1) := by
      have hs1'_le : (s₁' : ℝ) ≤ (s₁ : ℝ) + (s₁' : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s₁]
      calc _ = 6 * C0 * C_tr * ((L_G : ℝ) * N / (dg : ℝ)) * (s₁' : ℝ) * T_trunc⁻¹ ^ (K_dec - 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1'_le (by positivity)) (by positivity)
    have hC1 : 8 * C_tr * (N / (dg : ℝ) + 1) ≤
        8 * (C0 + 1) * C_tr * (N / (dg : ℝ) + (L_G : ℝ) * N / (dg : ℝ) + 1) := by
      have h1' : 1 ≤ C0 + 1 := by linarith
      have h2' : N / (dg : ℝ) + 1 ≤ N / (dg : ℝ) + (L_G : ℝ) * N / (dg : ℝ) + 1 := by
        have : 0 ≤ (L_G : ℝ) * N / (dg : ℝ) := by positivity
        linarith only [this]
      calc 8 * C_tr * (N / (dg : ℝ) + 1) = (8 * C_tr) * (1 * (N / (dg : ℝ) + 1)) := by ring
        _ ≤ (8 * C_tr) * ((C0 + 1) * (N / (dg : ℝ) + (L_G : ℝ) * N / (dg : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1' h2' (by positivity) (by positivity)) (by positivity)
        _ = _ := by ring
    have hC2 : 6 * C0 * C_tr * ((L_G : ℝ) * N / (dg : ℝ)) ≤
        8 * (C0 + 1) * C_tr * (N / (dg : ℝ) + (L_G : ℝ) * N / (dg : ℝ) + 1) := by
      have h1' : 6 * C0 ≤ 8 * (C0 + 1) := by linarith
      have h2' : (L_G : ℝ) * N / (dg : ℝ) ≤ N / (dg : ℝ) + (L_G : ℝ) * N / (dg : ℝ) + 1 := by
        have : 0 ≤ N / (dg : ℝ) + 1 := by positivity
        linarith only [this]
      calc 6 * C0 * C_tr * ((L_G : ℝ) * N / (dg : ℝ)) = C_tr * ((6 * C0) * ((L_G : ℝ) * N / (dg : ℝ))) := by ring
        _ ≤ C_tr * ((8 * (C0 + 1)) * (N / (dg : ℝ) + (L_G : ℝ) * N / (dg : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1' h2' (by positivity) (by positivity)) hC_tr.le
        _ = _ := by ring
    have hA' := (hA.trans h1).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 (by positivity)) (by positivity))
    have hB' := (hB.trans h2).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 (by positivity)) (by positivity))
    have hsum_eq : 8 * (C0 + 1) * C_tr * (N / (dg : ℝ) + (L_G : ℝ) * N / (dg : ℝ) + 1) * ((s₁ : ℝ) + (s₁' : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1) +
        8 * (C0 + 1) * C_tr * (N / (dg : ℝ) + (L_G : ℝ) * N / (dg : ℝ) + 1) * ((s₁ : ℝ) + (s₁' : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1) =
        16 * (C0 + 1) * C_tr * (N / (dg : ℝ) + (L_G : ℝ) * N / (dg : ℝ) + 1) * ((s₁ : ℝ) + (s₁' : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1) := by ring
    exact (add_le_add hA' hB').trans_eq hsum_eq
  have hcard_u : ((Finset.univ : Finset (ZMod dg)ˣ).card : ℝ) ≤ (dg : ℝ) := by
    rw [Finset.card_univ, ZMod.card_units_eq_totient]; exact_mod_cast Nat.totient_le dg
  calc _ ≤ ∑ _u₁ : (ZMod dg)ˣ,
          (16 * (C0 + 1) * C_tr * (N / (dg : ℝ) + (L_G : ℝ) * N / (dg : ℝ) + 1) *
            ((s₁ : ℝ) + (s₁' : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1)) := Finset.sum_le_sum fun u₁ _ => hper_u u₁
    _ = ((Finset.univ : Finset (ZMod dg)ˣ).card : ℝ) *
          (16 * (C0 + 1) * C_tr * (N / (dg : ℝ) + (L_G : ℝ) * N / (dg : ℝ) + 1) *
            ((s₁ : ℝ) + (s₁' : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (dg : ℝ) * (16 * (C0 + 1) * C_tr * (N / (dg : ℝ) + (L_G : ℝ) * N / (dg : ℝ) + 1) *
          ((s₁ : ℝ) + (s₁' : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1)) := mul_le_mul_of_nonneg_right hcard_u (by positivity)
    _ = 16 * (C0 + 1) * C_tr * (dg : ℝ) * (N / (dg : ℝ) + (L_G : ℝ) * N / (dg : ℝ) + 1) *
          ((s₁ : ℝ) + (s₁' : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1) := by ring

/-! ### 3. Harmonic sum, `(d, g)` gcd sum, and `V = 0` Diophantine count -/

/-- Elementary harmonic bound: `∑_{k ∈ Icc 1 M} 1 / k ≤ Real.log M + 1`. -/
theorem sum_inv_Icc_le_log {M : ℕ} (hM : 1 ≤ M) :
    (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) ≤ Real.log (M : ℝ) + 1 := by
  induction M with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hlog_step : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
          Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hm2_pos.ne' hm1_pos.ne']
        have h1 : 1 - ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) = 1 / ((m + 2 : ℕ) : ℝ) := by
          push_cast; field_simp [hm2_pos.ne']; ring
        have hinv : (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))⁻¹ = ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by
          rw [inv_div]
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hm2_pos hm1_pos)
        rw [hinv, h1] at hlog; exact hlog
      linarith [ih hm1, hlog_step]

/-- Divisor-weighted `(d, g)` gcd sum bound:
`∑_{d ∈ [D, 2D]} ∑_{g ∈ [G, 2G)} √(gcd(m, d g)) / (d g)^{3/2} ≤ 4 * τ(m)^2 / √(D G)`. -/
theorem sum_dg_sqrt_gcd_le {m D G : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D) (hG : 1 ≤ G) :
    (∑ d ∈ Finset.Icc D (2 * D), ∑ g ∈ Finset.Ico G (2 * G),
      Real.sqrt ((Nat.gcd m (d * g) : ℕ) : ℝ) / (((d * g : ℕ) : ℝ) * Real.sqrt ((d * g : ℕ) : ℝ))) ≤
    4 * (m.divisors.card : ℝ) ^ 2 / Real.sqrt ((D : ℝ) * (G : ℝ)) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
  have hDGpos : (0 : ℝ) < (D : ℝ) * (G : ℝ) := mul_pos hDpos hGpos
  -- Bound `1 / ((d g) * √(d g)) ≤ 1 / ((D G) * √(D G))` and `√(gcd(m, d g)) ≤ ∑_{u ∣ m, u ∣ d g} √u`!
  have hpt : ∀ d ∈ Finset.Icc D (2 * D), ∀ g ∈ Finset.Ico G (2 * G),
      Real.sqrt ((Nat.gcd m (d * g) : ℕ) : ℝ) / (((d * g : ℕ) : ℝ) * Real.sqrt ((d * g : ℕ) : ℝ)) ≤
      (1 / (((D : ℝ) * (G : ℝ)) * Real.sqrt ((D : ℝ) * (G : ℝ)))) *
        ∑ u ∈ m.divisors, if u ∣ d * g then Real.sqrt (u : ℝ) else 0 := by
    intro d hd g hg
    have hdI := Finset.mem_Icc.mp hd
    have hgI := Finset.mem_Ico.mp hg
    have hdg_ge : (D : ℝ) * (G : ℝ) ≤ ((d * g : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact mul_le_mul (by exact_mod_cast hdI.1) (by exact_mod_cast hgI.1) (by positivity) (by positivity)
    have hden_ge : ((D : ℝ) * (G : ℝ)) * Real.sqrt ((D : ℝ) * (G : ℝ)) ≤
        ((d * g : ℕ) : ℝ) * Real.sqrt ((d * g : ℕ) : ℝ) :=
      mul_le_mul hdg_ge (Real.sqrt_le_sqrt hdg_ge) (Real.sqrt_nonneg _) (by positivity)
    have hmem : Nat.gcd m (d * g) ∈ m.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left m (d * g), Nat.ne_of_gt hm⟩
    have hsum_ge : Real.sqrt ((Nat.gcd m (d * g) : ℕ) : ℝ) ≤
        ∑ u ∈ m.divisors, if u ∣ d * g then Real.sqrt (u : ℝ) else 0 := by
      have h1 := Finset.single_le_sum (f := fun u => if u ∣ d * g then Real.sqrt (u : ℝ) else 0)
        (fun u _ => by split_ifs; exact Real.sqrt_nonneg _; exact le_rfl) hmem
      rwa [ite_eq_left (Nat.gcd_dvd_right m (d * g))] at h1
    calc _ ≤ Real.sqrt ((Nat.gcd m (d * g) : ℕ) : ℝ) / (((D : ℝ) * (G : ℝ)) * Real.sqrt ((D : ℝ) * (G : ℝ))) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hden_ge
      _ = (1 / (((D : ℝ) * (G : ℝ)) * Real.sqrt ((D : ℝ) * (G : ℝ)))) * Real.sqrt ((Nat.gcd m (d * g) : ℕ) : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  calc _ ≤ ∑ d ∈ Finset.Icc D (2 * D), ∑ g ∈ Finset.Ico G (2 * G),
          (1 / (((D : ℝ) * (G : ℝ)) * Real.sqrt ((D : ℝ) * (G : ℝ)))) *
            ∑ u ∈ m.divisors, if u ∣ d * g then Real.sqrt (u : ℝ) else 0 :=
        Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun g hg => hpt d hd g hg
    _ = (1 / (((D : ℝ) * (G : ℝ)) * Real.sqrt ((D : ℝ) * (G : ℝ)))) *
          ∑ u ∈ m.divisors, Real.sqrt (u : ℝ) *
            (((Finset.Icc D (2 * D) ×ˢ Finset.Ico G (2 * G)).filter (fun dg : ℕ × ℕ => u ∣ dg.1 * dg.2)).card : ℝ) := by
        simp_rw [← Finset.mul_sum]; congr 1
        rw [← Finset.sum_product', Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ (1 / (((D : ℝ) * (G : ℝ)) * Real.sqrt ((D : ℝ) * (G : ℝ)))) *
          ∑ u ∈ m.divisors, 4 * (D : ℝ) * (G : ℝ) * (m.divisors.card : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu => ?_) (by positivity)
        have hu1 : 1 ≤ u := Nat.pos_of_mem_divisors hu
        have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu1
        -- Every `(d, g)` with `u ∣ d * g` has `u₁ = gcd u d ∈ u.divisors`, `u₁ ∣ d`, `(u / u₁) ∣ g`!
        have hcard_u : (((Finset.Icc D (2 * D) ×ˢ Finset.Ico G (2 * G)).filter (fun dg : ℕ × ℕ => u ∣ dg.1 * dg.2)).card : ℝ) ≤
            4 * (D : ℝ) * (G : ℝ) * (u.divisors.card : ℝ) / (u : ℝ) := by
          have hsub : (Finset.Icc D (2 * D) ×ˢ Finset.Ico G (2 * G)).filter (fun dg : ℕ × ℕ => u ∣ dg.1 * dg.2) ⊆
              u.divisors.biUnion fun u₁ =>
                ((Finset.Icc D (2 * D)).filter (fun d => u₁ ∣ d)) ×ˢ
                ((Finset.Ico G (2 * G)).filter (fun g => (u / u₁) ∣ g)) := by
            intro dg hdg
            obtain ⟨hdgP, hudvd⟩ := Finset.mem_filter.mp hdg
            obtain ⟨hdI, hgI⟩ := Finset.mem_product.mp hdgP
            set u₁ := Nat.gcd u dg.1
            have hu1_mem : u₁ ∈ u.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left u dg.1, Nat.ne_of_gt hu1⟩
            have hu1_dvd_d : u₁ ∣ dg.1 := Nat.gcd_dvd_right u dg.1
            have hu2_dvd_g : (u / u₁) ∣ dg.2 := by
              have hu1_pos : 1 ≤ u₁ := Nat.gcd_pos_of_pos_left _ hu1
              have hcop : (u / u₁).Coprime (dg.1 / u₁) := Nat.coprime_div_gcd_div_gcd hu1_pos
              have hdvd' : (u / u₁) ∣ (dg.1 / u₁) * dg.2 := by
                obtain ⟨q, hq⟩ := hudvd
                refine ⟨q, ?_⟩
                have h1 : u₁ * ((dg.1 / u₁) * dg.2) = u₁ * ((u / u₁) * q) := by
                  calc u₁ * ((dg.1 / u₁) * dg.2) = (u₁ * (dg.1 / u₁)) * dg.2 := by ring
                    _ = dg.1 * dg.2 := by rw [Nat.mul_div_cancel' hu1_dvd_d]
                    _ = u * q := hq
                    _ = (u₁ * (u / u₁)) * q := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left u dg.1)]
                    _ = u₁ * ((u / u₁) * q) := by ring
                exact Nat.eq_of_mul_eq_mul_left hu1_pos h1
              exact hcop.dvd_of_dvd_mul_left hdvd'
            exact Finset.mem_biUnion.mpr ⟨u₁, hu1_mem, Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨hdI, hu1_dvd_d⟩, Finset.mem_filter.mpr ⟨hgI, hu2_dvd_g⟩⟩⟩
          have hc_le : ((Finset.Icc D (2 * D) ×ˢ Finset.Ico G (2 * G)).filter (fun dg : ℕ × ℕ => u ∣ dg.1 * dg.2)).card ≤
              ∑ u₁ ∈ u.divisors, (2 * D / u₁) * (2 * G / (u / u₁)) := by
            refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u₁ hu₁ => ?_))
            rw [Finset.card_product]
            have hu1_1 : 1 ≤ u₁ := Nat.pos_of_mem_divisors hu₁
            have hu2_1 : 1 ≤ u / u₁ := Nat.div_pos (Nat.le_of_dvd hu1 (Nat.dvd_of_mem_divisors hu₁)) hu1_1
            have hc1 : ((Finset.Icc D (2 * D)).filter (fun d => u₁ ∣ d)).card ≤ 2 * D / u₁ := by
              have hs : (Finset.Icc D (2 * D)).filter (fun d => u₁ ∣ d) ⊆ (Finset.Icc 1 (2 * D / u₁)).image (fun k => u₁ * k) := by
                intro d hd
                obtain ⟨hdI, hdvd⟩ := Finset.mem_filter.mp hd
                have hdB := Finset.mem_Icc.mp hdI
                refine Finset.mem_image.mpr ⟨d / u₁, Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hu1_1,
                  (Nat.le_div_iff_mul_le hu1_1).mpr (by rw [mul_comm, Nat.mul_div_cancel' hdvd]; exact hdB.2)⟩,
                  Nat.mul_div_cancel' hdvd⟩
              exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel]))
            have hc2 : ((Finset.Ico G (2 * G)).filter (fun g => (u / u₁) ∣ g)).card ≤ 2 * G / (u / u₁) := by
              have hs : (Finset.Ico G (2 * G)).filter (fun g => (u / u₁) ∣ g) ⊆ (Finset.Icc 1 (2 * G / (u / u₁))).image (fun k => (u / u₁) * k) := by
                intro g hg
                obtain ⟨hgI, hdvd⟩ := Finset.mem_filter.mp hg
                have hgB := Finset.mem_Ico.mp hgI
                refine Finset.mem_image.mpr ⟨g / (u / u₁), Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hu2_1,
                  (Nat.le_div_iff_mul_le hu2_1).mpr (by rw [mul_comm, Nat.mul_div_cancel' hdvd]; omega)⟩,
                  Nat.mul_div_cancel' hdvd⟩
              exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel]))
            exact Nat.mul_le_mul hc1 hc2
          calc _ ≤ ∑ u₁ ∈ u.divisors, (((2 * D / u₁ : ℕ) : ℝ) * ((2 * G / (u / u₁) : ℕ) : ℝ)) := by
                have hcast : (((Finset.Icc D (2 * D) ×ˢ Finset.Ico G (2 * G)).filter (fun dg : ℕ × ℕ => u ∣ dg.1 * dg.2)).card : ℝ) ≤
                    ((∑ u₁ ∈ u.divisors, (2 * D / u₁) * (2 * G / (u / u₁)) : ℕ) : ℝ) := by exact_mod_cast hc_le
                simpa [Nat.cast_sum, Nat.cast_mul] using hcast
            _ ≤ ∑ _u₁ ∈ u.divisors, (4 * (D : ℝ) * (G : ℝ) / (u : ℝ)) := by
                refine Finset.sum_le_sum fun u₁ hu₁ => ?_
                have hu1_pos : (0 : ℝ) < (u₁ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hu₁)
                have hu2_pos : (0 : ℝ) < ((u / u₁ : ℕ) : ℝ) :=
                  Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd hu1 (Nat.dvd_of_mem_divisors hu₁)) (Nat.pos_of_mem_divisors hu₁))
                have h1 : ((2 * D / u₁ : ℕ) : ℝ) ≤ 2 * (D : ℝ) / (u₁ : ℝ) := by
                  simpa [Nat.cast_mul] using (Nat.cast_div_le (m := 2 * D) (n := u₁) (α := ℝ))
                have h2 : ((2 * G / (u / u₁) : ℕ) : ℝ) ≤ 2 * (G : ℝ) / ((u / u₁ : ℕ) : ℝ) := by
                  simpa [Nat.cast_mul] using (Nat.cast_div_le (m := 2 * G) (n := u / u₁) (α := ℝ))
                have hmul_u : (u₁ : ℝ) * ((u / u₁ : ℕ) : ℝ) = (u : ℝ) := by
                  exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu₁)
                calc _ ≤ (2 * (D : ℝ) / (u₁ : ℝ)) * (2 * (G : ℝ) / ((u / u₁ : ℕ) : ℝ)) :=
                      mul_le_mul h1 h2 (by positivity) (by positivity)
                  _ = 4 * (D : ℝ) * (G : ℝ) / ((u₁ : ℝ) * ((u / u₁ : ℕ) : ℝ)) := by ring
                  _ = 4 * (D : ℝ) * (G : ℝ) / (u : ℝ) := by rw [hmul_u]
            _ = 4 * (D : ℝ) * (G : ℝ) * (u.divisors.card : ℝ) / (u : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
        have hτu : (u.divisors.card : ℝ) ≤ (m.divisors.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hm) (Nat.dvd_of_mem_divisors hu))
        have hsqrt_le : Real.sqrt (u : ℝ) / (u : ℝ) ≤ 1 := by
          rw [div_le_one hu_pos]
          have h1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
          calc Real.sqrt (u : ℝ) ≤ Real.sqrt ((u : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = (u : ℝ) := Real.sqrt_sq hu_pos.le
        calc Real.sqrt (u : ℝ) * _ ≤ Real.sqrt (u : ℝ) * (4 * (D : ℝ) * (G : ℝ) * (u.divisors.card : ℝ) / (u : ℝ)) :=
              mul_le_mul_of_nonneg_left hcard_u (Real.sqrt_nonneg _)
          _ = (Real.sqrt (u : ℝ) / (u : ℝ)) * (4 * (D : ℝ) * (G : ℝ) * (u.divisors.card : ℝ)) := by ring
          _ ≤ 1 * (4 * (D : ℝ) * (G : ℝ) * (m.divisors.card : ℝ)) :=
              mul_le_mul hsqrt_le (mul_le_mul_of_nonneg_left hτu (by positivity)) (by positivity) zero_le_one
          _ = 4 * (D : ℝ) * (G : ℝ) * (m.divisors.card : ℝ) := one_mul _
    _ = (1 / (((D : ℝ) * (G : ℝ)) * Real.sqrt ((D : ℝ) * (G : ℝ)))) *
          ((m.divisors.card : ℝ) * (4 * (D : ℝ) * (G : ℝ) * (m.divisors.card : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 4 * (m.divisors.card : ℝ) ^ 2 / Real.sqrt ((D : ℝ) * (G : ℝ)) := by
        have hsq : Real.sqrt ((D : ℝ) * (G : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hDGpos).ne'
        field_simp [hDpos.ne', hGpos.ne', hsq]

/-- Count of 8-tuples `(s₁, s₁', s₂, s₂', h, h', h₂, h₂')` with `s₁, s₁', s₂, s₂' ∈ [S_min, S_max]`
(`S_max ≤ 8 * S_min`, `H_G ≤ S_max`) and `h, h', h₂, h₂' ∈ [-H_G, H_G] \ {0}` solving
`s₂' * (h * s₁' - h' * s₁) = s₂ * (h₂ * s₁' - h₂' * s₁)`:
at most `128 * S_max ^ 3 * H_G ^ 2 * D_V * (Real.log S_max + 1)` where `D_V` bounds `τ(n)` for `n ≤ 4 * S_max ^ 2 * H_G`. -/
theorem card_V0_solutions_le {S_min S_max H_G : ℕ} {D_V : ℝ}
    (hSmin : 1 ≤ S_min) (hSmax : S_min ≤ S_max) (hSratio : S_max ≤ 8 * S_min)
    (hHG : 1 ≤ H_G) (hHG_le : H_G ≤ S_max) (hDV : 1 ≤ D_V)
    (hτ_V : ∀ m : ℕ, 1 ≤ m → m ≤ 4 * S_max ^ 2 * H_G → (m.divisors.card : ℝ) ≤ D_V) :
    let Hset := (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)
    let Sset := Finset.Icc S_min S_max
    ((((Sset ×ˢ Sset ×ˢ Sset ×ˢ Sset) ×ˢ (Hset ×ˢ Hset ×ˢ Hset ×ˢ Hset)).filter
        (fun x =>
          let s₁ := x.1.1; let s₁' := x.1.2.1; let s₂ := x.1.2.2.1; let s₂' := x.1.2.2.2
          let h := x.2.1; let h' := x.2.2.1; let h₂ := x.2.2.2.1; let h₂' := x.2.2.2.2
          (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) = (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ)))).card : ℝ) ≤
      128 * (S_max : ℝ) ^ 3 * (H_G : ℝ) ^ 2 * D_V * (Real.log (S_max : ℝ) + 1) := by
  intro Hset Sset
  have hSmax1 : 1 ≤ S_max := hSmin.trans hSmax
  have hSpos : (0 : ℝ) < (S_max : ℝ) := Nat.cast_pos.mpr hSmax1
  have hlog_ge : 1 ≤ Real.log (S_max : ℝ) + 1 := by
    have : 0 ≤ Real.log (S_max : ℝ) := Real.log_nonneg (by exact_mod_cast hSmax1)
    linarith
  set All := ((Sset ×ˢ Sset ×ˢ Sset ×ˢ Sset) ×ˢ (Hset ×ˢ Hset ×ˢ Hset ×ˢ Hset)).filter
    (fun x =>
      let s₁ := x.1.1; let s₁' := x.1.2.1; let s₂ := x.1.2.2.1; let s₂' := x.1.2.2.2
      let h := x.2.1; let h' := x.2.2.1; let h₂ := x.2.2.2.1; let h₂' := x.2.2.2.2
      (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) = (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ)))
  set ZeroE := All.filter (fun x => x.2.1 * (x.1.2.1 : ℤ) - x.2.2.1 * (x.1.1 : ℤ) = 0)
  set NonzeroE := All.filter (fun x => x.2.1 * (x.1.2.1 : ℤ) - x.2.2.1 * (x.1.1 : ℤ) ≠ 0)
  have hsplit : (All.card : ℝ) = (ZeroE.card : ℝ) + (NonzeroE.card : ℝ) := by
    have h1 : All.card = ZeroE.card + NonzeroE.card := by
      have hu : All = ZeroE ∪ NonzeroE := (Finset.filter_union_filter_not_eq _ All).symm
      have hd : Disjoint ZeroE NonzeroE := Finset.disjoint_filter_filter_not All All _
      rw [hu, Finset.card_union_of_disjoint hd]
    exact_mod_cast h1
  rw [hsplit]
  -- Helper: `#Hset ≤ 2 * H_G`
  have hHcard : (Hset.card : ℝ) ≤ 2 * (H_G : ℝ) := by
    have hsub : Hset ⊆ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).erase 0 := fun h hh =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hh).2, (Finset.mem_filter.mp hh).1⟩
    have hc : Hset.card ≤ 2 * H_G := by
      calc _ ≤ ((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).erase 0).card := Finset.card_le_card hsub
        _ = (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).card - 1 :=
            Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        _ = 2 * H_G := by rw [Int.card_Icc]; omega
    exact_mod_cast hc
  -- Helper: `#Sset ≤ S_max`
  have hScard : (Sset.card : ℝ) ≤ (S_max : ℝ) := by
    have hc : Sset.card ≤ S_max := by dsimp only [Sset]; rw [Nat.card_Icc]; omega
    exact_mod_cast hc
  -- Subcase 1: `ZeroE` (`h s₁' = h' s₁` and `h₂ s₁' = h₂' s₁`)!
  -- Fix `(s₁, s₁')` (`k = gcd(s₁, s₁')`, `t₁ = s₁ / k`): `t₁ ∣ h` and `t₁ ∣ h₂`, and `h', h₂'` are unique!
  have hZero_bd : (ZeroE.card : ℝ) ≤ 16 * (S_max : ℝ) ^ 3 * (H_G : ℝ) ^ 2 * (Real.log (S_max : ℝ) + 1) := by
    have hcard_eq : (ZeroE.card : ℝ) ≤
        ∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, ∑ _s₂ ∈ Sset, ∑ _s₂' ∈ Sset,
          (4 * (H_G : ℝ) ^ 2 / (((s₁ / Nat.gcd s₁ s₁' : ℕ) : ℝ) ^ 2)) := by
      have hcount_per : ∀ s₁ ∈ Sset, ∀ s₁' ∈ Sset, ∀ s₂ ∈ Sset, ∀ s₂' ∈ Sset,
          (((Hset ×ˢ Hset ×ˢ Hset ×ˢ Hset).filter (fun hh =>
            hh.1 * (s₁' : ℤ) - hh.2.1 * (s₁ : ℤ) = 0 ∧
            (s₂' : ℤ) * (hh.1 * (s₁' : ℤ) - hh.2.1 * (s₁ : ℤ)) =
              (s₂ : ℤ) * (hh.2.2.1 * (s₁' : ℤ) - hh.2.2.2 * (s₁ : ℤ)))).card : ℝ) ≤
          4 * (H_G : ℝ) ^ 2 / (((s₁ / Nat.gcd s₁ s₁' : ℕ) : ℝ) ^ 2) := by
        intro s₁ hs₁ s₁' hs₁' s₂ hs₂ s₂' _
        have hs1_pos : 1 ≤ s₁ := by have := (Finset.mem_Icc.mp hs₁).1; omega
        have hs1'_pos : 1 ≤ s₁' := by have := (Finset.mem_Icc.mp hs₁').1; omega
        have hs2_pos : 1 ≤ s₂ := by have := (Finset.mem_Icc.mp hs₂).1; omega
        set k := Nat.gcd s₁ s₁'
        set t₁ := s₁ / k
        set t₁' := s₁' / k
        have hk_pos : 1 ≤ k := Nat.gcd_pos_of_pos_left _ hs1_pos
        have ht1_pos : 1 ≤ t₁ := Nat.div_pos (Nat.le_of_dvd hs1_pos (Nat.gcd_dvd_left s₁ s₁')) hk_pos
        have hcop_t : t₁.Coprime t₁' := Nat.coprime_div_gcd_div_gcd hk_pos
        -- Every valid `(h, h', h₂, h₂')` has `t₁ ∣ h`, `t₁ ∣ h₂`, and `h', h₂'` uniquely determined by `(h, h₂)`!
        have hinj : Set.InjOn (fun hh : ℤ × ℤ × ℤ × ℤ => (hh.1, hh.2.2.1))
            ((Hset ×ˢ Hset ×ˢ Hset ×ˢ Hset).filter (fun hh =>
              hh.1 * (s₁' : ℤ) - hh.2.1 * (s₁ : ℤ) = 0 ∧
              (s₂' : ℤ) * (hh.1 * (s₁' : ℤ) - hh.2.1 * (s₁ : ℤ)) =
                (s₂ : ℤ) * (hh.2.2.1 * (s₁' : ℤ) - hh.2.2.2 * (s₁ : ℤ)))) := by
          intro x hx y hy hxy
          have h1 := (Finset.mem_filter.mp hx).2
          have h2 := (Finset.mem_filter.mp hy).2
          dsimp only at hxy
          have hf : x.1 = y.1 := (Prod.mk.inj hxy).1
          have hs : x.2.2.1 = y.2.2.1 := (Prod.mk.inj hxy).2
          have h1b : x.2.2.1 * (s₁' : ℤ) - x.2.2.2 * (s₁ : ℤ) = 0 := by
            rw [h1.1, mul_zero] at h1; exact (mul_eq_zero.mp h1.2.symm).resolve_left (by omega)
          have h2b : y.2.2.1 * (s₁' : ℤ) - y.2.2.2 * (s₁ : ℤ) = 0 := by
            rw [h2.1, mul_zero] at h2; exact (mul_eq_zero.mp h2.2.symm).resolve_left (by omega)
          have h'eq : x.2.1 = y.2.1 := by
            have : (x.2.1 - y.2.1) * (s₁ : ℤ) = 0 := by
              have ha := h1.1; have hb := h2.1; rw [hf] at ha; linarith
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by omega))
          have h2'eq : x.2.2.2 = y.2.2.2 := by
            have : (x.2.2.2 - y.2.2.2) * (s₁ : ℤ) = 0 := by rw [hs] at h1b; linarith
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by omega))
          exact Prod.ext hf (Prod.ext h'eq (Prod.ext hs h2'eq))
        have hsub : ((Hset ×ˢ Hset ×ˢ Hset ×ˢ Hset).filter (fun hh =>
              hh.1 * (s₁' : ℤ) - hh.2.1 * (s₁ : ℤ) = 0 ∧
              (s₂' : ℤ) * (hh.1 * (s₁' : ℤ) - hh.2.1 * (s₁ : ℤ)) =
                (s₂ : ℤ) * (hh.2.2.1 * (s₁' : ℤ) - hh.2.2.2 * (s₁ : ℤ)))).image (fun hh => (hh.1, hh.2.2.1)) ⊆
            (Hset.filter (fun h : ℤ => (t₁ : ℤ) ∣ h)) ×ˢ (Hset.filter (fun h : ℤ => (t₁ : ℤ) ∣ h)) := by
          intro p hp
          obtain ⟨hh, hhm, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨hhP, heq1, heq2⟩ := Finset.mem_filter.mp hhm
          have heq2' : hh.2.2.1 * (s₁' : ℤ) - hh.2.2.2 * (s₁ : ℤ) = 0 := by
            rw [heq1, mul_zero] at heq2; exact (mul_eq_zero.mp heq2.symm).resolve_left (by omega)
          have hdvd_fn : ∀ a b : ℤ, a * (s₁' : ℤ) - b * (s₁ : ℤ) = 0 → (t₁ : ℤ) ∣ a := fun a b hab => by
            have hred : a * (t₁' : ℤ) = b * (t₁ : ℤ) := by
              have h1 : (k : ℤ) * (a * (t₁' : ℤ)) = (k : ℤ) * (b * (t₁ : ℤ)) := by
                have hk1 : (k : ℤ) * (t₁ : ℤ) = (s₁ : ℤ) := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left s₁ s₁')
                have hk2 : (k : ℤ) * (t₁' : ℤ) = (s₁' : ℤ) := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right s₁ s₁')
                calc (k : ℤ) * (a * (t₁' : ℤ)) = a * ((k : ℤ) * (t₁' : ℤ)) := by ring
                  _ = a * (s₁' : ℤ) := by rw [hk2]
                  _ = b * (s₁ : ℤ) := sub_eq_zero.mp hab
                  _ = b * ((k : ℤ) * (t₁ : ℤ)) := by rw [← hk1]
                  _ = (k : ℤ) * (b * (t₁ : ℤ)) := by ring
              exact mul_left_cancel₀ (by omega) h1
            have hdvdN : t₁ ∣ a.natAbs * t₁' := by
              have : (t₁ : ℤ) ∣ a * (t₁' : ℤ) := ⟨b, by rw [hred, mul_comm]⟩
              have h2 := Int.natCast_dvd.mp this
              simpa [Int.natAbs_mul] using h2
            exact Int.natCast_dvd.mpr (hcop_t.dvd_of_dvd_mul_right hdvdN)
          have hP1 := (Finset.mem_product.mp hhP).1
          have hP3 := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hhP).2).2).1
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hP1, hdvd_fn hh.1 hh.2.1 heq1⟩,
            Finset.mem_filter.mpr ⟨hP3, hdvd_fn hh.2.2.1 hh.2.2.2 heq2'⟩⟩
        have hH_t1 : ((Hset.filter (fun h : ℤ => (t₁ : ℤ) ∣ h)).card : ℝ) ≤ 2 * (H_G : ℝ) / (t₁ : ℝ) := by
          have hs : Hset.filter (fun h : ℤ => (t₁ : ℤ) ∣ h) ⊆
              (Finset.Icc 1 (H_G / t₁)).image (fun q : ℕ => ((t₁ * q : ℕ) : ℤ)) ∪
              (Finset.Icc 1 (H_G / t₁)).image (fun q : ℕ => -((t₁ * q : ℕ) : ℤ)) := by
            intro h hh
            obtain ⟨hhH, hdvd⟩ := Finset.mem_filter.mp hh
            obtain ⟨hhI, hh0⟩ := Finset.mem_filter.mp hhH
            have hhB := Finset.mem_Icc.mp hhI
            have hdvdN : t₁ ∣ h.natAbs := Int.natCast_dvd.mp hdvd
            have hq1 : 1 ≤ h.natAbs / t₁ := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hh0) hdvdN) ht1_pos
            have hqle : h.natAbs / t₁ ≤ H_G / t₁ := Nat.div_le_div_right (by omega)
            have hqt : t₁ * (h.natAbs / t₁) = h.natAbs := Nat.mul_div_cancel' hdvdN
            by_cases hsgn : 0 ≤ h
            · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨h.natAbs / t₁, Finset.mem_Icc.mpr ⟨hq1, hqle⟩, ?_⟩)
              rw [hqt]; omega
            · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨h.natAbs / t₁, Finset.mem_Icc.mpr ⟨hq1, hqle⟩, ?_⟩)
              rw [hqt]; omega
          have hc : (Hset.filter (fun h : ℤ => (t₁ : ℤ) ∣ h)).card ≤ 2 * (H_G / t₁) := by
            calc _ ≤ _ := Finset.card_le_card hs
              _ ≤ _ + _ := Finset.card_union_le _ _
              _ ≤ (Finset.Icc 1 (H_G / t₁)).card + (Finset.Icc 1 (H_G / t₁)).card :=
                  Nat.add_le_add Finset.card_image_le Finset.card_image_le
              _ = 2 * (H_G / t₁) := by rw [Nat.card_Icc, Nat.add_sub_cancel]; ring
          calc _ ≤ 2 * ((H_G / t₁ : ℕ) : ℝ) := by exact_mod_cast hc
            _ ≤ 2 * ((H_G : ℝ) / (t₁ : ℝ)) := mul_le_mul_of_nonneg_left (Nat.cast_div_le (m := H_G) (n := t₁) (α := ℝ)) two_pos.le
            _ = 2 * (H_G : ℝ) / (t₁ : ℝ) := by ring
        have hcN : ((Hset ×ˢ Hset ×ˢ Hset ×ˢ Hset).filter (fun hh =>
              hh.1 * (s₁' : ℤ) - hh.2.1 * (s₁ : ℤ) = 0 ∧
              (s₂' : ℤ) * (hh.1 * (s₁' : ℤ) - hh.2.1 * (s₁ : ℤ)) =
                (s₂ : ℤ) * (hh.2.2.1 * (s₁' : ℤ) - hh.2.2.2 * (s₁ : ℤ)))).card ≤
            (Hset.filter (fun h : ℤ => (t₁ : ℤ) ∣ h)).card ^ 2 := by
          rw [← Finset.card_image_of_injOn hinj]
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_product, sq])
        calc (((Hset ×ˢ Hset ×ˢ Hset ×ˢ Hset).filter (fun hh =>
              hh.1 * (s₁' : ℤ) - hh.2.1 * (s₁ : ℤ) = 0 ∧
              (s₂' : ℤ) * (hh.1 * (s₁' : ℤ) - hh.2.1 * (s₁ : ℤ)) =
                (s₂ : ℤ) * (hh.2.2.1 * (s₁' : ℤ) - hh.2.2.2 * (s₁ : ℤ)))).card : ℝ)
            ≤ ((Hset.filter (fun h : ℤ => (t₁ : ℤ) ∣ h)).card : ℝ) ^ 2 := by exact_mod_cast hcN
          _ ≤ (2 * (H_G : ℝ) / (t₁ : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hH_t1 2
          _ = 4 * (H_G : ℝ) ^ 2 / (t₁ : ℝ) ^ 2 := by ring
      have hcard_sum : (ZeroE.card : ℝ) =
          ∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, ∑ s₂ ∈ Sset, ∑ s₂' ∈ Sset,
            (((Hset ×ˢ Hset ×ˢ Hset ×ˢ Hset).filter (fun hh =>
              hh.1 * (s₁' : ℤ) - hh.2.1 * (s₁ : ℤ) = 0 ∧
              (s₂' : ℤ) * (hh.1 * (s₁' : ℤ) - hh.2.1 * (s₁ : ℤ)) =
                (s₂ : ℤ) * (hh.2.2.1 * (s₁' : ℤ) - hh.2.2.2 * (s₁ : ℤ)))).card : ℝ) := by
        have hN : ZeroE.card = ∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, ∑ s₂ ∈ Sset, ∑ s₂' ∈ Sset,
            ((Hset ×ˢ Hset ×ˢ Hset ×ˢ Hset).filter (fun hh =>
              hh.1 * (s₁' : ℤ) - hh.2.1 * (s₁ : ℤ) = 0 ∧
              (s₂' : ℤ) * (hh.1 * (s₁' : ℤ) - hh.2.1 * (s₁ : ℤ)) =
                (s₂ : ℤ) * (hh.2.2.1 * (s₁' : ℤ) - hh.2.2.2 * (s₁ : ℤ)))).card := by
          dsimp only [ZeroE, All]
          rw [Finset.filter_filter, Finset.card_filter]
          simp_rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₁' _ =>
            Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun s₂' _ => ?_
          rw [Finset.card_filter]; simp_rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ =>
            Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun h₄ _ => ?_
          by_cases h1 : (s₂' : ℤ) * (h₁ * (s₁' : ℤ) - h₂ * (s₁ : ℤ)) =
              (s₂ : ℤ) * (h₃ * (s₁' : ℤ) - h₄ * (s₁ : ℤ)) <;>
            by_cases h2 : h₁ * (s₁' : ℤ) - h₂ * (s₁ : ℤ) = 0 <;> simp [h1, h2]
        exact_mod_cast hN
      rw [hcard_sum]
      exact Finset.sum_le_sum fun s₁ hs₁ => Finset.sum_le_sum fun s₁' hs₁' =>
        Finset.sum_le_sum fun s₂ hs₂ => Finset.sum_le_sum fun s₂' hs₂' =>
          hcount_per s₁ hs₁ s₁' hs₁' s₂ hs₂ s₂' hs₂'
    -- Sum `4 H_G^2 / (s₁ / gcd(s₁, s₁'))^2` over `(s₁, s₁')` by partitioning on `k = gcd(s₁, s₁')`!
    have hsum_s1s1' : (∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, 1 / (((s₁ / Nat.gcd s₁ s₁' : ℕ) : ℝ) ^ 2)) ≤
        4 * (S_max : ℝ) * (Real.log (S_max : ℝ) + 1) := by
      rw [← Finset.sum_product']
      have hmaps : ∀ p ∈ Sset ×ˢ Sset, Nat.gcd p.1 p.2 ∈ Finset.Icc 1 S_max := fun p hp => by
        have h1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
        exact Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ (by omega), (Nat.gcd_le_left p.2 (by omega)).trans h1.2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hper_k : ∀ k ∈ Finset.Icc 1 S_max,
          (∑ p ∈ (Sset ×ˢ Sset).filter (fun p => Nat.gcd p.1 p.2 = k),
            1 / (((p.1 / Nat.gcd p.1 p.2 : ℕ) : ℝ) ^ 2)) ≤ 4 * (S_max : ℝ) / (k : ℝ) := by
        intro k hk
        have hkI := Finset.mem_Icc.mp hk
        have hk1 : 1 ≤ k := hkI.1
        have hsub : (Sset ×ˢ Sset).filter (fun p => Nat.gcd p.1 p.2 = k) ⊆
            (Finset.Icc 1 (S_max / k) ×ˢ Finset.Icc 1 (S_max / k)).image (fun tt => (k * tt.1, k * tt.2)) := by
          intro p hp
          obtain ⟨hpP, hgcd⟩ := Finset.mem_filter.mp hp
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpP
          have h1I := Finset.mem_Icc.mp h1; have h2I := Finset.mem_Icc.mp h2
          have hd1 : k ∣ p.1 := hgcd ▸ Nat.gcd_dvd_left p.1 p.2
          have hd2 : k ∣ p.2 := hgcd ▸ Nat.gcd_dvd_right p.1 p.2
          refine Finset.mem_image.mpr ⟨(p.1 / k, p.2 / k), Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd1) hk1, Nat.div_le_div_right h1I.2⟩,
             Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd2) hk1, Nat.div_le_div_right h2I.2⟩⟩,
            Prod.ext (Nat.mul_div_cancel' hd1) (Nat.mul_div_cancel' hd2)⟩
        have hinj : Set.InjOn (fun tt : ℕ × ℕ => (k * tt.1, k * tt.2))
            ((Finset.Icc 1 (S_max / k) ×ˢ Finset.Icc 1 (S_max / k) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro x _ y _ heq
          exact Prod.ext (Nat.eq_of_mul_eq_mul_left hk1 (congrArg Prod.fst heq))
            (Nat.eq_of_mul_eq_mul_left hk1 (congrArg Prod.snd heq))
        have hsum_le : (∑ p ∈ (Sset ×ˢ Sset).filter (fun p => Nat.gcd p.1 p.2 = k),
              1 / (((p.1 / Nat.gcd p.1 p.2 : ℕ) : ℝ) ^ 2)) ≤
            ∑ tt ∈ Finset.Icc 1 (S_max / k) ×ˢ Finset.Icc 1 (S_max / k), 1 / ((tt.1 : ℝ) ^ 2) := by
          calc _ = ∑ p ∈ (Sset ×ˢ Sset).filter (fun p => Nat.gcd p.1 p.2 = k), 1 / (((p.1 / k : ℕ) : ℝ) ^ 2) :=
                Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
            _ ≤ ∑ p ∈ (Finset.Icc 1 (S_max / k) ×ˢ Finset.Icc 1 (S_max / k)).image (fun tt => (k * tt.1, k * tt.2)),
                  1 / (((p.1 / k : ℕ) : ℝ) ^ 2) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            _ = ∑ tt ∈ Finset.Icc 1 (S_max / k) ×ˢ Finset.Icc 1 (S_max / k), 1 / (((k * tt.1 / k : ℕ) : ℝ) ^ 2) :=
                Finset.sum_image (fun x hx y hy h => hinj hx hy h)
            _ = _ := Finset.sum_congr rfl fun tt _ => by rw [Nat.mul_div_right _ hk1]
        refine hsum_le.trans ?_
        rw [Finset.sum_product]
        have hinv_sq : (∑ t₁ ∈ Finset.Icc 1 (S_max / k), (1 : ℝ) / ((t₁ : ℝ) ^ 2)) ≤ 2 := by
          cases hq : S_max / k with
          | zero => simp
          | succ m =>
            have h1 := sum_inv_sq_Icc_le (m + 1)
            simpa [one_div] using h1
        have hcard2 : ((Finset.Icc 1 (S_max / k)).card : ℝ) ≤ (S_max : ℝ) / (k : ℝ) := by
          rw [Nat.card_Icc, Nat.add_sub_cancel]
          exact Nat.cast_div_le (m := S_max) (n := k) (α := ℝ)
        calc ∑ t₁ ∈ Finset.Icc 1 (S_max / k), ∑ _t₂ ∈ Finset.Icc 1 (S_max / k), (1 : ℝ) / ((t₁ : ℝ) ^ 2)
            = ((Finset.Icc 1 (S_max / k)).card : ℝ) * ∑ t₁ ∈ Finset.Icc 1 (S_max / k), (1 : ℝ) / ((t₁ : ℝ) ^ 2) := by
              simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          _ ≤ ((S_max : ℝ) / (k : ℝ)) * 2 := mul_le_mul hcard2 hinv_sq (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ ≤ 4 * (S_max : ℝ) / (k : ℝ) := by
              have hnn : 0 ≤ (S_max : ℝ) / (k : ℝ) := by positivity
              have h1 : ((S_max : ℝ) / (k : ℝ)) * 2 = 2 * ((S_max : ℝ) / (k : ℝ)) := by ring
              have h2 : 4 * (S_max : ℝ) / (k : ℝ) = 4 * ((S_max : ℝ) / (k : ℝ)) := by ring
              linarith only [hnn, h1, h2]
      calc _ ≤ ∑ k ∈ Finset.Icc 1 S_max, (4 * (S_max : ℝ) / (k : ℝ)) := Finset.sum_le_sum hper_k
        _ = 4 * (S_max : ℝ) * ∑ k ∈ Finset.Icc 1 S_max, (1 : ℝ) / (k : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 4 * (S_max : ℝ) * (Real.log (S_max : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log hSmax1) (by positivity)
    refine hcard_eq.trans ?_
    calc ∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, ∑ _s₂ ∈ Sset, ∑ _s₂' ∈ Sset, (4 * (H_G : ℝ) ^ 2 / (((s₁ / Nat.gcd s₁ s₁' : ℕ) : ℝ) ^ 2))
        = (Sset.card : ℝ) ^ 2 * (4 * (H_G : ℝ) ^ 2) * ∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, 1 / (((s₁ / Nat.gcd s₁ s₁' : ℕ) : ℝ) ^ 2) := by
          simp_rw [Finset.sum_const, nsmul_eq_mul]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₁' _ => by ring
      _ ≤ ((S_max : ℝ) ^ 2 * (4 * (H_G : ℝ) ^ 2)) * (4 * (S_max : ℝ) * (Real.log (S_max : ℝ) + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hScard 2) (by positivity))
            hsum_s1s1' (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 16 * (S_max : ℝ) ^ 3 * (H_G : ℝ) ^ 2 * (Real.log (S_max : ℝ) + 1) := by ring
  -- Subcase 2: `NonzeroE` (`E₁ = h s₁' - h' s₁ ≠ 0`):
  -- Fix `(s₁, s₁', h, h', s₂')` ⇒ `M₀ = s₂' E₁ ≠ 0` has `≤ D_V` divisors `s₂`, fixing `E₂ = M₀ / s₂`,
  -- and `#(h₂, h₂') ≤ 2 H_G / (s₁ / k) + 1 ≤ 9 k`!
  have hNonzero_bd : (NonzeroE.card : ℝ) ≤ 100 * (S_max : ℝ) ^ 3 * (H_G : ℝ) ^ 2 * D_V * (Real.log (S_max : ℝ) + 1) := by
    have hcount_per : ∀ s₁ ∈ Sset, ∀ s₁' ∈ Sset, ∀ s₂' ∈ Sset, ∀ h ∈ Hset, ∀ h' ∈ Hset,
        (((Sset ×ˢ (Hset ×ˢ Hset)).filter (fun y =>
          h * (s₁' : ℤ) - h' * (s₁ : ℤ) ≠ 0 ∧
          (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) =
            (y.1 : ℤ) * (y.2.1 * (s₁' : ℤ) - y.2.2 * (s₁ : ℤ)))).card : ℝ) ≤
        D_V * (17 * (Nat.gcd s₁ s₁' : ℝ)) := by
      intro s₁ hs₁ s₁' hs₁' s₂' hs₂' h hh h' hh'
      set E₁ : ℤ := h * (s₁' : ℤ) - h' * (s₁ : ℤ)
      by_cases hE1 : E₁ = 0
      · have hemp : (Sset ×ˢ (Hset ×ˢ Hset)).filter (fun y =>
            h * (s₁' : ℤ) - h' * (s₁ : ℤ) ≠ 0 ∧
            (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) =
              (y.1 : ℤ) * (y.2.1 * (s₁' : ℤ) - y.2.2 * (s₁ : ℤ))) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro y _; exact fun hc => hc.1 hE1
        rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
      · have hs1I := Finset.mem_Icc.mp hs₁
        have hs1'I := Finset.mem_Icc.mp hs₁'
        have hs2'I := Finset.mem_Icc.mp hs₂'
        have hhI := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
        have hh'I := Finset.mem_Icc.mp (Finset.mem_filter.mp hh').1
        have hs1_pos : 1 ≤ s₁ := by omega
        have hs2'_pos : 1 ≤ s₂' := by omega
        set M₀ : ℤ := (s₂' : ℤ) * E₁
        have hM0_ne : M₀ ≠ 0 := mul_ne_zero (by omega) hE1
        have hM0_pos : 1 ≤ M₀.natAbs := Int.natAbs_pos.mpr hM0_ne
        have hM0_le : M₀.natAbs ≤ 4 * S_max ^ 2 * H_G := by
          have hE1_le : E₁.natAbs ≤ 2 * S_max * H_G := by
            have h1 : (h * (s₁' : ℤ)).natAbs ≤ H_G * S_max := by
              rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul (by omega) hs1'I.2
            have h2 : (h' * (s₁ : ℤ)).natAbs ≤ H_G * S_max := by
              rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul (by omega) hs1I.2
            have htri : E₁.natAbs ≤ (h * (s₁' : ℤ)).natAbs + (h' * (s₁ : ℤ)).natAbs := by
              dsimp only [E₁]; omega
            nlinarith
          have hM : M₀.natAbs = s₂' * E₁.natAbs := by dsimp only [M₀]; rw [Int.natAbs_mul, Int.natAbs_natCast]
          rw [hM]
          calc s₂' * E₁.natAbs ≤ S_max * (2 * S_max * H_G) := Nat.mul_le_mul hs2'I.2 hE1_le
            _ ≤ 4 * S_max ^ 2 * H_G := by
                have : S_max * (2 * S_max * H_G) = 2 * (S_max ^ 2 * H_G) := by ring
                have : 4 * S_max ^ 2 * H_G = 4 * (S_max ^ 2 * H_G) := by ring
                omega
        -- Partition by `s₂ ∈ M₀.natAbs.divisors` (`≤ D_V` choices); for each `s₂`, `E₂ = M₀ / s₂`, `#(h₂, h₂') ≤ 9 k`!
        have hmaps_s2 : ∀ y ∈ (Sset ×ˢ (Hset ×ˢ Hset)).filter (fun y => E₁ ≠ 0 ∧ M₀ = (y.1 : ℤ) * (y.2.1 * (s₁' : ℤ) - y.2.2 * (s₁ : ℤ))),
            y.1 ∈ M₀.natAbs.divisors := fun y hy => by
          have heq := (Finset.mem_filter.mp hy).2.2
          have hdvd : (y.1 : ℤ) ∣ M₀ := ⟨y.2.1 * (s₁' : ℤ) - y.2.2 * (s₁ : ℤ), heq⟩
          exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hdvd, Nat.ne_of_gt hM0_pos⟩
        have hfib_card : (((Sset ×ˢ (Hset ×ˢ Hset)).filter (fun y => E₁ ≠ 0 ∧ M₀ = (y.1 : ℤ) * (y.2.1 * (s₁' : ℤ) - y.2.2 * (s₁ : ℤ)))).card : ℝ) =
            ∑ s₂ ∈ M₀.natAbs.divisors,
              ((((Sset ×ˢ (Hset ×ˢ Hset)).filter (fun y => E₁ ≠ 0 ∧ M₀ = (y.1 : ℤ) * (y.2.1 * (s₁' : ℤ) - y.2.2 * (s₁ : ℤ)))).filter
                (fun y => y.1 = s₂)).card : ℝ) := by
          have h1 : ((Sset ×ˢ (Hset ×ˢ Hset)).filter (fun y => E₁ ≠ 0 ∧ M₀ = (y.1 : ℤ) * (y.2.1 * (s₁' : ℤ) - y.2.2 * (s₁ : ℤ)))).card =
              ∑ s₂ ∈ M₀.natAbs.divisors,
                (((Sset ×ˢ (Hset ×ˢ Hset)).filter (fun y => E₁ ≠ 0 ∧ M₀ = (y.1 : ℤ) * (y.2.1 * (s₁' : ℤ) - y.2.2 * (s₁ : ℤ)))).filter
                  (fun y => y.1 = s₂)).card := by
            simpa [Finset.sum_const, smul_eq_mul] using
              (Finset.sum_fiberwise_of_maps_to hmaps_s2 (fun _ => (1 : ℕ))).symm
          exact_mod_cast h1
        rw [hfib_card]
        set k := Nat.gcd s₁ s₁'
        have hk_pos : 1 ≤ k := Nat.gcd_pos_of_pos_left _ hs1_pos
        set t₁ := s₁ / k; set t₁' := s₁' / k
        have ht1_pos : 1 ≤ t₁ := Nat.div_pos (Nat.le_of_dvd hs1_pos (Nat.gcd_dvd_left s₁ s₁')) hk_pos
        have hcop_t : t₁.Coprime t₁' := Nat.coprime_div_gcd_div_gcd hk_pos
        have hper_s2 : ∀ s₂ ∈ M₀.natAbs.divisors,
            ((((Sset ×ˢ (Hset ×ˢ Hset)).filter (fun y => E₁ ≠ 0 ∧ M₀ = (y.1 : ℤ) * (y.2.1 * (s₁' : ℤ) - y.2.2 * (s₁ : ℤ)))).filter
              (fun y => y.1 = s₂)).card : ℝ) ≤ 17 * (k : ℝ) := by
          intro s₂ hs₂
          have hs2_pos : 1 ≤ s₂ := Nat.pos_of_mem_divisors hs₂
          set E₂ : ℤ := M₀ / (s₂ : ℤ)
          -- Project `y ↦ y.2.1` (h₂): injective since `s₁ * h₂' = h₂ * s₁' - E₂`!
          have hinj : Set.InjOn (fun y : ℕ × ℤ × ℤ => y.2.1)
              (((Sset ×ˢ (Hset ×ˢ Hset)).filter (fun y => E₁ ≠ 0 ∧ M₀ = (y.1 : ℤ) * (y.2.1 * (s₁' : ℤ) - y.2.2 * (s₁ : ℤ)))).filter
                (fun y => y.1 = s₂)) := by
            intro a ha b hb hab
            have ha1 := (Finset.mem_filter.mp ha).2; have hb1 := (Finset.mem_filter.mp hb).2
            have ha2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.2
            have hb2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.2
            rw [ha1] at ha2; rw [hb1] at hb2
            have heq_diff : a.2.1 * (s₁' : ℤ) - a.2.2 * (s₁ : ℤ) = b.2.1 * (s₁' : ℤ) - b.2.2 * (s₁ : ℤ) :=
              mul_left_cancel₀ (by omega : (s₂ : ℤ) ≠ 0) (ha2.symm.trans hb2)
            dsimp only at hab
            rw [hab] at heq_diff
            have h22 : a.2.2 = b.2.2 := by
              have : (a.2.2 - b.2.2) * (s₁ : ℤ) = 0 := by linarith
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by omega))
            exact Prod.ext (ha1.trans hb1.symm) (Prod.ext hab h22)
          by_cases hk_dvd_E2 : (k : ℤ) ∣ E₂
          · obtain ⟨E₂', hE2'⟩ := hk_dvd_E2
            have hsub : (((Sset ×ˢ (Hset ×ˢ Hset)).filter (fun y => E₁ ≠ 0 ∧ M₀ = (y.1 : ℤ) * (y.2.1 * (s₁' : ℤ) - y.2.2 * (s₁ : ℤ)))).filter
                  (fun y => y.1 = s₂)).image (fun y => y.2.1) ⊆
                (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (fun h₂ : ℤ => (t₁ : ℤ) ∣ (E₂' - (t₁' : ℤ) * h₂)) := by
              intro h₂ hh₂
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hh₂
              have hy1 := (Finset.mem_filter.mp hy).2
              obtain ⟨hyP, _, heqM⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hy).1
              rw [hy1] at heqM
              have hE2_eq : y.2.1 * (s₁' : ℤ) - y.2.2 * (s₁ : ℤ) = E₂ := by
                dsimp only [E₂]; rw [heqM, Int.mul_ediv_cancel_left _ (by omega)]
              have hh2I := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hyP).2).1).1
              refine Finset.mem_filter.mpr ⟨hh2I, ⟨-y.2.2, ?_⟩⟩
              have hmul : (k : ℤ) * (E₂' - (t₁' : ℤ) * y.2.1) = (k : ℤ) * ((t₁ : ℤ) * -y.2.2) := by
                have hk1 : (k : ℤ) * (t₁ : ℤ) = (s₁ : ℤ) := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left s₁ s₁')
                have hk2 : (k : ℤ) * (t₁' : ℤ) = (s₁' : ℤ) := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right s₁ s₁')
                calc (k : ℤ) * (E₂' - (t₁' : ℤ) * y.2.1)
                    = (k : ℤ) * E₂' - ((k : ℤ) * (t₁' : ℤ)) * y.2.1 := by ring
                  _ = E₂ - (s₁' : ℤ) * y.2.1 := by rw [← hE2', hk2]
                  _ = (y.2.1 * (s₁' : ℤ) - y.2.2 * (s₁ : ℤ)) - (s₁' : ℤ) * y.2.1 := by rw [← hE2_eq]
                  _ = -(y.2.2 * (s₁ : ℤ)) := by ring
                  _ = -(y.2.2 * ((k : ℤ) * (t₁ : ℤ))) := by rw [← hk1]
                  _ = (k : ℤ) * ((t₁ : ℤ) * -y.2.2) := by ring
              exact mul_left_cancel₀ (by omega) hmul
            have hcop_Z : IsCoprime (t₁' : ℤ) (t₁ : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_t.symm)
            have hc_le : ((((Sset ×ˢ (Hset ×ˢ Hset)).filter (fun y => E₁ ≠ 0 ∧ M₀ = (y.1 : ℤ) * (y.2.1 * (s₁' : ℤ) - y.2.2 * (s₁ : ℤ)))).filter (fun y => y.1 = s₂)).card : ℝ) ≤
                2 * (H_G : ℝ) / (t₁ : ℝ) + 1 := by
              have hN_le : (((Sset ×ˢ (Hset ×ˢ Hset)).filter (fun y => E₁ ≠ 0 ∧ M₀ = (y.1 : ℤ) * (y.2.1 * (s₁' : ℤ) - y.2.2 * (s₁ : ℤ)))).filter (fun y => y.1 = s₂)).card ≤
                  ((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (fun h₂ : ℤ => (t₁ : ℤ) ∣ (E₂' - (t₁' : ℤ) * h₂))).card := by
                rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
              exact (by exact_mod_cast hN_le : _ ≤ _).trans (card_int_Icc_linear_dvd_le hHG ht1_pos E₂' (t₁' : ℤ) hcop_Z)
            refine hc_le.trans ?_
            have ht1_ge : (S_max : ℝ) / (8 * (k : ℝ)) ≤ (t₁ : ℝ) := by
              rw [div_le_iff₀ (by positivity)]
              have hk1 : (k : ℝ) * (t₁ : ℝ) = (s₁ : ℝ) := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left s₁ s₁')
              have hs1_ge : (S_max : ℝ) ≤ 8 * (s₁ : ℝ) := by exact_mod_cast (hSratio.trans (Nat.mul_le_mul_left 8 hs1I.1))
              linarith only [hk1, hs1_ge]
            have hfrac : 2 * (H_G : ℝ) / (t₁ : ℝ) ≤ 16 * (k : ℝ) := by
              calc 2 * (H_G : ℝ) / (t₁ : ℝ) ≤ 2 * (S_max : ℝ) / ((S_max : ℝ) / (8 * (k : ℝ))) :=
                    div_le_div₀ (by positivity) (by exact_mod_cast (Nat.mul_le_mul_left 2 hHG_le)) (by positivity) ht1_ge
                _ = 16 * (k : ℝ) := by field_simp [hSpos.ne']; try ring
            have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
            linarith only [hfrac, hk_ge1]
          · -- If `¬ k ∣ E₂`, the fiber is empty!
            have hemp : (((Sset ×ˢ (Hset ×ˢ Hset)).filter (fun y => E₁ ≠ 0 ∧ M₀ = (y.1 : ℤ) * (y.2.1 * (s₁' : ℤ) - y.2.2 * (s₁ : ℤ)))).filter (fun y => y.1 = s₂)) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro y hy hys2
              have heqM := (Finset.mem_filter.mp hy).2.2
              rw [hys2] at heqM
              have hE2_eq : y.2.1 * (s₁' : ℤ) - y.2.2 * (s₁ : ℤ) = E₂ := by
                dsimp only [E₂]; rw [heqM, Int.mul_ediv_cancel_left _ (by omega)]
              apply hk_dvd_E2; rw [← hE2_eq]
              exact dvd_sub (dvd_mul_of_dvd_right (by exact_mod_cast Nat.gcd_dvd_right s₁ s₁') _)
                (dvd_mul_of_dvd_right (by exact_mod_cast Nat.gcd_dvd_left s₁ s₁') _)
            rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
        calc _ ≤ ∑ _s₂ ∈ M₀.natAbs.divisors, (17 * (k : ℝ)) := Finset.sum_le_sum hper_s2
          _ = (M₀.natAbs.divisors.card : ℝ) * (17 * (k : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ D_V * (17 * (k : ℝ)) := mul_le_mul_of_nonneg_right (hτ_V M₀.natAbs hM0_pos hM0_le) (by positivity)
    -- Sum `hcount_per` over `(s₁, s₁', s₂', h, h')` using `∑_{s₁, s₁'} gcd(s₁, s₁') ≤ S_max^2 (log S_max + 1)`!
    have hsum_gcd : (∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, (Nat.gcd s₁ s₁' : ℝ)) ≤
        (S_max : ℝ) ^ 2 * (Real.log (S_max : ℝ) + 1) := by
      rw [← Finset.sum_product']
      have hmaps : ∀ p ∈ Sset ×ˢ Sset, Nat.gcd p.1 p.2 ∈ Finset.Icc 1 S_max := fun p hp => by
        have h1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
        exact Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ (by omega), (Nat.gcd_le_left p.2 (by omega)).trans h1.2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hper_k : ∀ k ∈ Finset.Icc 1 S_max,
          (∑ p ∈ (Sset ×ˢ Sset).filter (fun p => Nat.gcd p.1 p.2 = k), (Nat.gcd p.1 p.2 : ℝ)) ≤
          (S_max : ℝ) ^ 2 / (k : ℝ) := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have hconst : (∑ p ∈ (Sset ×ˢ Sset).filter (fun p => Nat.gcd p.1 p.2 = k), (Nat.gcd p.1 p.2 : ℝ)) =
            (((Sset ×ˢ Sset).filter (fun p => Nat.gcd p.1 p.2 = k)).card : ℝ) * (k : ℝ) := by
          calc _ = ∑ _p ∈ (Sset ×ˢ Sset).filter (fun p => Nat.gcd p.1 p.2 = k), (k : ℝ) :=
                Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        rw [hconst]
        have hsub : (Sset ×ˢ Sset).filter (fun p => Nat.gcd p.1 p.2 = k) ⊆
            (Finset.Icc 1 (S_max / k) ×ˢ Finset.Icc 1 (S_max / k)).image (fun tt => (k * tt.1, k * tt.2)) := by
          intro p hp
          obtain ⟨hpP, hgcd⟩ := Finset.mem_filter.mp hp
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpP
          have h1I := Finset.mem_Icc.mp h1; have h2I := Finset.mem_Icc.mp h2
          have hd1 : k ∣ p.1 := hgcd ▸ Nat.gcd_dvd_left p.1 p.2
          have hd2 : k ∣ p.2 := hgcd ▸ Nat.gcd_dvd_right p.1 p.2
          refine Finset.mem_image.mpr ⟨(p.1 / k, p.2 / k), Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd1) hk1, Nat.div_le_div_right h1I.2⟩,
             Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd2) hk1, Nat.div_le_div_right h2I.2⟩⟩,
            Prod.ext (Nat.mul_div_cancel' hd1) (Nat.mul_div_cancel' hd2)⟩
        have hc : ((Sset ×ˢ Sset).filter (fun p => Nat.gcd p.1 p.2 = k)).card ≤ (S_max / k) ^ 2 :=
          (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
            (by rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, sq]))
        calc _ ≤ (((S_max / k : ℕ) : ℝ) ^ 2) * (k : ℝ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
          _ ≤ ((S_max : ℝ) / (k : ℝ)) ^ 2 * (k : ℝ) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_div_le (m := S_max) (n := k) (α := ℝ)) 2) (by positivity)
          _ = (S_max : ℝ) ^ 2 / (k : ℝ) := by field_simp [hkpos.ne']
      calc _ ≤ ∑ k ∈ Finset.Icc 1 S_max, ((S_max : ℝ) ^ 2 / (k : ℝ)) := Finset.sum_le_sum hper_k
        _ = (S_max : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 1 S_max, (1 : ℝ) / (k : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (S_max : ℝ) ^ 2 * (Real.log (S_max : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log hSmax1) (by positivity)
    have hcard_sum : (NonzeroE.card : ℝ) =
        ∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, ∑ s₂' ∈ Sset, ∑ h ∈ Hset, ∑ h' ∈ Hset,
          (((Sset ×ˢ (Hset ×ˢ Hset)).filter (fun y =>
            h * (s₁' : ℤ) - h' * (s₁ : ℤ) ≠ 0 ∧
            (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) =
              (y.1 : ℤ) * (y.2.1 * (s₁' : ℤ) - y.2.2 * (s₁ : ℤ)))).card : ℝ) := by
      have hN : NonzeroE.card = ∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, ∑ s₂' ∈ Sset, ∑ h ∈ Hset, ∑ h' ∈ Hset,
          ((Sset ×ˢ (Hset ×ˢ Hset)).filter (fun y =>
            h * (s₁' : ℤ) - h' * (s₁ : ℤ) ≠ 0 ∧
            (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) =
              (y.1 : ℤ) * (y.2.1 * (s₁' : ℤ) - y.2.2 * (s₁ : ℤ)))).card := by
        dsimp only [NonzeroE, All]
        rw [Finset.filter_filter, Finset.card_filter]
        simp_rw [Finset.sum_product]
        -- Reorder sums cleanly using `Finset.sum_comm`!
        calc ∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, ∑ s₂ ∈ Sset, ∑ s₂' ∈ Sset, ∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ h₂ ∈ Hset, ∑ h₂' ∈ Hset, _
            = ∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, ∑ s₂' ∈ Sset, ∑ s₂ ∈ Sset, ∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ h₂ ∈ Hset, ∑ h₂' ∈ Hset, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, ∑ s₂' ∈ Sset, ∑ h ∈ Hset, ∑ s₂ ∈ Sset, ∑ h' ∈ Hset, ∑ h₂ ∈ Hset, ∑ h₂' ∈ Hset, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, ∑ s₂' ∈ Sset, ∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ s₂ ∈ Sset, ∑ h₂ ∈ Hset, ∑ h₂' ∈ Hset, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₁' _ =>
                Finset.sum_congr rfl fun s₂' _ => Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
              rw [Finset.card_filter]; simp_rw [Finset.sum_product]
              refine Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun h₂' _ => ?_
              by_cases h1 : (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) =
                  (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ)) <;>
                by_cases h2 : h * (s₁' : ℤ) - h' * (s₁ : ℤ) ≠ 0 <;> simp [h1, h2]
      exact_mod_cast hN
    rw [hcard_sum]
    calc _ ≤ ∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, ∑ _s₂' ∈ Sset, ∑ _h ∈ Hset, ∑ _h' ∈ Hset,
            (D_V * (17 * (Nat.gcd s₁ s₁' : ℝ))) :=
          Finset.sum_le_sum fun s₁ hs₁ => Finset.sum_le_sum fun s₁' hs₁' =>
            Finset.sum_le_sum fun s₂' hs₂' => Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun h' hh' =>
              hcount_per s₁ hs₁ s₁' hs₁' s₂' hs₂' h hh h' hh'
      _ = (Sset.card : ℝ) * (Hset.card : ℝ) ^ 2 * (17 * D_V) * ∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, (Nat.gcd s₁ s₁' : ℝ) := by
          simp_rw [Finset.sum_const, nsmul_eq_mul]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₁' _ => by ring
      _ ≤ ((S_max : ℝ) * (2 * (H_G : ℝ)) ^ 2 * (17 * D_V)) * ((S_max : ℝ) ^ 2 * (Real.log (S_max : ℝ) + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hScard (pow_le_pow_left₀ (Nat.cast_nonneg _) hHcard 2)
            (sq_nonneg _) (by positivity)) (by positivity)) hsum_gcd
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
      _ = 68 * (S_max : ℝ) ^ 3 * (H_G : ℝ) ^ 2 * D_V * (Real.log (S_max : ℝ) + 1) := by ring
      _ ≤ 100 * (S_max : ℝ) ^ 3 * (H_G : ℝ) ^ 2 * D_V * (Real.log (S_max : ℝ) + 1) := by
          have : 0 ≤ 32 * (S_max : ℝ) ^ 3 * (H_G : ℝ) ^ 2 * D_V * (Real.log (S_max : ℝ) + 1) := by positivity
          linarith only [this]
  have hZ' : 16 * (S_max : ℝ) ^ 3 * (H_G : ℝ) ^ 2 * (Real.log (S_max : ℝ) + 1) ≤
      16 * (S_max : ℝ) ^ 3 * (H_G : ℝ) ^ 2 * D_V * (Real.log (S_max : ℝ) + 1) := by
    have hL : 16 * (S_max : ℝ) ^ 3 * (H_G : ℝ) ^ 2 * (Real.log (S_max : ℝ) + 1) =
        (16 * (S_max : ℝ) ^ 3 * (H_G : ℝ) ^ 2 * (Real.log (S_max : ℝ) + 1)) * 1 := by ring
    have hR : 16 * (S_max : ℝ) ^ 3 * (H_G : ℝ) ^ 2 * D_V * (Real.log (S_max : ℝ) + 1) =
        (16 * (S_max : ℝ) ^ 3 * (H_G : ℝ) ^ 2 * (Real.log (S_max : ℝ) + 1)) * D_V := by ring
    rw [hL, hR]; exact mul_le_mul_of_nonneg_left hDV (by positivity)
  have h12 : 0 ≤ 12 * (S_max : ℝ) ^ 3 * (H_G : ℝ) ^ 2 * D_V * (Real.log (S_max : ℝ) + 1) := by positivity
  linarith only [hZero_bd, hNonzero_bd, hZ', h12]

end
end MaynardPascadi.Part1Type2S3
