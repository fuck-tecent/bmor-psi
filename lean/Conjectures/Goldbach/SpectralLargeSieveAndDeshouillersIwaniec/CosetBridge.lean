import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.Unfolding
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.LatticeMajorant

/-!
# Bridge between cosets and bottom rows

* `coset_im`, `coset_im_eq_div_normSq`: for a coset `r` with bottom row `(c, d) = cosetRow r`,
  `Im (r.out⁻¹ • z) = imT x y c d = Im z / |c z + d|^2`.
* `coset_tsum_eq`: reindexing of a nonnegative coset sum by the identity coset and the coprime
  rows `(c, d)` with `c ≥ 1`, in the exact index form of `LatticeMajorant.majorant_coprime`.
* `cosetMajorant`: `cosetMajorantStatement κ (25 / κ)` for `0 < κ ≤ 1`.
* `box_majorant`, `box_majorant_deriv`: summable majorants uniform on boxes.
-/

namespace DISoft.SR

open Complex
open scoped UpperHalfPlane MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices

/-! ## Rows of cosets -/

/-- SL(2,ℤ) representative of a coset with positive projective bottom row. -/
noncomputable def cosetRep (r : CosetIdx) : SL(2, ℤ) := gamma0CuspRepresentative 1 1 r

/-- The bottom row `(c, d)` of a coset (normalised: `c > 0`, or `(c, d) = (0, 1)`). -/
noncomputable def cosetRow (r : CosetIdx) : ℤ × ℤ := (gamma0CuspRow 1 1 r).1

theorem cosetRow_eq (r : CosetIdx) : cosetRow r = (cosetRep r 1 0, cosetRep r 1 1) := rfl

theorem cosetRep_smul (r : CosetIdx) (z : ℍ) : cosetRep r • z = r.out⁻¹ • z := by
  have h := gamma0_cusp_representative_smul 1 1 r z
  rwa [one_smul] at h

theorem cosetRow_injective : Function.Injective cosetRow :=
  Subtype.val_injective.comp (gamma0_cusp_row_bijective 1 1).1

theorem cosetRow_coprime (r : CosetIdx) : IsCoprime (cosetRow r).2 (cosetRow r).1 :=
  (gamma0CuspRow 1 1 r).2.2.1

theorem cosetRow_pos (r : CosetIdx) :
    0 < (cosetRow r).1 ∨ (cosetRow r).1 = 0 ∧ (cosetRow r).2 = 1 :=
  (gamma0CuspRow 1 1 r).2.2.2

theorem cosetRow_sq_ge (r : CosetIdx) : (1 : ℝ) ≤ ((cosetRow r).1 : ℝ) ^ 2 + ((cosetRow r).2 : ℝ) ^ 2 := by
  have hcop := cosetRow_coprime r
  have hZ : (1 : ℤ) ≤ (cosetRow r).1 ^ 2 + (cosetRow r).2 ^ 2 := by
    by_contra hlt
    push Not at hlt
    have hc : (cosetRow r).1 = 0 := by nlinarith [sq_nonneg (cosetRow r).1, sq_nonneg (cosetRow r).2]
    have hd : (cosetRow r).2 = 0 := by nlinarith [sq_nonneg (cosetRow r).1, sq_nonneg (cosetRow r).2]
    rw [hc, hd] at hcop
    exact not_isCoprime_zero_zero hcop
  exact_mod_cast hZ

theorem coset_im_eq_div_normSq (r : CosetIdx) (z : ℍ) :
    (r.out⁻¹ • z).im =
      z.im / Complex.normSq ((((cosetRow r).1 : ℤ) : ℂ) * (z : ℂ) + (((cosetRow r).2 : ℤ) : ℂ)) := by
  rw [← cosetRep_smul, ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  rfl

theorem coset_im (r : CosetIdx) (z : ℍ) :
    (r.out⁻¹ • z).im = imT z.re z.im (cosetRow r).1 (cosetRow r).2 := by
  rw [coset_im_eq_div_normSq, imT, Complex.normSq_apply]
  congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  ring

/-! ## Reindexing -/

/-- Index type of the library's splice: the identity coset, then pairs `(c, d)`, `c ≥ 1`. -/
abbrev SpliceIdx : Type := cuspZeroRowType 1 1 ⊕ (Σ c : ℕ, cuspPositiveRowType 1 1 (c + 1))

theorem cosetRow_splice (v : SpliceIdx) :
    cosetRow (gamma0CuspCosetSplice 1 1 v) = (spliceProjectiveCuspRows 1 1 v).1 :=
  congrArg Subtype.val (gamma0_cusp_row_coset_splice 1 1 v)

/-- Reindexing of a nonnegative coset sum: identity coset plus coprime rows `(c, d)`, `c ≥ 1`
(each class `±(c, d)` counted once, with `c = n + 1 > 0`). -/
theorem coset_tsum_eq (F : ℝ → ℝ) (hF : ∀ t, 0 < t → 0 ≤ F t) (z : ℍ) :
    (Summable (fun r : CosetIdx => F ((r.out⁻¹ • z).im)) ↔
      (∀ n : ℕ, Summable (fun d : ℤ =>
        if Int.gcd ((n : ℤ) + 1) d = 1 then F (imT z.re z.im ((n : ℤ) + 1) d) else 0)) ∧
      Summable (fun n : ℕ => ∑' d : ℤ,
        if Int.gcd ((n : ℤ) + 1) d = 1 then F (imT z.re z.im ((n : ℤ) + 1) d) else 0)) ∧
    (Summable (fun r : CosetIdx => F ((r.out⁻¹ • z).im)) →
      ∑' r : CosetIdx, F ((r.out⁻¹ • z).im) = F z.im + ∑' n : ℕ, ∑' d : ℤ,
        (if Int.gcd ((n : ℤ) + 1) d = 1 then F (imT z.re z.im ((n : ℤ) + 1) d) else 0)) := by
  classical
  let f : CosetIdx → ℝ := fun r => F ((r.out⁻¹ • z).im)
  let g : ℕ → ℤ → ℝ := fun n d =>
    if Int.gcd ((n : ℤ) + 1) d = 1 then F (imT z.re z.im ((n : ℤ) + 1) d) else 0
  let S : ℕ → Set ℤ := fun c => {d | Int.gcd ((c : ℤ) + 1) d = 1}
  let h : ℕ → ℤ → ℝ := fun c d => F (imT z.re z.im ((c : ℤ) + 1) d)
  have hf0 : ∀ r, 0 ≤ f r := fun r => hF _ (UpperHalfPlane.im_pos _)
  have hinl : ∀ u, f (gamma0CuspCosetSplice 1 1 (Sum.inl u)) = F z.im := by
    intro u
    change F (((gamma0CuspCosetSplice 1 1 (Sum.inl u)).out⁻¹ • z).im) = F z.im
    rw [coset_im, cosetRow_splice]
    congr 1
    change imT z.re z.im 0 1 = z.im
    simp [imT]
  have hinr : ∀ c (d : cuspPositiveRowType 1 1 (c + 1)),
      f (gamma0CuspCosetSplice 1 1 (Sum.inr ⟨c, d⟩)) = h c d.1 := by
    intro c d
    change F (((gamma0CuspCosetSplice 1 1 (Sum.inr ⟨c, d⟩)).out⁻¹ • z).im) =
      F (imT z.re z.im ((c : ℤ) + 1) d.1)
    rw [coset_im, cosetRow_splice]
    congr 1
  have hmem : ∀ (c : ℕ) (d : ℤ), (((1 : ℕ) : ℤ) ∣ ((c + 1 : ℕ) : ℤ) * (1 : SL(2, ℤ)) 1 1 -
      d * (1 : SL(2, ℤ)) 1 0 ∧ IsCoprime d ((c + 1 : ℕ) : ℤ)) ↔ d ∈ S c := by
    intro c d
    change _ ↔ Int.gcd ((c : ℤ) + 1) d = 1
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm, Nat.cast_succ]
    exact ⟨fun hh => hh.2, fun hh => ⟨by simp, hh⟩⟩
  let E : ∀ c : ℕ, cuspPositiveRowType 1 1 (c + 1) ≃ S c := fun c => Equiv.subtypeEquivRight (hmem c)
  have hind : ∀ c, (S c).indicator (h c) = g c := by
    intro c
    funext d
    by_cases hd : Int.gcd ((c : ℤ) + 1) d = 1
    · rw [Set.indicator_of_mem (show d ∈ S c from hd)]
      change h c d = if Int.gcd ((c : ℤ) + 1) d = 1 then h c d else 0
      rw [if_pos hd]
    · rw [Set.indicator_of_notMem (show d ∉ S c from hd)]
      change (0 : ℝ) = if Int.gcd ((c : ℤ) + 1) d = 1 then h c d else 0
      rw [if_neg hd]
  have hfibS : ∀ c, Summable (fun d : cuspPositiveRowType 1 1 (c + 1) =>
      f (gamma0CuspCosetSplice 1 1 (Sum.inr ⟨c, d⟩))) ↔ Summable (g c) := by
    intro c
    have e1 : (fun d : cuspPositiveRowType 1 1 (c + 1) =>
        f (gamma0CuspCosetSplice 1 1 (Sum.inr ⟨c, d⟩))) = (fun x : S c => h c x.1) ∘ E c :=
      funext fun d => hinr c d
    rw [e1, (E c).summable_iff, ← hind c]
    exact summable_subtype_iff_indicator (f := h c) (s := S c)
  have htfib : ∀ c, ∑' d : cuspPositiveRowType 1 1 (c + 1),
      f (gamma0CuspCosetSplice 1 1 (Sum.inr ⟨c, d⟩)) = ∑' d, g c d := by
    intro c
    calc ∑' d : cuspPositiveRowType 1 1 (c + 1), f (gamma0CuspCosetSplice 1 1 (Sum.inr ⟨c, d⟩))
        = ∑' d : cuspPositiveRowType 1 1 (c + 1), (fun x : S c => h c x.1) (E c d) :=
          tsum_congr (fun d => hinr c d)
      _ = ∑' x : S c, h c x.1 := (E c).tsum_eq (fun x : S c => h c x.1)
      _ = ∑' d, (S c).indicator (h c) d := tsum_subtype (S c) (h c)
      _ = ∑' d, g c d := by rw [hind c]
  let G : SpliceIdx → ℝ := fun v => f (gamma0CuspCosetSplice 1 1 v)
  have hG0 : ∀ v, 0 ≤ G v := fun v => hf0 _
  have hfG : Summable f ↔ Summable G := ((gamma0CuspCosetSplice 1 1).summable_iff (f := f)).symm
  have hGinr : Summable G ↔ Summable (G ∘ Sum.inr) :=
    ⟨fun hs => hs.comp_injective Sum.inr_injective,
      fun hs => Summable.sum G Summable.of_finite hs⟩
  have hsig : Summable (G ∘ Sum.inr) ↔ (∀ c, Summable fun d => (G ∘ Sum.inr) ⟨c, d⟩) ∧
      Summable fun c => ∑' d, (G ∘ Sum.inr) ⟨c, d⟩ :=
    summable_sigma_of_nonneg (fun p => hG0 _)
  have hout : (fun c => ∑' d, (G ∘ Sum.inr) ⟨c, d⟩) = fun c => ∑' d, g c d := funext htfib
  refine ⟨⟨fun hs => ?_, fun hs => ?_⟩, fun hs => ?_⟩
  · obtain ⟨h1, h2⟩ := hsig.1 (hGinr.1 (hfG.1 hs))
    rw [hout] at h2
    exact ⟨fun c => (hfibS c).1 (h1 c), h2⟩
  · obtain ⟨h1, h2⟩ := hs
    have h2' : Summable fun c => ∑' d, (G ∘ Sum.inr) ⟨c, d⟩ := by rw [hout]; exact h2
    exact hfG.2 (hGinr.2 (hsig.2 ⟨fun c => (hfibS c).2 (h1 c), h2'⟩))
  · have hG : Summable G := hfG.1 hs
    have h1 : Summable (G ∘ Sum.inl) := Summable.of_finite
    have h2 : Summable (G ∘ Sum.inr) := hGinr.1 hG
    have hz : ∑' u, G (Sum.inl u) = F z.im := by
      rw [tsum_eq_single ⟨(), by simp⟩ (fun b hb => (hb (Subsingleton.elim _ _)).elim)]
      exact hinl _
    have hs2 : ∑' p, G (Sum.inr p) = ∑' n, ∑' d, g n d :=
      (Summable.tsum_sigma h2).trans (tsum_congr htfib)
    calc ∑' r, f r = ∑' v, G v := ((gamma0CuspCosetSplice 1 1).tsum_eq f).symm
      _ = ∑' u, G (Sum.inl u) + ∑' p, G (Sum.inr p) := Summable.tsum_sum h1 h2
      _ = F z.im + ∑' n, ∑' d, g n d := by rw [hz, hs2]

/-! ## The coset majorant of B.1 step 6 -/

theorem cosetMajorant (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) : cosetMajorantStatement κ (25 / κ) := by
  intro z hz
  have hy : Real.sqrt 3 / 2 ≤ z.im := im_ge_of_mem_fd (ModularGroup.fdo_subset_fd hz)
  obtain ⟨h1, h2, h3⟩ := majorant_coprime (x := z.re) hy hκ0 hκ1
  have hF : ∀ t : ℝ, 0 < t → 0 ≤ min 1 t ^ (1 + κ) := fun t ht =>
    Real.rpow_nonneg (le_min zero_le_one ht.le) _
  obtain ⟨hiff, heq⟩ := coset_tsum_eq (fun t => min 1 t ^ (1 + κ)) hF z
  have hs : Summable (fun r : CosetIdx => min 1 ((r.out⁻¹ • z).im) ^ (1 + κ)) := hiff.2 ⟨h1, h2⟩
  refine ⟨hs, ?_⟩
  have hF1 : min 1 z.im ^ (1 + κ) ≤ 1 :=
    Real.rpow_le_one (le_min zero_le_one z.im_pos.le) (min_le_left _ _) (by linarith)
  have he := heq hs
  calc ∑' r : CosetIdx, min 1 ((r.out⁻¹ • z).im) ^ (1 + κ)
      = min 1 z.im ^ (1 + κ) + ∑' n : ℕ, ∑' d : ℤ,
        (if Int.gcd ((n : ℤ) + 1) d = 1 then min 1 (imT z.re z.im ((n : ℤ) + 1) d) ^ (1 + κ)
          else 0) := he
    _ ≤ 1 + ∑' n : ℕ, ∑' d : ℤ,
        (if Int.gcd ((n : ℤ) + 1) d = 1 then min 1 (imT z.re z.im ((n : ℤ) + 1) d) ^ (1 + κ)
          else 0) := add_le_add hF1 le_rfl
    _ ≤ 25 / κ := h3

/-! ## Box-uniform majorants -/

/-- `(c x + d)^2 + c^2 y^2 ≥ y^2 (c^2 + d^2) / (1 + x^2 + y^2)`, multiplied out. -/
theorem quad_form_ge (x y c d : ℝ) :
    y ^ 2 * (c ^ 2 + d ^ 2) ≤ (1 + x ^ 2 + y ^ 2) * ((c * x + d) ^ 2 + c ^ 2 * y ^ 2) := by
  have key : (1 + x ^ 2 + y ^ 2) * ((c * x + d) ^ 2 + c ^ 2 * y ^ 2) - y ^ 2 * (c ^ 2 + d ^ 2) =
      (c * x + d) ^ 2 + (x * (c * x + d) + c * y ^ 2) ^ 2 := by ring
  nlinarith [sq_nonneg (c * x + d), sq_nonneg (x * (c * x + d) + c * y ^ 2)]

/-- On a box, `imT x y c d ≤ K / (1 + c^2 + d^2)` for nonzero rows. -/
theorem imT_le_box {x y c d a A : ℝ} (ha : 0 < a) (hx : |x| ≤ A) (hya : a ≤ y) (hyA : y ≤ A)
    (hcd : 1 ≤ c ^ 2 + d ^ 2) :
    y / ((c * x + d) ^ 2 + c ^ 2 * y ^ 2) ≤ (2 * (1 + 2 * A ^ 2) / a) / (1 + c ^ 2 + d ^ 2) := by
  have hy : 0 < y := lt_of_lt_of_le ha hya
  have hT : 0 < 1 + x ^ 2 + y ^ 2 := by positivity
  have hq := quad_form_ge x y c d
  have hQ : 0 < (c * x + d) ^ 2 + c ^ 2 * y ^ 2 := by
    by_contra hn
    push Not at hn
    have : y ^ 2 * (c ^ 2 + d ^ 2) ≤ 0 := by nlinarith
    nlinarith [sq_pos_of_pos hy]
  have hx2 : x ^ 2 ≤ A ^ 2 := by
    have := sq_abs x
    nlinarith [abs_nonneg x]
  have hy2 : y ^ 2 ≤ A ^ 2 := by nlinarith
  rw [div_le_div_iff₀ hQ (by positivity)]
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  -- y * (1 + c^2 + d^2) * a ≤ 2 (1 + 2A^2) Q
  have h1 : y * (1 + c ^ 2 + d ^ 2) * a ≤ y * (2 * (c ^ 2 + d ^ 2)) * y := by
    have : 1 + c ^ 2 + d ^ 2 ≤ 2 * (c ^ 2 + d ^ 2) := by linarith
    calc y * (1 + c ^ 2 + d ^ 2) * a ≤ y * (2 * (c ^ 2 + d ^ 2)) * a := by gcongr
      _ ≤ y * (2 * (c ^ 2 + d ^ 2)) * y := by gcongr
  have h2 : y * (2 * (c ^ 2 + d ^ 2)) * y ≤ 2 * ((1 + x ^ 2 + y ^ 2) * ((c * x + d) ^ 2 + c ^ 2 * y ^ 2)) := by
    nlinarith
  have h3 : 2 * ((1 + x ^ 2 + y ^ 2) * ((c * x + d) ^ 2 + c ^ 2 * y ^ 2)) ≤
      2 * (1 + 2 * A ^ 2) * ((c * x + d) ^ 2 + c ^ 2 * y ^ 2) := by
    have : 1 + x ^ 2 + y ^ 2 ≤ 1 + 2 * A ^ 2 := by linarith
    nlinarith
  linarith

/-- Summability of `n ↦ 1 / (1 + n^2)^(σ/2)` over `ℤ` for `σ > 1`. -/
theorem summable_int_one_add_sq_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℤ => 1 / (1 + (n : ℝ) ^ 2) ^ (σ / 2)) := by
  classical
  have hB : Summable (fun n : ℤ => |(n : ℝ)| ^ (-σ) + if n = 0 then (1 : ℝ) else 0) :=
    (Real.summable_abs_int_rpow hσ).add (summable_of_ne_finset_zero (s := {0})
      (fun n hn => by
        have : n ≠ 0 := by simpa using hn
        simp [this]))
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hB
  by_cases hn : n = 0
  · subst hn
    have : (0 : ℝ) ≤ |((0 : ℤ) : ℝ)| ^ (-σ) := Real.rpow_nonneg (abs_nonneg _) _
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.one_rpow, div_one, if_true] at this ⊢
    linarith
  · rw [if_neg hn, add_zero]
    have hpos : 0 < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
    have e1 : |(n : ℝ)| ^ (-σ) = 1 / (|(n : ℝ)| ^ 2) ^ (σ / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, Real.rpow_neg hpos.le, one_div]
      congr 2
      push_cast
      ring
    rw [e1]
    apply one_div_le_one_div_of_le (by positivity)
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    rw [sq_abs]
    linarith

/-- Box-uniform majorant (blueprint LatticeMajorant (a)), with the explicit bound
`Im (r.out⁻¹ • z) ≤ K / (1 + c^2 + d^2)` built in. -/
noncomputable def boxU (σ a A : ℝ) (r : CosetIdx) : ℝ :=
  (2 * (1 + 2 * A ^ 2) / a) ^ σ *
    (1 / (1 + ((cosetRow r).1 : ℝ) ^ 2) ^ (σ / 2) * (1 / (1 + ((cosetRow r).2 : ℝ) ^ 2) ^ (σ / 2)))

theorem box_majorant_aux {σ a A : ℝ} (hσ : 1 < σ) (ha : 0 < a) :
    Summable (boxU σ a A) ∧
    ∀ (r : CosetIdx) (z : ℍ), |z.re| ≤ A → a ≤ z.im → z.im ≤ A →
      (r.out⁻¹ • z).im ≤ 2 * (1 + 2 * A ^ 2) / a ∧ (r.out⁻¹ • z).im ^ σ ≤ boxU σ a A r := by
  set K : ℝ := 2 * (1 + 2 * A ^ 2) / a with hK
  have hK0 : 0 < K := by positivity
  let w : ℤ → ℝ := fun n => 1 / (1 + (n : ℝ) ^ 2) ^ (σ / 2)
  have hw : Summable w := summable_int_one_add_sq_rpow hσ
  have hw0 : 0 ≤ w := fun n => by positivity
  have hprod : Summable (fun p : ℤ × ℤ => w p.1 * w p.2) := hw.mul_of_nonneg hw hw0 hw0
  refine ⟨(hprod.comp_injective cosetRow_injective).mul_left (K ^ σ), ?_⟩
  intro r z hx hya hyA
  unfold boxU
  set c : ℝ := ((cosetRow r).1 : ℝ)
  set d : ℝ := ((cosetRow r).2 : ℝ)
  have hcd : 1 ≤ c ^ 2 + d ^ 2 := cosetRow_sq_ge r
  have hy : 0 < z.im := z.im_pos
  have hS : 0 < 1 + c ^ 2 + d ^ 2 := by positivity
  have hle : (r.out⁻¹ • z).im ≤ K / (1 + c ^ 2 + d ^ 2) := by
    rw [coset_im]
    exact imT_le_box ha hx hya hyA hcd
  have h0 : 0 ≤ (r.out⁻¹ • z).im := (UpperHalfPlane.im_pos _).le
  refine ⟨hle.trans (div_le_self hK0.le (by linarith)), ?_⟩
  have h1 : (r.out⁻¹ • z).im ^ σ ≤ K ^ σ / (1 + c ^ 2 + d ^ 2) ^ σ := by
    rw [← Real.div_rpow hK0.le hS.le]
    exact Real.rpow_le_rpow h0 hle (by linarith)
  refine h1.trans ?_
  have hP : 0 < (1 + c ^ 2) ^ (σ / 2) * (1 + d ^ 2) ^ (σ / 2) := by positivity
  have h2 : (1 + c ^ 2) ^ (σ / 2) * (1 + d ^ 2) ^ (σ / 2) ≤ (1 + c ^ 2 + d ^ 2) ^ σ := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have e : (1 + c ^ 2 + d ^ 2) ^ σ = ((1 + c ^ 2 + d ^ 2) ^ 2) ^ (σ / 2) := by
      rw [← Real.rpow_natCast (1 + c ^ 2 + d ^ 2) 2, ← Real.rpow_mul hS.le]
      congr 1
      push_cast
      ring
    rw [e]
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    nlinarith [sq_nonneg c, sq_nonneg d, mul_nonneg (sq_nonneg c) (sq_nonneg d)]
  calc K ^ σ / (1 + c ^ 2 + d ^ 2) ^ σ ≤ K ^ σ / ((1 + c ^ 2) ^ (σ / 2) * (1 + d ^ 2) ^ (σ / 2)) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hK0.le _) hP h2
    _ = K ^ σ * (1 / (1 + c ^ 2) ^ (σ / 2) * (1 / (1 + d ^ 2) ^ (σ / 2))) := by
        field_simp

/-- Box-uniform majorant (blueprint LatticeMajorant (a)). -/
theorem box_majorant {σ a A : ℝ} (hσ : 1 < σ) (ha : 0 < a) :
    ∃ u : CosetIdx → ℝ, Summable u ∧ ∀ (r : CosetIdx) (z : ℍ),
      |z.re| ≤ A → a ≤ z.im → z.im ≤ A → (r.out⁻¹ • z).im ^ σ ≤ u r := by
  obtain ⟨hs, hb⟩ := box_majorant_aux (A := A) hσ ha
  exact ⟨_, hs, fun r z hx hya hyA => (hb r z hx hya hyA).2⟩

/-- Box-uniform majorant with the derivative factor of section 3.13:
`Im(γz)^σ (1 + B Im(γz)) / Im z` for any `B ≥ 0` (e.g. `B = 2πm`). -/
theorem box_majorant_deriv {σ a A B : ℝ} (hσ : 1 < σ) (ha : 0 < a) (hB : 0 ≤ B) :
    ∃ u : CosetIdx → ℝ, Summable u ∧ ∀ (r : CosetIdx) (z : ℍ),
      |z.re| ≤ A → a ≤ z.im → z.im ≤ A →
        (r.out⁻¹ • z).im ^ σ * (1 + B * (r.out⁻¹ • z).im) / z.im ≤ u r := by
  obtain ⟨hs, hb⟩ := box_majorant_aux (A := A) hσ ha
  set K : ℝ := 2 * (1 + 2 * A ^ 2) / a
  refine ⟨_, hs.mul_left ((1 + B * K) / a), fun r z hx hya hyA => ?_⟩
  obtain ⟨hK, hu⟩ := hb r z hx hya hyA
  have h0 : 0 ≤ (r.out⁻¹ • z).im := (UpperHalfPlane.im_pos _).le
  have hy : 0 < z.im := z.im_pos
  show _ ≤ (1 + B * K) / a * boxU σ a A r
  generalize boxU σ a A r = U at hu ⊢
  generalize (r.out⁻¹ • z).im = t at hK hu h0 ⊢
  have hp : 0 ≤ t ^ σ := Real.rpow_nonneg h0 _
  have hU : 0 ≤ U := hp.trans hu
  have h1 : 1 + B * t ≤ 1 + B * K := by gcongr
  have h1' : 0 ≤ 1 + B * t := by positivity
  have hBK : 0 ≤ 1 + B * K := h1'.trans h1
  rw [div_le_iff₀ hy]
  calc t ^ σ * (1 + B * t) ≤ U * (1 + B * K) := mul_le_mul hu h1 h1' hU
    _ = (1 + B * K) / a * U * a := by field_simp
    _ ≤ (1 + B * K) / a * U * z.im :=
        mul_le_mul_of_nonneg_left hya (mul_nonneg (div_nonneg hBK ha.le) hU)

end DISoft.SR
