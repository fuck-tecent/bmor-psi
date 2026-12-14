import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.APDefs

/-!
# Type I estimates for a moving even residue

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 005,
006, 008 and 009, revision ff8607e35d06ec684a7780f05b7d294d93a72f90
(Apache-2.0).

The outer endpoint H controls both truncations. At any smaller endpoint L
the cut defining a long factor can be applied once more without changing it.
This permits direct use of the pointwise estimate at L.
-/

noncomputable section
namespace FIGold
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus
open scoped ArithmeticFunction.zeta

private lemma long_increasing (H : ℕ) {A : ArithmeticFunction ℝ} (ha : R3Increasing A) :
    R3Increasing (r3Long H A) := by
  refine ⟨r3_long_increasing H ha,fun n => ?_⟩
  change (if n ≤ r3Cut H then 0 else A n) ≤ _
  split
  · exact add_nonneg zero_le_one (Real.log_natCast_nonneg n)
  · exact ha.2 n

private lemma long_stable {H L : ℕ} (h : L ≤ H) (A : ArithmeticFunction ℝ) :
    r3Long L (r3Long H A) = r3Long H A := by
  have ht : r3Cut L ≤ r3Cut H :=
    Nat.floor_mono (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr h) (by norm_num))
  ext n
  change (if n ≤ r3Cut L then 0 else if n ≤ r3Cut H then 0 else A n) =
    if n ≤ r3Cut H then 0 else A n
  split
  next hn => rw [ite_eq_left (hn.trans ht)]
  next => rfl

private lemma type_pointwise {H L r : ℕ} (hL : Even L) (hpos : 0 < L)
    (hle : L ≤ H) (hr : Odd r)
    {A B : ArithmeticFunction ℝ} (ha : R3Increasing A) (hb : R3Cofactor L B 2) :
    |apCentered L r (B * r3Long H A)| ≤
      4 * (H:ℝ)^(439/1000 : ℝ) * (1+Real.log H)^5 := by
  have hlog := Real.log_natCast_nonneg H
  by_cases hc : L.Coprime r
  · have h := r3_typeI_pointwise hL hr hc hpos (long_increasing H ha) hb
    rw [long_stable hle] at h
    have he : apCentered L r (B * r3Long H A) = hbCentered L r (B * r3Long H A) := by
      simp only [apCentered,hbCentered,apKernel,ite_eq_left hc]
    rw [he]
    refine h.trans ?_
    have hlog' := Real.log_natCast_nonneg L
    have hcast : (L:ℝ) ≤ H := Nat.cast_le.mpr hle
    have hlogle := Real.log_le_log (Nat.cast_pos.mpr hpos) hcast
    gcongr
  · simp [apCentered,apKernel,hc]
    positivity

private lemma ap_long_saving (A : ArithmeticFunction ℝ) (B : ℕ → ArithmeticFunction ℝ)
    (ha : R3Increasing A) (hb : ∀ H L, R3Cofactor L (B H) 2) :
    APSaving (fun H L r => apCentered L r (B H * r3Long H A)) := by
  intro _ J ε he
  filter_upwards [r3_typeI_log_saving J 1 he] with k hk L hL hlo hle c hc
  have hpos : 0 < L := by
    have h : 0 < (2:ℕ)^k := by positivity
    omega
  have hs : highModuliAbove (49999/100000) k ⊆ oddInterval 0 (hbD k) := by
    intro r hr
    obtain ⟨hr,ho⟩ := mem_filter.mp hr
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_le _ |>.trans_lt hl,hu⟩,ho⟩
  have hf : R3Pointwise k (fun r => apCentered L r (B (2^k) * r3Long (2^k) A)) :=
    fun _ hr => type_pointwise hL hpos hle hr ha (hb _ _)
  simpa only [pow_one,scale] using hk _ hf _ hs c
    (fun r hr => hc.1 r ((hb_modulus_ranges k).2.2 hr))

private lemma ap_saving_add {F G K : ℕ → ℕ → ℕ → ℝ}
    (he : ∀ H L r, K H L r = F H L r + G H L r)
    (hf : APSaving F) (hg : APSaving G) : APSaving K := by
  intro h J ε hε
  filter_upwards [hf h J _ (half_pos hε), hg h J _ (half_pos hε)] with k hk hk' L hL hlo hle c hc
  let S := highModuliAbove (49999/100000) k
  have he' : weightedError S c (K (2^k) L) =
      weightedError S c (F (2^k) L) + weightedError S c (G (2^k) L) := by
    simp only [weightedError, he, mul_add, sum_add_distrib]
  rw [he']
  exact (abs_add_le _ _).trans ((add_le_add (hk L hL hlo hle c hc)
    (hk' L hL hlo hle c hc)).trans_eq (by ring))

private lemma short_cofactor (H L : ℕ) : R3Cofactor L (r3Pair H * r3M H) 2 := by
  apply r3_cofactor_mul
  apply r3_cofactor_mul
  intro n _ hn
  rw [pow_zero,mul_one]
  change |if n ≤ r3Cut H then log n else 0| ≤ _
  split
  · rw [abs_of_nonneg (show 0 ≤ log n by rw [log_apply];exact Real.log_natCast_nonneg _)]
    exact (r3_log_increasing.1 hn).trans (r3_log_increasing.2 L)
  · rw [abs_zero]
    exact add_nonneg zero_le_one (Real.log_natCast_nonneg L)

private lemma ap_centered_add (H r : ℕ) (A B : ArithmeticFunction ℝ) :
    apCentered H r (A + B) = apCentered H r A + apCentered H r B := by
  simp only [apCentered, dyadicClosureGlobalAddApply, add_mul, sum_add_distrib]

/-- Adding the long logarithmic factor back to the pair. -/
theorem ap_pair_long (hp : APSaving (fun H L r => apCentered L r (r3Pair H))) :
    APSaving apPair := by
  refine ap_saving_add ?_ hp (ap_long_saving log r3M r3_log_increasing
    (fun _ L => r3_moebius_cofactor L _ _))
  intro H L r
  unfold apPair r3Pair r3L r3M
  rw [← ap_centered_add, mul_comm _ (r3Long H log), ← add_mul, r3Short_add_long]

/-- The quadruple has two long cases, separated according to the logarithmic factor. -/
theorem ap_quad_long (hq : APSaving (fun H L r => apCentered L r (r3Quad H))) :
    APSaving apQuad := by
  have hl := ap_long_saving log (fun H => ((ζ : ArithmeticFunction ℝ) * r3M H) * r3M H)
    r3_log_increasing (fun _ L => r3_triple_cofactor r3_zeta_increasing L _)
  have hz := ap_long_saving (ζ : ArithmeticFunction ℝ) (fun H => r3Pair H * r3M H)
    r3_zeta_increasing short_cofactor
  refine ap_saving_add ?_ hq (ap_saving_add (fun _ _ _ => rfl) hl hz)
  intro H L r
  let M := r3M H
  change apCentered L r ((log * M) * ((ζ : ArithmeticFunction ℝ) * M)) = _
  rw [← ap_centered_add, ← ap_centered_add]
  congr 1
  unfold r3Quad r3Pair r3L r3Z
  calc
    _ = ((r3Short H log + r3Long H log) * M) * ((ζ : ArithmeticFunction ℝ) * M) := by
      rw [r3Short_add_long]
    _ = (r3Short H log * M) * ((r3Short H (ζ : ArithmeticFunction ℝ) +
        r3Long H (ζ : ArithmeticFunction ℝ)) * M) +
        (r3Long H log * M) * ((ζ : ArithmeticFunction ℝ) * M) := by
      rw [r3Short_add_long H (ζ : ArithmeticFunction ℝ), add_mul, add_mul]
    _ = _ := by dsimp [M]; ring

end FIGold
