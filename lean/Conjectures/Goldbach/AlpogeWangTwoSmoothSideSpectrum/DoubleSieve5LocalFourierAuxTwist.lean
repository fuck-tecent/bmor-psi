import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DSFourierDefs
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5LocalFourierAuxSide
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5LocalFourierAuxEnergy
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5Perron

/- DoubleSieve5LocalFourierAuxTwist -/
section SourceDoubleSieve5LocalFourierAuxTwist

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from DoubleSieve5LocalFourierAuxTwist to compiler version 4.36.0 in namespace WangDS. -/

/-! The Stage 1 smooth twist on the actual dyad with prescribed multiples and real cuts. -/

namespace WangDS.DoubleSieve5LocalFourier

open Finset MeasureTheory Set DS5Plan
open scoped Classical Interval

noncomputable section

private def dividedAtoms (v : ℕ) (l r : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊r⌋₊).filter (fun n : ℕ => l < (n : ℝ) ∧ n.Coprime v)

private theorem mem_dividedAtoms {v u : ℕ} {l r : ℝ} :
    u ∈ dividedAtoms v l r ↔ 1 ≤ u ∧ l < (u : ℝ) ∧ (u : ℝ) ≤ r ∧ u.Coprime v := by
  by_cases hu : u = 0
  · simp [hu, dividedAtoms]
  · simp only [dividedAtoms, Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff' hu]
    tauto

private theorem mem_scaledAtoms {d v n : ℕ} (hd : 0 < d) {a b : ℝ} :
    n ∈ (dividedAtoms v (a / d) (b / d)).image (fun u => d * u) ↔
      1 ≤ n ∧ d ∣ n ∧ (n / d).Coprime v ∧ a < (n : ℝ) ∧ (n : ℝ) ≤ b := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  constructor
  · intro hn
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hu₀, ha, hb, hm⟩ := mem_dividedAtoms.mp hu
    rw [div_lt_iff₀ hdR] at ha
    rw [le_div_iff₀ hdR] at hb
    refine ⟨Nat.mul_pos hd hu₀, dvd_mul_right d u, ?_, ?_, ?_⟩
    · simpa only [Nat.mul_div_cancel_left _ hd] using hm
    · simpa only [Nat.cast_mul, mul_comm (d : ℝ)] using ha
    · simpa only [Nat.cast_mul, mul_comm (d : ℝ)] using hb
  · rintro ⟨hn, ⟨u, rfl⟩, hm, ha, hb⟩
    have hu : 1 ≤ u := by
      by_contra! h
      have he : u = 0 := by omega
      simp [he] at hn
    refine Finset.mem_image.mpr ⟨u, mem_dividedAtoms.mpr ⟨hu, ?_, ?_, ?_⟩, rfl⟩
    · apply (div_lt_iff₀ hdR).mpr
      simpa only [Nat.cast_mul, mul_comm (d : ℝ)] using ha
    · apply (le_div_iff₀ hdR).mpr
      simpa only [Nat.cast_mul, mul_comm (d : ℝ)] using hb
    · simpa only [Nat.mul_div_cancel_left _ hd] using hm

private theorem endpoint_atom_difference (X d v : ℕ) (hX : 3 ≤ X) (D l r : ℝ) (hd : 0 < d)
    (logWeight : Bool) (t : ℝ) :
    let a := max D l
    let b := min (min (2 * D) (x (Y X))) r
    ‖atomicSide X d v D (Ioc l r) logWeight (fun y => mellin (y / D) t) -
      ∑ u ∈ dividedAtoms v (a / d) (b / d),
        smooth logWeight ((d : ℝ) * u) * mellin ((u : ℝ) / (D / d)) t‖ ≤ 2 * L X := by
  let a := max D l
  let b := min (min (2 * D) (x (Y X))) r
  let A := maskedAtoms X d v D (Ioc l r)
  let B := (dividedAtoms v (a / d) (b / d)).image (fun u => d * u)
  let w (n : ℕ) := smooth logWeight n * mellin ((n : ℝ) / D) t
  have hb (n : ℕ) : n ∈ B ↔ 1 ≤ n ∧ d ∣ n ∧ (n / d).Coprime v ∧ a < (n : ℝ) ∧ (n : ℝ) ≤ b :=
    mem_scaledAtoms hd
  have hA (n : ℕ) : n ∈ A ↔
      1 ≤ n ∧ n ≤ Y X ∧ D ≤ (n : ℝ) ∧ (n : ℝ) < 2 * D ∧
        l < (n : ℝ) ∧ (n : ℝ) ≤ r ∧ d ∣ n ∧ (n / d).Coprime v := by
    simp only [A, maskedAtoms, dyad, Finset.mem_filter, Finset.mem_Icc, Set.mem_Ioc]
    tauto
  have hAb (n : ℕ) (hn : n ∈ A \ B) : (n : ℝ) = D := by
    obtain ⟨hnA, hnB⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hn₀, hnY, hnD, hn2D, hnl, hnr, hnd, hnv⟩ := (hA n).mp hnA
    apply le_antisymm _ hnD
    by_contra! H
    apply hnB
    exact (hb n).mpr ⟨hn₀, hnd, hnv, max_lt H hnl,
      le_min (le_min hn2D.le (by unfold x; exact_mod_cast hnY)) hnr⟩
  have hBa (n : ℕ) (hn : n ∈ B \ A) : (n : ℝ) = 2 * D := by
    obtain ⟨hnB, hnA⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hn₀, hnd, hnv, hna, hnb⟩ := (hb n).mp hnB
    have h2D := hnb.trans ((min_le_left _ _).trans (min_le_left _ _))
    apply le_antisymm h2D
    by_contra! H
    apply hnA
    have hnY := hnb.trans ((min_le_left _ _).trans (min_le_right _ _))
    exact (hA n).mpr ⟨hn₀, by unfold x at hnY; exact_mod_cast hnY,
      (le_max_left _ _).trans hna.le, H, lt_of_le_of_lt (le_max_right _ _) hna, hnb.trans (min_le_right _ _),
      hnd, hnv⟩
  have hAcard : (A \ B).card ≤ 1 :=
    Finset.card_le_one_iff.mpr (fun {n m} hn hm => by exact_mod_cast (hAb n hn).trans (hAb m hm).symm)
  have hBcard : (B \ A).card ≤ 1 :=
    Finset.card_le_one_iff.mpr (fun {n m} hn hm => by exact_mod_cast (hBa n hn).trans (hBa m hm).symm)
  have hnorm (n : ℕ) (hn₀ : 1 ≤ n) (hnY : (n : ℝ) ≤ x (Y X)) : ‖w n‖ ≤ L X := by
    simp only [w, norm_mul, DS5Plan.mellin, ModelMajor.norm_e, mul_one]
    exact smooth_weight_le X logWeight (by exact_mod_cast hn₀) hnY
  have hsum (S : Finset ℕ) (hc : S.card ≤ 1) (hS : ∀ n ∈ S, ‖w n‖ ≤ L X) :
      ‖∑ n ∈ S, w n‖ ≤ L X := by
    calc
      _ ≤ ∑ n ∈ S, ‖w n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ S, L X := Finset.sum_le_sum hS
      _ = (S.card : ℝ) * L X := by simp
      _ ≤ 1 * L X := mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
        (zero_le_one.trans (smooth_height_le_log X hX))
      _ = _ := one_mul _
  have hA₁ := hsum _ hAcard (fun n hn => by
    have hnA := (hA n).mp (Finset.mem_sdiff.mp hn).1
    exact hnorm n hnA.1 (by unfold x; exact_mod_cast hnA.2.1))
  have hB₁ := hsum _ hBcard (fun n hn => by
    have hnB := (hb n).mp (Finset.mem_sdiff.mp hn).1
    exact hnorm n hnB.1 (hnB.2.2.2.2.trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hBsum : (∑ n ∈ B, w n) = ∑ u ∈ dividedAtoms v (a / d) (b / d),
      smooth logWeight ((d : ℝ) * u) * mellin ((u : ℝ) / (D / d)) t := by
    rw [show B = (dividedAtoms v (a / d) (b / d)).image (fun u => d * u) from rfl, sum_image]
    · apply Finset.sum_congr rfl
      intro u _
      simp only [w, Nat.cast_mul, div_div_eq_mul_div, mul_comm (d : ℝ)]
    · exact (mul_right_injective₀ hd.ne').injOn
  change ‖(∑ n ∈ A, w n) -
    ∑ u ∈ dividedAtoms v (a / d) (b / d), smooth logWeight ((d : ℝ) * u) *
      mellin ((u : ℝ) / (D / d)) t‖ ≤ _
  rw [← hBsum, ← Finset.sum_sdiff_sub_sum_sdiff]
  exact (norm_sub_le _ _).trans (by linarith)

private theorem continuous_side_divided (X d v : ℕ) (D l r : ℝ) (hd : 0 < d)
    (logWeight : Bool) (t : ℝ) (hab : max D l ≤ min (min (2 * D) (x (Y X))) r) :
    let a := max D l / d
    let b := min (min (2 * D) (x (Y X))) r / d
    continuousSide X d v D (Ioc l r) logWeight (fun y => mellin (y / D) t) =
      ((Nat.totient v : ℝ) / v : ℝ) * ∫ u in a..b,
        smooth logWeight ((d : ℝ) * u) * mellin (u / (D / d)) t := by
  let a := max D l
  let b := min (min (2 * D) (x (Y X))) r
  let f (y : ℝ) := smooth logWeight y * mellin (y / D) t
  have hDae : Ico D (min (2 * D) (x (Y X))) =ᵐ[volume] Ioc D (min (2 * D) (x (Y X))) :=
    Ico_ae_eq_Icc.trans Ioc_ae_eq_Icc.symm
  have hJ : (Ico D (min (2 * D) (x (Y X))) ∩ Ioc l r : Set ℝ) =ᵐ[volume] Ioc a b := by
    simpa only [a, b, Set.Ioc_inter_Ioc] using ae_eq_set_inter hDae (show Ioc l r =ᵐ[volume] Ioc l r from Filter.EventuallyEqSet.rfl)
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hI := intervalIntegral.integral_comp_mul_left (a := a / (d : ℝ)) (b := b / (d : ℝ)) f hdR
  rw [mul_div_cancel₀ _ hdR, mul_div_cancel₀ _ hdR] at hI
  have hfun : (fun u : ℝ => smooth logWeight ((d : ℝ) * u) * mellin (u / (D / d)) t) =
      fun u => f ((d : ℝ) * u) := by
    funext u
    simp only [f, div_div_eq_mul_div, mul_comm u (d : ℝ)]
  simp only [hfun]
  change ((Nat.totient v : ℝ) / ((v : ℝ) * d) : ℝ) *
      (∫ u in Ico D (min (2 * D) (x (Y X))) ∩ Ioc l r, f u) =
    ((Nat.totient v : ℝ) / v : ℝ) * ∫ u in a / (d : ℝ)..b / (d : ℝ), f ((d : ℝ) * u)
  rw [setIntegral_congr_set hJ, ← intervalIntegral.integral_of_le hab, hI, Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul]
  congr 1
  ring

set_option maxHeartbeats 1200000 in
/-- The Stage 1 endpoint twist bounds the actual frozen smooth-side discrepancy.
Only the two endpoint atoms can differ under the dyad convention. -/
theorem smoothError_mellin_le (H : DirichletLZerosOnLine) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X d v : ℕ) (D l r : ℝ) (logWeight : Bool) (t : ℝ),
      3 ≤ X → 1 ≤ d → 1 ≤ v → (d : ℝ) ≤ x X ^ (4 : ℕ) → (v : ℝ) ≤ x X ^ (4 : ℕ) →
      1 ≤ D → (d : ℝ) ≤ 2 * D → |t| ≤ x X ^ (4 : ℕ) →
      ‖smoothError X D (Ioc l r) logWeight d v (fun y => mellin y t)‖ ≤
        C * Real.sqrt (D / d) * x X ^ ε := by
  obtain ⟨C, hC, htwist⟩ := ds5_smooth_twist H ε 4 hε (by norm_num)
  obtain ⟨C₀, hC₀, hlog⟩ := height_subpower ε hε
  refine ⟨C + 4 * C₀, by positivity, fun X d v D l r logWeight t hX hd hv hdX hvX hD hdD ht => ?_⟩
  let a := max D l
  let b := min (min (2 * D) (x (Y X))) r
  let f (y : ℝ) := mellin (y / D) t
  have hp : 0 < D := zero_lt_one.trans_le hD
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hN : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hN₃ : 3 ≤ x X := by unfold x; exact_mod_cast hX
  have hNx : 2 * x X ≤ x X ^ (4 : ℕ) := by
    calc
      _ ≤ (x X) ^ 2 := by nlinarith
      _ ≤ _ := pow_le_pow_right₀ hN (by decide)
  have hDₕ : 1 / 2 ≤ D / (d : ℝ) := (le_div_iff₀ hdR).mpr (by linarith)
  have hsqrt : 1 / 2 ≤ Real.sqrt (D / (d : ℝ)) := by
    have h' : (1 / 2 : ℝ) ^ 2 ≤ D / (d : ℝ) := by linarith
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using Real.sqrt_le_sqrt h'
  have hfactor (y : ℝ) (hy : 0 < y) : mellin y t = mellin D t * f y := by
    change mellin y t = mellin D t * mellin (y / D) t
    rw [← mellin_mul_pos hp (div_pos hy hp), mul_div_cancel₀ _ hp.ne']
  rw [smoothError_congr_pos X d v hp _ measurableSet_Ioc logWeight hfactor,
    smoothError_mul_left, norm_mul, show ‖mellin D t‖ = 1 from ModelMajor.norm_e _, one_mul, smoothError_eq_sub]
  have hAt := endpoint_atom_difference X d v hX D l r hd logWeight t
  let A := ∑ u ∈ dividedAtoms v (a / d) (b / d),
    smooth logWeight ((d : ℝ) * u) * mellin ((u : ℝ) / (D / d)) t
  let B := continuousSide X d v D (Ioc l r) logWeight f
  have hBound : ‖A - B‖ ≤ C * Real.sqrt (D / d) * x X ^ ε := by
    by_cases hab : a ≤ b
    · have hDa : D / (d : ℝ) ≤ a / d := div_le_div_of_nonneg_right (le_max_left _ _) hdR.le
      have hab' : a / (d : ℝ) ≤ b / d := div_le_div_of_nonneg_right hab hdR.le
      have hBD : b / (d : ℝ) ≤ 2 * (D / d) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hdR.le
      have hbX : b / (d : ℝ) ≤ x X ^ (4 : ℕ) := by
        calc
          _ ≤ b := div_le_self (by
            have haD : D ≤ a := le_max_left _ _
            linarith) (by exact_mod_cast hd)
          _ ≤ x (Y X) := (min_le_left _ _).trans (min_le_right _ _)
          _ = 2 * x X := by simp [x, Y]
          _ ≤ _ := hNx
      have hh (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
        rw [Subsingleton.elim (n : ZMod 1) 1]
        exact map_one _
      have hb₀ : B = ((Nat.totient v : ℝ) / v : ℝ) * ∫ u in a / (d : ℝ)..b / (d : ℝ),
          smooth logWeight ((d : ℝ) * u) * mellin (u / (D / d)) t :=
        continuous_side_divided X d v D l r hd logWeight t hab
      rw [hb₀]
      simpa [A, dividedAtoms, smooth, DS5Plan.mellin, hh] using
        (htwist X 1 v d 1 logWeight (D / d) (a / d) (b / d) t hX
          (by simpa [Real.rpow_ofNat] using (show 1 ≤ x X ^ (4 : ℕ) from one_le_pow₀ hN))
          hv (by simpa [Real.rpow_ofNat] using hvX)
          hd (by simpa [Real.rpow_ofNat] using hdX)
          hDₕ hDa hab' hBD (by simpa [Real.rpow_ofNat] using hbX) (by simpa [Real.rpow_ofNat] using ht))
    · have hA : dividedAtoms v (a / d) (b / d) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro n hn
        obtain ⟨_, hn₁, hn₂, _⟩ := mem_dividedAtoms.mp hn
        have := (div_le_div_iff_of_pos_right hdR).mp (hn₁.le.trans hn₂)
        exact hab this
      have hJ : Ico D (min (2 * D) (x (Y X))) ∩ Ioc l r = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro u hu
        apply hab
        exact (max_le hu.1.1 hu.2.1.le).trans (le_min hu.1.2.le hu.2.2)
      simp only [A, B, hA, Finset.sum_empty, continuousSide, hJ, setIntegral_empty, mul_zero, sub_zero, norm_zero]
      positivity
  change ‖atomicSide X d v D (Ioc l r) logWeight f - B‖ ≤ _
  calc
    _ = ‖(atomicSide X d v D (Ioc l r) logWeight f - A) + (A - B)‖ := by congr 1; ring
    _ ≤ 2 * L X + C * Real.sqrt (D / d) * x X ^ ε :=
      (norm_add_le _ _).trans (add_le_add hAt hBound)
    _ ≤ (C + 4 * C₀) * Real.sqrt (D / d) * x X ^ ε := by
      have hLog := hlog X hX
      linarith [mul_le_mul_of_nonneg_right hsqrt (show 0 ≤ 4 * C₀ * x X ^ ε by positivity)]

end

end WangDS.DoubleSieve5LocalFourier

end SourceDoubleSieve5LocalFourierAuxTwist

/- DoubleSieve5LocalFourierAuxUncut -/
section SourceDoubleSieve5LocalFourierAuxUncut

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from DoubleSieve5LocalFourierAuxUncut to compiler version 4.36.0 in namespace WangDS. -/

/-! The bounded-height Mellin estimate before the joint product cutoff. -/

namespace WangDS.DoubleSieve5LocalFourier

open Finset MeasureTheory DS5Plan
open scoped Classical

noncomputable section

/-- Uniform Mellin bound for the uncut centered principal product on its full height range. -/
theorem centeredPrincipal_uncut_bound (H : DirichletLZerosOnLine) (K ε : ℝ)
    (family : ℕ → Set TwoSmoothBox) (hK : 1 ≤ K) (hε : 0 < ε) (hfamily : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q : ℕ) [NeZero q] (b : TwoSmoothBox) (d : ℕ × ℕ × ℕ),
      3 ≤ X → b ∈ family X → FixedBox X b K → q ≤ Q X →
      (d.1 ∣ q ∧ d.2.1 ∣ q ∧ d.2.2 ∣ q) →
      (d.2.1 : ℝ) ≤ 2 * b.left → (d.2.2 : ℝ) ≤ 2 * b.right →
      ∀ t : ℝ, |t| ≤ x X ^ (4 : ℕ) →
        ‖centeredPrincipal X q { b with productCut := Set.univ } d (fun y => DS5Plan.mellin (y / x X) t)‖ ≤
          C * Real.sqrt ((x X / (d.1 * d.2.1 * d.2.2 : ℕ)) * (b.short / d.1)) * x X ^ ε := by
  let η := ε / 3
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨B, hB, hCoeff⟩ := hfamily η hη
  obtain ⟨C, hC, hTwist⟩ := smoothError_mellin_le H η hη
  refine ⟨2 * B * C ^ 2 * Real.sqrt K, by positivity,
    fun X q _ b d hX hf hb hqX hd hd₁D hd₂D t ht => ?_⟩
  obtain ⟨hshort, hleft, hright, _, hsc, _, ⟨l₁, r₁, hv⟩, ⟨l₂, r₂, hw⟩, _⟩ := hb
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hxp : 0 < x X := zero_lt_one.trans_le hx
  have hq := NeZero.pos q
  have hd₀ := Nat.pos_of_dvd_of_pos hd.1 hq
  have hd₁ := Nat.pos_of_dvd_of_pos hd.2.1 hq
  have hd₂ := Nat.pos_of_dvd_of_pos hd.2.2 hq
  have hd₀R : 0 < (d.1 : ℝ) := by exact_mod_cast hd₀
  have hd₁R : 0 < (d.2.1 : ℝ) := by exact_mod_cast hd₁
  have hd₂R : 0 < (d.2.2 : ℝ) := by exact_mod_cast hd₂
  have hqR : (q : ℝ) ≤ x X ^ (4 : ℕ) := calc
    _ ≤ Real.sqrt (x X) := (by exact_mod_cast hqX : (q : ℝ) ≤ (Q X : ℝ)).trans
      (Nat.floor_le (Real.sqrt_nonneg _))
    _ ≤ x X := (Real.sqrt_le_iff).mpr ⟨hxp.le, by nlinarith⟩
    _ ≤ _ := by simpa using (pow_le_pow_right₀ hx (show 1 ≤ 4 by decide))
  have hm₁ : 0 < q / d.2.1 := Nat.div_pos (Nat.le_of_dvd hq hd.2.1) hd₁
  have hm₂ : 0 < q / d.2.2 := Nat.div_pos (Nat.le_of_dvd hq hd.2.2) hd₂
  let F := b.short / (d.1 : ℝ)
  let A := b.left / (d.2.1 : ℝ)
  let B' := b.right / (d.2.2 : ℝ)
  let D := d.1 * d.2.1 * d.2.2
  let W := (x X / (D : ℝ)) * F
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB' : 0 ≤ B' := by dsimp [B']; positivity
  have hD : 0 < (D : ℝ) := by dsimp [D]; push_cast; positivity
  let S := maskedAtoms X d.1 (q / d.1) b.short b.nCut
  have hS : ‖∑ n ∈ S, b.c n * DS5Plan.mellin (n : ℝ) t‖ ≤ 2 * F * (B * x X ^ η) := calc
    _ ≤ ∑ n ∈ S, ‖b.c n * DS5Plan.mellin (n : ℝ) t‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, B * x X ^ η := by
      refine Finset.sum_le_sum fun n hn => ?_
      simpa only [norm_mul, DS5Plan.mellin, ModelMajor.norm_e, mul_one] using (hCoeff X b hX hf).1 n (mem_filter.mp hn).1
    _ = (S.card : ℝ) * (B * x X ^ η) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (maskedAtoms_card_le X _ _ (zero_le_one.trans hshort) hd₀ _)
      (by positivity)
  have hE₁ : ‖smoothError X b.left b.vCut b.leftLog d.2.1 (q / d.2.1) (fun u => DS5Plan.mellin u t)‖ ≤
      C * Real.sqrt A * x X ^ η := by
    rw [hv]
    exact hTwist X _ _ _ _ _ _ t hX hd₁ hm₁
      ((by exact_mod_cast Nat.le_of_dvd hq hd.2.1 : (d.2.1 : ℝ) ≤ q).trans hqR)
      ((by exact_mod_cast Nat.div_le_self q d.2.1 : ((q / d.2.1 : ℕ) : ℝ) ≤ q).trans hqR)
      hleft hd₁D ht
  have hE₂ : ‖smoothError X b.right b.wCut b.rightLog d.2.2 (q / d.2.2) (fun v => DS5Plan.mellin v t)‖ ≤
      C * Real.sqrt B' * x X ^ η := by
    rw [hw]
    exact hTwist X _ _ _ _ _ _ t hX hd₂ hm₂
      ((by exact_mod_cast Nat.le_of_dvd hq hd.2.2 : (d.2.2 : ℝ) ≤ q).trans hqR)
      ((by exact_mod_cast Nat.div_le_self q d.2.2 : ((q / d.2.2 : ℕ) : ℝ) ≤ q).trans hqR)
      hright hd₂D ht
  have hScale : F * A * B' ≤ K * (x X / (D : ℝ)) := by
    rw [← mul_div_assoc K (x X) (D : ℝ)]
    calc
      _ = (b.short * b.left * b.right) / (D : ℝ) := by
        dsimp only [F, A, B', D]
        push_cast
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hsc hD.le
  have hscale' : F * Real.sqrt A * Real.sqrt B' ≤ Real.sqrt K * Real.sqrt W := by
    rw [← Real.sqrt_mul (zero_le_one.trans hK)]
    have hs : F * Real.sqrt A * Real.sqrt B' = Real.sqrt (F * A * B' * F) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ F * A * B'), Real.sqrt_mul (by positivity : 0 ≤ F * A),
        Real.sqrt_mul hF]
      calc
        _ = (Real.sqrt F * Real.sqrt F) * Real.sqrt A * Real.sqrt B' := by rw [Real.mul_self_sqrt hF]
        _ = _ := by ring
    rw [hs]
    apply Real.sqrt_le_sqrt
    simpa only [W, mul_assoc] using mul_le_mul_of_nonneg_right hScale hF
  have hpow : x X ^ η * x X ^ η * x X ^ η = x X ^ ε := by
    simp only [← Real.rpow_add hxp]
    congr 1
    dsimp [η]
    ring
  rw [centeredPrincipal_mellin_uncut X q b d t hxp (zero_lt_one.trans_le hleft)
    (zero_lt_one.trans_le hright) (hv ▸ measurableSet_Ioc) (hw ▸ measurableSet_Ioc)]
  simp only [norm_mul, show ‖DS5Plan.mellin (x X)⁻¹ t‖ = 1 from ModelMajor.norm_e _, one_mul]
  rw [← Finset.sum_filter]
  calc
    _ ≤ (2 * F * (B * x X ^ η)) * (C * Real.sqrt A * x X ^ η) *
        (C * Real.sqrt B' * x X ^ η) := by
      apply mul_le_mul (mul_le_mul hS hE₁ (norm_nonneg _) (by positivity)) hE₂ (norm_nonneg _) (by positivity)
    _ = (2 * B * C ^ 2) * (F * Real.sqrt A * Real.sqrt B') * x X ^ ε := by rw [← hpow]; ring
    _ ≤ _ := by
      change _ ≤ (2 * B * C ^ 2 * Real.sqrt K) * Real.sqrt W * x X ^ ε
      calc
        _ ≤ (2 * B * C ^ 2) * (Real.sqrt K * Real.sqrt W) * x X ^ ε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale' (by positivity)) (by positivity)
        _ = _ := by ring

end

end WangDS.DoubleSieve5LocalFourier

end SourceDoubleSieve5LocalFourierAuxUncut
