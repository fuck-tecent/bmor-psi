import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.PowerSavingBoxesAuxModes
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.SieveRangePiecesAuxModes
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6ChambersCover

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

namespace DoubleSieveAuxCompat
open Goldbach.Boxes Goldbach.SieveRangePieces

def modes (U v h : ℕ) : ℂ :=
  (∑ l ∈ range (v + 1), e ((l : ℝ) * (-(h : ℝ) / U))) / U

lemma geom_range (v : ℕ) (y : ℝ) :
    (∑ l ∈ range v, e ((l : ℝ) * y)) = intervalGeom 0 v y := by
  unfold intervalGeom
  rw [zero_add]
  apply sum_nbij' (fun l : ℕ => (l : ℤ)) Int.toNat
  · intro i hi
    simp only [mem_range] at hi
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i hi
    obtain ⟨h0, hv⟩ := mem_Ico.mp hi
    exact mem_range.mpr (by omega)
  · simp
  · intro i hi
    exact Int.toNat_of_nonneg (mem_Ico.mp hi).1
  · simp

lemma modeWeight_on_range (N h : ℕ) (hh : h ≤ U_N N) :
    modeWeight N h = 2 / (1 + ((min h (U_N N - h) : ℕ) : ℝ)) := by
  rw [Nat.cast_min, Nat.cast_sub hh]
  rfl

lemma modes_norm (geom : ps_interval_geom) (N v h : ℕ) (hv : v < U_N N)
    (hh : h < U_N N) : ‖modes (U_N N) v h‖ ≤ modeWeight N h := by
  let U := U_N N
  have hU : 0 < (U : ℝ) := by dsimp [U, U_N]; positivity
  let y := -(h : ℝ) / U
  have hb := geom 0 (v+1) y
  change ‖(∑ l ∈ range (v+1), e ((l : ℝ) * y)) / (U : ℂ)‖ ≤ _
  rw [norm_div, geom_range, Complex.norm_natCast, modeWeight_on_range N h hh.le]
  by_cases hh0 : h = 0
  · subst h
    simp only [Nat.zero_min, Nat.cast_zero, add_zero, div_one]
    apply (div_le_iff₀ hU).2
    have hv' : v + 1 ≤ U := hv
    have hv'' := (show (v+1 : ℕ) ≤ (U : ℝ) by exact_mod_cast hv')
    linarith [hb.1]
  · let d := min h (U - h)
    have hd : 0 < d := lt_min (Nat.pos_of_ne_zero hh0) (Nat.sub_pos_of_lt hh)
    have hdy : (d : ℝ) / U ≤ torusDist y := by
      have h₁ : (d : ℝ) ≤ h := by exact_mod_cast min_le_left h (U-h)
      have h₂ : (d : ℝ) ≤ (U : ℝ) - h := by
        rw [← Nat.cast_sub (le_of_lt hh : h ≤ U)]
        exact_mod_cast min_le_right h (U-h)
      unfold torusDist
      rcases le_or_gt 0 (round y) with hz | hz
      · have hz' : (0 : ℝ) ≤ (round y : ℤ) := by exact_mod_cast hz
        apply le_trans _ (neg_le_abs _)
        calc
          _ ≤ (h : ℝ)/U := div_le_div_of_nonneg_right h₁ hU.le
          _ ≤ -(y - (round y : ℤ)) := by
            change _ ≤ -(-(h:ℝ)/U - (round y : ℤ))
            rw [neg_div]
            linarith only [hz']
      · have hz' : ((round y : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show round y ≤ -1 by omega)
        apply le_trans _ (le_abs_self _)
        calc
          _ ≤ ((U:ℝ)-h)/U := div_le_div_of_nonneg_right h₂ hU.le
          _ = 1 + y := by dsimp only [y]; field_simp; ring
          _ ≤ _ := by linarith only [hz']
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hy := (div_pos hd' hU).trans_le hdy
    have hgeom := hb.2 hy
    change _ ≤ 2 / (1 + (d : ℝ))
    calc
      _ ≤ (1 / (2 * torusDist y)) / U := div_le_div_of_nonneg_right hgeom hU.le
      _ ≤ (1 / (2 * ((d : ℝ) / U))) / U := by
        gcongr
      _ = 1 / (2 * (d : ℝ)) := by field_simp
      _ ≤ _ := by
        have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith

lemma modes_invert (U v n : ℕ) (hU : 0 < U) (hv : v < U) (hn : n < U) :
    (∑ h ∈ range U, modes U v h * e ((h : ℝ) * n / U)) = if n ≤ v then 1 else 0 := by
  have hUc : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU.ne'
  simp only [modes, div_mul_eq_mul_div, ← sum_div]
  calc
    _ = (∑ l ∈ range (v+1), ∑ h ∈ range U, e (((n : ℤ) - l : ℤ) * (h : ℝ) / U)) / U := by
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro h _
      rw [sum_mul]
      apply sum_congr rfl
      intro l _
      rw [← Fourier.e_add]
      congr 1
      push_cast
      ring
    _ = (∑ l ∈ range (v+1), if l = n then (U : ℂ) else 0) / U := by
      congr 1
      apply sum_congr rfl
      intro l hl
      rw [Fourier.sum_e_range U hU]
      congr 1
      apply propext
      constructor
      · intro hd
        have hlv := mem_range.mp hl
        have he := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
        omega
      · rintro rfl
        simp
    _ = _ := by
      simp [mem_range, apply_ite (fun z : ℂ => z / U), hUc]

lemma weights_sum (N : ℕ) :
    (∑ h ∈ range (U_N N), modeWeight N h) ≤ 6 * (1 + Real.log (U_N N)) := by
  let U := U_N N
  let f := fun j : ℕ => 2 * ((j+1 : ℕ) : ℝ)⁻¹
  have hmajor (j : ℕ) (hj : j < U) : modeWeight N j ≤ f j + f (U-1-j) := by
    have hre : U - 1 - j + 1 = U - j := by omega
    have hj0 : 0 < U-j := Nat.sub_pos_of_lt hj
    rw [modeWeight_on_range N j hj.le]
    change 2 / (1 + ((min j (U-j) : ℕ) : ℝ)) ≤ _
    dsimp only [f]
    rw [hre]
    by_cases h : j ≤ U-j
    · rw [min_eq_left h, Nat.cast_add_one, add_comm (1:ℝ), div_eq_mul_inv]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right (le_of_not_ge h)]
      have h' : 2 / (1 + ((U-j : ℕ) : ℝ)) ≤ 2 * ((U-j : ℕ) : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv]
        gcongr
        linarith
      exact h'.trans (le_add_of_nonneg_left (by positivity))
  have hsum : ∑ j ∈ range U, f j ≤ 2 * (1 + Real.log U) := by
    have hh := ModelCount.harm_le U
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range] at hh
    simp only [Nat.add_sub_cancel, Nat.add_comm 1] at hh
    simpa only [f, ← mul_sum] using mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)
  have hlog : 0 ≤ Real.log U := Real.log_nonneg (by dsimp [U,U_N]; norm_cast; omega)
  calc
    _ ≤ ∑ j ∈ range U, (f j + f (U-1-j)) := sum_le_sum fun j hj => hmajor j (mem_range.mp hj)
    _ = (∑ j ∈ range U, f j) + ∑ j ∈ range U, f j := by rw [sum_add_distrib, sum_range_reflect]
    _ ≤ _ := by change _ ≤ 6 * (1 + Real.log U); linarith

theorem mode_pos (N j : ℕ) (hj : j ≤ U_N N) : 0 < modeWeight N j := by
  unfold modeWeight
  rw [← Nat.cast_sub hj, ← Nat.cast_min]
  positivity

theorem least_le {X n : ℕ} (hn : 1 ≤ n) (hnY : n ≤ Y X) :
    srLeast X n ≤ Y X + 1 := by
  unfold srLeast
  split_ifs
  · rfl
  · exact (Nat.minFac_le hn).trans (by omega)

theorem phi_eq_cmp {X n v : ℕ} (hn : 1 ≤ n) (hv : v ≤ Y X + 1) :
    (srPhi v n : ℂ) = if v ≤ srLeast X n then 1 else 0 := by
  by_cases hn1 : n = 1
  · simp [hn1, srPhi, srLeast, hv]
  have hmin : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn1, Nat.minFac_dvd _, by omega⟩
  have he : (∀ q ∈ n.primeFactors, v ≤ q) ↔ v ≤ n.minFac := by
    refine ⟨fun h => h _ hmin, fun h q hq => h.trans ?_⟩
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
    exact Nat.minFac_le_of_dvd hp.two_le hd
  simp only [srPhi, srLeast, if_neg hn1, show 0 < n from hn, true_and, he]
  split_ifs <;> norm_num

theorem modes_log {X V : ℕ} (hX : 3 ≤ X) (hV : 0 < V) (hle : V ≤ srCmpMod X) :
    6 * (1 + Real.log V) ≤ 12 * L X := by
  have hx : 3 ≤ x X := by unfold x; exact_mod_cast hX
  have hg : (srCmpMod X : ℝ) ≤ (2 * x X) ^ 2 := by
    unfold srCmpMod Y x at *
    push_cast
    nlinarith only [hx, sq_nonneg ((X : ℝ) - 3)]
  have hl := Real.log_le_log (Nat.cast_pos.mpr hV) ((Nat.cast_le.mpr hle).trans hg)
  rw [Real.log_pow] at hl
  unfold L
  norm_num at hl
  linarith only [hl]

def wallLinear {n : ℕ} (s : Finset (Fin (n + 1))) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  (∑ i : Fin n, if i.castSucc ∈ s then LinearMap.proj i else 0) -
    if Fin.last n ∈ s then ∑ i : Fin n, LinearMap.proj i else 0

def wallAffine {n : ℕ} (s : Finset (Fin (n + 1))) : (Fin n → ℝ) →ᵃ[ℝ] ℝ where
  toFun x := (if Fin.last n ∈ s then 1 else 0) + wallLinear s x
  linear := wallLinear s
  map_vadd' p v := by simp [vadd_eq_add, map_add]; ring

theorem wallAffine_apply {n : ℕ} (s : Finset (Fin (n + 1))) (x : Fin n → ℝ) :
    wallAffine s x = ∑ i ∈ s, DS5Plan.closeSlice x i := by
  have he : (univ.filter fun i => i ∈ s) = s := by ext i; simp

  rw [show (∑ i ∈ s, DS5Plan.closeSlice x i) =
      ∑ i : Fin (n + 1), if i ∈ s then DS5Plan.closeSlice x i else 0 by
        rw [← sum_filter, he]]
  rw [Fin.sum_univ_castSucc]
  change (if Fin.last n ∈ s then (1 : ℝ) else 0) + wallLinear s x = _
  simp only [DS5Plan.closeSlice, Fin.lastCases_last, Fin.lastCases_castSucc, wallLinear, LinearMap.sub_apply,
    LinearMap.sum_apply]
  have h₁ (i : Fin n) : (if i.castSucc ∈ s then LinearMap.proj i else 0 : (Fin n → ℝ) →ₗ[ℝ] ℝ) x =
      if i.castSucc ∈ s then x i else 0 := by split_ifs <;> rfl
  simp only [h₁]
  by_cases h : Fin.last n ∈ s <;> simp [h, LinearMap.sum_apply] <;> ring

end DoubleSieveAuxCompat
end
end Goldbach
