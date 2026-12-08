import Conjectures.Goldbach.B22BalancedShortFactorResidual.CharacterLayers

section

open MeasureTheory

namespace B22BalancedMellin

noncomputable section

def laplace (f : ℝ → ℂ) (z : ℂ) : ℂ := ∫ x : ℝ, f x * Complex.exp (z * (x : ℂ))

def scaledTwist (f : ℝ → ℂ) (c t : ℝ) (x : ℝ) : ℂ :=
  f (x - c) * Complex.exp ((t : ℂ) * (↑(x - c) : ℂ) * Complex.I)

theorem laplace_scaledTwist (f : ℝ → ℂ) (c t : ℝ) (z : ℂ) :
    laplace (scaledTwist f c t) z =
      Complex.exp (z * (c : ℂ)) * laplace f (z + (t : ℂ) * Complex.I) := by
  let g (x : ℝ) := scaledTwist f c t x * Complex.exp (z * (x : ℂ))
  change (∫ x : ℝ, g x) = _
  calc
    _ = ∫ x : ℝ, g (x + c) := (integral_add_right_eq_self g c).symm
    _ = _ := by
      unfold laplace
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [g, scaledTwist, add_sub_cancel_right, Complex.ofReal_add]
      rw [mul_add, Complex.exp_add]
      rw [show (z + (t : ℂ) * Complex.I) * (x : ℂ) =
        z * (x : ℂ) + (t : ℂ) * (x : ℂ) * Complex.I by ring, Complex.exp_add]
      ring

theorem norm_scaledTwist_on_critical_line (f : ℝ → ℂ) {P : ℝ} (hP : 0 < P) (t γ : ℝ) :
    ‖laplace (scaledTwist f (Real.log P) t) (1 / 2 + (γ : ℂ) * Complex.I)‖ =
      Real.sqrt P * ‖laplace f (1 / 2 + ((γ + t : ℝ) : ℂ) * Complex.I)‖ := by
  rw [laplace_scaledTwist, norm_mul, Complex.norm_exp]
  have hshift : 1 / 2 + (γ : ℂ) * Complex.I + (t : ℂ) * Complex.I =
      1 / 2 + ((γ + t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hre : ((1 / 2 + (γ : ℂ) * Complex.I) * (Real.log P : ℂ)).re = Real.log P * (1 / 2) := by
    simp [Complex.mul_re]
    ring
  rw [hshift, hre, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hP]

theorem shift_critical_decay (f : ℝ → ℂ) {P : ℝ} (hP : 0 < P) (t γ C : ℝ)
    (hDecay : ∀ v : ℝ, (1 + |v|) ^ 3 * ‖laplace f (1 / 2 + (v : ℂ) * Complex.I)‖ ≤ C) :
    ‖laplace (scaledTwist f (Real.log P) t) (1 / 2 + (γ : ℂ) * Complex.I)‖ ≤
      C * Real.sqrt P / (1 + |γ + t|) ^ 3 := by
  rw [norm_scaledTwist_on_critical_line f hP]
  have hpos : 0 < (1 + |γ + t|) ^ 3 := pow_pos (by positivity) _
  apply (le_div_iff₀ hpos).2
  calc
    _ = Real.sqrt P * ((1 + |γ + t|) ^ 3 *
        ‖laplace f (1 / 2 + ((γ + t : ℝ) : ℂ) * Complex.I)‖) := by ring
    _ ≤ Real.sqrt P * C := mul_le_mul_of_nonneg_left (hDecay (γ + t)) (Real.sqrt_nonneg _)
    _ = _ := mul_comm _ _

/-- A linearly growing unit-window count is summable against the cubic Mellin tail. -/
theorem finite_window_count_to_cubic_decay {ι : Type*} (s : Finset ι)
    (w γ : ι → ℝ) (hW : ∀ z ∈ s, 0 ≤ w z) {A : ℝ} (hA : 0 ≤ A)
    (hCount : ∀ j : ℕ, (∑ z ∈ s.filter (fun z => ⌊|γ z|⌋₊ = j), w z) ≤ A * (1 + (j : ℝ))) :
    (∑ z ∈ s, w z / (1 + |γ z|) ^ 3) ≤ A * ∑' j : ℕ, 1 / (1 + (j : ℝ)) ^ 2 := by
  classical
  let b (z : ι) := ⌊|γ z|⌋₊
  let g (j : ℕ) := 1 / (1 + (j : ℝ)) ^ 2
  let r (z : ι) := w z / (1 + |γ z|) ^ 3
  have hg : Summable g := by
    refine ((Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)).congr fun j => ?_
    have hj : 0 ≤ (j : ℝ) + 1 := by positivity
    simp only [g, abs_of_nonneg hj, Real.rpow_two, add_comm (1 : ℝ)]
  have hfiber (j : ℕ) : (∑ z ∈ s.filter (fun z => b z = j), r z) ≤ A * g j := by
    let S := s.filter (fun z => b z = j)
    calc
      _ ≤ ∑ z ∈ S, w z / (1 + (j : ℝ)) ^ 3 := by
        refine Finset.sum_le_sum fun z hz => ?_
        obtain ⟨hzS, hzb⟩ := Finset.mem_filter.mp hz
        have hjz : (j : ℝ) ≤ |γ z| := by
          rw [← hzb]
          exact Nat.floor_le (abs_nonneg _)
        have hjden : 0 < (1 + (j : ℝ)) ^ 3 := by positivity
        exact div_le_div_of_nonneg_left (hW z hzS) hjden
          (pow_le_pow_left₀ (by positivity) (add_le_add_right hjz 1) 3)
      _ = (∑ z ∈ S, w z) / (1 + (j : ℝ)) ^ 3 := by rw [Finset.sum_div]
      _ ≤ A * (1 + (j : ℝ)) / (1 + (j : ℝ)) ^ 3 :=
        div_le_div_of_nonneg_right (hCount j) (by positivity)
      _ = _ := by
        dsimp [g]
        field_simp
  calc
    _ = ∑ j ∈ s.image b, ∑ z ∈ s.filter (fun z => b z = j), r z := by
      rw [Finset.sum_fiberwise_eq_sum_filter]
      have hfilter : s.filter (fun z => b z ∈ s.image b) = s :=
        Finset.filter_true_of_mem fun z hz => Finset.mem_image_of_mem b hz
      simp only [hfilter, r]
    _ ≤ ∑ j ∈ s.image b, A * g j := Finset.sum_le_sum fun j _ => hfiber j
    _ = A * ∑ j ∈ s.image b, g j := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hg.sum_le_tsum _ (fun j _ => by dsimp [g]; positivity)) hA

end

end B22BalancedMellin

end

section

open Finset

namespace B22BalancedMellin

noncomputable section
open scoped Classical

theorem laplace_cubic_envelope_real {h : ℝ → ℝ} (hSmooth : ContDiff ℝ (⊤ : ℕ∞) h)
    (hSupport : HasCompactSupport h) (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ v : ℝ,
      (1 + |v|) ^ 3 * ‖laplace (fun x => (h x : ℂ)) ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤ C := by
  obtain ⟨C₀, h₀⟩ := GoldbachR581.laplace_vertical_decay hSmooth hSupport σ 0
  obtain ⟨C₃, h₃⟩ := GoldbachR581.laplace_vertical_decay hSmooth hSupport σ 3
  refine ⟨8 * (1 + max (max C₀ C₃) 0), by positivity, fun v => ?_⟩
  let M : ℝ := 1 + max (max C₀ C₃) 0
  let E := ‖laplace (fun x => (h x : ℂ)) ((σ : ℂ) + (v : ℂ) * Complex.I)‖
  have hE : 0 ≤ E := norm_nonneg _
  have hM₀ : C₀ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans (by dsimp [M]; linarith))
  have hM₃ : C₃ ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans (by dsimp [M]; linarith))
  have hE₀ : E ≤ C₀ := by
    simpa only [pow_zero, one_mul, E, laplace, GoldbachR581.laplaceTransform,
      GoldbachR581.verticalPoint, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using h₀ v
  have hE₃ : |v| ^ 3 * E ≤ C₃ := by
    simpa only [E, laplace, GoldbachR581.laplaceTransform, GoldbachR581.verticalPoint,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using h₃ v
  change (1 + |v|) ^ 3 * E ≤ 8 * M
  by_cases hv : |v| ≤ 1
  · have hb : (1 + |v|) ^ 3 ≤ 8 := by
      calc
        _ ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith only [hv]) _
        _ = _ := by norm_num
    exact (mul_le_mul_of_nonneg_right hb hE).trans
      (mul_le_mul_of_nonneg_left (hE₀.trans hM₀) (by norm_num))
  · have hb : (1 + |v|) ^ 3 ≤ 8 * |v| ^ 3 := by
      calc
        _ ≤ (2 * |v|) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith [le_of_not_ge hv]) _
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_right hb hE).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hE₃.trans hM₃) (by norm_num))

def zeroMass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) : ℝ :=
  (analyticOrderNatAt (DirichletCharacter.LFunction χ) z : ℝ)

theorem critical_window_count {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (Z : Finset ℂ) (hZ : ∀ z ∈ Z, z.re = 1 / 2) (t : ℝ) (j : ℕ) :
    (∑ z ∈ Z.filter (fun z => ⌊|z.im + t|⌋₊ = j), zeroMass χ z) ≤
      (164 / 10) * (Real.log ((q : ℝ) * (2 + |t|)) + 6) * (1 + (j : ℝ)) := by
  let C := Z.filter (fun z => ⌊|z.im + t|⌋₊ = j)
  let T : ℝ := 2 + |t| + (j : ℝ)
  let U : ℝ := 2 + |t|
  let Spos := C.filter (fun z => |z.im - ((j : ℝ) - t)| ≤ 1)
  let Sneg := C.filter (fun z => |z.im - (-(j : ℝ) - t)| ≤ 1)
  have hT : 2 ≤ T := by dsimp [T]; linarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) j]
  have hj (z : ℂ) (hz : z ∈ C) : (j : ℝ) ≤ |z.im + t| ∧ |z.im + t| < (j : ℝ) + 1 := by
    rw [← (mem_filter.mp hz).2]
    exact ⟨Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
  have hCT (z : ℂ) (hz : z ∈ C) : z.re = 1 / 2 ∧ |z.im| ≤ T := by
    refine ⟨hZ z (mem_filter.mp hz).1, ?_⟩
    have ha : |z.im| ≤ |z.im + t| + |t| := by
      simpa only [add_neg_cancel_right, abs_neg] using abs_add_le (z.im + t) (-t)
    have := (hj z hz).2
    dsimp [T]
    linarith only [ha, this]
  have hcover : C ⊆ Spos ∪ Sneg := by
    intro z hz
    have hb := hj z hz
    apply mem_union.mpr
    by_cases hz₀ : 0 ≤ z.im + t
    · left
      simp only [abs_of_nonneg hz₀] at hb
      exact mem_filter.mpr ⟨hz, abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hb.2]⟩⟩
    · right
      simp only [abs_of_nonpos (le_of_not_ge hz₀)] at hb
      exact mem_filter.mpr ⟨hz, abs_le.mpr ⟨by linarith only [hb.2], by linarith only [hb.1]⟩⟩
  have hSpos := GoldbachGallagherArc.I_window_order_le χ hχ T hT C hCT ((j : ℝ) - t)
  have hSneg := GoldbachGallagherArc.I_window_order_le χ hχ T hT C hCT (-(j : ℝ) - t)
  have hsum : (∑ z ∈ C, zeroMass χ z) ≤
      (82 / 10) * (Real.log ((q : ℝ) * T) + 6) + (82 / 10) * (Real.log ((q : ℝ) * T) + 6) := by
    calc
      _ ≤ ∑ z ∈ Spos ∪ Sneg, zeroMass χ z :=
        sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ (∑ z ∈ Spos, zeroMass χ z) + (∑ z ∈ Sneg, zeroMass χ z) := by
        refine (le_add_of_nonneg_right (b := ∑ z ∈ Spos ∩ Sneg, zeroMass χ z) ?_).trans_eq ?_
        · exact sum_nonneg fun _ _ => Nat.cast_nonneg _
        · exact sum_union_inter
      _ ≤ _ := add_le_add hSpos hSneg
  have hU : 2 ≤ U := by dsimp [U]; linarith [abs_nonneg t]
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq₀ : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans_le hq
  have hscale : T ≤ U * (1 + (j : ℝ)) := by
    change U + (j : ℝ) ≤ U * (1 + (j : ℝ))
    have := mul_le_mul_of_nonneg_right (show 1 ≤ U by linarith only [hU])
      (Nat.cast_nonneg j)
    nlinarith only [this]
  have hlog : Real.log ((q : ℝ) * T) ≤ Real.log ((q : ℝ) * U) + (j : ℝ) := by
    calc
      _ ≤ Real.log (((q : ℝ) * U) * (1 + (j : ℝ))) := by
        apply (Real.log_le_log_iff (by positivity) (by positivity)).mpr
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hscale hq₀.le
      _ = Real.log ((q : ℝ) * U) + Real.log (1 + (j : ℝ)) := by
        rw [Real.log_mul (by positivity : (q : ℝ) * U ≠ 0) (by positivity : 1 + (j : ℝ) ≠ 0)]
      _ ≤ _ := by
        have hh := Real.log_le_sub_one_of_pos (show 0 < 1 + (j : ℝ) by positivity)
        linarith only [hh]
  have hqU : 1 ≤ (q : ℝ) * U := one_le_mul_of_one_le_of_one_le hq (by linarith only [hU])
  have hlog₀ : 0 ≤ Real.log ((q : ℝ) * U) := Real.log_nonneg hqU
  have hstep : Real.log ((q : ℝ) * T) + 6 ≤
      (Real.log ((q : ℝ) * U) + 6) * (1 + (j : ℝ)) := by
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ Real.log ((q : ℝ) * U) + 6 by
      linarith only [hlog₀]) (Nat.cast_nonneg j)
    nlinarith only [hlog, h]
  change _ ≤ (164 / 10) * (Real.log ((q : ℝ) * U) + 6) * (1 + (j : ℝ))
  calc
    _ ≤ (82 / 10) * (Real.log ((q : ℝ) * T) + 6) + (82 / 10) * (Real.log ((q : ℝ) * T) + 6) := hsum
    _ = (164 / 10) * (Real.log ((q : ℝ) * T) + 6) := by ring
    _ ≤ (164 / 10) * ((Real.log ((q : ℝ) * U) + 6) * (1 + (j : ℝ))) :=
      mul_le_mul_of_nonneg_left hstep (by norm_num)
    _ = _ := by ring

theorem critical_zeros_mellin_bound {h : ℝ → ℝ} (hSmooth : ContDiff ℝ (⊤ : ℕ∞) h)
    (hSupport : HasCompactSupport h)
    (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 → z.re = 1 / 2) :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ P > (0 : ℝ), ∀ t : ℝ,
        ‖∑' z : ℂ, GoldbachR581.dirichletCriticalZeroTerm χ
          (laplace (scaledTwist (fun x => (h x : ℂ)) (Real.log P) t)) z‖ ≤
        C * Real.sqrt P * (Real.log ((q : ℝ) * (2 + |t|)) + 6) := by
  obtain ⟨D, hD, hdecay⟩ := laplace_cubic_envelope_real hSmooth hSupport (1 / 2)
  let K : ℝ := ∑' j : ℕ, 1 / (1 + (j : ℝ)) ^ 2
  have hK : 0 ≤ K := tsum_nonneg (fun _ => by positivity)
  let C : ℝ := (164 / 10) * D * max K 1
  have hC : 0 < C := by
    dsimp [C]
    have : 0 < max K 1 := zero_lt_one.trans_le (le_max_right ..)
    positivity
  refine ⟨C, hC, fun q _ χ hχ P hP t => ?_⟩
  let L : ℝ := Real.log ((q : ℝ) * (2 + |t|)) + 6
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hqt : (1 : ℝ) ≤ (q : ℝ) * (2 + |t|) :=
    one_le_mul_of_one_le_of_one_le hq (by linarith [abs_nonneg t])
  have hL : 0 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hqt]
  let W := laplace (scaledTwist (fun x => (h x : ℂ)) (Real.log P) t)
  let u := GoldbachR581.dirichletCriticalZeroTerm χ W
  have hins (z : ℂ) (hz : z.re = 1 / 2) : ‖u z‖ = zeroMass χ z * ‖W z‖ := by
    have hz' : z.re ∈ Set.Ioo (0 : ℝ) 1 := by rw [hz]; exact ⟨by norm_num, by norm_num⟩
    dsimp only [u, GoldbachR581.dirichletCriticalZeroTerm, zeroMass]
    rw [ite_eq_left hz', GoldbachGallagherArc.I_dirichletOrder_eq_natOrder χ hz'.2]
    simp
  have hout (z : ℂ) (hz : z.re ≠ 1 / 2) : u z = 0 := by
    by_cases hstrip : z.re ∈ Set.Ioo (0 : ℝ) 1
    · have hnot : DirichletCharacter.LFunction χ z ≠ 0 :=
        fun hn => hz (hGRH q χ z hstrip.1 hstrip.2 hn)
      have hz₁ : z ≠ 1 := by
        intro he
        rw [he] at hstrip
        norm_num at hstrip
      have hOrder := GoldbachGallagherArc.I_order_eq_zero_of_ne_zero χ hz₁ hnot
      simp [u, GoldbachR581.dirichletCriticalZeroTerm, hstrip,
        GoldbachGallagherArc.I_dirichletOrder_eq_natOrder χ hstrip.2, hOrder]
    · simp [u, GoldbachR581.dirichletCriticalZeroTerm, hstrip]
  have hsum (Z : Finset ℂ) : (∑ z ∈ Z, ‖u z‖) ≤ C * Real.sqrt P * L := by
    let Z₀ := Z.filter (fun z => z.re = 1 / 2)
    have hZ₀ : ∀ z ∈ Z₀, z.re = 1 / 2 := fun z hz => (mem_filter.mp hz).2
    have hZero := finite_window_count_to_cubic_decay Z₀ (zeroMass χ) (fun z => z.im + t)
      (fun _ _ => Nat.cast_nonneg _) (show 0 ≤ (164 / 10 : ℝ) * L by positivity)
      (critical_window_count χ hχ Z₀ hZ₀ t)
    calc
      _ = ∑ z ∈ Z₀, ‖u z‖ := by
        symm
        refine sum_subset (filter_subset _ _) fun z hz hn => ?_
        have hn' : z.re ≠ 1 / 2 := fun h => hn (mem_filter.mpr ⟨hz, h⟩)
        simp [hout z hn']
      _ = ∑ z ∈ Z₀, zeroMass χ z * ‖W z‖ :=
        sum_congr rfl fun z hz => hins z (hZ₀ z hz)
      _ ≤ ∑ z ∈ Z₀, (D * Real.sqrt P) * (zeroMass χ z / (1 + |z.im + t|) ^ 3) := by
        refine sum_le_sum fun z hz => ?_
        have he : z = 1 / 2 + (z.im : ℂ) * Complex.I := by
          apply Complex.ext
          · simpa using hZ₀ z hz
          · simp
        have hW : ‖W z‖ ≤ D * Real.sqrt P / (1 + |z.im + t|) ^ 3 := by
          conv_lhs => rw [he]
          exact shift_critical_decay _ hP t z.im D
            (by simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hdecay)
        exact (mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _)).trans_eq (by unfold zeroMass; ring)
      _ = (D * Real.sqrt P) * ∑ z ∈ Z₀, zeroMass χ z / (1 + |z.im + t|) ^ 3 := (mul_sum ..).symm
      _ ≤ (D * Real.sqrt P) * ((164 / 10 : ℝ) * L * K) := mul_le_mul_of_nonneg_left hZero (by positivity)
      _ ≤ (D * Real.sqrt P) * ((164 / 10 : ℝ) * L * max K 1) := by
        gcongr
        exact le_max_left ..
      _ = _ := by unfold C; ring
  have hs := summable_of_sum_le (fun z => norm_nonneg (u z)) hsum
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_le hsum)

end

end B22BalancedMellin

end

section

open Finset MeasureTheory

namespace B22BalancedMellin

noncomputable section
open scoped Classical

def mangoldtComplex {q : ℕ} (χ : DirichletCharacter ℂ q) (f : ℝ → ℂ) : ℂ :=
  ∑' n : ℕ, (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
    f (Real.log (n : ℝ))

private theorem summable_mangoldt_of_support {q : ℕ} (χ : DirichletCharacter ℂ q)
    {f : ℝ → ℂ} {b : ℝ} (hb : ∀ x > b, f x = 0) :
    Summable (fun n : ℕ => (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
      f (Real.log (n : ℝ))) := by
  refine summable_of_ne_finset_zero (s := Finset.range (⌈Real.exp b⌉₊ + 1)) fun n hn => ?_
  have hlt : ⌈Real.exp b⌉₊ < n := by simpa only [mem_range, not_lt, Nat.succ_le_iff] using hn
  have hlt' : (⌈Real.exp b⌉₊ : ℝ) < (n : ℝ) := by exact_mod_cast hlt
  have he : Real.exp b < (n : ℝ) := (Nat.le_ceil _).trans_lt hlt'
  have hn₀ := (Real.exp_pos b).trans he
  rw [hb _ ((Real.lt_log_iff_exp_lt hn₀).2 he), mul_zero]

private theorem re_im_support {f : ℝ → ℂ} {a b : ℝ} (hf : tsupport f ⊆ Set.Icc a b) :
    (tsupport (fun x => (f x).re) ⊆ Set.Icc a b) ∧
    (tsupport (fun x => (f x).im) ⊆ Set.Icc a b) := by
  constructor
  · apply (closure_mono ?_).trans hf
    intro x hx
    change (f x).re ≠ 0 at hx
    exact fun h => hx (by simp [h])
  · apply (closure_mono ?_).trans hf
    intro x hx
    change (f x).im ≠ 0 at hx
    exact fun h => hx (by simp [h])

theorem complex_explicit {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {a b : ℝ} (hF : tsupport f ⊆ Set.Icc a b) (ha : 0 < a) :
    mangoldtComplex χ f =
      (if q = 1 then laplace f 1 else 0) -
        (∑' n : ℕ, laplace f (GoldbachR581.dirichletTrivialZero χ n)) -
        ∑' z : ℂ, GoldbachR581.dirichletCriticalZeroTerm χ (laplace f) z := by
  let r (x : ℝ) := (f x).re
  let s (x : ℝ) := (f x).im
  have hr : ContDiff ℝ (⊤ : ℕ∞) r := Complex.reCLM.contDiff.comp hf
  have hs : ContDiff ℝ (⊤ : ℕ∞) s := Complex.imCLM.contDiff.comp hf
  obtain ⟨hrS, hsS⟩ := re_im_support hF
  have hrC : HasCompactSupport r := isCompact_Icc.of_isClosed_subset isClosed_closure hrS
  have hsC : HasCompactSupport s := isCompact_Icc.of_isClosed_subset isClosed_closure hsS
  have hdecomp (x : ℝ) : f x = (r x : ℂ) + Complex.I * (s x : ℂ) := by
    rw [mul_comm]
    exact (Complex.re_add_im (f x)).symm
  have hInt (u : ℝ → ℝ) (hu : Continuous u) (hC : HasCompactSupport u) (z : ℂ) :
      Integrable (fun x : ℝ => (u x : ℂ) * Complex.exp (z * (x : ℂ))) := by
    apply Continuous.integrable_of_hasCompactSupport
    · fun_prop
    · apply HasCompactSupport.mul_right
      apply hC.mono
      intro x hx
      change (u x : ℂ) ≠ 0 at hx
      exact fun e => hx (by simp [e])
  have hLaplace (z : ℂ) :
      laplace f z = GoldbachR581.laplaceTransform r z +
        Complex.I * GoldbachR581.laplaceTransform s z := by
    unfold laplace GoldbachR581.laplaceTransform
    rw [← integral_const_mul, ← integral_add (hInt r hr.continuous hrC z)
      ((hInt s hs.continuous hsC z).const_mul Complex.I)]
    apply integral_congr_ae
    filter_upwards with x
    rw [hdecomp]
    ring
  have hFinite (u : ℝ → ℝ) (hu : tsupport u ⊆ Set.Icc a b) :
      Summable (fun n : ℕ => (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
        (u (Real.log (n : ℝ)) : ℂ)) := by
    refine summable_mangoldt_of_support χ (f := fun x => (u x : ℂ)) (b := b) ?_
    intro x hx
    have hn : x ∉ Function.support u := fun h => (not_le_of_gt hx) (hu (subset_closure h)).2
    rw [Function.notMem_support.mp hn, Complex.ofReal_zero]
  have hM : mangoldtComplex χ f = GoldbachR581.mangoldtSum χ r +
      Complex.I * GoldbachR581.mangoldtSum χ s := by
    unfold mangoldtComplex GoldbachR581.mangoldtSum
    rw [← (hFinite s hsS).tsum_mul_left Complex.I,
      ← (hFinite r hrS).tsum_add ((hFinite s hsS).mul_left Complex.I)]
    apply tsum_congr
    intro n
    rw [hdecomp]
    ring
  have hRTriv := (GoldbachR581.summable_norm_laplace_dirichletTrivialZero χ
    (hr.continuous.integrable_of_hasCompactSupport hrC)
    (subset_closure.trans (hrS.trans Set.Icc_subset_Ici_self)) ha).of_norm
  have hSTriv := (GoldbachR581.summable_norm_laplace_dirichletTrivialZero χ
    (hs.continuous.integrable_of_hasCompactSupport hsC)
    (subset_closure.trans (hsS.trans Set.Icc_subset_Ici_self)) ha).of_norm
  have hRCrit := (GoldbachR581.summable_norm_laplace_dirichletCriticalZero χ hr hrS).of_norm
  have hSCrit := (GoldbachR581.summable_norm_laplace_dirichletCriticalZero χ hs hsS).of_norm
  have hTriv : (∑' n : ℕ, laplace f (GoldbachR581.dirichletTrivialZero χ n)) =
      (∑' n : ℕ, GoldbachR581.laplaceTransform r (GoldbachR581.dirichletTrivialZero χ n)) +
        Complex.I * (∑' n : ℕ, GoldbachR581.laplaceTransform s (GoldbachR581.dirichletTrivialZero χ n)) := by
    simp only [hLaplace]
    rw [hRTriv.tsum_add (hSTriv.mul_left Complex.I), hSTriv.tsum_mul_left Complex.I]
  have hsplit (z : ℂ) : GoldbachR581.dirichletCriticalZeroTerm χ (laplace f) z =
      GoldbachR581.dirichletCriticalZeroTerm χ (GoldbachR581.laplaceTransform r) z +
      Complex.I * GoldbachR581.dirichletCriticalZeroTerm χ (GoldbachR581.laplaceTransform s) z := by
    unfold GoldbachR581.dirichletCriticalZeroTerm
    split_ifs
    · rw [hLaplace]
      ring
    · simp
  have hCrit : (∑' z : ℂ, GoldbachR581.dirichletCriticalZeroTerm χ (laplace f) z) =
      (∑' z : ℂ, GoldbachR581.dirichletCriticalZeroTerm χ (GoldbachR581.laplaceTransform r) z) +
      Complex.I * (∑' z : ℂ, GoldbachR581.dirichletCriticalZeroTerm χ (GoldbachR581.laplaceTransform s) z) := by
    simp only [hsplit]
    rw [hRCrit.tsum_add (hSCrit.mul_left Complex.I), hSCrit.tsum_mul_left Complex.I]
  rw [hM, hTriv, hCrit, GoldbachR581.mangoldtSum_eq_full_zero_sums hχ hr hrS ha,
    GoldbachR581.mangoldtSum_eq_full_zero_sums hχ hs hsS ha]
  by_cases hq : q = 1 <;> simp only [hq, ite_true, ite_false, hLaplace] <;> ring

theorem complex_explicit_nonprincipal {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hq : q ≠ 1) {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {a b : ℝ} (hF : tsupport f ⊆ Set.Icc a b) (ha : 0 < a) :
    mangoldtComplex χ f =
      -(∑' n : ℕ, laplace f (GoldbachR581.dirichletTrivialZero χ n)) -
        ∑' z : ℂ, GoldbachR581.dirichletCriticalZeroTerm χ (laplace f) z := by
  simpa only [hq, ite_false, zero_sub] using complex_explicit hχ hf hF ha

private theorem norm_laplace_negative_re {f : ℝ → ℂ} (hf : Integrable f) {a : ℝ}
    (ha : Function.support f ⊆ Set.Ici a) {z : ℂ} (hz : z.re ≤ 0) :
    ‖laplace f z‖ ≤ (∫ x : ℝ, ‖f x‖) * Real.exp (z.re * a) := by
  unfold laplace
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_mul_const]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    (hf.norm.mul_const _) (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : f x = 0
  · simp [hx]
  have hax : a ≤ x := ha (Function.mem_support.mpr hx)
  simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hax hz))
    (norm_nonneg _)

theorem trivial_zeros_mellin_bound {f : ℝ → ℂ} (hf : Integrable f) {a : ℝ}
    (ha : Function.support f ⊆ Set.Ici a) :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (P t : ℝ), 1 ≤ a + Real.log P →
      ‖∑' n : ℕ, laplace (scaledTwist f (Real.log P) t) (GoldbachR581.dirichletTrivialZero χ n)‖ ≤ C := by
  let A : ℝ := ∫ x : ℝ, ‖f x‖
  have hA : 0 ≤ A := integral_nonneg (fun _ => norm_nonneg _)
  let K : ℝ := ∑' n : ℕ, (Real.exp (-2 : ℝ)) ^ n
  have hK : 0 ≤ K := tsum_nonneg (fun _ => by positivity)
  refine ⟨1 + A * K, by positivity, fun q χ P t hP => ?_⟩
  let u (n : ℕ) := laplace (scaledTwist f (Real.log P) t) (GoldbachR581.dirichletTrivialZero χ n)
  have hnorm (n : ℕ) : ‖u n‖ ≤ A * (Real.exp (-2 : ℝ)) ^ n := by
    let z := GoldbachR581.dirichletTrivialZero χ n
    have hz₀ : z.re ≤ -(2 * (n : ℝ)) := GoldbachGallagherArc.E_trivialZero_re_le χ n
    have hz : z.re ≤ 0 := hz₀.trans (neg_nonpos.mpr (by positivity))
    have hre : (z + (t : ℂ) * Complex.I).re = z.re := by simp [Complex.mul_re]
    have hEnv : ‖laplace f (z + (t : ℂ) * Complex.I)‖ ≤ A * Real.exp (z.re * a) := by
      simpa only [hre] using (norm_laplace_negative_re hf ha
        (z := z + (t : ℂ) * Complex.I) (hre.symm ▸ hz))
    have hprod : z.re * (a + Real.log P) ≤ -(2 * (n : ℝ)) := by
      have h := mul_nonpos_of_nonpos_of_nonneg hz (sub_nonneg.mpr hP)
      nlinarith only [h, hz₀]
    calc
      _ = Real.exp (z.re * Real.log P) * ‖laplace f (z + (t : ℂ) * Complex.I)‖ := by
        change ‖laplace (scaledTwist f (Real.log P) t) z‖ = _
        rw [laplace_scaledTwist, norm_mul, Complex.norm_exp]
        simp [Complex.mul_re]
      _ ≤ Real.exp (z.re * Real.log P) * (A * Real.exp (z.re * a)) :=
        mul_le_mul_of_nonneg_left hEnv (Real.exp_nonneg _)
      _ = A * Real.exp (z.re * (a + Real.log P)) := by rw [mul_add, Real.exp_add]; ring
      _ ≤ A * Real.exp (-(2 * (n : ℝ))) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hprod) hA
      _ = _ := by
        rw [← Real.exp_nat_mul, show -(2 * (n : ℝ)) = (n : ℝ) * (-2) by ring]
  have hgeo : Summable (fun n : ℕ => (Real.exp (-2 : ℝ)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by norm_num))
  have hs : Summable (fun n => ‖u n‖) :=
    (hgeo.mul_left A).of_nonneg_of_le (fun _ => norm_nonneg _) hnorm
  have htsum : (∑' n : ℕ, ‖u n‖) ≤ A * K := by
    have hh := hs.tsum_mono (hgeo.mul_left A) hnorm
    simpa only [K, hgeo.tsum_mul_left] using hh
  exact (norm_tsum_le_tsum_norm hs).trans (htsum.trans (le_add_of_nonneg_left zero_le_one))

/-- Smooth Mellin twists have a square-root error after taking out the principal pole. -/
theorem smooth_mangoldt_mellin_error_bound {h : ℝ → ℝ} (hSmooth : ContDiff ℝ (⊤ : ℕ∞) h)
    {a b : ℝ} (hSupport : tsupport h ⊆ Set.Icc a b)
    (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 → z.re = 1 / 2) :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ (P t : ℝ), 1 ≤ P → 1 ≤ a + Real.log P →
      let f := scaledTwist (fun x => (h x : ℂ)) (Real.log P) t
      ‖mangoldtComplex χ f - (if q = 1 then laplace f 1 else 0)‖ ≤
        C * Real.sqrt P * (Real.log ((q : ℝ) * (2 + |t|)) + 6) := by
  have hCompact : HasCompactSupport h := isCompact_Icc.of_isClosed_subset isClosed_closure hSupport
  let F (x : ℝ) : ℂ := h x
  have hCompactF : HasCompactSupport F := by
    apply hCompact.mono
    intro x hx
    change (h x : ℂ) ≠ 0 at hx
    exact fun e => hx (by simp [e])
  have hSmoothF : ContDiff ℝ (⊤ : ℕ∞) F := Complex.ofRealCLM.contDiff.comp hSmooth
  have hLeft : Function.support F ⊆ Set.Ici a := by
    intro x hx
    have hx' : x ∈ Function.support h := fun e => hx (by simp [F, e])
    exact (hSupport (subset_closure hx')).1
  obtain ⟨C₁, hC₁, hCrit⟩ := critical_zeros_mellin_bound hSmooth hCompact hGRH
  obtain ⟨C₀, hC₀, hTriv⟩ := trivial_zeros_mellin_bound
    (hSmoothF.continuous.integrable_of_hasCompactSupport hCompactF) hLeft
  refine ⟨C₀ + C₁, add_pos hC₀ hC₁, fun q _ χ hχ P t hP hLog => ?_⟩
  let f := scaledTwist F (Real.log P) t
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := by
    unfold f scaledTwist
    have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => x - Real.log P) :=
      contDiff_id.sub contDiff_const
    have hcc : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => ((x - Real.log P : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hc
    exact (hSmoothF.comp hc).mul (Complex.contDiff_exp.comp ((contDiff_const.mul hcc).mul contDiff_const))
  have hsupp : tsupport f ⊆ Set.Icc (a + Real.log P) (b + Real.log P) := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    have hx' : x - Real.log P ∈ Function.support h := by
      intro e
      exact hx (by simp [f, scaledTwist, F, e])
    obtain ⟨hlo, hhi⟩ := hSupport (subset_closure hx')
    exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
  have hu : 0 < a + Real.log P := zero_lt_one.trans_le hLog
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have hQ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let L : ℝ := Real.log ((q : ℝ) * (2 + |t|)) + 6
  have hL : 1 ≤ L := by
    dsimp [L]
    have hqt : (1 : ℝ) ≤ (q : ℝ) * (2 + |t|) :=
      one_le_mul_of_one_le_of_one_le hQ (by linarith [abs_nonneg t])
    linarith [Real.log_nonneg hqt]
  have hroot : 1 ≤ Real.sqrt P := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hP
  have hscale : 1 ≤ Real.sqrt P * L := one_le_mul_of_one_le_of_one_le hroot hL
  change ‖mangoldtComplex χ f - (if q = 1 then laplace f 1 else 0)‖ ≤ (C₀ + C₁) * Real.sqrt P * L
  rw [complex_explicit hχ hf hsupp hu, show ∀ (m a b : ℂ), m - a - b - m = -a - b by intros; ring]
  calc
    _ ≤ ‖-(∑' n : ℕ, laplace f (GoldbachR581.dirichletTrivialZero χ n))‖ +
      ‖∑' z : ℂ, GoldbachR581.dirichletCriticalZeroTerm χ (laplace f) z‖ := norm_sub_le _ _
    _ ≤ C₀ + C₁ * Real.sqrt P * L := by
      rw [norm_neg]
      exact add_le_add (hTriv q χ P t hLog) (hCrit q χ hχ P hP₀ t)
    _ ≤ (C₀ * (Real.sqrt P * L)) + C₁ * Real.sqrt P * L :=
      (add_le_add_left) (le_mul_of_one_le_right hC₀.le hscale) _
    _ = _ := by ring

end

end B22BalancedMellin

end

section

open Finset
open MeasureTheory
open scoped Interval

namespace B22BalancedMellin

noncomputable section
open scoped Classical

def primeLog (n : ℕ) : ℝ := if n.Prime then Real.log (n : ℝ) else 0

def primeComplex {q : ℕ} (χ : DirichletCharacter ℂ q) (f : ℝ → ℂ) : ℂ :=
  ∑' n : ℕ, (χ (n : ZMod q) * (primeLog n : ℂ)) * f (Real.log (n : ℝ))

private theorem scaledTwist_zero_past {h : ℝ → ℝ} {a b P t : ℝ}
    (hSupport : tsupport h ⊆ Set.Icc a b) (hP : 0 < P) {n : ℕ}
    (hn : ⌈P * Real.exp b⌉₊ < n) :
    scaledTwist (fun x => (h x : ℂ)) (Real.log P) t (Real.log (n : ℝ)) = 0 := by
  have hn' : (⌈P * Real.exp b⌉₊ : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hPexp : P * Real.exp b < (n : ℝ) := (Nat.le_ceil _).trans_lt hn'
  have hn₀ := (mul_pos hP (Real.exp_pos b)).trans hPexp
  have hb : b < Real.log (n : ℝ) - Real.log P := by
    have he := (Real.log_lt_log_iff (mul_pos hP (Real.exp_pos b)) hn₀).2 hPexp
    rw [Real.log_mul hP.ne' (Real.exp_pos b).ne', Real.log_exp] at he
    linarith only [he]
  have hm : Real.log (n : ℝ) - Real.log P ∉ Function.support h :=
    fun hx => (not_le_of_gt hb) (hSupport (subset_closure hx)).2
  simp [scaledTwist, Function.notMem_support.mp hm]

theorem primeComplex_scaled_finset {a b P t : ℝ} {h : ℝ → ℝ}
    (hSupport : tsupport h ⊆ Set.Icc a b) (hP : 0 < P)
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    primeComplex χ (scaledTwist (fun x => (h x : ℂ)) (Real.log P) t) =
      ∑ n ∈ Icc 1 ⌈P * Real.exp b⌉₊, (χ (n : ZMod q) * (primeLog n : ℂ)) *
        scaledTwist (fun x => (h x : ℂ)) (Real.log P) t (Real.log (n : ℝ)) := by
  unfold primeComplex
  refine tsum_eq_sum fun n hn => ?_
  by_cases hn₀ : n = 0
  · simp [primeLog, hn₀]
  · have hn' := lt_of_not_ge (fun he => hn (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn₀, he⟩))
    rw [scaledTwist_zero_past hSupport hP hn', mul_zero]

theorem prime_mangoldt_mellin_difference (h : ℝ → ℝ) {a b : ℝ} (hCont : Continuous h)
    (hSupport : tsupport h ⊆ Set.Icc a b) :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (P t : ℝ), 1 ≤ P →
      let f := scaledTwist (fun x => (h x : ℂ)) (Real.log P) t
      ‖mangoldtComplex χ f - primeComplex χ f‖ ≤ C * Real.sqrt P := by
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hCont.continuousOn
  obtain ⟨K, hK, hKbound⟩ := Conjectures.Goldbach.B22BalancedShortFactorResidual_aux.exists_prime_power_sum_le
  let A := max D 1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right ..)
  let F : ℝ := Real.sqrt (Real.exp b + 1)
  have hF : 0 < F := Real.sqrt_pos.mpr (by positivity)
  refine ⟨A * K * F, by positivity, fun q _ χ P t hP => ?_⟩
  let f := scaledTwist (fun x => (h x : ℂ)) (Real.log P) t
  let N : ℕ := ⌈P * Real.exp b⌉₊
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have htail (n : ℕ) (hn : N < n) : f (Real.log (n : ℝ)) = 0 := by
    exact scaledTwist_zero_past hSupport hP₀ hn
  have hnorm (x : ℝ) : ‖f x‖ ≤ A := by
    unfold f scaledTwist
    rw [norm_mul, Complex.norm_exp, Complex.norm_real]
    have he : (((t : ℂ) * (↑(x - Real.log P) : ℂ)) * Complex.I).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [he, Real.exp_zero, mul_one]
    by_cases hx : x - Real.log P ∈ Function.support h
    · exact (hD _ (hSupport (subset_closure hx))).trans (le_max_left ..)
    · rw [Function.notMem_support.mp hx, norm_zero]
      exact hA.le
  have hM : mangoldtComplex χ f = ∑ n ∈ Icc 1 N,
      (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * f (Real.log (n : ℝ)) := by
    unfold mangoldtComplex
    refine tsum_eq_sum fun n hn => ?_
    by_cases hn₀ : n = 0
    · simp [hn₀]
    · have hgt : N < n := lt_of_not_ge (fun h => hn (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn₀, h⟩))
      rw [htail n hgt, mul_zero]
  have hPrime : primeComplex χ f = ∑ n ∈ Icc 1 N,
      (χ (n : ZMod q) * (primeLog n : ℂ)) * f (Real.log (n : ℝ)) :=
    primeComplex_scaled_finset hSupport hP₀ χ
  change ‖mangoldtComplex χ f - primeComplex χ f‖ ≤ A * K * F * Real.sqrt P
  rw [hM, hPrime, ← sum_sub_distrib]
  have hdiff :
      (∑ n ∈ Icc 1 N, ((χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
        f (Real.log (n : ℝ)) - (χ (n : ZMod q) * (primeLog n : ℂ)) * f (Real.log (n : ℝ)))) =
      ∑ n ∈ (Icc 1 N).filter (fun n => ¬n.Prime),
        (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * f (Real.log (n : ℝ)) := by
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : n.Prime
    · simp [primeLog, hn, ArithmeticFunction.vonMangoldt_apply_prime hn]
    · simp [primeLog, hn]
  rw [hdiff]
  have hNs : (N : ℝ) ≤ P * (Real.exp b + 1) := by
    have hN := (Nat.ceil_lt_add_one (show 0 ≤ P * Real.exp b by positivity)).le
    linarith only [hN, hP]
  have hsqrt : Real.sqrt (N : ℝ) ≤ F * Real.sqrt P := by
    refine (Real.sqrt_le_sqrt hNs).trans_eq ?_
    rw [Real.sqrt_mul hP₀.le, mul_comm]
  calc
    _ ≤ ∑ n ∈ (Icc 1 N).filter (fun n => ¬n.Prime),
        ‖(χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * f (Real.log (n : ℝ))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ (Icc 1 N).filter (fun n => ¬n.Prime), A * ArithmeticFunction.vonMangoldt n := by
      refine sum_le_sum fun n _ => ?_
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hΛ : (‖χ (n : ZMod q)‖ * ArithmeticFunction.vonMangoldt n) ≤
          ArithmeticFunction.vonMangoldt n := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
      exact (mul_le_mul hΛ (hnorm _) (norm_nonneg _)
        ArithmeticFunction.vonMangoldt_nonneg).trans_eq (mul_comm _ _)
    _ = A * ∑ n ∈ (Icc 1 N).filter (fun n => ¬n.Prime), ArithmeticFunction.vonMangoldt n :=
      (Finset.mul_sum ..).symm
    _ ≤ A * (K * Real.sqrt (N : ℝ)) := mul_le_mul_of_nonneg_left (hKbound _) hA.le
    _ ≤ A * (K * (F * Real.sqrt P)) := by gcongr
    _ = _ := by ring

/-- The smooth prime row in the wide-arc calculation, with the principal pole retained. -/
theorem smooth_prime_mellin_error_bound {h : ℝ → ℝ} (hSmooth : ContDiff ℝ (⊤ : ℕ∞) h)
    {a b : ℝ} (hSupport : tsupport h ⊆ Set.Icc a b)
    (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 → z.re = 1 / 2) :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ (P t : ℝ), 1 ≤ P → 1 ≤ a + Real.log P →
      let f := scaledTwist (fun x => (h x : ℂ)) (Real.log P) t
      ‖primeComplex χ f - (if q = 1 then laplace f 1 else 0)‖ ≤
        C * Real.sqrt P * (Real.log ((q : ℝ) * (2 + |t|)) + 6) := by
  obtain ⟨A, hA, hM⟩ := smooth_mangoldt_mellin_error_bound hSmooth hSupport hGRH
  obtain ⟨B, hB, hDiff⟩ := prime_mangoldt_mellin_difference h hSmooth.continuous hSupport
  refine ⟨A + B, add_pos hA hB, fun q _ χ hχ P t hP hLog => ?_⟩
  let f := scaledTwist (fun x => (h x : ℂ)) (Real.log P) t
  let L : ℝ := Real.log ((q : ℝ) * (2 + |t|)) + 6
  let pole := if q = 1 then laplace f 1 else 0
  have hQ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hL : 1 ≤ L := by
    have hprod : (1 : ℝ) ≤ (q : ℝ) * (2 + |t|) :=
      one_le_mul_of_one_le_of_one_le hQ (by linarith [abs_nonneg t])
    dsimp [L]
    linarith [Real.log_nonneg hprod]
  change ‖primeComplex χ f - pole‖ ≤ (A + B) * Real.sqrt P * L
  have he : primeComplex χ f - pole =
      (mangoldtComplex χ f - pole) - (mangoldtComplex χ f - primeComplex χ f) := by ring
  calc
    _ = ‖(mangoldtComplex χ f - pole) - (mangoldtComplex χ f - primeComplex χ f)‖ := congrArg norm he
    _ ≤ ‖mangoldtComplex χ f - pole‖ + ‖mangoldtComplex χ f - primeComplex χ f‖ := norm_sub_le _ _
    _ ≤ A * Real.sqrt P * L + B * Real.sqrt P :=
      (add_le_add) (hM q χ hχ P t hP hLog) (hDiff q χ P t hP)
    _ ≤ A * Real.sqrt P * L + B * Real.sqrt P * L :=
      (add_le_add_right) (le_mul_of_one_le_right (by positivity) hL) _
    _ = _ := by ring

theorem smooth_prime_mellin_bound {h : ℝ → ℝ} (hSmooth : ContDiff ℝ (⊤ : ℕ∞) h)
    {a b : ℝ} (hSupport : tsupport h ⊆ Set.Icc a b)
    (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 → z.re = 1 / 2) :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → q ≠ 1 → ∀ (P t : ℝ), 1 ≤ P → 1 ≤ a + Real.log P →
      ‖primeComplex χ (scaledTwist (fun x => (h x : ℂ)) (Real.log P) t)‖ ≤
        C * Real.sqrt P * (Real.log ((q : ℝ) * (2 + |t|)) + 6) := by
  obtain ⟨C, hC, hh⟩ := smooth_prime_mellin_error_bound hSmooth hSupport hGRH
  refine ⟨C, hC, fun q _ χ hχ hq P t hP hLog => ?_⟩
  simpa only [hq, ite_false, sub_zero] using hh q χ hχ P t hP hLog

/-- The pole of the principal row has cubic decay in the Mellin height. -/
theorem smooth_mellin_pole_bound {h : ℝ → ℝ} (hSmooth : ContDiff ℝ (⊤ : ℕ∞) h)
    (hSupport : HasCompactSupport h) :
    ∃ C > (0 : ℝ), ∀ (P t : ℝ), 0 < P →
      ‖laplace (scaledTwist (fun x => (h x : ℂ)) (Real.log P) t) 1‖ ≤
        C * P / (1 + |t|) ^ 3 := by
  obtain ⟨C, hC, hE⟩ := laplace_cubic_envelope_real hSmooth hSupport 1
  refine ⟨C, hC, fun P t hP => ?_⟩
  have henv : ‖laplace (fun x => (h x : ℂ)) (1 + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 3 := by
    apply (le_div_iff₀ (by positivity)).2
    simpa only [Complex.ofReal_one, mul_comm] using hE t
  rw [laplace_scaledTwist, norm_mul, Complex.norm_exp, one_mul, Complex.ofReal_re, Real.exp_log hP]
  exact (mul_le_mul_of_nonneg_left henv hP.le).trans_eq (by ring)

/-- The decaying pole contributes only its fixed square mass, even after
paying for Abel summation in the free short variable. -/
theorem square_with_decaying_pole (F : ℝ → ℂ) (hF : Continuous F)
    {A B T : ℝ} (hT : 0 ≤ T)
    (hbound : ∀ t ∈ Set.Icc (-T) T, ‖F t‖ ≤ A / (1 + |t|) ^ 3 + B) :
    (∫ t in (-T)..T, (1 + |t|) ^ 2 * ‖F t‖ ^ 2) ≤
      2 * Real.pi * A ^ 2 + 4 * T * (1 + T) ^ 2 * B ^ 2 := by
  let f (t : ℝ) := (1 + |t|) ^ 2 * ‖F t‖ ^ 2
  let g (t : ℝ) := 2 * A ^ 2 * (1 + t ^ 2)⁻¹ + 2 * (1 + T) ^ 2 * B ^ 2
  let inv (t : ℝ) := (1 + t ^ 2)⁻¹
  have hle : -T ≤ T := by linarith only [hT]
  have hf : Continuous f := by unfold f; fun_prop
  have hi : Continuous inv := by
    unfold inv
    refine (continuous_const.add (continuous_id.pow 2)).inv₀ fun t => ?_
    change (1 + t ^ 2 : ℝ) ≠ 0
    positivity
  have hg : Continuous g := hi.const_mul (2 * A ^ 2) |>.add continuous_const
  have hpt (t : ℝ) (ht : t ∈ Set.Icc (-T) T) : f t ≤ g t := by
    let u := 1 + |t|
    have h₁ : 1 ≤ u := by dsimp [u]; linarith only [abs_nonneg t]
    have hu : 0 < u := zero_lt_one.trans_le h₁
    have hnorm : u * ‖F t‖ ≤ A / u ^ 2 + u * B := by
      calc
        _ ≤ u * (A / u ^ 3 + B) := mul_le_mul_of_nonneg_left (hbound t ht) hu.le
        _ = _ := by field_simp
    have hut : u ≤ 1 + T := add_le_add_right (abs_le.mpr ht) _
    have hshort : (u * B) ^ 2 ≤ (1 + T) ^ 2 * B ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hut _) (sq_nonneg _)
    have hden : 1 + t ^ 2 ≤ u ^ 4 := by
      calc
        _ ≤ u ^ 2 := by dsimp [u]; nlinarith only [abs_nonneg t, sq_abs t]
        _ ≤ _ := pow_le_pow_right₀ h₁ (by norm_num)
    have hpole : (A / u ^ 2) ^ 2 ≤ A ^ 2 * (1 + t ^ 2)⁻¹ := by
      rw [div_pow, ← pow_mul, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by simpa using hden)
    calc
      f t = (u * ‖F t‖) ^ 2 := (mul_pow _ _ _).symm
      _ ≤ (A / u ^ 2 + u * B) ^ 2 := pow_le_pow_left₀ (by positivity) hnorm _
      _ ≤ 2 * (A / u ^ 2) ^ 2 + 2 * (u * B) ^ 2 := by
        nlinarith only [sq_nonneg (A / u ^ 2 - u * B)]
      _ ≤ g t := by
        dsimp [g]
        nlinarith only [hpole, hshort]
  have hinv : (∫ t in (-T)..T, inv t) ≤ Real.pi := by
    unfold inv
    rw [integral_inv_one_add_sq, Real.arctan_neg]
    linarith only [Real.arctan_lt_pi_div_two T]
  calc
    _ ≤ ∫ t in (-T)..T, g t := intervalIntegral.integral_mono_on hle
      (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) hpt
    _ = 2 * A ^ 2 * (∫ t in (-T)..T, inv t) +
        (2 * T) * (2 * (1 + T) ^ 2 * B ^ 2) := by
      change (∫ t in (-T)..T, 2 * A ^ 2 * inv t + 2 * (1 + T) ^ 2 * B ^ 2) = _
      rw [intervalIntegral.integral_add ((hi.const_mul _).intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 2 * A ^ 2 by positivity)
      linarith

/-- Conductor one in the wide-arc estimate, with the loss from taking an
ordinary initial interval bound in the other variable included in the integrand. -/
theorem smooth_principal_mellin_weighted_square {h : ℝ → ℝ}
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) h) {a b : ℝ} (hSupport : tsupport h ⊆ Set.Icc a b)
    (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 → z.re = 1 / 2) :
    ∃ A > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (P T : ℝ), 1 ≤ P → 1 ≤ a + Real.log P → 0 ≤ T →
      (∫ t in (-T)..T, (1 + |t|) ^ 2 *
        ‖primeComplex (1 : DirichletCharacter ℂ 1)
          (scaledTwist (fun x => (h x : ℂ)) (Real.log P) t)‖ ^ 2) ≤
        2 * Real.pi * (A * P) ^ 2 +
          4 * T * (1 + T) ^ 2 * (C * Real.sqrt P * (Real.log (2 + T) + 6)) ^ 2 := by
  obtain ⟨A, hA, hpole⟩ := smooth_mellin_pole_bound hSmooth
    (isCompact_Icc.of_isClosed_subset isClosed_closure hSupport)
  obtain ⟨C, hC, herr⟩ := smooth_prime_mellin_error_bound hSmooth hSupport hGRH
  refine ⟨A, hA, C, hC, fun P T hP hLog hT => ?_⟩
  let χ : DirichletCharacter ℂ 1 := 1
  let F (t : ℝ) := primeComplex χ (scaledTwist (fun x => (h x : ℂ)) (Real.log P) t)
  have hP₀ := zero_lt_one.trans_le hP
  have hF : Continuous F := by
    unfold F
    simp_rw [primeComplex_scaled_finset hSupport hP₀ χ]
    apply continuous_finsetSum
    intro n _
    unfold scaledTwist
    fun_prop
  apply square_with_decaying_pole F hF hT
  intro t ht
  let f := scaledTwist (fun x => (h x : ℂ)) (Real.log P) t
  have hbound : ‖F t - laplace f 1‖ ≤ C * Real.sqrt P * (Real.log (2 + |t|) + 6) := by
    simpa only [F, f, ite_true, Nat.cast_one, one_mul] using
      herr 1 χ DirichletCharacter.isPrimitive_one_level_one P t hP hLog
  have hLT : Real.log (2 + |t|) ≤ Real.log (2 + T) :=
    Real.log_le_log (by positivity) (add_le_add_right (abs_le.mpr ht) _)
  calc
    ‖F t‖ ≤ ‖laplace f 1‖ + ‖F t - laplace f 1‖ := by
      simpa only [add_sub_cancel] using norm_add_le (laplace f 1) (F t - laplace f 1)
    _ ≤ A * P / (1 + |t|) ^ 3 + C * Real.sqrt P * (Real.log (2 + |t|) + 6) :=
      (add_le_add) (hpole P t hP₀) hbound
    _ ≤ _ := by gcongr

/-- Summing the local square-root bound over the allowed conductor family
and Mellin heights costs the family size times the length of the height interval. -/
theorem finite_family_mellin_l2 {ι : Type*} (S : Finset ι) (F : ι → ℝ → ℂ)
    {T C U : ℝ} (hT : 0 ≤ T) (hcard : (S.card : ℝ) ≤ U)
    (hcont : ∀ i ∈ S, Continuous (F i))
    (hbound : ∀ i ∈ S, ∀ t ∈ Set.Icc (-T) T, ‖F i t‖ ≤ C) :
    (∑ i ∈ S, ∫ t in (-T)..T, ‖F i t‖ ^ 2) ≤ 2 * T * U * C ^ 2 := by
  have hc (i : ι) (hi : i ∈ S) : (∫ t in (-T)..T, ‖F i t‖ ^ 2) ≤ 2 * T * C ^ 2 := by
    have hle : -T ≤ T := by linarith only [hT]
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hle
      (((hcont i hi).norm.pow 2).intervalIntegrable _ _)
      (intervalIntegrable_const (c := C ^ 2))
      (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hbound i hi t ht) 2)
    have hConst : (∫ _t in (-T)..T, C ^ 2) = 2 * T * C ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    exact hmono.trans_eq hConst
  calc
    _ ≤ ∑ _i ∈ S, 2 * T * C ^ 2 := sum_le_sum hc
    _ = (S.card : ℝ) * (2 * T * C ^ 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ U * (2 * T * C ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

end

end B22BalancedMellin

end

section

open Finset

namespace B22BalancedPhysicalProjection

open B13BilateralVaughanReductionProof
open DyadicMixedB4GaussLift DyadicMixedB4DualCharacter
open B22BalancedCharacterLayers B22BalancedMellin

noncomputable section

theorem reduced_product_coprime {q a g : ℕ} (hg : 0 < g) (ha : a.gcd q = g) :
    (a/g).Coprime (q/g) := by
  rw [← ha] at hg ⊢
  exact Nat.coprime_div_gcd_div_gcd hg

theorem physical_reduction_phase {q a c p g r : ℕ} [NeZero r]
    (hg : 0 < g) (hq : q = g*r) (ha : g ∣ a) :
    DyadicMixedB4Geometric.phase ((a:ℝ)*(p:ℝ)*((c:ℝ)/q)) =
      ZMod.stdAddChar ((a/g*p*c : ℕ) : ZMod r) := by
  rw [stdAddChar_nat_fraction, DyadicMixedB4Ramanujan.phase_eq_additivePhase]
  have hr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  have hg' : (0:ℝ) < g := by exact_mod_cast hg
  have ha' : (g:ℝ)*(a/g:ℕ) = a := by exact_mod_cast Nat.mul_div_cancel' ha
  congr 1
  rw [hq]
  push_cast
  field_simp
  rw [← ha']
  ring

theorem numerator_lift_sum {r g : ℕ} [NeZero r] (f : ZMod r → ℝ) :
    (∑ c ∈ range (g*r), f (c : ZMod r)) = (g:ℝ) * ∑ x : ZMod r, f x := by
  rw [Nat.mul_comm g r, sum_range_blocks]
  have hcast (j a : ℕ) : ((r*j+a:ℕ):ZMod r) = a := by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  simp_rw [hcast, sum_natCast_range_eq_zmod]
  simp

theorem shortFibre_card_le {r g B : ℕ} [NeZero r] (s : Finset ℕ)
    (a : ℕ → (ZMod r)ˣ) (hB : ∀ x ∈ s, x ≤ B)
    (hg : ∀ x ∈ s, g ∣ x) (hrep : ∀ x ∈ s, (a x : ZMod r) = (x/g : ℕ))
    (z : (ZMod r)ˣ) : (s.filter (fun x => a x = z)).card ≤ B/(g*r)+1 := by
  classical
  let q := g*r
  change _ ≤ B/q+1
  suffices hf : (s.filter (fun x => a x = z)).card ≤ (range (B/q+1)).card by simpa using hf
  refine Finset.card_le_card_of_injOn (fun x : ℕ => x/q) ?_ ?_
  · intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hB x (mem_filter.mp hx).1)))
  · intro x hx y hy hxy
    change x/q = y/q at hxy
    obtain ⟨hxs,hxz⟩ := mem_filter.mp hx
    obtain ⟨hys,hyz⟩ := mem_filter.mp hy
    have hc : ((x/g : ℕ) : ZMod r) = ((y/g : ℕ) : ZMod r) := by
      rw [← hrep x hxs, ← hrep y hys, hxz, hyz]
    have hmod := congrArg ZMod.val hc
    simp only [ZMod.val_natCast] at hmod
    have hm (t : ℕ) (ht : t ∈ s) : t % q = g*((t/g) % r) := by
      calc
        _ = (g*(t/g)) % q := by rw [Nat.mul_div_cancel' (hg t ht)]
        _ = _ := by unfold q; rw [Nat.mul_mod_mul_left]
    have hh : x % q = y % q := by rw [hm x hxs, hm y hys, hmod]
    have hRemainder : Nat.mod x q=Nat.mod y q := hh
    calc
      x = q*(x/q) + Nat.mod x q := (Nat.div_add_mod x q).symm
      _ = q*(y/q) + Nat.mod y q := by rw [hxy,hRemainder]
      _ = y := Nat.div_add_mod y q

def reducedError {r : ℕ} [NeZero r] (s : Finset ℕ) (a : ℕ → (ZMod r)ˣ) (w : ℕ → ℂ)
    (E : DirichletCharacter ℂ r → ℂ) (x : ZMod r) : ℂ :=
  ∑ χ : DirichletCharacter ℂ r,
    (gaussSum χ⁻¹ ZMod.stdAddChar * shortCharacterRow s a w χ * E χ / (r.totient:ℂ)) * χ x

/-- Unit numerators at the original modulus and short rows at the actual reduced
modulus are controlled together, with the original gcd multiplicity. -/
theorem physical_numerator_energy {r g B : ℕ} [NeZero r] (s : Finset ℕ)
    (a : ℕ → (ZMod r)ˣ) (w : ℕ → ℂ) (E : DirichletCharacter ℂ r → ℂ)
    (hB : ∀ x ∈ s, x ≤ B) (hg : ∀ x ∈ s, g ∣ x)
    (hrep : ∀ x ∈ s, (a x : ZMod r) = (x/g : ℕ))
    {P : ℝ} (hP : 0 ≤ P) (hE : ∀ χ, ‖E χ‖ ^ 2 ≤ P) :
    (∑ c ∈ (range (g*r)).filter (fun c => c.Coprime (g*r)),
      ‖reducedError s a w E (c : ZMod r)‖ ^ 2) ≤
      (g:ℝ)*(r:ℝ)*P*((↑(B/(g*r)+1) : ℝ) * ∑ i ∈ s, ‖w i‖ ^ 2) := by
  calc
    _ ≤ ∑ c ∈ range (g*r), ‖reducedError s a w E (c:ZMod r)‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun c _ _ => sq_nonneg _
    _ = (g:ℝ) * ∑ x : ZMod r, ‖reducedError s a w E x‖ ^ 2 :=
      numerator_lift_sum (r := r) (g := g) (fun x => ‖reducedError s a w E x‖ ^ 2)
    _ ≤ (g:ℝ) * ((r:ℝ)*P*((↑(B/(g*r)+1) : ℝ) * ∑ i ∈ s, ‖w i‖ ^ 2)) := by
      refine mul_le_mul_of_nonneg_left (reduced_energy s a w E hP hE ?_) (Nat.cast_nonneg g)
      exact shortFibre_card_le s a hB hg hrep
    _ = _ := by ring

theorem direct_arc_budget {A S Q H K : ℝ} (hA : 0 ≤ A) (hAQ : A ≤ Q)
    (hS : 0 < S) (hSQ : S ≤ Q) (hSH : S ≤ H) (hK : 0 ≤ K) :
    (K*(1+H/S))*S*(S+A) ≤ 4*K*H*Q := by
  have hH := hS.le.trans hSH
  have hQ := hS.le.trans hSQ
  have hleft : (K*(1+H/S))*S = K*(S+H) := by field_simp
  rw [hleft]
  calc
    _ ≤ (K*(2*H))*(2*Q) := by
      gcongr <;> linarith
    _ = _ := by ring

/-- Verified square-root bound for the actual smooth long prime row. -/
theorem verified_prime_mellin_error {h : ℝ → ℝ} (hSmooth : ContDiff ℝ (⊤ : ℕ∞) h)
    {a b : ℝ} (hSupport : tsupport h ⊆ Set.Icc a b) :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ (P t : ℝ), 1 ≤ P → 1 ≤ a + Real.log P →
      let f := scaledTwist (fun x => (h x : ℂ)) (Real.log P) t
      ‖primeComplex χ f - (if q = 1 then laplace f 1 else 0)‖ ≤
        C * Real.sqrt P * (Real.log ((q : ℝ) * (2 + |t|)) + 6) :=
  smooth_prime_mellin_error_bound hSmooth hSupport LFunction_eq_zero_re

end
end B22BalancedPhysicalProjection

end

section

open Finset MeasureTheory
open scoped Interval

namespace B22BalancedPhysicalEnergy

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

noncomputable section

open scoped Classical

def coefficient (s : Finset ProductRow) (w : ProductRow → ℂ) (x : ℕ) : ℂ :=
  ∑ v ∈ s.filter (fun v => physical v = x), w v

def polynomial (s : Finset ProductRow) (w : ProductRow → ℂ) (α : ℝ) : ℂ :=
  ∑ v ∈ s, w v * phase (physical v : ℤ) α

private theorem phase_eq_mode (x : ℤ) (α : ℝ) :
    phase x α = B13BilateralVaughanReductionProof.DyadicMixedB4Fourier.mode x α := by
  unfold phase B13BilateralVaughanReductionProof.DyadicMixedB4Fourier.mode
    B13BilateralVaughanReductionProof.DyadicMixedB4Fourier.frequency
  push_cast
  congr 1
  ring

theorem polynomial_eq_coefficients {n : ℕ} {s : Finset ProductRow} (hs : s ⊆ products n)
    (w : ProductRow → ℂ) (t : ℝ) :
    polynomial s w t = ∑ x ∈ range (n+1), coefficient s w x * phase (x:ℤ) t := by
  unfold polynomial coefficient
  have hm : ∀ v ∈ s, physical v ∈ range (n+1) := fun v hv =>
    mem_range.mpr (Nat.lt_succ_of_le (products_info (hs hv)).2.2.1)
  rw [← sum_fiberwise_of_maps_to hm (fun v => w v * phase (physical v:ℤ) t)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun v hv => ?_
  rw [(mem_filter.mp hv).2]

theorem polynomial_energy_eq {n : ℕ} {s : Finset ProductRow} (hs : s ⊆ products n)
    (w : ProductRow → ℂ) :
    (∫ t in (0:ℝ)..1, ‖polynomial s w t‖ ^ 2) =
      ∑ m ∈ range (n+1), ‖coefficient s w m‖ ^ 2 := by
  simp only [polynomial_eq_coefficients hs, phase_eq_mode]
  exact B13BilateralVaughanReductionProof.DyadicMixedB4Fourier.parseval_real (n+1)
    (coefficient s w)

theorem coefficient_total_abs_le {n : ℕ} {s : Finset ProductRow} (hs : s ⊆ products n)
    (w : ProductRow → ℂ) :
    (∑ x ∈ range (n+1), ‖coefficient s w x‖) ≤ ∑ v ∈ s, ‖w v‖ := by
  have hm : ∀ v ∈ s, physical v ∈ range (n+1) := fun v hv =>
    mem_range.mpr (Nat.lt_succ_of_le (products_info (hs hv)).2.2.1)
  calc
    _ ≤ ∑ x ∈ range (n+1), ∑ v ∈ s.filter (fun v => physical v = x), ‖w v‖ :=
      sum_le_sum fun x _ => norm_sum_le _ _
    _ = _ := sum_fiberwise_of_maps_to hm (fun v => ‖w v‖)

theorem polynomial_energy_le_mass {n : ℕ} {s : Finset ProductRow} (hs : s ⊆ products n)
    (w : ProductRow → ℂ) {D : ℝ} (hD : 0 ≤ D)
    (hcap : ∀ x ∈ range (n+1), ‖coefficient s w x‖ ≤ D) :
    (∫ t in (0:ℝ)..1, ‖polynomial s w t‖ ^ 2) ≤ D * ∑ v ∈ s, ‖w v‖ := by
  rw [polynomial_energy_eq hs w]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (coefficient_total_abs_le hs w) hD)
  rw [Finset.mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (hcap x hx) (norm_nonneg _)

theorem polynomial_energy_le_support {n : ℕ} {s : Finset ProductRow} (hs : s ⊆ products n)
    (w : ProductRow → ℂ) (support : Finset ℕ)
    (hSupport : ∀ v ∈ s, physical v ∈ support)
    {D : ℝ} (hD : 0 ≤ D) (hcap : ∀ x ∈ range (n+1), ‖coefficient s w x‖ ≤ D) :
    (∫ t in (0:ℝ)..1, ‖polynomial s w t‖ ^ 2) ≤ (support.card:ℝ)*D^2 := by
  rw [polynomial_energy_eq hs w]
  calc
    _ ≤ ∑ x ∈ range (n+1), if x ∈ support then D^2 else 0 := by
      refine sum_le_sum fun x hx => ?_
      by_cases hx' : x ∈ support
      · rw [ite_eq_left hx']
        exact pow_le_pow_left₀ (norm_nonneg _) (hcap x hx) _
      · have he : s.filter (fun v => physical v = x) = ∅ := by
          refine eq_empty_iff_forall_notMem.mpr fun v hv => ?_
          obtain ⟨hvs, hve⟩ := mem_filter.mp hv
          exact hx' (hve ▸ hSupport v hvs)
        simp [coefficient, he, hx']
    _ ≤ _ := by
      rw [←sum_filter, sum_const, nsmul_eq_mul]
      have h := card_le_card (show (range (n+1)).filter (fun x => x ∈ support) ⊆ support from
        fun x hx => (mem_filter.mp hx).2)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)

theorem physical_coefficient_norm_le {n : ℕ} {s : Finset ProductRow} (hs : s ⊆ products n)
    (hn : 1 ≤ n) (w : ProductRow → ℂ)
    (hw : ∀ v ∈ s, ‖w v‖ ≤ ‖rowWeight n v‖)
    {D : ℝ} (hD : 0 ≤ D) (hdiv : ∀ a ≤ n, 0 < a → (a.divisors.card:ℝ) ≤ D)
    (x : ℕ) (hx : x ≤ n) :
    ‖coefficient s w x‖ ≤ D^2 * Real.log (n:ℝ) := by
  by_cases hx₀ : 0 < x
  · have hcap (v : ProductRow) (hv : v ∈ s) : ‖w v‖ ≤ D * Real.log (n:ℝ) := by
      have hvinfo := products_info (hs hv)
      have hshort := (norm_shortWeight_le_divisors n v.1).trans (hdiv _ hvinfo.2.2.2.2.1 hvinfo.1)
      have hΛ : ArithmeticFunction.vonMangoldt v.2 ≤ Real.log (n:ℝ) := by
        exact (ArithmeticFunction.vonMangoldt_le_log (n := v.2)).trans
          (Real.log_le_log (by exact_mod_cast hvinfo.2.1) (by exact_mod_cast hvinfo.2.2.2.2.2))
      have hrow := hw v hv
      rw [norm_rowWeight_eq] at hrow
      exact hrow.trans (mul_le_mul hshort hΛ ArithmeticFunction.vonMangoldt_nonneg hD)
    have hsub : s.filter (fun v => physical v = x) ⊆ (products n).filter (fun v => physical v = x) :=
      fun v hv => mem_filter.mpr ⟨hs (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
    have hN : ((s.filter (fun v => physical v = x)).card:ℝ) ≤ D := by
      calc
        _ ≤ (x.divisors.card:ℝ) := by
          exact_mod_cast (card_le_card hsub).trans (card_physical_fiber_le n x)
        _ ≤ _ := hdiv _ hx hx₀
    unfold coefficient
    calc
      _ ≤ ∑ v ∈ s.filter (fun v => physical v = x), ‖w v‖ := norm_sum_le _ _
      _ ≤ ∑ _v ∈ s.filter (fun v => physical v = x), D*Real.log (n:ℝ) :=
        sum_le_sum fun v hv => hcap v (mem_filter.mp hv).1
      _ ≤ D*(D*Real.log (n:ℝ)) := by
        simp only [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hN (mul_nonneg hD
          (Real.log_nonneg (by exact_mod_cast hn)))
      _ = _ := by ring
  · have he : s.filter (fun v => physical v=x) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun v hv => ?_
      obtain ⟨hvs,hve⟩ := mem_filter.mp hv
      have hinfo := products_info (hs hvs)
      exact hx₀ (hve ▸ Nat.mul_pos hinfo.1 hinfo.2.1)
    simpa [coefficient, he] using
      (mul_nonneg (sq_nonneg D) (Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)))

theorem prime_power_polynomial_energy (n : ℕ) (hn : 1 ≤ n)
    (w : ProductRow → ℂ) (hw : ∀ v ∈ nonprimeProducts n, ‖w v‖ ≤ ‖rowWeight n v‖)
    {D C : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hdiv : ∀ a ≤ n, 0 < a → (a.divisors.card:ℝ) ≤ D)
    (hΛ : ∑ p ∈ (Icc 1 n).filter (fun p => ¬p.Prime), ArithmeticFunction.vonMangoldt p ≤
      C * Real.sqrt n) :
    (∫ t in (0:ℝ)..1, ‖polynomial (nonprimeProducts n) w t‖ ^ 2) ≤
      D^3 * C * Real.log (n:ℝ) * Real.sqrt n * (shortUpper n : ℝ) := by
  have hs : nonprimeProducts n ⊆ products n := filter_subset _ _
  have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hp := polynomial_energy_le_mass hs w (mul_nonneg (sq_nonneg D) hlog) (fun x hx =>
    physical_coefficient_norm_le hs hn w hw hD hdiv x (Nat.le_of_lt_succ (mem_range.mp hx)))
  refine hp.trans ?_
  calc
    _ ≤ (D^2*Real.log (n:ℝ))*(D*C*Real.sqrt n*(shortUpper n:ℝ)) :=
      mul_le_mul_of_nonneg_left ((sum_le_sum hw).trans (nonprime_mass_bound n hD hC hdiv hΛ))
        (mul_nonneg (sq_nonneg D) hlog)
    _ = _ := by ring

end
end B22BalancedPhysicalEnergy

end

section

open Finset MeasureTheory

namespace B22BalancedSharpRatio

noncomputable section

def ratioModulus (Q : ℕ) : ℕ := 2 * Q + 1

instance (Q : ℕ) : NeZero (ratioModulus Q) :=
  ⟨by unfold ratioModulus; omega⟩

def prefixStep (Q : ℕ) (z : ZMod (ratioModulus Q)) : ℂ :=
  if z.val ≤ Q then 1 else 0

theorem prefixStep_sub {Q j b : ℕ} (hj : j ≤ Q) (hb : b ≤ Q) :
    prefixStep Q ((j : ZMod (ratioModulus Q)) - b) = if b ≤ j then 1 else 0 := by
  by_cases h : b ≤ j
  · rw [← Nat.cast_sub h, prefixStep, ZMod.val_natCast_of_lt, ite_eq_left h, ite_eq_left]
    · omega
    · unfold ratioModulus
      omega
  · have h₁ : b ≤ ratioModulus Q + j := by unfold ratioModulus; omega
    have h₂ : ratioModulus Q + j - b < ratioModulus Q := by omega
    have h₃ : ¬ ratioModulus Q + j - b ≤ Q := by unfold ratioModulus; omega
    have he : ((j : ZMod (ratioModulus Q)) - b) =
        (((ratioModulus Q + j - b : ℕ)) : ZMod (ratioModulus Q)) := by
      rw [Nat.cast_sub h₁, Nat.cast_add, ZMod.natCast_self, zero_add]
    rw [he, prefixStep, ZMod.val_natCast_of_lt h₂, ite_eq_right h₃, ite_eq_right h]

def coefficient (Q : ℕ) (k : ZMod (ratioModulus Q)) : ℂ :=
  (ratioModulus Q : ℂ)⁻¹ * ZMod.dft (prefixStep Q) k

theorem prefixStep_expansion (Q : ℕ) (z : ZMod (ratioModulus Q)) :
    prefixStep Q z = ∑ k : ZMod (ratioModulus Q),
      coefficient Q k * ZMod.stdAddChar (k * z) := by
  have h := congrFun ((ZMod.dft (N := ratioModulus Q) (E := ℂ)).symm_apply_apply
    (prefixStep Q)) z
  rw [ZMod.invDFT_apply] at h
  rw [← h]
  simp only [smul_eq_mul, coefficient, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

def upperIndex (Q : ℕ) (ρ : ℝ) (a : ℕ) : ℕ :=
  min Q ⌊ρ * (a : ℝ)⌋₊

theorem le_upperIndex_iff {Q a b : ℕ} (hb : b ≤ Q) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    b ≤ upperIndex Q ρ a ↔ (b : ℝ) ≤ ρ * (a : ℝ) := by
  rw [upperIndex, le_min_iff, Nat.le_floor_iff (by positivity)]
  simp [hb]

theorem upper_test_expansion {Q a b : ℕ} (hb : b ≤ Q) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (if (b : ℝ) ≤ ρ * (a : ℝ) then (1 : ℂ) else 0) =
      ∑ k : ZMod (ratioModulus Q), coefficient Q k *
        (ZMod.stdAddChar (k * (upperIndex Q ρ a : ZMod (ratioModulus Q))) *
         ZMod.stdAddChar (-(k * (b : ZMod (ratioModulus Q))))) := by
  have hstep : (if (b : ℝ) ≤ ρ * (a : ℝ) then (1 : ℂ) else 0) =
      prefixStep Q ((upperIndex Q ρ a : ZMod (ratioModulus Q)) - b) := by
    rw [prefixStep_sub (j := upperIndex Q ρ a) (min_le_left _ _) hb]
    by_cases h : (b : ℝ) ≤ ρ * (a : ℝ)
    · simp [h, (le_upperIndex_iff hb hρ).mpr h]
    · have h' : ¬ b ≤ upperIndex Q ρ a := fun hb' => h ((le_upperIndex_iff hb hρ).mp hb')
      rw [ite_eq_right h, ite_eq_right h']
  rw [hstep, prefixStep_expansion]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]

theorem ratio_iff {ρ : ℝ} (hρ : 0 ≤ ρ) {a b : ℕ} :
    (↑(max a b) : ℝ) ≤ ρ * (↑(min a b) : ℝ) ↔
      (b : ℝ) ≤ ρ * (a : ℝ) ∧ (a : ℝ) ≤ ρ * (b : ℝ) := by
  rcases le_total a b with h | h
  · have hab : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [max_eq_right h, min_eq_left h]
    exact ⟨fun h' => ⟨h', hab.trans (h'.trans (mul_le_mul_of_nonneg_left hab hρ))⟩, And.left⟩
  · have hba : (b : ℝ) ≤ a := by exact_mod_cast h
    rw [max_eq_left h, min_eq_right h]
    exact ⟨fun h' => ⟨hba.trans (h'.trans (mul_le_mul_of_nonneg_left hba hρ)), h'⟩, And.right⟩

theorem ratio_indicator_eq_two_upper_tests {ρ : ℝ} (hρ : 1 ≤ ρ) (a b : ℕ) :
    (if (↑(max a b) : ℝ) ≤ ρ * ↑(min a b) then (1 : ℂ) else 0) =
      (if (b : ℝ) ≤ ρ * (a : ℝ) then 1 else 0) +
      (if (a : ℝ) ≤ ρ * (b : ℝ) then 1 else 0) - 1 := by
  simp only [ratio_iff (zero_le_one.trans hρ)]
  have h : (b : ℝ) ≤ ρ * (a : ℝ) ∨ (a : ℝ) ≤ ρ * (b : ℝ) := by
    rcases le_total (a : ℝ) b with h | h
    · exact Or.inr (h.trans (le_mul_of_one_le_left (Nat.cast_nonneg b) hρ))
    · exact Or.inl (h.trans (le_mul_of_one_le_left (Nat.cast_nonneg a) hρ))
  rcases h with h | h
  · by_cases h' : (a : ℝ) ≤ ρ * (b : ℝ) <;> simp [h, h']
  · by_cases h' : (b : ℝ) ≤ ρ * (a : ℝ) <;> simp [h, h']

/-- Two finite inverse transforms implement the frozen comparison, including equality. -/
theorem ratio_indicator_expansion {Q a b : ℕ} (ha : a ≤ Q) (hb : b ≤ Q)
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    (if (↑(max a b) : ℝ) ≤ ρ * ↑(min a b) then (1 : ℂ) else 0) =
      (∑ k : ZMod (ratioModulus Q), coefficient Q k *
        (ZMod.stdAddChar (k * (upperIndex Q ρ a : ZMod (ratioModulus Q))) *
         ZMod.stdAddChar (-(k * (b : ZMod (ratioModulus Q)))))) +
      (∑ k : ZMod (ratioModulus Q), coefficient Q k *
        (ZMod.stdAddChar (k * (upperIndex Q ρ b : ZMod (ratioModulus Q))) *
         ZMod.stdAddChar (-(k * (a : ZMod (ratioModulus Q)))))) - 1 := by
  rw [ratio_indicator_eq_two_upper_tests hρ, upper_test_expansion hb (by linarith),
    upper_test_expansion ha (by linarith)]


open B13BilateralVaughanReductionProof.DyadicMixedB4DualCharacter
open B13BilateralVaughanReductionProof.DyadicMixedB4Geometric

theorem coefficient_eq_geometric (Q : ℕ) (k : ZMod (ratioModulus Q)) :
    coefficient Q k = (ratioModulus Q : ℂ)⁻¹ *
      ∑ i ∈ range (Q + 1), ZMod.stdAddChar (-k) ^ i := by
  unfold coefficient
  rw [ZMod.dft_apply, ← sum_natCast_range_eq_zmod]
  congr 1
  calc
    _ = ∑ i ∈ range (ratioModulus Q),
        if i ≤ Q then ZMod.stdAddChar (-k) ^ i else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [prefixStep, ZMod.val_natCast_of_lt (mem_range.mp hi),
        smul_eq_mul, ← mul_neg, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
      split_ifs <;> simp
    _ = _ := by
      rw [← sum_filter]
      congr 1
      ext i
      simp only [mem_filter, mem_range, ratioModulus]
      omega

private theorem sin_pi_fraction_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    2 * min x (1 - x) ≤ Real.sin (Real.pi * x) := by
  have hlow (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1/2) :
      2*y ≤ Real.sin (Real.pi*y) := by
    convert Real.mul_le_sin (mul_nonneg Real.pi_pos.le hy)
      (show Real.pi*y ≤ Real.pi/2 by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hy')])
      using 1
    field_simp [Real.pi_ne_zero]
  by_cases h : x ≤ 1/2
  · rw [min_eq_left (by linarith)]
    exact hlow x hx h
  · rw [min_eq_right (by linarith), show Real.pi*x = Real.pi - Real.pi*(1-x) by ring,
      Real.sin_pi_sub]
    exact hlow _ (by linarith) (by linarith)

private theorem coefficient_zero_norm (Q : ℕ) : ‖coefficient Q 0‖ ≤ 1 := by
  rw [coefficient_eq_geometric]
  simp only [neg_zero, AddChar.map_zero_eq_one, one_pow, sum_const, card_range, nsmul_eq_mul,
    mul_one, norm_mul, norm_inv, Complex.norm_natCast]
  rw [inv_mul_eq_div]
  exact (div_le_one (by unfold ratioModulus; positivity)).mpr
    (by unfold ratioModulus; exact_mod_cast (show Q+1 ≤ 2*Q+1 by omega))

set_option maxHeartbeats 1200000 in
private theorem coefficient_nonzero_norm {Q : ℕ} {k : ZMod (ratioModulus Q)}
    (hk : k ≠ 0) :
    ‖coefficient Q k‖ ≤ ((((k.val : ℝ))⁻¹) + ((((-k).val : ℝ))⁻¹)) / 2 := by
  let M := ratioModulus Q
  have hM : 0 < (M : ℝ) := by
    exact_mod_cast NeZero.pos M
  have hp : 0 < k.val := Nat.pos_iff_ne_zero.mpr (fun h => hk ((ZMod.val_eq_zero _).mp h))
  have hlt : k.val < M := ZMod.val_lt k
  have hp' : 0 < (k.val : ℝ) := by exact_mod_cast hp
  have hlt' : (k.val : ℝ) < (M : ℝ) := by exact_mod_cast hlt
  let x : ℝ := (k.val : ℝ) / M
  have hx : 0 < x := div_pos hp' hM
  have hx' : x < 1 := (div_lt_one hM).mpr hlt'
  have hsin := sin_pi_fraction_bound hx.le hx'.le
  have hmin : 0 < min x (1 - x) := lt_min hx (sub_pos.mpr hx')
  have hsinpos : 0 < Real.sin (Real.pi * x) := (mul_pos (by norm_num) hmin).trans_le hsin
  have hphase : ZMod.stdAddChar (-k) =
      Complex.exp (Complex.I * (2 * Real.pi * (-x) : ℝ)) := by
    have hs : -k = -(k.val : ZMod M) := by rw [ZMod.natCast_zmod_val]
    calc
      _ = ZMod.stdAddChar (-(k.val : ZMod M)) := congrArg ZMod.stdAddChar hs
      _ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-(k.val : ℂ)) / (M : ℂ)) := by
        simpa only [Int.cast_neg, Int.cast_natCast] using ZMod.stdAddChar_coe (N := M) (-(k.val : ℤ))
      _ = _ := by
        unfold x
        push_cast
        congr 1 <;> ring
  have hgeom := norm_geometric_phase_sum_le (x := -x) (by
    rw [mul_neg, Real.sin_neg]; exact neg_ne_zero.mpr hsinpos.ne') (Q+1)
  rw [← hphase, mul_neg, Real.sin_neg, abs_neg, abs_of_pos hsinpos] at hgeom
  rw [coefficient_eq_geometric, norm_mul, norm_inv, Complex.norm_natCast]
  change (M : ℝ)⁻¹ * ‖∑ i ∈ range (Q+1), ZMod.stdAddChar (-k)^i‖ ≤ _
  have hv : (((-k).val : ℕ) : ℝ) = (M : ℝ) - (k.val : ℝ) := by
    letI : NeZero k := ⟨hk⟩
    rw [ZMod.val_neg_of_ne_zero k, Nat.cast_sub hlt.le]
  have hx₁ : 1 - x = (((-k).val : ℕ) : ℝ) / (M : ℝ) := by
    rw [hv]; unfold x; field_simp
  have hmin' : min x (1-x) =
      min (k.val : ℝ) ((-k).val : ℝ) / (M : ℝ) := by
    rw [hx₁]
    unfold x
    rw [min_div_div_right hM.le]
  have hn : (0 : ℝ) < (-k).val := by rw [hv]; linarith
  have hm : 0 < min (k.val : ℝ) ((-k).val : ℝ) := lt_min hp' hn
  calc
    _ ≤ (M : ℝ)⁻¹ * (1 / Real.sin (Real.pi * x)) :=
      mul_le_mul_of_nonneg_left hgeom (inv_nonneg.mpr hM.le)
    _ ≤ (M : ℝ)⁻¹ * (1 / (2 * min x (1-x))) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num)
        (mul_pos (by norm_num) hmin) hsin) (inv_nonneg.mpr hM.le)
    _ = (min (k.val : ℝ) ((-k).val : ℝ))⁻¹ / 2 := by
      rw [hmin']
      field_simp
    _ ≤ _ := by
      rcases le_total (k.val : ℝ) ((-k).val : ℝ) with h | h
      · rw [min_eq_left h]
        have := inv_nonneg.mpr hn.le
        linarith
      · rw [min_eq_right h]
        have := inv_nonneg.mpr hp'.le
        linarith

theorem coefficient_mass_le (Q : ℕ) :
    (∑ k : ZMod (ratioModulus Q), ‖coefficient Q k‖) ≤
      2 + Real.log (ratioModulus Q : ℝ) := by
  classical
  let M := ratioModulus Q
  have hterm (k : ZMod M) : ‖coefficient Q k‖ ≤
      (if k = 0 then (1 : ℝ) else 0) + (((k.val : ℝ))⁻¹ + (((-k).val : ℝ))⁻¹) / 2 := by
    by_cases hk : k = 0
    · subst k
      simpa using coefficient_zero_norm Q
    · simpa [hk] using coefficient_nonzero_norm hk
  have hneg : (∑ k : ZMod M, (((-k).val : ℝ))⁻¹) = ∑ k : ZMod M, ((k.val : ℝ))⁻¹ :=
    Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  have hharm : (∑ k : ZMod M, ((k.val : ℝ))⁻¹) = (harmonic (M-1) : ℝ) := by
    rw [← sum_natCast_range_eq_zmod]
    calc
      _ = ∑ j ∈ range M, ((j : ℝ))⁻¹ := by
        exact sum_congr rfl fun j hj => by rw [ZMod.val_natCast_of_lt (mem_range.mp hj)]
      _ = _ := by
        rw [harmonic_eq_sum_Icc]
        simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        have hm : range M = insert 0 (Icc 1 (M-1)) := by
          ext j
          simp only [mem_range, mem_insert, mem_Icc]
          have := NeZero.pos M
          omega
        rw [hm, sum_insert (by simp), Nat.cast_zero, inv_zero, zero_add]
  calc
    _ ≤ (∑ k : ZMod M, ((if k = 0 then (1 : ℝ) else 0) +
      (((k.val : ℝ))⁻¹ + (((-k).val : ℝ))⁻¹) / 2)) := sum_le_sum fun k _ => hterm k
    _ = 1 + (harmonic (M-1) : ℝ) := by
      rw [sum_add_distrib, ← sum_div, sum_add_distrib, hneg, hharm]
      simp
    _ ≤ _ := by
      by_cases hM : M = 1
      · change (1 : ℝ) + (harmonic (M-1) : ℝ) ≤ 2 + Real.log (M : ℝ)
        simp [hM]
      · have hm : 0 < M - 1 := by have := NeZero.pos M; omega
        have hlog : Real.log ((M-1 : ℕ) : ℝ) ≤ Real.log (M : ℝ) :=
          Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast Nat.sub_le M 1)
        have h := harmonic_le_one_add_log (M-1)
        change (1 : ℝ) + (harmonic (M-1) : ℝ) ≤ 2 + Real.log (M : ℝ)
        linarith

end
end B22BalancedSharpRatio

end

section

open Finset

namespace B22BalancedRatioPairing

open B22BalancedSharpRatio

noncomputable section

def pairTransform {ι κ : Type*} (s : Finset (ι × κ)) (K : ι × κ → ℂ)
    (u : ι → ℂ) (v : κ → ℂ) : ℂ :=
  ∑ p ∈ s, (u p.1 * v p.2) * K p

def leftWave {ι : Type*} (Q : ℕ) (ρ : ℝ) (a : ι → ℕ)
    (k : ZMod (ratioModulus Q)) (i : ι) : ℂ :=
  ZMod.stdAddChar (k * (upperIndex Q ρ (a i) : ZMod (ratioModulus Q)))

def rightWave {ι : Type*} (Q : ℕ) (a : ι → ℕ)
    (k : ZMod (ratioModulus Q)) (i : ι) : ℂ :=
  ZMod.stdAddChar (-(k * (a i : ZMod (ratioModulus Q))))

@[simp] theorem norm_leftWave {ι : Type*} (Q : ℕ) (ρ : ℝ) (a : ι → ℕ)
    (k : ZMod (ratioModulus Q)) (i : ι) : ‖leftWave Q ρ a k i‖ = 1 := by
  simp [leftWave, ZMod.stdAddChar_apply]

@[simp] theorem norm_rightWave {ι : Type*} (Q : ℕ) (a : ι → ℕ)
    (k : ZMod (ratioModulus Q)) (i : ι) : ‖rightWave Q a k i‖ = 1 := by
  simp [rightWave, ZMod.stdAddChar_apply]

theorem pairTransform_expansion {ι κ : Type*} (Q : ℕ) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (s : Finset (ι × κ)) (a : ι → ℕ) (b : κ → ℕ) (K : ι × κ → ℂ)
    (ha : ∀ p ∈ s, a p.1 ≤ Q) (hb : ∀ p ∈ s, b p.2 ≤ Q) :
    (∑ p ∈ s, if (↑(max (a p.1) (b p.2)) : ℝ) ≤ ρ * ↑(min (a p.1) (b p.2))
      then K p else 0) =
      (∑ k : ZMod (ratioModulus Q), coefficient Q k *
        pairTransform s K (leftWave Q ρ a k) (rightWave Q b k)) +
      (∑ k : ZMod (ratioModulus Q), coefficient Q k *
        pairTransform s K (rightWave Q a k) (leftWave Q ρ b k)) -
      ∑ p ∈ s, K p := by
  let u (k : ZMod (ratioModulus Q)) (p : ι × κ) :=
    leftWave Q ρ a k p.1 * rightWave Q b k p.2
  let v (k : ZMod (ratioModulus Q)) (p : ι × κ) :=
    rightWave Q a k p.1 * leftWave Q ρ b k p.2
  have hs (F : ZMod (ratioModulus Q) → ι × κ → ℂ) :
      (∑ p ∈ s, (∑ k : ZMod (ratioModulus Q), coefficient Q k * F k p) * K p) =
        ∑ k : ZMod (ratioModulus Q), coefficient Q k * ∑ p ∈ s, F k p * K p := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun p _ => by ring
  calc
    _ = ∑ p ∈ s,
        ((∑ k : ZMod (ratioModulus Q), coefficient Q k * u k p) +
          (∑ k : ZMod (ratioModulus Q), coefficient Q k * v k p) - 1) * K p := by
      refine sum_congr rfl fun p hp => ?_
      have hv' (k : ZMod (ratioModulus Q)) :
          (ZMod.stdAddChar (k * (upperIndex Q ρ (b p.2) : ZMod (ratioModulus Q))) *
            ZMod.stdAddChar (-(k * (a p.1 : ZMod (ratioModulus Q))))) = v k p := by
        exact mul_comm _ _
      calc
        _ = (if (↑(max (a p.1) (b p.2)) : ℝ) ≤ ρ * ↑(min (a p.1) (b p.2))
          then (1:ℂ) else 0) * K p := by split_ifs <;> simp
        _ = _ := by
          rw [ratio_indicator_expansion (ha p hp) (hb p hp) hρ]
          simp only [hv', u, leftWave, rightWave]
    _ = _ := by
      simp_rw [sub_mul, add_mul, one_mul, sum_sub_distrib, sum_add_distrib, hs]
      rfl

/-- A uniform bound for separable unit modulations gives the sharp ratio bound
at a logarithmic cost. It also applies to an error kernel after subtracting the
continuous principal part. -/
theorem norm_sharp_pairing_le {ι κ : Type*} (Q : ℕ) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (s : Finset (ι × κ)) (a : ι → ℕ) (b : κ → ℕ) (K : ι × κ → ℂ)
    (ha : ∀ p ∈ s, a p.1 ≤ Q) (hb : ∀ p ∈ s, b p.2 ≤ Q)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (u : ι → ℂ) (v : κ → ℂ), (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
      ‖pairTransform s K u v‖ ≤ C) :
    ‖∑ p ∈ s, if (↑(max (a p.1) (b p.2)) : ℝ) ≤ ρ * ↑(min (a p.1) (b p.2))
      then K p else 0‖ ≤ (5 + 2*Real.log (ratioModulus Q : ℝ))*C := by
  rw [pairTransform_expansion Q hρ s a b K ha hb]
  let U (k : ZMod (ratioModulus Q)) := pairTransform s K (leftWave Q ρ a k) (rightWave Q b k)
  let V (k : ZMod (ratioModulus Q)) := pairTransform s K (rightWave Q a k) (leftWave Q ρ b k)
  let L := 2 + Real.log (ratioModulus Q : ℝ)
  have hbound (E : ZMod (ratioModulus Q) → ℂ) (hE : ∀ k, ‖E k‖ ≤ C) :
      ‖∑ k : ZMod (ratioModulus Q), coefficient Q k * E k‖ ≤ L*C := by
    calc
      _ ≤ ∑ k : ZMod (ratioModulus Q), ‖coefficient Q k * E k‖ := norm_sum_le _ _
      _ ≤ ∑ k : ZMod (ratioModulus Q), ‖coefficient Q k‖ * C :=
        sum_le_sum fun k _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hE k) (norm_nonneg _)
      _ = (∑ k : ZMod (ratioModulus Q), ‖coefficient Q k‖) * C := (sum_mul ..).symm
      _ ≤ L*C := mul_le_mul_of_nonneg_right (coefficient_mass_le Q) hC
  have hU := hbound U (fun k => h _ _ (fun i => norm_leftWave Q ρ a k i)
    (fun j => norm_rightWave Q b k j))
  have hV := hbound V (fun k => h _ _ (fun i => norm_rightWave Q a k i)
    (fun j => norm_leftWave Q ρ b k j))
  have hK : ‖∑ p ∈ s, K p‖ ≤ C := by
    simpa [pairTransform] using h (fun _ => 1) (fun _ => 1) (by simp) (by simp)
  change ‖(∑ k, coefficient Q k * U k) + (∑ k, coefficient Q k * V k) - ∑ p ∈ s, K p‖ ≤ _
  calc
    _ ≤ ‖(∑ k, coefficient Q k * U k) + (∑ k, coefficient Q k * V k)‖ +
      ‖∑ p ∈ s, K p‖ := norm_sub_le _ _
    _ ≤ (L*C+L*C)+C := add_le_add ((norm_add_le _ _).trans (add_le_add hU hV)) hK
    _ = _ := by unfold L; ring

end
end B22BalancedRatioPairing

end

section

open Finset MeasureTheory
open scoped Interval

namespace B22BalancedWidePairing

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open B22BalancedPhysicalEnergy B22BalancedRatioPairing

noncomputable section

open scoped Classical

def arcDomain (n : ℕ) : Set ℝ := Set.Ioc 0 1 ∩ wide n

theorem arcDomain_measurable (n : ℕ) : MeasurableSet (arcDomain n) :=
  measurableSet_Ioc.inter (measurableSet_wide n)

theorem phase_continuous (h : ℤ) : Continuous (phase h) := by
  unfold phase
  fun_prop

theorem phase_unit (h : ℤ) (t : ℝ) : ‖phase h t‖ = 1 := by simp [phase,Complex.norm_exp]

theorem phase_add (h k : ℤ) (t : ℝ) : phase (h+k) t = phase h t * phase k t := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem polynomial_continuous (s : Finset ProductRow) (w : ProductRow → ℂ) :
    Continuous (polynomial s w) := by
  unfold polynomial
  exact continuous_finsetSum _ fun a _ => continuous_const.mul (phase_continuous _)

theorem polynomial_norm_le_abs (s : Finset ProductRow) (w : ProductRow → ℂ) (t : ℝ) :
    ‖polynomial s w t‖ ≤ ∑ v ∈ s, ‖w v‖ := by
  unfold polynomial
  simpa only [norm_mul, phase_unit, mul_one] using
    norm_sum_le s (fun v => w v * phase (physical v : ℤ) t)

private theorem finite_interval_measure :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc 0 1)) :=
  ⟨by rw [Measure.restrict_apply_univ]; simp⟩

private theorem finite_arc_measure (n : ℕ) :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (arcDomain n)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact
    (measure_mono Set.inter_subset_left).trans_lt (by simp)⟩

theorem polynomial_memLp_restrict (s : Finset ProductRow) (w : ProductRow → ℂ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    MemLp (polynomial s w) 2 μ :=
  MemLp.of_bound (polynomial_continuous s w).aestronglyMeasurable _
    (Filter.Eventually.of_forall (polynomial_norm_le_abs s w))

theorem kernel_eq_arcIntegral (n : ℕ) (h : ℤ) :
    kernel (wide n) h = ∫ t in arcDomain n, phase h t := by
  rw [kernel, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_indicator (measurableSet_wide n)]
  rw [arcDomain, Set.inter_comm]

set_option maxHeartbeats 1000000 in
/-- The exact arc kernel after any separable unit modulation. -/
theorem pairTransform_kernel (n : ℕ) (s t : Finset ProductRow)
    (w z : ProductRow → ℂ) (u v : ProductRow → ℂ) :
    pairTransform (s ×ˢ t)
        (fun p => w p.1 * z p.2 * kernel (wide n) ((physical p.1 : ℤ)+(physical p.2 : ℤ)-n)) u v =
      ∫ β in arcDomain n, phase (-(n:ℤ)) β *
        polynomial s (fun p => u p * w p) β * polynomial t (fun p => v p * z p) β := by
  let μ := volume.restrict (arcDomain n)
  letI : IsFiniteMeasure μ := finite_arc_measure n
  have hm (h : ℤ) : Integrable (phase h) μ := by
    apply (MemLp.of_bound (p := 1) (phase_continuous h).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => (phase_unit h x).le)).integrable le_rfl
  have hf (a b : ProductRow) (β : ℝ) :
      (u a*v b)*(w a*z b*phase ((physical a:ℤ)+(physical b:ℤ)-n) β) =
        phase (-(n:ℤ)) β * ((u a*w a)*phase (physical a:ℤ) β) *
          ((v b*z b)*phase (physical b:ℤ) β) := by
    rw [sub_eq_add_neg, phase_add, phase_add]
    ring
  unfold pairTransform
  rw [sum_product]
  simp_rw [kernel_eq_arcIntegral, ← integral_const_mul, hf]
  let F (a b : ProductRow) (β : ℝ) :=
    phase (-(n:ℤ)) β * ((u a*w a)*phase (physical a:ℤ) β) * ((v b*z b)*phase (physical b:ℤ) β)
  have hI (a b : ProductRow) : Integrable (F a b) μ := by
    have hEq : F a b = fun β =>
        (u a*v b)*(w a*z b*phase ((physical a:ℤ)+(physical b:ℤ)-n) β) :=
      funext fun β => (hf a b β).symm
    rw [hEq]
    exact ((hm _).const_mul _).const_mul _
  change (∑ a ∈ s, ∑ b ∈ t, ∫ β : ℝ, F a b β ∂μ) = _
  calc
    _ = ∑ a ∈ s, ∫ β : ℝ, (∑ b ∈ t, F a b β) ∂μ := by
      refine sum_congr rfl fun a _ => ?_
      exact (integral_finsetSum t (fun b _ => hI a b)).symm
    _ = ∫ β : ℝ, (∑ a ∈ s, ∑ b ∈ t, F a b β) ∂μ :=
      (integral_finsetSum s (fun a _ => integrable_finsetSum t fun b _ => hI a b)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with β
      simp_rw [F, ← mul_sum, ← sum_mul, polynomial]
      simp only [mul_sum]

set_option maxHeartbeats 1000000 in
theorem arc_polynomial_pairing_le (n : ℕ) (s t : Finset ProductRow) (w z : ProductRow → ℂ) :
    ‖∫ β in arcDomain n, phase (-(n:ℤ)) β * polynomial s w β * polynomial t z β‖ ≤
      Real.sqrt (∫ β in (0:ℝ)..1, ‖polynomial s w β‖^2) *
      Real.sqrt (∫ β in (0:ℝ)..1, ‖polynomial t z β‖^2) := by
  let μ := volume.restrict (arcDomain n)
  letI : IsFiniteMeasure μ := finite_arc_measure n
  let μ₀ := volume.restrict (Set.Ioc (0:ℝ) 1)
  letI : IsFiniteMeasure μ₀ := finite_interval_measure
  have ha := polynomial_memLp_restrict s w μ
  have hb := polynomial_memLp_restrict t z μ
  have hc := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (show MemLp (polynomial s w) (ENNReal.ofReal 2) μ by simpa using ha)
    (show MemLp (polynomial t z) (ENNReal.ofReal 2) μ by simpa using hb)
  have hcs :
      (∫ β in arcDomain n, ‖polynomial s w β‖ * ‖polynomial t z β‖) ≤
        Real.sqrt (∫ β in arcDomain n, ‖polynomial s w β‖^2) *
        Real.sqrt (∫ β in arcDomain n, ‖polynomial t z β‖^2) := by
    simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using hc
  have hrest (p : Finset ProductRow) (y : ProductRow → ℂ) :
      (∫ β in arcDomain n, ‖polynomial p y β‖^2) ≤
        ∫ β in (0:ℝ)..1, ‖polynomial p y β‖^2 := by
    have hp := polynomial_memLp_restrict p y μ₀
    have hi : IntegrableOn (fun β => ‖polynomial p y β‖^2) (Set.Ioc 0 1) :=
      hp.integrable_norm_pow (by norm_num)
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall Set.inter_subset_left)
  calc
    _ ≤ ∫ β in arcDomain n, ‖phase (-(n:ℤ)) β * polynomial s w β * polynomial t z β‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ β in arcDomain n, ‖polynomial s w β‖ * ‖polynomial t z β‖ := by
      simp only [norm_mul, phase_unit, one_mul]
    _ ≤ _ := hcs.trans (mul_le_mul (Real.sqrt_le_sqrt (hrest s w))
      (Real.sqrt_le_sqrt (hrest t z)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end
end B22BalancedWidePairing

end

section

open Filter Finset MeasureTheory
open scoped Interval Topology

namespace B22BalancedWideReduction

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open B22BalancedPhysicalEnergy B22BalancedWidePairing B22BalancedSharpRatio B22BalancedRatioPairing

noncomputable section

open scoped Classical

def rawWidePair (n : ℕ) (p : ProductRow × ProductRow) : ℂ :=
  rowWeight n p.1 * rowWeight n p.2 *
    kernel (wide n) ((physical p.1 : ℤ) + (physical p.2 : ℤ) - n)

def wideRows (n : ℕ) (s t : Finset ProductRow) : ℂ :=
  ∑ p ∈ s ×ˢ t, if comparable n p.1.1 p.2.1 then rawWidePair n p else 0

theorem original_wideRows (n : ℕ) : wideValue n = wideRows n (products n) (products n) := by
  rw [wideValue,sumKernel_eq_products,wideRows,sum_product]
  rfl

theorem wideRows_split_left (n : ℕ) (t : Finset ProductRow) :
    wideRows n (products n) t =
      wideRows n (primeProducts n) t + wideRows n (nonprimeProducts n) t := by
  simp only [wideRows,sum_product,primeProducts,nonprimeProducts]
  exact (sum_filter_add_sum_filter_not _ (fun v : ProductRow => v.2.Prime) _).symm

theorem wideRows_split_right (n : ℕ) (s : Finset ProductRow) :
    wideRows n s (products n) =
      wideRows n s (primeProducts n) + wideRows n s (nonprimeProducts n) := by
  simp only [wideRows,sum_product,primeProducts,nonprimeProducts,←sum_add_distrib]
  exact sum_congr rfl fun a _ =>
    (sum_filter_add_sum_filter_not _ (fun v : ProductRow => v.2.Prime) _).symm

theorem wideRows_prime_error_exact (n : ℕ) :
    wideValue n - wideRows n (primeProducts n) (primeProducts n) =
      wideRows n (nonprimeProducts n) (products n) +
        wideRows n (primeProducts n) (nonprimeProducts n) := by
  rw [original_wideRows,wideRows_split_left,wideRows_split_right n (primeProducts n)]
  ring

def HasAngularEnergy (n : ℕ) (s : Finset ProductRow) (E : ℝ) : Prop :=
  ∀ u : ProductRow → ℂ, (∀ v, ‖u v‖ = 1) →
    (∫ β in (0:ℝ)..1, ‖polynomial s (fun v => u v*rowWeight n v) β‖^2) ≤ E

set_option maxHeartbeats 1500000 in
/-- Application of the sharp finite selector to the original wide values. -/
theorem wideRows_energy_bound (n : ℕ) {s t : Finset ProductRow} (hs : s ⊆ products n)
    (ht : t ⊆ products n) {E F : ℝ} (hEs : HasAngularEnergy n s E) (hFt : HasAngularEnergy n t F) :
    ‖wideRows n s t‖ ≤ (5+2*Real.log (ratioModulus (shortUpper n):ℝ)) *
      (Real.sqrt E * Real.sqrt F) := by
  let ρ := Real.exp ((1+Real.log n) ^ (3/50:ℝ))
  have hρ : 1 ≤ ρ := Real.one_le_exp_iff.mpr
    (Real.rpow_nonneg (zero_le_one.trans (one_le_logScale n)) _)
  have hEq : wideRows n s t =
      ∑ p ∈ s ×ˢ t, if (↑(max p.1.1 p.2.1) : ℝ) ≤ ρ * ↑(min p.1.1 p.2.1)
      then rawWidePair n p else 0 := by
    unfold wideRows
    refine sum_congr rfl fun p _ => ?_
    have hcmp : comparable n p.1.1 p.2.1 ↔
        (↑(max p.1.1 p.2.1):ℝ) ≤ ρ*(↑(min p.1.1 p.2.1):ℝ) := by
      simp only [comparable, ρ, Nat.cast_max, Nat.cast_min]
    by_cases hc : comparable n p.1.1 p.2.1
    · rw [ite_eq_left hc, ite_eq_left (hcmp.mp hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcmp.mpr h))]
  have hsa (p : ProductRow × ProductRow) (hp : p ∈ s ×ˢ t) : p.1.1 ≤ shortUpper n :=
    (products_info (hs (mem_product.mp hp).1)).2.2.2.1
  have hta (p : ProductRow × ProductRow) (hp : p ∈ s ×ˢ t) : p.2.1 ≤ shortUpper n :=
    (products_info (ht (mem_product.mp hp).2)).2.2.2.1
  have hPair (u v : ProductRow → ℂ) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
      ‖pairTransform (s ×ˢ t) (rawWidePair n) u v‖ ≤ Real.sqrt E * Real.sqrt F := by
    have hh : pairTransform (s ×ˢ t) (rawWidePair n) u v =
        ∫ β in arcDomain n, phase (-(n:ℤ)) β *
          polynomial s (fun p => u p * rowWeight n p) β *
          polynomial t (fun p => v p * rowWeight n p) β :=
      pairTransform_kernel n s t (rowWeight n) (rowWeight n) u v
    rw [hh]
    exact (arc_polynomial_pairing_le n s t _ _).trans
      (mul_le_mul (Real.sqrt_le_sqrt (hEs u hu)) (Real.sqrt_le_sqrt (hFt v hv))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [hEq]
  exact norm_sharp_pairing_le (shortUpper n) hρ (s ×ˢ t)
    (fun p : ProductRow => p.1) (fun p : ProductRow => p.1) (rawWidePair n) hsa hta
    (mul_nonneg (Real.sqrt_nonneg E) (Real.sqrt_nonneg F)) hPair

theorem full_row_energy (n : ℕ) (hn : 1 ≤ n) {s : Finset ProductRow} (hs : s ⊆ products n)
    {D : ℝ} (hD : 0 ≤ D) (hdiv : ∀ a ≤ n, 0 < a → (a.divisors.card:ℝ) ≤ D) :
    HasAngularEnergy n s (((n+1:ℕ):ℝ)*(D^2*Real.log (n:ℝ))^2) := by
  intro u hu
  have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have h := polynomial_energy_le_support hs (fun v => u v*rowWeight n v) (range (n+1))
    (fun v hv => mem_range.mpr (Nat.lt_succ_of_le (products_info (hs hv)).2.2.1))
    (mul_nonneg (sq_nonneg D) hlog)
    (fun x hx => physical_coefficient_norm_le hs hn (fun v => u v*rowWeight n v)
      (fun v _ => by simp only [norm_mul, hu, one_mul, le_refl])
      hD hdiv x (Nat.le_of_lt_succ (mem_range.mp hx)))
  simpa only [card_range] using h

theorem nonprime_row_energy (n : ℕ) (hn : 1 ≤ n) {D C : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hdiv : ∀ a ≤ n, 0 < a → (a.divisors.card:ℝ) ≤ D)
    (hΛ : ∑ p ∈ (Icc 1 n).filter (fun p => ¬p.Prime), ArithmeticFunction.vonMangoldt p ≤
      C * Real.sqrt n) :
    HasAngularEnergy n (nonprimeProducts n)
      (D^3 * C * Real.log (n:ℝ) * Real.sqrt n * (shortUpper n : ℝ)) := by
  intro u hu
  exact prime_power_polynomial_energy n hn (fun v => u v * rowWeight n v)
    (fun v _ => by simp only [norm_mul, hu, one_mul, le_refl]) hD hC hdiv hΛ

theorem wide_prime_power_error_bound (n : ℕ) (hn : 1 ≤ n) {D C : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hdiv : ∀ a ≤ n, 0 < a → (a.divisors.card:ℝ) ≤ D)
    (hΛ : ∑ p ∈ (Icc 1 n).filter (fun p => ¬p.Prime), ArithmeticFunction.vonMangoldt p ≤
      C * Real.sqrt n) :
    ‖wideValue n - wideRows n (primeProducts n) (primeProducts n)‖ ≤
      2*(5+2*Real.log (ratioModulus (shortUpper n):ℝ)) *
        Real.sqrt (((n+1:ℕ):ℝ)*(D^2*Real.log (n:ℝ))^2) *
        Real.sqrt (D^3 * C * Real.log (n:ℝ) * Real.sqrt n * (shortUpper n : ℝ)) := by
  let S := products n
  let P := primeProducts n
  let R := nonprimeProducts n
  let E := ((n+1:ℕ):ℝ)*(D^2*Real.log (n:ℝ))^2
  let F := D^3 * C * Real.log (n:ℝ) * Real.sqrt n * (shortUpper n : ℝ)
  let L := 5+2*Real.log (ratioModulus (shortUpper n):ℝ)
  have hPS : P ⊆ S := filter_subset _ _
  have hRS : R ⊆ S := filter_subset _ _
  have hfull : HasAngularEnergy n S E := full_row_energy n hn Subset.rfl hD hdiv
  have hprime : HasAngularEnergy n P E := full_row_energy n hn hPS hD hdiv
  have hnonprime : HasAngularEnergy n R F := nonprime_row_energy n hn hD hC hdiv hΛ
  have hLeft : ‖wideRows n R S‖ ≤ L*(Real.sqrt F*Real.sqrt E) :=
    wideRows_energy_bound n hRS Subset.rfl hnonprime hfull
  have hRight : ‖wideRows n P R‖ ≤ L*(Real.sqrt E*Real.sqrt F) :=
    wideRows_energy_bound n hPS hRS hprime hnonprime
  rw [wideRows_prime_error_exact]
  calc
    _ ≤ ‖wideRows n R S‖ + ‖wideRows n P R‖ := norm_add_le _ _
    _ ≤ L*(Real.sqrt F*Real.sqrt E)+L*(Real.sqrt E*Real.sqrt F) := add_le_add hLeft hRight
    _ = _ := by unfold L E F; ring


set_option maxHeartbeats 2000000 in
/-- On the exact frozen wide set, replacing both von Mangoldt rows by their
prime terms changes the sharply selected sum by \(o(n)\). -/
theorem wide_prime_power_vanishes :
    VanishesEven (fun n => wideValue n - wideRows n (primeProducts n) (primeProducts n)) := by
  obtain ⟨A,hA,hτ⟩ := card_divisors_le_rpow (ε := 1/200) (by norm_num)
  obtain ⟨C,hC,hpp⟩ := exists_prime_power_sum_le
  let R := Real.sqrt (2*A^7*C)
  let K : ℝ := 18*R*1000000
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have hK : 0 ≤ K := by unfold K; positivity
  have hpow (n : ℕ) (hn : 1 ≤ n) :
      ‖wideValue n - wideRows n (primeProducts n) (primeProducts n)‖ ≤
        K*(n:ℝ)^(49/50:ℝ) := by
    let x : ℝ := n
    let L := logScale n
    let D := A*x^(1/200:ℝ)
    have hx : 1 ≤ x := by unfold x; exact_mod_cast hn
    have hxp : 0 < x := zero_lt_one.trans_le hx
    have hL : 1 ≤ L := one_le_logScale n
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
    have hlogL : Real.log x ≤ L := by unfold L logScale x; linarith
    have hD : 0 ≤ D := by unfold D; positivity
    have hdiv : ∀ a ≤ n, 0 < a → (a.divisors.card:ℝ) ≤ D := by
      intro a ha ha₀
      exact (hτ a ha₀.ne').trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by unfold x; exact_mod_cast ha) (by norm_num)) hA.le)
    have hQ : (shortUpper n:ℝ) ≤ x^(1/3:ℝ) := Nat.floor_le (by positivity)
    have hthird : (1/3:ℝ) ≤ 1 := by norm_num
    have hQx : (shortUpper n:ℝ) ≤ x := hQ.trans
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hthird)
    have hM : (ratioModulus (shortUpper n):ℝ) ≤ 3*x := by
      unfold ratioModulus
      push_cast
      linarith
    have hM₀ : 0 < (ratioModulus (shortUpper n):ℝ) := by unfold ratioModulus; positivity
    have hmass : 5+2*Real.log (ratioModulus (shortUpper n):ℝ) ≤ 9*L := by
      have hh := Real.log_le_log hM₀ hM
      rw [Real.log_mul (by norm_num : (3:ℝ) ≠0) hxp.ne'] at hh
      have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
      unfold L logScale x at *
      linarith
    let E := ((n+1:ℕ):ℝ)*(D^2*Real.log x)^2
    let F := D^3*C*Real.log x*Real.sqrt x*(shortUpper n:ℝ)
    have hE : 0 ≤ E := by unfold E; positivity
    have hF : 0 ≤ F := by unfold F; positivity
    have hxs : ((n+1:ℕ):ℝ) ≤ 2*x := by unfold x; push_cast; linarith
    have hEF : E*F ≤ (2*A^7*C)*(x^(1121/600:ℝ))*L^3 := by
      calc
        _ = ((n+1:ℕ):ℝ)*D^7*C*(Real.log x)^3*Real.sqrt x*(shortUpper n:ℝ) := by
          unfold E F
          ring
        _ ≤ (2*x)*D^7*C*L^3*(x^(1/2:ℝ))*(x^(1/3:ℝ)) := by
          rw [← Real.sqrt_eq_rpow]
          gcongr
        _ = _ := by
          unfold D
          rw [mul_pow, ← Real.rpow_mul_natCast hxp.le]
          rw [show (1/200:ℝ)*(7:ℕ) = (7/200:ℝ) by norm_num]
          rw [show (2*x)*(A^7*x^(7/200:ℝ))*C*L^3*x^(1/2:ℝ)*x^(1/3:ℝ) =
            (2*A^7*C)*(x*x^(7/200:ℝ)*x^(1/2:ℝ)*x^(1/3:ℝ))*L^3 by ring]
          nth_rw 1 [← Real.rpow_one x]
          rw [← Real.rpow_add hxp, ← Real.rpow_add hxp, ← Real.rpow_add hxp]
          norm_num
    have hroots : Real.sqrt E * Real.sqrt F ≤ R*x^(19/20:ℝ)*L^2 := by
      rw [← Real.sqrt_mul hE, Real.sqrt_le_left (by positivity)]
      refine hEF.trans ?_
      have hp : x^(1121/600:ℝ) ≤ x^(19/10:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      calc
        _ ≤ (2*A^7*C)*x^(19/10:ℝ)*L^4 := by
          gcongr <;> norm_num
        _ = (R*x^(19/20:ℝ)*L^2)^2 := by
          rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hxp.le, show (19/20:ℝ)*(2:ℕ)=19/10 by norm_num]
          unfold R
          rw [Real.sq_sqrt (by positivity)]
          ring
    have hLpower : L ≤ 100*x^(1/100:ℝ) := by
      have hh := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxp (1/100:ℝ))
      rw [Real.log_rpow hxp] at hh
      unfold L logScale x at *
      linarith
    have hh := wide_prime_power_error_bound n hn hD hC.le hdiv (hpp n)
    change _ ≤ 2*(5+2*Real.log (ratioModulus (shortUpper n):ℝ))*Real.sqrt E*Real.sqrt F at hh
    refine hh.trans ?_
    calc
      _ = (2*(5+2*Real.log (ratioModulus (shortUpper n):ℝ)))*(Real.sqrt E*Real.sqrt F) := by ring
      _ ≤ (2*(9*L))*(R*x^(19/20:ℝ)*L^2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmass (by norm_num)) hroots
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
      _ = (18*R)*x^(19/20:ℝ)*L^3 := by ring
      _ ≤ (18*R)*x^(19/20:ℝ)*(100*x^(1/100:ℝ))^3 := by gcongr
      _ = _ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hxp.le]
        unfold K
        rw [show 18*R*x^(19/20:ℝ)*(100^3*x^((1/100:ℝ)*(3:ℕ))) =
          (18*R*1000000)*(x^(19/20:ℝ)*x^((1/100:ℝ)*(3:ℕ))) by ring,
          ← Real.rpow_add hxp]
        norm_num [x]
  intro e he
  have hlim := (tendsto_rpow_neg_atTop (show (0:ℝ)<1/50 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hk : Filter.Tendsto (fun n : ℕ => K*(n:ℝ)^(-1/50:ℝ)) Filter.atTop (𝓝 0) := by
    have hs : (-(1/50):ℝ) = (-1/50:ℝ) := by norm_num
    simpa only [Function.comp_apply, hs, mul_zero] using Filter.Tendsto.const_mul K hlim
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hk).2 e he)
  refine ⟨max N 1,fun n hn _ => ?_⟩
  have hn₁ := (le_max_right N 1).trans hn
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  refine (hpow n hn₁).trans ?_
  calc
    _ = (K*(n:ℝ)^(-1/50:ℝ))*(n:ℝ) := by
      have hh : (n:ℝ)^(-1/50:ℝ)*(n:ℝ) = (n:ℝ)^(49/50:ℝ) := by
        calc
          _ = (n:ℝ)^(-1/50:ℝ)*(n:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hn₀]; norm_num
      change K*(n:ℝ)^(49/50:ℝ) = _
      rw [mul_assoc K,hh]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hN n ((le_max_left N 1).trans hn)).le hn₀.le

end
end B22BalancedWideReduction

end

section

open Finset

namespace B22BalancedPrincipalNumerators

open B13BilateralVaughanReductionProof
open DyadicMixedB4GaussLift DyadicMixedB4MoebiusGauss DyadicMixedB4Ramanujan
open DyadicMixedB4ArcCenters

noncomputable section

/-- The continuous prime pole has exactly the ordinary Möbius Gauss coefficient. -/
theorem gaussianPrincipal_eq_moebius (r : ℕ) [NeZero r] :
    gaussSum (1 : DirichletCharacter ℂ r) ZMod.stdAddChar = moebiusComplex r := by
  by_cases hr : r = 1
  · subst r
    have hu (x : ZMod 1) : (1 : DirichletCharacter ℂ 1) x = 1 := by
      rw [Subsingleton.elim x (1 : ZMod 1), map_one]
    have ha (x : ZMod 1) : ZMod.stdAddChar x = 1 := by
      rw [Subsingleton.elim x (0 : ZMod 1), AddChar.map_zero_eq_one]
    simp [gaussSum, hu, ha, moebiusComplex]
  · have hr' : 1 < r := lt_of_le_of_ne (NeZero.pos r) (Ne.symm hr)
    have h := ramanujan_natural_gauss hr' 1
    simp only [Nat.cast_one, AddChar.mulShift_one] at h
    rw [← h]
    change ramanujan r ((1 : ℕ) : ℤ) = _
    rw [ramanujan_moebius hr' 1]
    rw [sum_eq_single_of_mem r (Nat.mem_divisors.mpr ⟨dvd_refl _, NeZero.ne r⟩)]
    · simp [Nat.div_self (NeZero.pos r)]
    · intro d hd hd'
      have hd₁ := (Nat.mem_divisors.mp hd).1
      have hnd : ¬ r / d ∣ (1 : ℕ) := by
        intro he
        have he' := Nat.dvd_one.mp he
        have hx := Nat.div_mul_cancel hd₁
        rw [he', one_mul] at hx
        exact hd' hx
      simp [hnd]

/-- The numerator sum can be paid for by common divisors of the actual fixed target. -/
theorem ramanujan_norm_le_common_divisors {q n : ℕ} [NeZero q] (hq : 1 < q) (hn : n ≠ 0) :
    ‖ramanujan q (n : ℤ)‖ ≤ ∑ d ∈ n.divisors.filter (fun d => d ∣ q), (d : ℝ) := by
  have h := norm_ramanujan_le_divisor_sum hq n
  let F (d : ℕ) : ℝ := if d ∣ n then (d : ℝ) else 0
  have hf : ∑ e ∈ q.divisors, F (q/e) = ∑ e ∈ q.divisors, F e := Nat.sum_div_divisors q F
  change ‖ramanujan q (n : ℤ)‖ ≤ ∑ e ∈ q.divisors, F (q/e) at h
  rw [hf] at h
  unfold F at h
  rw [← sum_filter] at h
  have heq : q.divisors.filter (fun d => d ∣ n) = n.divisors.filter (fun d => d ∣ q) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨fun ⟨⟨hq', _⟩, hn'⟩ => ⟨⟨hn', hn⟩, hq'⟩,
      fun ⟨⟨hn', _⟩, hq'⟩ => ⟨⟨hq', NeZero.ne q⟩, hn'⟩⟩
  rw [heq] at h
  exact h

end
end B22BalancedPrincipalNumerators

end

section

open Finset

namespace B22BalancedSquarefreeCount

noncomputable section

open scoped Classical

def squarefreeWeight (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  if Squarefree m then ∏ p ∈ m.primeFactors, f p else 0

theorem weight_nonneg {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) (m : ℕ) :
    0 ≤ squarefreeWeight f m := by
  unfold squarefreeWeight
  split_ifs
  · exact prod_nonneg fun p _ => hf p
  · exact le_rfl

theorem weight_prime_mul_le {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) {p : ℕ}
    (hp : p.Prime) (d : ℕ) :
    squarefreeWeight f (p*d) ≤ f p * squarefreeWeight f d := by
  by_cases h : Squarefree (p*d)
  · have hcop := Nat.coprime_of_squarefree_mul h
    rw [squarefreeWeight, ite_eq_left h, squarefreeWeight, ite_eq_left h.of_mul_right,
      hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]
    simp [hp.primeFactors]
  · rw [squarefreeWeight, ite_eq_right h]
    exact mul_nonneg (hf p) (weight_nonneg hf d)

theorem rescale_multiples (X p : ℕ) (hp : 0 < p) (W : ℕ → ℝ) :
    (∑ m ∈ (Ioc 0 X).filter (fun m => p ∣ m), W m) =
      ∑ d ∈ Ioc 0 (X/p), W (p*d) := by
  refine sum_bij' (fun m _ => m/p) (fun d _ => p*d) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm, hdiv⟩ := mem_filter.mp hm
    obtain ⟨hm₀, hmX⟩ := mem_Ioc.mp hm
    have h := Nat.mul_div_cancel' hdiv
    have hp' : 0 < m/p := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, mul_zero] at h
      omega
    exact mem_Ioc.mpr ⟨hp', Nat.div_le_div_right hmX⟩
  · intro d hd
    obtain ⟨hd₀, hdX⟩ := mem_Ioc.mp hd
    have hle : p*d ≤ X := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hp).mp hdX
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp hd₀, hle⟩, dvd_mul_right _ _⟩
  · exact fun m hm => Nat.mul_div_cancel' (mem_filter.mp hm).2
  · intro d _
    rw [mul_comm p d, Nat.mul_div_cancel _ hp]
  · intro m hm
    rw [Nat.mul_div_cancel' (mem_filter.mp hm).2]

private theorem log_prod_squarefree {m : ℕ} (hm : Squarefree m) :
    Real.log (m : ℝ) = ∑ p ∈ m.primeFactors, Real.log (p : ℝ) := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hm]
  rw [Nat.cast_prod, Real.log_prod]
  exact fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

set_option maxHeartbeats 1000000 in
/-- The Chebyshev bound controls the sum after extracting a logarithm from a
squarefree factorisation. -/
theorem squarefree_log_sum_le {f : ℕ → ℝ} {K : ℝ}
    (hf : ∀ p, 0 ≤ f p) (hK : 0 ≤ K) (hfK : ∀ p, p.Prime → f p ≤ K) (X : ℕ) :
    (∑ m ∈ Ioc 0 X, squarefreeWeight f m * Real.log (m : ℝ)) ≤
      (K * Real.log 4 * (X:ℝ)) * ∑ d ∈ Ioc 0 X, squarefreeWeight f d / (d : ℝ) := by
  let P (Y : ℕ) := (Ioc 0 Y).filter Nat.Prime
  let W := squarefreeWeight f
  have hlog (p : ℕ) (hp : p.Prime) : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hW (m : ℕ) : 0 ≤ W m := weight_nonneg hf m
  have hP (m : ℕ) (hm : m ∈ Ioc 0 X) : (P X).filter (fun p => p ∣ m) = m.primeFactors := by
    ext p
    obtain ⟨hm₀, hmX⟩ := mem_Ioc.mp hm
    simp only [P, mem_filter, mem_Ioc, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨_, hp⟩, hpm⟩ => ⟨hp, hpm, hm₀.ne'⟩,
      fun ⟨hp, hpm, _⟩ => ⟨⟨⟨hp.pos, (Nat.le_of_dvd hm₀ hpm).trans hmX⟩,hp⟩,hpm⟩⟩
  have hm (m : ℕ) (hm : m ∈ Ioc 0 X) :
      W m * Real.log (m : ℝ) =
        ∑ p ∈ P X, if p ∣ m then W m * Real.log (p : ℝ) else 0 := by
    rw [← sum_filter, hP m hm, ← mul_sum]
    by_cases hs : Squarefree m
    · rw [log_prod_squarefree hs]
    · simp [W,squarefreeWeight,hs]
  have hp (p : ℕ) (hPp : p ∈ P X) :
      (∑ m ∈ Ioc 0 X, if p ∣ m then W m * Real.log (p : ℝ) else 0) ≤
        ∑ d ∈ Ioc 0 (X/p), K * W d * Real.log (p : ℝ) := by
    have hprime := (mem_filter.mp hPp).2
    rw [← sum_filter, rescale_multiples X p hprime.pos]
    exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_right
      ((weight_prime_mul_le hf hprime d).trans
        (mul_le_mul_of_nonneg_right (hfK p hprime) (hW d))) (hlog p hprime)
  have hmove (p : ℕ) (hPp : p ∈ P X) :
      (∑ d ∈ Ioc 0 (X/p), K * W d * Real.log (p : ℝ)) =
        ∑ d ∈ Ioc 0 X, if p ≤ X/d then K * W d * Real.log (p : ℝ) else 0 := by
    rw [← sum_filter]
    congr 1
    ext d
    have hp₀ := (mem_filter.mp hPp).2.pos
    constructor
    · intro hd
      obtain ⟨hd₀, hdX⟩ := mem_Ioc.mp hd
      have hpd := (Nat.le_div_iff_mul_le hp₀).mp hdX
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hd₀, hdX.trans (Nat.div_le_self _ _)⟩, ?_⟩
      apply (Nat.le_div_iff_mul_le hd₀).mpr
      simpa only [Nat.mul_comm] using hpd
    · intro hd
      obtain ⟨hd, hpd⟩ := mem_filter.mp hd
      have hd₀ := (mem_Ioc.mp hd).1
      apply mem_Ioc.mpr
      refine ⟨hd₀,(Nat.le_div_iff_mul_le hp₀).mpr ?_⟩
      simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd₀).mp hpd
  have hTheta (d : ℕ) : (∑ p ∈ P (X/d), Real.log (p : ℝ)) ≤
      Real.log 4 * (X:ℝ)/(d:ℝ) := by
    have hθ : (∑ p ∈ P (X/d), Real.log (p : ℝ)) ≤ Real.log 4 * ((X/d : ℕ) : ℝ) := by
      simpa [Chebyshev.theta,P] using
        (Chebyshev.theta_le_log4_mul_x (show (0:ℝ) ≤ (X/d : ℕ) by positivity))
    have hdiv : ((X/d : ℕ) : ℝ) ≤ (X:ℝ)/(d:ℝ) := Nat.cast_div_le
    rw [mul_div_assoc]
    exact hθ.trans (mul_le_mul_of_nonneg_left hdiv (by positivity))
  calc
    _ = ∑ m ∈ Ioc 0 X, ∑ p ∈ P X, if p ∣ m then W m * Real.log (p : ℝ) else 0 :=
      sum_congr rfl hm
    _ = ∑ p ∈ P X, ∑ m ∈ Ioc 0 X, if p ∣ m then W m * Real.log (p : ℝ) else 0 :=
      Finset.sum_comm
    _ ≤ ∑ p ∈ P X, ∑ d ∈ Ioc 0 (X/p), K * W d * Real.log (p : ℝ) := sum_le_sum hp
    _ = ∑ p ∈ P X, ∑ d ∈ Ioc 0 X, if p ≤ X/d then K * W d * Real.log (p : ℝ) else 0 :=
      sum_congr rfl hmove
    _ = ∑ d ∈ Ioc 0 X, ∑ p ∈ P X, if p ≤ X/d then K * W d * Real.log (p : ℝ) else 0 :=
      Finset.sum_comm
    _ = ∑ d ∈ Ioc 0 X, (K * W d) * ∑ p ∈ P (X/d), Real.log (p : ℝ) := by
      refine sum_congr rfl fun d _ => ?_
      rw [←sum_filter, mul_sum]
      congr 1
      ext p
      simp only [mem_filter, P, mem_Ioc]
      have hd := Nat.div_le_self X d
      exact ⟨fun ⟨⟨⟨h₀, _⟩, hp⟩, hpd⟩ => ⟨⟨h₀,hpd⟩,hp⟩,
        fun ⟨⟨h₀,hpd⟩,hp⟩ => ⟨⟨⟨h₀,hpd.trans hd⟩,hp⟩,hpd⟩⟩
    _ ≤ ∑ d ∈ Ioc 0 X, (K * W d) * (Real.log 4 * (X:ℝ)/(d:ℝ)) :=
      sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hTheta d) (mul_nonneg hK (hW d))
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun d _ => by ring

/-- Dropping the size restriction after passing to a subset of the available primes
costs only the finite Euler product. -/
theorem squarefree_harmonic_euler {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) (X : ℕ) :
    (∑ m ∈ Ioc 0 X, squarefreeWeight f m / (m:ℝ)) ≤
      ∏ p ∈ (Ioc 0 X).filter Nat.Prime, (1 + f p/(p:ℝ)) := by
  let S := (Ioc 0 X).filter Squarefree
  let P := (Ioc 0 X).filter Nat.Prime
  let g (t : Finset ℕ) := ∏ p ∈ t, f p/(p:ℝ)
  have hinj : Set.InjOn Nat.primeFactors S := by
    intro a ha b hb he
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    rw [← Nat.prod_primeFactors_of_squarefree ha', ← Nat.prod_primeFactors_of_squarefree hb', he]
  have hsub : S.image Nat.primeFactors ⊆ P.powerset := by
    intro t ht
    obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
    obtain ⟨hm₀,hmX⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    refine mem_powerset.mpr fun p hp => ?_
    have hp' := Nat.prime_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp'.pos,
      (Nat.le_of_dvd hm₀ (Nat.dvd_of_mem_primeFactors hp)).trans hmX⟩,hp'⟩
  calc
    _ = ∑ m ∈ S, squarefreeWeight f m / (m:ℝ) := by
      unfold S
      rw [sum_filter]
      refine sum_congr rfl fun m _ => ?_
      by_cases hm : Squarefree m <;> simp [squarefreeWeight, hm]
    _ = ∑ m ∈ S, g m.primeFactors := by
      refine sum_congr rfl fun m hm => ?_
      dsimp only [g]
      rw [squarefreeWeight, ite_eq_left (mem_filter.mp hm).2, prod_div_distrib,
        ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (mem_filter.mp hm).2]
    _ = ∑ t ∈ S.image Nat.primeFactors, g t := (Finset.sum_image hinj).symm
    _ ≤ ∑ t ∈ P.powerset, g t := sum_le_sum_of_subset_of_nonneg hsub fun t _ _ =>
      prod_nonneg fun p _ => div_nonneg (hf p) (Nat.cast_nonneg _)
    _ = _ := (Finset.prod_one_add (f := fun p => f p/(p:ℝ)) P).symm


theorem squarefree_weight_le_sqrt {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p)
    (hfs : ∀ p, p.Prime → f p ≤ Real.sqrt (p:ℝ)) (m : ℕ) :
    squarefreeWeight f m ≤ Real.sqrt (m:ℝ) := by
  by_cases hm : Squarefree m
  · rw [squarefreeWeight, ite_eq_left hm]
    calc
      _ ≤ ∏ p ∈ m.primeFactors, Real.sqrt (p:ℝ) :=
        prod_le_prod₀ (fun p _ => hf p) fun p hp => hfs p (Nat.prime_of_mem_primeFactors hp)
      _ = _ := by
        rw [← Real.sqrt_prod _ (fun p _ => Nat.cast_nonneg p), ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree hm]
  · rw [squarefreeWeight, ite_eq_right hm]
    exact Real.sqrt_nonneg _

set_option maxHeartbeats 1000000 in
/-- A weighted squarefree counting bound with the explicit small-integer
remainder and with the harmonic mass replaced by its Euler product. -/
theorem squarefree_count_le {f : ℕ → ℝ} {K : ℝ} (hf : ∀ p, 0 ≤ f p)
    (hK : 0 ≤ K) (hfK : ∀ p, p.Prime → f p ≤ K)
    (hfs : ∀ p, p.Prime → f p ≤ Real.sqrt (p:ℝ))
    (X : ℕ) (hX : 1 < X) :
    (∑ m ∈ Ioc 0 X, squarefreeWeight f m) ≤
      Real.sqrt (X:ℝ)*Real.sqrt (Real.sqrt (X:ℝ)) +
      (2*K*Real.log 4*(X:ℝ)/Real.log (X:ℝ)) *
        ∏ p ∈ (Ioc 0 X).filter Nat.Prime, (1+f p/(p:ℝ)) := by
  let W := squarefreeWeight f
  let I := Ioc 0 X
  let S := I.filter (fun m : ℕ => (m:ℝ) ≤ Real.sqrt (X:ℝ))
  let T := I.filter (fun m : ℕ => ¬ (m:ℝ) ≤ Real.sqrt (X:ℝ))
  have hXr : 1 < (X:ℝ) := by exact_mod_cast hX
  have hX₀ : 0 < (X:ℝ) := zero_lt_one.trans hXr
  have hx := Real.sqrt_pos_of_pos hX₀
  have hlog := Real.log_pos hXr
  have hw (m : ℕ) : 0 ≤ W m := weight_nonneg hf m
  have hSc : (S.card:ℝ) ≤ Real.sqrt (X:ℝ) := by
    have hsub : S ⊆ Ioc 0 ⌊Real.sqrt (X:ℝ)⌋₊ := by
      intro m hm
      obtain ⟨hmI, hms⟩ := mem_filter.mp hm
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp hmI).1,
        (Nat.le_floor_iff hx.le).mpr hms⟩
    have hcard : (S.card:ℝ) ≤ (⌊Real.sqrt (X:ℝ)⌋₊ : ℝ) := by
      exact_mod_cast (show S.card ≤ ⌊Real.sqrt (X:ℝ)⌋₊ from by
        simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card hsub)
    exact hcard.trans (Nat.floor_le hx.le)
  have hsmall : (∑ m ∈ S, W m) ≤ Real.sqrt (X:ℝ)*Real.sqrt (Real.sqrt (X:ℝ)) := by
    calc
      _ ≤ ∑ _m ∈ S, Real.sqrt (Real.sqrt (X:ℝ)) := by
        refine sum_le_sum fun m hm => ?_
        exact (squarefree_weight_le_sqrt hf hfs m).trans
          (Real.sqrt_le_sqrt ((mem_filter.mp hm).2))
      _ = (S.card:ℝ) * Real.sqrt (Real.sqrt (X:ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hSc (Real.sqrt_nonneg _)
  have hlHS : 0 ≤ 2/Real.log (X:ℝ) := by positivity
  have hlarge : (∑ m ∈ T, W m) ≤ (2/Real.log (X:ℝ)) *
      ∑ m ∈ I, W m * Real.log (m:ℝ) := by
    calc
      _ ≤ ∑ m ∈ T, (2/Real.log (X:ℝ))*(W m*Real.log (m:ℝ)) := by
        refine sum_le_sum fun m hm => ?_
        have hl : Real.log (X:ℝ)/2 ≤ Real.log (m:ℝ) := by
          rw [← Real.log_sqrt hX₀.le]
          exact Real.log_le_log hx (le_of_not_ge (mem_filter.mp hm).2)
        have hmul := mul_le_mul_of_nonneg_right hl (hw m)
        calc
          W m = (2/Real.log (X:ℝ))*(W m*(Real.log (X:ℝ)/2)) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hlHS
      _ = (2/Real.log (X:ℝ))*∑ m ∈ T, W m*Real.log (m:ℝ) := (mul_sum ..).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hlHS
        refine sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m hm _ => ?_
        have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast (mem_Ioc.mp hm).1
        exact mul_nonneg (hw _) (Real.log_nonneg hm₁)
  have hlogs := squarefree_log_sum_le hf hK hfK X
  have heul := squarefree_harmonic_euler hf X
  have hK₀ : 0 ≤ K * Real.log 4 * (X:ℝ) := by positivity
  change (∑ m ∈ I, W m) ≤ _
  rw [← sum_filter_add_sum_filter_not I (fun m : ℕ => (m:ℝ) ≤ Real.sqrt (X:ℝ)) W]
  refine add_le_add hsmall (hlarge.trans ?_)
  calc
    _ ≤ (2/Real.log (X:ℝ))*((K*Real.log 4*(X:ℝ)) *
        ∏ p ∈ (Ioc 0 X).filter Nat.Prime, (1+f p/(p:ℝ))) :=
      mul_le_mul_of_nonneg_left (hlogs.trans (mul_le_mul_of_nonneg_left heul hK₀)) hlHS
    _ = _ := by ring

end
end B22BalancedSquarefreeCount

end

section

open Finset

namespace B22BalancedLargeRamanujan

open B13BilateralVaughanReductionProof.DyadicMixedB4ArcCenters
open B22BalancedPrincipalNumerators B22BalancedSquarefreeCount

noncomputable section

private theorem reciprocal_q_split {q T : ℕ} (hT : 0 < T) (hq : T ≤ q) :
    1 / (q:ℝ)^2 ≤ (T:ℝ)^(-1/2:ℝ)*(q:ℝ)^(-3/2:ℝ) := by
  have hTr : (0:ℝ) < T := by exact_mod_cast hT
  have hqr : (T:ℝ) ≤ q := by exact_mod_cast hq
  have hp := hTr.trans_le hqr
  calc
    _ = (q:ℝ)^(-1/2:ℝ)*(q:ℝ)^(-3/2:ℝ) := by
      rw [←Real.rpow_add hp, show (-1/2:ℝ)+(-3/2) = -(2:ℝ) by norm_num,
        Real.rpow_neg hp.le, Real.rpow_two, one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hTr hqr (by norm_num)) (Real.rpow_nonneg hp.le _)

set_option maxHeartbeats 1200000 in
/-- Each actual shifted numerator sum can be charged to common divisors of the
target. Large denominators then gain the square root of the cutoff. -/
theorem fixed_target_large_ramanujan :
    ∃ C > (0:ℝ), ∀ n T Q : ℕ, n ≠ 0 → 1 ≤ T →
      (∑ q ∈ Ioc T Q, ‖ramanujan q (n:ℤ)‖/(q:ℝ)^2) ≤
        C*(T:ℝ)^(-1/2:ℝ)*(n.divisors.card:ℝ) := by
  let P : ℝ := ∑' j : ℕ, (j:ℝ)^(-3/2:ℝ)
  let C := 1+P
  have hP : 0 ≤ P := tsum_nonneg fun j => Real.rpow_nonneg (Nat.cast_nonneg j) _
  have hs : Summable (fun j : ℕ => (j:ℝ)^(-3/2:ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
  refine ⟨C,by unfold C; linarith,fun n T Q hn hT => ?_⟩
  let A : ℝ := (T:ℝ)^(-1/2:ℝ)
  have hA : 0 ≤ A := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hd (d : ℕ) (hdn : d ∈ n.divisors) :
      (∑ q ∈ Ioc 0 Q, if d ∣ q then (d:ℝ)*(q:ℝ)^(-3/2:ℝ) else 0) ≤ C := by
    have hdp := Nat.pos_of_mem_divisors hdn
    have hdp' : (0:ℝ) < d := by exact_mod_cast hdp
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hdp
    have hdpow : (d:ℝ)*(d:ℝ)^(-3/2:ℝ) = (d:ℝ)^(-1/2:ℝ) := by
      calc
        _ = (d:ℝ)^(1:ℝ)*(d:ℝ)^(-3/2:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hdp']; norm_num
    rw [← sum_filter,rescale_multiples Q d hdp]
    calc
      _ = (d:ℝ)^(-1/2:ℝ)*∑ j ∈ Ioc 0 (Q/d), (j:ℝ)^(-3/2:ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [Nat.cast_mul,Real.mul_rpow hdp'.le (Nat.cast_nonneg _), ← mul_assoc, hdpow]
      _ ≤ 1*P := mul_le_mul
        (Real.rpow_le_one_of_one_le_of_nonpos hd1 (by norm_num))
        (hs.sum_le_tsum _ fun j _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (sum_nonneg fun j _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
        zero_le_one
      _ ≤ _ := by unfold C; linarith
  calc
    _ ≤ ∑ q ∈ Ioc T Q, A*∑ d ∈ n.divisors, if d ∣ q then (d:ℝ)*(q:ℝ)^(-3/2:ℝ) else 0 := by
      refine sum_le_sum fun q hq => ?_
      have hq1 := hT.trans_lt (mem_Ioc.mp hq).1
      letI : NeZero q := ⟨(zero_lt_one.trans hq1).ne'⟩
      have hnum := ramanujan_norm_le_common_divisors hq1 hn
      calc
        _ ≤ ‖ramanujan q (n:ℤ)‖*(A*(q:ℝ)^(-3/2:ℝ)) := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left (reciprocal_q_split hT (mem_Ioc.mp hq).1.le)
            (norm_nonneg _)
        _ ≤ (∑ d ∈ n.divisors.filter (fun d => d ∣ q), (d:ℝ)) *
            (A*(q:ℝ)^(-3/2:ℝ)) := mul_le_mul_of_nonneg_right hnum (by positivity)
        _ = _ := by rw [← sum_filter, sum_mul, mul_sum]; exact sum_congr rfl fun d _ => by ring
    _ ≤ ∑ q ∈ Ioc 0 Q, A*∑ d ∈ n.divisors, if d ∣ q then (d:ℝ)*(q:ℝ)^(-3/2:ℝ) else 0 := by
      refine sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le T)) fun q _ _ => ?_
      refine mul_nonneg hA (sum_nonneg fun d _ => ?_)
      split_ifs <;> positivity
    _ = A*∑ d ∈ n.divisors, ∑ q ∈ Ioc 0 Q, if d ∣ q then (d:ℝ)*(q:ℝ)^(-3/2:ℝ) else 0 := by
      rw [← mul_sum, Finset.sum_comm]
    _ ≤ A*∑ _d ∈ n.divisors, C := mul_le_mul_of_nonneg_left (sum_le_sum hd) hA
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; unfold A; ring

end
end B22BalancedLargeRamanujan

end

section

open Finset

namespace B22BalancedOriginalAffine

open B22BalancedAffineSieve

noncomputable section

open scoped Classical

def affinePrimes (A B N : ℕ) (s t : Finset ℕ) : Finset (ℕ × ℕ) :=
  (s ×ˢ t).filter (fun r => A*r.1+B*r.2=N)

def affineSieveBudget (S : Finset ℕ) (len k : ℕ) : ℝ :=
  (len:ℝ) * (∏ p ∈ S, (1-2/(p:ℝ))) +
    (2 * (len:ℝ) * ((∑ p ∈ S, 2/(p:ℝ))^(k+1)/(k+1).factorial) +
      (∑ t ∈ S.powerset.filter (fun t => t.card ≤ k), (2:ℝ)^t.card) +
      ∑ t ∈ S.powersetCard (k+1), (2:ℝ)^t.card)

theorem affineSieveBudget_nonneg (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (len k : ℕ) :
    0 ≤ affineSieveBudget S len k := by
  have hprod : 0 ≤ ∏ p ∈ S, (1-2/(p:ℝ)) := by
    refine prod_nonneg fun p hp => sub_nonneg.mpr ?_
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    exact (div_le_one (by linarith)).mpr hp'
  unfold affineSieveBudget
  positivity

set_option maxHeartbeats 1500000 in
/-- Choose an actual first point so that the affine sieve acts on nonnegative
integers and keeps every prime pair on the original line. -/
theorem affine_prime_pairs_le_sieve {A B N U : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hcop : A.Coprime B) (s t S : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ U < p) (ht : ∀ p ∈ t, p.Prime ∧ U < p)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ U ∧ ¬(p:ℤ) ∣ (A:ℤ) ∧
      ¬(p:ℤ) ∣ (B:ℤ) ∧ ¬(p:ℤ) ∣ (N:ℤ))
    (k : ℕ) : ((affinePrimes A B N s t).card:ℝ) ≤ affineSieveBudget S (N/(A*B)+1) k := by
  let F := affinePrimes A B N s t
  let len := N/(A*B)+1
  change (F.card:ℝ) ≤ affineSieveBudget S len k
  by_cases hF : F.Nonempty
  · let P := F.image Prod.fst
    have hP : P.Nonempty := hF.image _
    let p₀ := P.min' hP
    have hp₀ : p₀ ∈ P := Finset.min'_mem _ _
    obtain ⟨r₀,hr₀,hrp⟩ := mem_image.mp hp₀
    let l₀ := r₀.2
    have hr₀eq := (mem_filter.mp hr₀).2
    have hbase : A*p₀+B*l₀=N := by
      rw [← hrp]
      exact hr₀eq
    have Hbase : (A:ℤ)*(p₀:ℤ)+(B:ℤ)*(l₀:ℤ)=(N:ℤ) := by exact_mod_cast hbase
    have hB' : (0:ℤ) < B := by exact_mod_cast hB
    have hcop' : Int.gcd (B:ℤ) (A:ℤ) = 1 := by simpa using hcop.symm.gcd_eq_one
    let idx (r : ℕ × ℕ) : ℕ := (r.1-p₀)/B
    have hrep (r : ℕ × ℕ) (hr : r ∈ F) :
        ((r.1:ℤ)=(p₀:ℤ)+(B:ℤ)*(idx r:ℤ)) ∧
          ((r.2:ℤ)=(l₀:ℤ)-(A:ℤ)*(idx r:ℤ)) := by
      have heq : (A:ℤ)*(r.1:ℤ)+(B:ℤ)*(r.2:ℤ)=N := by
        exact_mod_cast (mem_filter.mp hr).2
      obtain ⟨z,hp,hl⟩ := (affine_line Hbase hB'.ne' hcop').mp heq
      have hmin : (p₀:ℤ) ≤ (r.1:ℤ) := by
        exact_mod_cast (Finset.min'_le P r.1 (mem_image_of_mem _ hr))
      have hz : 0 ≤ z := by
        by_contra! hz
        have hh := mul_neg_of_pos_of_neg hB' hz
        linarith [hp]
      have hnat := Int.toNat_of_nonneg hz
      rw [← hnat] at hp hl
      have hpn : r.1 = p₀+B*z.toNat := by exact_mod_cast hp
      have hj : idx r = z.toNat := by
        unfold idx
        rw [hpn,Nat.add_sub_cancel_left,Nat.mul_comm B, Nat.mul_div_cancel _ hB]
      rw [hj]
      exact ⟨hp,hl⟩
    have hidx (r : ℕ × ℕ) (hr : r ∈ F) : idx r < len := by
      have hp : r.1 = p₀+B*idx r := by exact_mod_cast (hrep r hr).1
      have hl : A*r.1+B*r.2=N := (mem_filter.mp hr).2
      have hle : idx r * (A*B) ≤ N := calc
        _ = A*(B*idx r) := by ring
        _ ≤ A*r.1 := Nat.mul_le_mul_left _ (by omega)
        _ ≤ _ := by omega
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (Nat.mul_pos hA hB)).mpr hle)
    let Urow := (Ico 0 (0+len)).filter fun j =>
      ∀ p ∈ S, ¬ affineHit (A:ℤ) (B:ℤ) (p₀:ℤ) (l₀:ℤ) (j:ZMod p)
    have hcard : F.card ≤ Urow.card := by
      refine Finset.card_le_card_of_injOn idx ?_ ?_
      · intro r hr
        refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _, by simpa using hidx r hr⟩, ?_⟩
        intro p hp
        obtain ⟨hp', hpU, _⟩ := hS p hp
        have hst := mem_product.mp (mem_filter.mp hr).1
        have hpS := hs r.1 hst.1
        have hlT := ht r.2 hst.2
        letI : Fact p.Prime := ⟨hp'⟩
        exact primes_avoid_affineHit hpS.1 hlT.1 (hpU.trans_lt hpS.2) (hpU.trans_lt hlT.2)
          (hrep r hr).1.symm (hrep r hr).2.symm
      · intro r hr q hq he
        have hr' := hrep r hr
        have hq' := hrep q hq
        change idx r = idx q at he
        rw [he] at hr'
        exact Prod.ext (by exact_mod_cast hr'.1.trans hq'.1.symm)
          (by exact_mod_cast hr'.2.trans hq'.2.symm)
    refine (by exact_mod_cast hcard : (F.card:ℝ) ≤ Urow.card).trans ?_
    exact affine_sieve_interval (A:ℤ) (B:ℤ) p₀ l₀ N Hbase S
      (fun p hp => ⟨(hS p hp).1,(hS p hp).2.2⟩) 0 len k
  · have h₀ : F = ∅ := not_nonempty_iff_eq_empty.mp hF
    rw [h₀,card_empty,Nat.cast_zero]
    exact affineSieveBudget_nonneg S (fun p hp => (hS p hp).1) len k

end
end B22BalancedOriginalAffine

end
