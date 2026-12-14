import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.VendorSwitchDoubleMass















namespace Conjectures.Goldbach.Maynard11over21.PolarDoubleH

open Finset
open DistributionSwitch
open DistributionSwitch.Additive
open DistributionSwitch.Double
open Erdos287 Erdos287.ClassicalDI Erdos287.DIBilinear Erdos287.DIAverage
open Erdos287.DIMellin Erdos287.PairPrimeMoment Erdos287.SpectralProbe.ExchangeBudget
open scoped ComplexConjugate

noncomputable section

private theorem bound_pi_exp_H : 16 * (8 * Real.pi * Real.exp 10) ≤ 10 ^ 8 := by
  have he := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le 10
  norm_num [Real.exp_one_pow] at he
  calc
    _ ≤ (16 : ℝ) * (8 * 4 * 59049) := by
      have := Real.pi_lt_four.le
      gcongr
    _ ≤ _ := by norm_num

private theorem middle_ratio_H {a g d L H P : ℝ}
    (hg : 0 < g) (hd : 0 < d) (hL : 1 ≤ L) (hH : 1 ≤ H)
    (hP : 0 < P) (hp : P ≤ 16 * H * L) (ha : 0 ≤ a) (haH : a * H ≤ g * L) :
    a * P ^ 2 / (g * d * L) ≤ 16 * (P * H * L / d) := by
  have hag := (le_mul_of_one_le_right ha hH).trans haH
  have h : a * P ≤ 16 * g * H * L ^ 2 := by
    calc
      _ ≤ (g * L) * (16 * H * L) := by gcongr
      _ = _ := by ring
  field_simp
  linarith only [h]

private theorem last_ratio_H {a g d L H P : ℝ}
    (hg : 0 < g) (hd : 0 < d) (hL : 1 ≤ L) (hH : 1 ≤ H)
    (hP : 0 < P) (hp : P ≤ 16 * H * L) (hHL : H ≤ 8 * L)
    (_ha : 0 ≤ a) (haH : a * H ≤ g * L) :
    a * P ^ 2 * H ^ 2 / (g * d * L ^ 2) ≤ 128 * (P * H * L / d) := by
  have h : a * H * P ≤ 128 * g * L ^ 3 := by
    calc
      _ ≤ (g * L) * (16 * (8 * L) * L) := by
        apply mul_le_mul haH _ hP.le (by positivity)
        exact hp.trans (by gcongr)
      _ = _ := by ring
  field_simp
  linarith only [h]




theorem double_ratio_H {a g d L H P : ℝ}
    (hg : 0 < g) (hd : 0 < d) (hL : 1 ≤ L) (hH : 1 ≤ H)
    (hP : 0 < P) (hp : P ≤ 16 * H * L) (hHL : H ≤ 8 * L)
    (ha : 0 ≤ a) (haH : a * H ≤ g * L) (hdp : d ≤ 10 ^ 8 * P * H / L) :
    16 / (g * d * L ^ 2) * (P * H / L) ^ 2 *
        (g * d * (L ^ 2 / P) ^ 2 * (L / H) ^ 2 + a * L * (L / H) ^ 2 + a * L ^ 2) ≤
      2000000000 * (P * H * L) / d := by
  have hh : 0 < H := by positivity
  have h₁ : L ^ 2 ≤ 10 ^ 8 * (P * H * L / d) := by
    have h := (le_div_iff₀ (by positivity : 0 < L)).mp hdp
    field_simp
    nlinarith only [h, mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ L)]
  have h₂ := middle_ratio_H hg hd hL hH hP hp ha haH
  have h₃ := last_ratio_H hg hd hL hH hP hp hHL ha haH
  calc
    _ = 16 * (L ^ 2 + a * P ^ 2 / (g * d * L) + a * P ^ 2 * H ^ 2 / (g * d * L ^ 2)) := by
      field_simp
    _ ≤ 16 * (10 ^ 8 * (P * H * L / d) + 16 * (P * H * L / d) + 128 * (P * H * L / d)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) (by norm_num)
    _ ≤ _ := by
      have h₀ : 0 ≤ P * H * L / d := by positivity
      calc
        _ = (16 * (10 ^ 8 + 16 + 128)) * (P * H * L / d) := by ring
        _ ≤ 2000000000 * (P * H * L / d) := by gcongr; norm_num
        _ = _ := by ring


def doubleBudgetH (G L H P D A K T : ℝ) : ℝ :=
  (10 : ℝ) ^ 22 * T ^ 5 * K * A ^ 4 * (1 + Real.log D) * (G * P * H * L)

theorem sum_double_H {a : ℕ} {G L H P D A K T : ℝ} {V : Finset Triple} {ds : Triple → Finset ℕ}
    (W : Triple → ℕ → ℝ)
    (hG : 0 < G) (hL : 1 ≤ L) (hH : 1 ≤ H) (hP : 0 < P) (hD : 1 ≤ D)
    (hT : 1 ≤ T) (hK : 0 ≤ K) (hHL : H ≤ 8 * L)
    (hp : P ≤ 16 * H * L) (haH : (a : ℝ) * H ≤ G * L)
    (hb : ∀ t ∈ V, TripleBox G L t)
    (hds : ∀ t ∈ V, ∀ d ∈ ds t, 0 < d ∧ (d : ℝ) ≤ D ∧ (d : ℝ) ≤ 10 ^ 8 * P * H / L)
    (hw : ∀ t ∈ V, ∀ d ∈ ds t, 0 ≤ W t d)
    (hs : ∀ g ∈ V.image Prod.fst, ∀ d ∈ dSlice V ds g,
      (∑ p ∈ pSlice V ds g d, W (g, p) d) ≤ doubleSliceBudget a (g * d) L H P A K T) :
    (∑ t ∈ V, ∑ d ∈ ds t, W t d / denom t d) ≤ doubleBudgetH G L H P D A K T := by
  let B := 6400000000 * T ^ 4 * K * A ^ 4 * (2000000000 * (P * H * L))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hrow (g : ℕ) (hg : g ∈ V.image Prod.fst) (d : ℕ) (hd : d ∈ dSlice V ds g) :
      (∑ p ∈ pSlice V ds g d, W (g, p) d / denom (g, p) d) ≤ B / d := by
    obtain ⟨p, hp', hdp⟩ := mem_dSlice.mp hd
    have hgb : G ≤ (g : ℝ) := (hb _ hp').g₁
    obtain ⟨hd₁, _, hd₂⟩ := hds _ hp' d hdp
    have hgd : (a : ℝ) * H ≤ g * L := haH.trans (mul_le_mul_of_nonneg_right hgb (by positivity))
    have hratio := double_ratio_H (hG.trans_le hgb) (Nat.cast_pos.mpr hd₁)
      hL hH hP hp hHL (Nat.cast_nonneg _) hgd hd₂
    calc
      _ ≤ ∑ p ∈ pSlice V ds g d, 16 / ((g : ℝ) * d * L ^ 2) * W (g, p) d := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨hq, hqd⟩ := mem_pSlice.mp hq
        exact (hb _ hq).div_upper hG hL hd₁ (hw _ hq d hqd)
      _ ≤ 16 / ((g : ℝ) * d * L ^ 2) * doubleSliceBudget a (g * d) L H P A K T := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hs g hg d hd) (by positivity)
      _ ≤ B / d := by
        unfold doubleSliceBudget B
        rw [Nat.cast_mul]
        convert mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 6400000000 * T ^ 4 * K * A ^ 4)
          using 1 <;> ring
  have hh := sum_slices (fun t d => W t d / denom t d) hG hD hB hb
    (fun t ht d hd => ⟨(hds t ht d hd).1, (hds t ht d hd).2.1⟩) hrow
  apply hh.trans
  have hlog := Real.log_nonneg hD
  have hT5 : T ^ 4 ≤ T ^ 5 := pow_le_pow_right₀ hT (by decide)
  calc
    _ = 25600000000000000000 * T ^ 4 * K * A ^ 4 * (1 + Real.log D) * (G * P * H * L) := by
      dsimp only [B]
      ring
    _ ≤ doubleBudgetH G L H P D A K T := by
      unfold doubleBudgetH
      gcongr
      norm_num



theorem support_double_H {a : ℕ} {G L H P D T Y : ℝ} {V : Finset Triple}
    (b : Params a G L H P D T V)
    (hy : (a : ℝ) * Y ≤ G * L * H) (hDH : 10 ^ 8 * P * H / L ≤ D)
    (p : Triple) (ht : p ∈ V) (d : ℕ) (hd : d ∈ dsAt a P Y p) :
    0 < d ∧ (d : ℝ) ≤ D ∧ (d : ℝ) ≤ 10 ^ 8 * P * H / L := by
  have hL := b.long
  have hG := b.g_pos
  have hP := b.p_pos
  have hH := b.short
  have hq : 0 < (level p : ℝ) := Nat.cast_pos.mpr (b.modulus_pos ht)
  obtain ⟨hd₁, hd₂⟩ := mem_divisorsAt.mp hd
  have hd_cap : (d : ℝ) ≤ 10 ^ 8 * P * H / L := by
    refine hd₂.trans ?_
    apply (div_le_div_iff₀ hq (by positivity : 0 < L)).mpr
    calc
      _ = (8 * Real.pi * Real.exp 10) * P * ((a : ℝ) * Y) * L := by ring
      _ ≤ (8 * Real.pi * Real.exp 10) * P * (G * L * H) * L := by gcongr
      _ = (8 * Real.pi * Real.exp 10) * P * H * (G * L ^ 2) := by ring
      _ ≤ (8 * Real.pi * Real.exp 10) * P * H * (16 * level p) :=
        mul_le_mul_of_nonneg_left (b.guv ht) (by positivity)
      _ = (16 * (8 * Real.pi * Real.exp 10)) * P * H * level p := by ring
      _ ≤ _ := by gcongr; exact bound_pi_exp_H
  exact ⟨hd₁, hd_cap.trans hDH, hd_cap⟩

theorem geom_double_H {a : ℕ} {G L H P D T Y α β A B : ℝ} {V : Finset Triple}
    {s t : Finset ℤ} {φ ψ : ℝ → ℂ}
    (b : Params a G L H P D T V)
    (hy : (a : ℝ) * Y ≤ G * L * H) (hDH : 10 ^ 8 * P * H / L ≤ D)
    (hHL : H ≤ 8 * L) (hPL : L ≤ 10 ^ 8 * P)
    (hA : 1 ≤ A) (hφ : ShortWeight s H α A B φ) (hψ : ShortWeight t H β A B ψ)
    (ξ : ℂ) (r : ℝ) :
    geomSum V a s t H P Y α β φ ψ ξ r ≤
      doubleBudgetH G L H P D (scale A ξ r) ((peakCost B * scale A ξ r) ^ 2) T := by
  refine sum_double_H (geomWeight a s t H P α β φ ψ ξ r) b.g_pos b.long b.short b.p_pos
    b.d_one b.t_one (sq_nonneg _) hHL b.width b.height b.box (support_double_H b hy hDH)
    (fun p _ d _ => sumWeight_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  intro g _ d hd
  obtain ⟨p, ht, hdp⟩ := mem_dSlice.mp hd
  obtain ⟨hd₁, hd₂, _⟩ := support_double_H b hy hDH _ ht d hdp
  have hG : G ≤ (g : ℝ) := (b.box _ ht).g₁
  have hg := b.g_pos.trans_le hG
  have hd₃ : (1 : ℝ) ≤ d := by exact_mod_cast hd₁
  have hgh : (a : ℝ) * H ≤ 8 * (g * d : ℕ) * L := by
    have hL := b.long
    have hgd : (g : ℝ) ≤ (g * d : ℕ) := by
      rw [Nat.cast_mul]
      exact le_mul_of_one_le_right hg.le hd₃
    apply b.height.trans
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact weighted_bound (fun p => denom (g, p) d) (pSlice V (dsAt a P Y) g d)
    (fun p => unitRange (denom (g, p) d))
    (fun p => unitWeight a s t p.1 p.2 H P α β φ ψ ξ r)
    b.a_pos (Nat.mul_pos (Nat.cast_pos.mp hg) hd₁) b.long b.short hHL b.p_pos b.width
    (scale_one hA ξ r) (sq_nonneg _) b.t_one hgh (b.tau_right ht hd₂)
    (fun q hq => b.admissible (mem_pSlice.mp hq).1 hd₁)
    (fun q hq z _ => unitWeight_peaks (b.to_box_scale (mem_pSlice.mp hq).1 hPL)
      hA hφ hψ ξ r z)

theorem source_double_H {a : ℕ} {G L H P D T Y α β A B : ℝ} {V : Finset Triple}
    {s t : Finset ℤ} {φ ψ : ℝ → ℂ}
    (b : Params a G L H P D T V)
    (hy : (a : ℝ) * Y ≤ G * L * H) (hDH : 10 ^ 8 * P * H / L ≤ D)
    (hHL : H ≤ 8 * L) (hPL : L ≤ 10 ^ 8 * P)
    (hA : 1 ≤ A) (hφ : ShortWeight s H α A B φ) (hψ : ShortWeight t H β A B ψ)
    (ξ : ℂ) :
    (∑ p ∈ V, sourceIntegral a s t H P Y α β φ ψ ξ p) ≤
      geometricBudget G L H P D B T *
        ((A + 5) ^ 6 * MellinBudget.distributionTwistCost ξ ^ 2 * density6Cost) := by
  apply source_integral_bound
  intro r
  apply (geom_double_H b hy hDH hHL hPL hA hφ hψ ξ r).trans
  unfold doubleBudgetH geometricBudget
  have hL := b.long
  have hG := b.g_pos
  have hH := b.short
  have hP := b.p_pos
  have hT := b.t_one
  have hl := Real.log_nonneg b.d_one
  have h1HL : (1 : ℝ) ≤ 1 + H / L := le_add_of_nonneg_right (by positivity)
  calc
    _ = (10 : ℝ) ^ 22 * T ^ 5 * (peakCost B) ^ 2 * (1 + Real.log D) * (G * P * H * L * 1) *
        scale A ξ r ^ 6 := by ring
    _ ≤ (10 : ℝ) ^ 22 * T ^ 5 * (peakCost B) ^ 2 * (1 + Real.log D) *
        (G * P * H * L * (1 + H / L)) * scale A ξ r ^ 6 := by gcongr




theorem polar_double_H {U G L H P D T Y α β A B : ℝ} {a : ℕ} {V : Finset Triple}
    {s t : Finset ℤ} {φ ψ : ℝ → ℂ}
    (b : Params a G L H P D T V)
    (hY : 1 ≤ Y) (hy : (a : ℝ) * Y ≤ G * L * H) (hDH : 10 ^ 8 * P * H / L ≤ D)
    (hHL : H ≤ 8 * L) (hPL : L ≤ 10 ^ 8 * P)
    (q : V → coprimeDyadicPairs U 1)
    (hq : ∀ p, (q p).val.val.1 * (q p).val.val.2 = level p.val)
    (hA : 1 ≤ A) (hφ : ShortWeight s H α A B φ) (hψ : ShortWeight t H β A B ψ)
    (hbφ : ∀ h ∈ s, ‖φ (h / H)‖ ≤ B) (hbψ : ∀ k ∈ t, ‖ψ (k / H)‖ ≤ B)
    (hzero : ψ 0 = 0) (C P' Y' : ℝ) (ξ : ℂ) :
    (∑ p ∈ V.attach, polarMass (q p) a s t p.val H P Y α β φ ψ C P' Y' ξ) ≤
      MellinBudget.distributionTwistCost ξ ^ 2 * columnBudget G L H P D A B T Y := by
  have hh := triple_polar b hY q hq hA hφ hψ hbφ hbψ hzero C P' Y' ξ 1 le_rfl
    (by rw [mul_one]; exact source_double_H b hy hDH hHL hPL hA hφ hψ ξ)
  rwa [mul_one] at hh




theorem polar_double_H_surfaceMass {G L H P D T Y α β A B : ℝ} {a : ℕ} {V : Finset Triple}
    {s t : Finset ℤ} {φ ψ : ℝ → ℂ}
    (b : Params a G L H P D T V)
    (hY : 1 ≤ Y) (hy : (a : ℝ) * Y ≤ G * L * H) (hDH : 10 ^ 8 * P * H / L ≤ D)
    (hHL : H ≤ 8 * L) (hPL : L ≤ 10 ^ 8 * P)
    (hA : 1 ≤ A) (hφ : ShortWeight s H α A B φ) (hψ : ShortWeight t H β A B ψ)
    (hbφ : ∀ h ∈ s, ‖φ (h / H)‖ ≤ B) (hbψ : ∀ k ∈ t, ‖ψ (k / H)‖ ≤ B)
    (hzero : ψ 0 = 0) :
    (∑ p ∈ V.attach,
      IntervalMean.surfaceMass (b.modulus_pos p.property) Y
        (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P)))
        (fun n => conj (natCoefficient (polarColumn a s t p.val.2.1 p.val.2.2 H ((a : ℝ) * P) α β φ ψ) n))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))) ≤
      MellinBudget.distributionTwistCost 0 ^ 2 * columnBudget G L H P D A B T Y := by
  have hQ : 0 < (a : ℝ) * P := mul_pos (Nat.cast_pos.mpr b.a_pos) b.p_pos
  have hn := natCarrier_positive (DIMellin.frequencyWindow ((a : ℝ) * P))
    (fun _ hn => frequencyWindow_pos hn)
  have hl := natCarrier_length (DIMellin.frequencyWindow ((a : ℝ) * P))
    (fun _ hn => (frequencyWindow_bounds hQ.le hn).2)
  have hfixed (p : V) :
      IntervalMean.surfaceMass (b.modulus_pos p.property) Y
        (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P)))
        (fun n => conj (natCoefficient (polarColumn a s t p.val.2.1 p.val.2.2 H ((a : ℝ) * P) α β φ ψ) n))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) ≤
      16 * (ordinaryCost Y * polarSquare a s t p.val H P α β φ ψ +
        sourceIntegral a s t H P Y α β φ ψ 0 p.val) := by
    let l : ℕ+ := ⟨level p.val, b.modulus_pos p.property⟩
    let f : ℕ → ℂ := polarColumn a s t p.val.2.1 p.val.2.2 H ((a : ℝ) * P) α β φ ψ
    have htw : natCoefficient f =
        twistedColumn a s t p.val.2.1 p.val.2.2 H P α β φ ψ 0 1 := by
      funext n
      unfold twistedColumn natCoefficient
      simp [f, geometricMellinPhase]
    have hc : coefficientMass (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P)))
        (fun n => conj (natCoefficient f n)) = polarSquare a s t p.val H P α β φ ψ := by
      simp only [coefficientMass, RCLike.norm_conj, natCoefficient_energy, polarSquare, f]
    have hle := fixed_mass_le_physical hQ hY l
      (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P)))
      (fun n => conj (natCoefficient f n)) hn hl
    rw [hc] at hle
    apply hle.trans
    simp only [Complex.conj_conj, htw]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
    · have hm : 1 + (a : ℝ) * P / (l : ℕ) ≤ 257 := by
        have hh : (a : ℝ) * P / (l : ℕ) ≤ 256 := b.height_cap p.property
        linarith
      have hlog := Real.log_nonneg (show 1 ≤ 2 * Y by linarith)
      unfold ordinaryCost
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity))
        (sum_nonneg fun _ _ => sq_nonneg _)
    · have hb := physical_bound b.a_pos s t p.val.2.1 p.val.2.2 H b.p_pos hY α β φ ψ 0
        (show ‖(1 : ℂ)‖ = 1 by simp) l (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))
      unfold sourceIntegral
      exact hb
  have ho : (∑ p ∈ V, polarSquare a s t p H P α β φ ψ) ≤ ordinaryBudget G L H P B T :=
    ordinary_bound α β b hφ.cap hφ.radius hψ.radius hbφ hbψ hzero
  have hgeom := source_double_H b hy hDH hHL hPL hA hφ hψ 0
  apply le_trans (sum_le_sum fun p _ => hfixed p)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_attach,
    sum_attach V (fun p => polarSquare a s t p H P α β φ ψ)]
  have hpay := column_payment (B := B) b hA hY 0 1 le_rfl
  rw [mul_one, mul_one] at hpay
  refine le_trans ?_ hpay
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ho (ordinaryCost_nonneg hY)) hgeom) (by norm_num)

end
end Conjectures.Goldbach.Maynard11over21.PolarDoubleH
