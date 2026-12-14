import Conjectures.Goldbach.Ogp12SmallPrimes.DiskFamily

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

open Finset Filter Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open scoped Classical
noncomputable section

private def Growth (E : ℝ) (f : ℕ → ℝ → ℝ) : Prop := ∃ n : ℕ, ∀ᶠ X : ℝ in atTop,
  ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E → 0 ≤ f b X ∧ f b X ≤ Real.log X ^ n

namespace Growth

variable {E : ℝ} {f g : ℕ → ℝ → ℝ}

private lemma constant (v : ℝ) (hv : 0 ≤ v) : Growth E (fun _ _ => v) := by
  refine ⟨1, ?_⟩
  filter_upwards [log_large v] with X hx
  exact fun _ _ _ => ⟨hv, by rwa [pow_one]⟩

private lemma parameter (E : ℝ) : Growth E (fun b _ => (b : ℝ)) := by
  refine ⟨⌈E⌉₊, ?_⟩
  filter_upwards [log_large 1] with X hx
  intro b _ hb
  rw [← Real.rpow_natCast]
  exact ⟨by positivity, hb.trans (Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil E))⟩

private lemma logarithm (E : ℝ) : Growth E (fun _ X => Real.log X) := by
  refine ⟨1, ?_⟩
  filter_upwards [log_large 0] with X hx
  exact fun _ _ _ => ⟨hx, by rw [pow_one]⟩

private lemma mul (hf : Growth E f) (hg : Growth E g) : Growth E (fun b X => f b X * g b X) := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  refine ⟨i+j, ?_⟩
  filter_upwards [hi, hj] with X hx hy
  intro b hb hbx
  obtain ⟨hf, hf'⟩ := hx b hb hbx
  obtain ⟨hg, hg'⟩ := hy b hb hbx
  rw [pow_add]
  exact ⟨mul_nonneg hf hg, mul_le_mul hf' hg' hg (hf.trans hf')⟩

private lemma add (hf : Growth E f) (hg : Growth E g) : Growth E (fun b X => f b X + g b X) := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  refine ⟨max i j + 1, ?_⟩
  filter_upwards [hi, hj, log_large 2] with X hx hy hl
  intro b hb hbx
  obtain ⟨hf, hf'⟩ := hx b hb hbx
  obtain ⟨hg, hg'⟩ := hy b hb hbx
  have hl1 : 1 ≤ Real.log X := by linarith
  rw [pow_succ]
  refine ⟨add_nonneg hf hg, (add_le_add (hf'.trans (pow_le_pow_right₀ hl1 (le_max_left i j)))
    (hg'.trans (pow_le_pow_right₀ hl1 (le_max_right i j)))).trans ?_⟩
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

private lemma pow (hf : Growth E f) (k : ℕ) : Growth E (fun b X => f b X ^ k) := by
  obtain ⟨i, hi⟩ := hf
  refine ⟨i*k, ?_⟩
  filter_upwards [hi] with X hx
  intro b hb hbx
  obtain ⟨hf, hf'⟩ := hx b hb hbx
  rw [pow_mul]
  exact ⟨pow_nonneg hf _, pow_le_pow_left₀ hf hf' _⟩

private lemma rep (E : ℝ) : Growth E (fun b _ => repConst 1 b) := by
  simp only [repConst, one_mul]
  exact (constant 56 (by norm_num)).mul ((parameter E).pow 3)

private lemma form (E : ℝ) : Growth E (fun b _ => formConst 1 b) := by
  simp only [formConst, one_mul, Nat.cast_add, Nat.cast_one]
  exact ((constant 1000000 (by norm_num)).mul (((rep E).add (constant 1 zero_le_one)).pow 2)).mul
    (((parameter E).add (constant 1 zero_le_one)).pow 8)

private lemma shift (E : ℝ) : Growth E (fun b X => 66 * Real.sqrt b * Real.log X) := by
  have hs : Growth E (fun b _ => Real.sqrt b) := by
    obtain ⟨i, hi⟩ := parameter E
    refine ⟨i, ?_⟩
    filter_upwards [hi] with X hx
    intro b hb hbx
    have hb' : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
    have hroot : Real.sqrt b ≤ b := (Real.sqrt_le_iff.mpr
      ⟨Nat.cast_nonneg _, le_self_pow₀ hb' (by decide)⟩)
    exact ⟨Real.sqrt_nonneg _, hroot.trans (hx b hb hbx).2⟩
  exact ((constant 66 (by norm_num)).mul hs).mul (logarithm E)

private lemma physical (E : ℝ) : Growth E fun b X =>
    (18 + 30 * repConst 1 b ^ 2) * (1 + Real.log (10 * X)) ^ energyExp := by
  have hh : Growth E (fun _ X => Real.log (10 * X)) := by
    obtain ⟨i, hi⟩ := (constant (Real.log 10) (Real.log_nonneg (by norm_num))).add (logarithm E)
    refine ⟨i, ?_⟩
    filter_upwards [hi, eventually_gt_atTop 0] with X hx hx0
    rw [Real.log_mul (by norm_num) hx0.ne']
    exact hx
  exact ((constant 18 (by norm_num)).add ((constant 30 (by norm_num)).mul ((rep E).pow 2))).mul
    (((constant 1 zero_le_one).add hh).pow energyExp)

private lemma discard (E : ℝ) : Growth E fun b X =>
    (8 + 18 * ((56 * ((1 : ℝ) * b) ^ 3) ^ 2)) * (1 + Real.log X) ^ discardExp := by
  simp only [one_mul]
  exact ((constant 8 (by norm_num)).add ((constant 18 (by norm_num)).mul
    (((constant 56 (by norm_num)).mul ((parameter E).pow 3)).pow 2))).mul
    (((constant 1 zero_le_one).add (logarithm E)).pow discardExp)

end Growth

private lemma ambient28 {θ : ℝ} (hθ : θ < 1 / 8) {m : ℕ} (hm : 300 ≤ m) :
    ∀ᶠ X : ℝ in atTop,
      Ambient X θ (Real.log X ^ m) (X ^ slack θ) ((Real.log X ^ m) ^ 28) := by
  have hδ : 0 < slack θ := by unfold slack; linarith
  filter_upwards [eventually_gt_atTop 1, log_large 1000000, small_divisors hδ,
    logarithmic_power hδ 1 (m * 28 * 1000),
    log_dominate 1 1 (by omega : 16 < m * 28)] with X hx hl hs he hq
  have hl' : 1 ≤ Real.log X := by linarith
  have hx' : 0 < X := by linarith
  have hm₁ : Real.log X ≤ Real.log X ^ m := le_self_pow₀ hl' (by omega)
  have hm₂ : Real.log X ^ m ≤ (Real.log X ^ m) ^ 28 :=
    le_self_pow₀ (one_le_pow₀ hl') (by decide)
  rw [one_mul, pow_mul, pow_mul] at he
  rw [one_mul, pow_mul] at hq
  refine ⟨hx.le, hl', by linarith, pow_le_pow_right₀ (one_le_pow₀ hl') (by decide),
    hl.trans (hm₁.trans hm₂), he, rfl, hs, ?_, ?_⟩
  · intro u hu hu'
    have hi : 1 ≤ ⌊X⌋₊ := Nat.floor_pos.mpr hx.le
    have h : tau u ^ 4 / u ≤ (1 + Real.log ⌊X⌋₊) ^ 16 :=
      le_trans (single_le_sum (f := fun n => tau n ^ 4 / n)
        (fun n _ => by unfold tau; positivity)
        (mem_Icc.mpr ⟨hu, Nat.le_floor hu'⟩)) (harmonic_majorant hi 4)
    apply (div_le_iff₀ (by positivity : 0 < (u : ℝ))).mp
    have hlog := Real.log_nonneg (Nat.one_le_cast.mpr hi : 1 ≤ (⌊X⌋₊ : ℝ))
    exact h.trans ((pow_le_pow_left₀ (by positivity) (add_le_add_right (Real.log_le_log
      (by positivity) (Nat.floor_le hx'.le)) 1) 16).trans hq)
  · have he' : 66 * Real.log X ≤ Real.log X ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hl]) (by linarith only [hl])
    exact he'.trans ((pow_le_pow_right₀ hl' (by omega : 2 ≤ m)).trans hm₂)

set_option maxRecDepth 4096 in
private lemma family_budget {a b j overhead : ℕ} (ho : 1 ≤ overhead) {X G : ℝ} (hx : 0 < X) (hl : 2 ≤ Real.log X)
    (hg : G = Real.log X ^ (j + overhead))
    (hd : (8 + 18 * ((56 * (a * b) ^ 3 : ℝ) ^ 2)) * (1 + Real.log X) ^ discardExp ≤
      Real.log X ^ overhead) :
    (bins X G).card * ((bins X G).card * (2 * X / G ^ 28)) +
      2 * (9 * ((56 * (a * b) ^ 3 : ℝ) ^ 2) * X * (1 + Real.log X) ^ discardExp / G) ≤
      X / Real.log X ^ j := by
  have hl' : 1 ≤ Real.log X := by linarith
  have hG : Real.log X ≤ G := hg ▸ le_self_pow₀ hl' (by omega)
  have hG' := hl'.trans hG
  have h₁ : 0 ≤ Real.log X := by linarith
  have hcard := bins_size hG' h₁ hG
  have hp := one_le_pow₀ (le_add_of_nonneg_right h₁ : 1 ≤ 1 + Real.log X) (n := discardExp)
  calc
    _ ≤ 2 * G ^ 13 * (2 * G ^ 13 * (2 * X / G ^ 28)) +
        2 * (9 * ((56 * (a * b) ^ 3 : ℝ) ^ 2) * X * (1 + Real.log X) ^ discardExp / G) := by
      gcongr
    _ ≤ 8 * X / G +
        2 * (9 * ((56 * (a * b) ^ 3 : ℝ) ^ 2) * X * (1 + Real.log X) ^ discardExp / G) := by
      apply add_le_add_left
      have hGpos : 0 < G := by positivity
      have hG28 : G ^ 28 = G ^ 26 * G ^ 2 := by rw [← pow_add]
      have h1 : 2 * G ^ 13 * (2 * G ^ 13 * (2 * X / G ^ 28)) = 8 * X / G ^ 2 := by
        rw [hG28]; field_simp; ring
      rw [h1]
      exact div_le_div_of_nonneg_left (by positivity) hGpos (le_self_pow₀ hG' (by decide))
    _ = (8 + 18 * ((56 * (a * b) ^ 3 : ℝ) ^ 2) * (1 + Real.log X) ^ discardExp) * X / G := by
      ring
    _ ≤ Real.log X ^ overhead * X / G := by
      have hh : 8 + 18 * ((56 * (a * b) ^ 3 : ℝ) ^ 2) * (1 + Real.log X) ^ discardExp ≤
          Real.log X ^ overhead := by
        have h8 : 8 ≤ 8 * (1 + Real.log X) ^ discardExp := le_mul_of_one_le_right (by norm_num) hp
        linarith only [h8, hd]
      gcongr
    _ = _ := by
      rw [hg, pow_add]
      have : 0 < Real.log X := by linarith only [hl]
      field_simp

def FamilyEnergy (θ E : ℝ) (S : ℕ → Prop) : Prop := ∀ j : ℕ, ∀ᶠ X : ℝ in atTop,
  ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E → S b → ∀ Q : FormQuad,
  IsReduced 1 b Q.1 → IsPrimitiveForm Q.1 → IsReduced 1 b Q.2.1 →
  IsFormQuadruple 1 b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2 → ∀ c : ℕ → ℕ,
  ∃ p : ℕ → ℤ × ℤ → ℤ → ℂ,
    (∀ q ∈ unitModuli X θ c, ∀ w ∈ directionsQ 1 b Q X θ, KernelQ b Q X q w (p q w)) ∧
    ∑ q ∈ unitModuli X θ c, ∑ w ∈ directionsQ 1 b Q X θ, energyQ 1 b Q X q (c q) w (p q w) ≤
      X / Real.log X ^ j

set_option maxRecDepth 4096 in
theorem family_energy {θ : ℝ} {S : ℕ → Prop} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8)
    (h : DiskFamily S) (E : ℝ) : FamilyEnergy θ E S := by
  intro j
  obtain ⟨nf, hf⟩ := Growth.form E
  obtain ⟨ns, hs⟩ := Growth.shift E
  obtain ⟨np, hp⟩ := Growth.physical E
  obtain ⟨nd, hd⟩ := Growth.discard E
  let overhead := nf + ns + np + nd + 300
  let m := j + overhead
  have hm : 300 ≤ m := by unfold m overhead; omega
  filter_upwards [ambient28 hθ' hm, log_large 2, logarithmic_power zero_lt_one 1 (m * 12),
    disk_scales h E m, hf, hs, hp, hd] with X he hl hx hmajor hf hs hp hd
  intro b hb hbx hS Q hM hprim hN hQ c
  have hb' : 1 ≤ b := by omega
  have hx0 : 0 < X := zero_lt_one.trans_le he.size
  have hlog := he.logs
  have hscale (n : ℕ) (hn : n ≤ overhead) : Real.log X ^ n ≤ (Real.log X ^ m) ^ 28 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hlog ((hn.trans (Nat.le_add_left overhead j)).trans
      (Nat.le_mul_of_pos_right _ (by decide)))
  have hform := (hf b hb' hbx).2.trans (hscale nf (by unfold overhead; omega))
  have hshift := (hs b hb' hbx).2.trans (hscale ns (by unfold overhead; omega))
  have hdrop := (hd b hb' hbx).2.trans (pow_le_pow_right₀ hlog
    (show nd ≤ overhead by unfold overhead; omega))
  have hphys : physLossQ 1 b X ≤ X * ((Real.log X ^ m) ^ 28) ^ 2 := by
    rw [physLossQ, mul_comm _ X, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hx0.le
    refine ((hp b hb' hbx).2.trans (hscale np (by unfold overhead; omega))).trans ?_
    exact le_self_pow₀ (one_le_pow₀ (one_le_pow₀ hlog)) (by decide)
  rw [one_mul, pow_mul, Real.rpow_one] at hx
  obtain ⟨kernel, hker, hen⟩ := all_saving_Q (a := 1) one_pos hb' (Nat.coprime_one_left b)
    (Q := Q) hM hprim hN hQ he hx hθ hθ' hform hphys hshift (hmajor b hb hbx hS Q hM hprim) c
  exact ⟨kernel, hker, hen.trans (family_budget (a := 1) (b := b) (overhead := overhead)
    (by unfold overhead; omega) hx0 hl rfl hdrop)⟩

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse
