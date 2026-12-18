import Conjectures.Cuts.Refute7e09c5e9b47cdc3215b05b19.Part002

section TerminalUniform









open Finset
open scoped BigOperators Classical

namespace Green39.Terminal

noncomputable section


def scale (p : ℕ) : ℕ := (Nat.sqrt p).sqrt.sqrt + 1

theorem zz26 (p : ℕ) : p ≤ (scale p) ^ 8 := by
  let k := p.sqrt
  let L := k.sqrt.sqrt
  have h₁ : p < (k + 1) ^ 2 := Nat.lt_succ_sqrt' p
  have h₂ : k < (k.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' k
  have h₃ : k.sqrt + 1 ≤ (L + 1) ^ 2 := Nat.lt_succ_sqrt' k.sqrt
  have h₄ : k + 1 ≤ (L + 1) ^ 4 := by
    calc
      _ ≤ (k.sqrt + 1) ^ 2 := h₂
      _ ≤ ((L + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h₃ _
      _ = _ := by ring
  calc
    _ ≤ (k + 1) ^ 2 := h₁.le
    _ ≤ ((L + 1) ^ 4) ^ 2 := Nat.pow_le_pow_left h₄ _
    _ = _ := by unfold scale; change _ = (L + 1) ^ 8; ring

theorem zz13 (p : ℕ) (hk : 1 < p.sqrt) :
    scale p ≤ p.sqrt ∧ scale p ^ 3 ≤ 8 * p.sqrt := by
  let k := p.sqrt
  let L := k.sqrt.sqrt
  have hL : L ≤ k.sqrt := Nat.sqrt_le_self _
  have hL0 : 1 ≤ L := by
    have hh : 1 ≤ k.sqrt := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by simpa using hh)
  have hpow : L ^ 4 ≤ k := by
    calc
      _ = (L ^ 2) ^ 2 := by ring
      _ ≤ k.sqrt ^ 2 := Nat.pow_le_pow_left (Nat.sqrt_le' k.sqrt) _
      _ ≤ k := Nat.sqrt_le' k
  change L + 1 ≤ k ∧ (L + 1) ^ 3 ≤ 8 * k
  constructor
  · have hks : k.sqrt < k := Nat.sqrt_lt_self hk
    exact Nat.succ_le_of_lt (hL.trans_lt hks)
  · calc
      _ ≤ (2 * L) ^ 3 := Nat.pow_le_pow_left (by omega) _
      _ = 8 * L ^ 3 := by ring
      _ ≤ 8 * L ^ 4 := by
        apply Nat.mul_le_mul_left
        calc
          _ = L ^ 3 * 1 := (Nat.mul_one _).symm
          _ ≤ L ^ 3 * L := Nat.mul_le_mul_left _ hL0
          _ = L ^ 4 := (pow_succ L 3).symm
      _ ≤ _ := Nat.mul_le_mul_left _ hpow


def densityLower (M : ℝ) : ℝ := Real.exp (-4 * M)


def decay (M δ : ℝ) : ℝ :=
  min (Real.log 2) ((δ * densityLower M) ^ 2 / (256 * (max 1 M) ^ 2))

theorem decay_pos (M : ℝ) {δ : ℝ} (hδ : 0 < δ) : 0 < decay M δ := by
  unfold decay densityLower
  have hB : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  have hA := mul_pos hδ (Real.exp_pos (-4 * M))
  exact lt_min (Real.log_pos (by norm_num)) (by positivity)


def uniformBound (M δ x : ℝ) : ℝ :=
  (Real.exp (2 * M) + 2) * x ^ 8 * Real.exp (-decay M δ * x)

theorem zz4x (M δ x : ℝ) : 0 ≤ uniformBound M δ x := by
  unfold uniformBound
  positivity

theorem uniform_parameters {p m : ℕ} {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 < δ)
    (hk : 1 < p.sqrt) (hsize : (m : ℝ) ≤ M * (p.sqrt : ℝ))
    (hlarge : 2 * (1 + M) ≤ (p.sqrt : ℝ))
    (hlarge' : 4 * M / δ ≤ (p.sqrt : ℝ))
    (hsmall : uniformBound M δ (scale p) ≤ δ * densityLower M / 4) :
    let k := p.sqrt
    let L := k.sqrt.sqrt
    let u := δ * densityLower M * (k : ℝ) / 4
    0 < rho p k m ∧
    scoreMean p k m + (k : ℝ) * irregularBound p k m L + u ≤ (1 + δ) * k * rho p k m ∧
    failureBound p k m L δ u ≤ uniformBound M δ (scale p) := by
  let k := p.sqrt
  let L := k.sqrt.sqrt
  let x : ℝ := scale p
  let B : ℝ := max 1 M
  let a := δ * densityLower M
  let c := decay M δ
  let u := a * (k : ℝ) / 4
  change 0 < rho p k m ∧
    scoreMean p k m + (k : ℝ) * irregularBound p k m L + u ≤ (1 + δ) * k * rho p k m ∧
    failureBound p k m L δ u ≤ uniformBound M δ x
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hp : 0 < p := (show 0 < k by omega).trans_le (Nat.sqrt_le_self p)
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have ha : 0 < a := mul_pos hδ (Real.exp_pos _)
  have hc : 0 < c := decay_pos M hδ
  have hx : 0 < x := by dsimp [x, scale]; positivity
  have hxk : x ≤ k := Nat.cast_le.mpr (zz13 p hk).1
  have hxcube : x ^ 3 ≤ 8 * (k : ℝ) := by
    dsimp only [x, k]
    exact_mod_cast (zz13 p hk).2
  have hpx : (p : ℝ) ≤ x ^ 8 := by
    dsimp only [x]
    exact_mod_cast zz26 p
  have hk2 : (k : ℝ) ^ 2 ≤ p := by exact_mod_cast Nat.sqrt_le' p
  have hkm : 2 * (k + m) ≤ p := by
    have h₁ : (2 : ℝ) * ((k : ℝ) + m) ≤ (2 * (1 + M)) * k := by linarith
    have h₂ := mul_le_mul_of_nonneg_right hlarge hkpos.le
    have hh : (2 : ℝ) * ((k : ℝ) + m) ≤ p := by nlinarith
    exact_mod_cast hh
  have hmp : (m : ℝ) * k / p ≤ M := by
    apply (div_le_iff₀ hpr).mpr
    have h₁ := mul_le_mul_of_nonneg_right hsize hkpos.le
    have h₂ := mul_le_mul_of_nonneg_left hk2 hM
    nlinarith
  have hrho : densityLower M ≤ rho p k m :=
    (Real.exp_le_exp.mpr (by linarith)).trans (zz3s hp hkm)
  have hrhopos : 0 < rho p k m := (Real.exp_pos (-4 * M)).trans_le hrho
  have hQ : irregularBound p k m L ≤
      (p : ℝ) * Real.exp (2 * M) * Real.exp (-c * x) := by
    have h := zz44 (p := p) (k := k) (m := m) (L := L) (M := M)
      (Nat.sqrt_le_self p) (zz13 p hk).1 (by rwa [← mul_div_assoc])
    refine h.trans ?_
    rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hcLog : c ≤ Real.log 2 := min_le_left _ _
    have hh := mul_le_mul_of_nonneg_right hcLog hx.le
    change -(x * Real.log 2) ≤ -c * x
    linarith [mul_comm (Real.log 2) x]
  have hQsmall : irregularBound p k m L ≤ a / 4 := by
    refine hQ.trans (le_trans ?_ hsmall)
    unfold uniformBound
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    calc
      _ ≤ x ^ 8 * Real.exp (2 * M) := mul_le_mul_of_nonneg_right hpx (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [mul_comm (Real.exp (2 * M) + 2)]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hpm : m < p := by omega
  have hratio : (p : ℝ) / ((p : ℝ) - m) ≤ 1 + δ / 2 := by
    have h₁ : (4 : ℝ) * m ≤ δ * p := by
      have h₂ := (div_le_iff₀ hδ).mp hlarge'
      have h₃ := mul_le_mul_of_nonneg_right h₂ hkpos.le
      have h₄ := mul_le_mul_of_nonneg_left hk2 hδ.le
      nlinarith
    have h₂ : (2 : ℝ) * m ≤ p := by exact_mod_cast (show 2 * m ≤ p by omega)
    have h₃ := mul_le_mul_of_nonneg_left (show (p : ℝ) / 2 ≤ p - m by linarith)
      (show 0 ≤ δ / 2 by positivity)
    apply (div_le_iff₀ (sub_pos.mpr (by exact_mod_cast hpm))).mpr
    nlinarith
  have hmargin : scoreMean p k m + (k : ℝ) * irregularBound p k m L + u ≤
      (1 + δ) * (k : ℝ) * rho p k m := by
    rw [scoreMean_eq (show 0 < k by omega) hpm]
    have hmean := mul_le_mul_of_nonneg_left hratio (show 0 ≤ (k : ℝ) * rho p k m by positivity)
    have hQk := mul_le_mul_of_nonneg_left hQsmall hkpos.le
    have haρ : a ≤ δ * rho p k m := mul_le_mul_of_nonneg_left hrho hδ.le
    have haρk := mul_le_mul_of_nonneg_right haρ hkpos.le
    dsimp [u]
    nlinarith
  have hMax : max 1 (m : ℝ) ≤ B * (k : ℝ) := by
    apply max_le
    · exact le_trans hk1 (by simpa using (mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) M) hkpos.le))
    · exact hsize.trans (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) M) hkpos.le)
  have hc₀ : c ≤ a ^ 2 / (256 * B ^ 2) := min_le_right _ _
  have hc₁ : c ≤ a ^ 2 / 256 := hc₀.trans (by
    have hB1 : 1 ≤ B := le_max_left _ _
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
    nlinarith [sq_nonneg (B - 1)])
  have hhole : c * x ≤ (δ * (p : ℝ) * rho p k m) ^ 2 /
      (2 * (k : ℝ) * (max 1 (m : ℝ)) ^ 2) := by
    have hc₂ : c ≤ a ^ 2 / (2 * B ^ 2) := hc₀.trans (by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      nlinarith [sq_nonneg B])
    have ham : a * (k : ℝ) ^ 2 ≤ δ * (p : ℝ) * rho p k m := by
      calc
        _ ≤ a * (p : ℝ) := mul_le_mul_of_nonneg_left hk2 ha.le
        _ = δ * (p : ℝ) * densityLower M := by dsimp [a]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hrho (by positivity)
    have hmaxpos : 0 < max 1 (m : ℝ) := zero_lt_one.trans_le (le_max_left _ _)
    calc
      _ ≤ c * (k : ℝ) := mul_le_mul_of_nonneg_left hxk hc.le
      _ ≤ a ^ 2 / (2 * B ^ 2) * (k : ℝ) := mul_le_mul_of_nonneg_right hc₂ hkpos.le
      _ = (a * (k : ℝ) ^ 2) ^ 2 / (2 * (k : ℝ) * (B * (k : ℝ)) ^ 2) := by
        field_simp
      _ ≤ _ := by gcongr
  have hscore : c * x ≤ u ^ 2 / (2 * (k : ℝ) * (1 + (L : ℝ)) ^ 2) := by
    have hxL : x = 1 + (L : ℝ) := by dsimp [x, scale, L, k]; push_cast; ring
    have hx' : x ≤ 8 * (k : ℝ) / x ^ 2 := (le_div_iff₀ (by positivity)).mpr
      (by calc x * x ^ 2 = x ^ 3 := by ring
               _ ≤ _ := hxcube)
    calc
      _ ≤ a ^ 2 / 256 * x := mul_le_mul_of_nonneg_right hc₁ hx.le
      _ ≤ a ^ 2 / 256 * (8 * (k : ℝ) / x ^ 2) :=
        mul_le_mul_of_nonneg_left hx' (by positivity)
      _ = _ := by
        rw [← hxL]
        dsimp [u]
        field_simp
        ring
  refine ⟨hrhopos, hmargin, ?_⟩
  have hH : Real.exp (-(δ * (p : ℝ) * rho p k m) ^ 2 /
      (2 * (k : ℝ) * (max 1 (m : ℝ)) ^ 2)) ≤ Real.exp (-c * x) := by
    simpa only [neg_div, neg_mul] using Real.exp_le_exp.mpr (neg_le_neg hhole)
  have hX : (p : ℝ) * Real.exp (-u ^ 2 / (2 * (k : ℝ) * (1 + (L : ℝ)) ^ 2)) ≤
      (p : ℝ) * Real.exp (-c * x) := by
    simpa only [neg_div, neg_mul] using
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hscore)) hpr.le
  calc
    _ ≤ (p : ℝ) * Real.exp (2 * M) * Real.exp (-c * x) +
        Real.exp (-c * x) + (p : ℝ) * Real.exp (-c * x) := add_le_add (add_le_add hQ hH) hX
    _ ≤ uniformBound M δ x := by
      unfold uniformBound
      change _ ≤ (Real.exp (2 * M) + 2) * x ^ 8 * Real.exp (-c * x)
      have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp
      have h₁ : (p : ℝ) * Real.exp (2 * M) ≤ x ^ 8 * Real.exp (2 * M) :=
        mul_le_mul_of_nonneg_right hpx (Real.exp_nonneg _)
      have h := mul_le_mul_of_nonneg_right (show (p : ℝ) * Real.exp (2 * M) + 1 + p ≤
        (Real.exp (2 * M) + 2) * x ^ 8 by linarith) (Real.exp_nonneg (-c * x))
      linarith


theorem zz0d {p : ℕ} [NeZero p]
    (Ps : Finset (Finset (ZMod p))) {M δ ζ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (hk : 1 < p.sqrt) (hsize : ∀ P ∈ Ps, (P.card : ℝ) ≤ M * (p.sqrt : ℝ))
    (hlarge : 2 * (1 + M) ≤ (p.sqrt : ℝ)) (hlarge' : 4 * M / δ ≤ (p.sqrt : ℝ))
    (hsmall : uniformBound M δ (scale p) ≤ δ * densityLower M / 4)
    (hζ : 1 - ζ ≤ (1 - δ) / (1 + δ)) :
    probability p p.sqrt (fun A ↦ ¬ ∀ P ∈ Ps, CoversOutside P p.sqrt ζ A) ≤
      (Ps.card : ℝ) * uniformBound M δ (scale p) := by
  let q := fun P hP ↦ uniform_parameters hM hδ hk (hsize P hP) hlarge hlarge' hsmall
  have hk' : 0 < p.sqrt := (Nat.zero_lt_one).trans hk
  refine (zz0s Ps p.sqrt.sqrt.sqrt hk' (Nat.sqrt_le_self p)
    hδ.le (by unfold densityLower; positivity) hζ (fun P hP ↦ (q P hP).1)
    (fun P hP ↦ (q P hP).2.1)).trans ?_
  calc
    _ ≤ ∑ _P ∈ Ps, uniformBound M δ (scale p) := sum_le_sum fun P hP ↦ (q P hP).2.2
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end

end Green39.Terminal

end TerminalUniform



section TerminalLimit









open Filter Topology Asymptotics
open scoped BigOperators Classical

namespace Green39.Terminal

noncomputable section

theorem tendsto_nat_sqrt : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop.mpr fun b ↦ (eventually_ge_atTop (b * b)).mono fun _ h ↦ Nat.le_sqrt.mpr h

theorem tendsto_scale : Tendsto (fun p : ℕ ↦ (scale p : ℝ)) atTop atTop := by
  apply (tendsto_natCast_atTop_atTop (R := ℝ)).comp
  have h := tendsto_nat_sqrt.comp (tendsto_nat_sqrt.comp tendsto_nat_sqrt)
  exact tendsto_atTop.mpr fun b ↦ (h.eventually_ge_atTop b).mono fun p hp ↦
    (show b ≤ p.sqrt.sqrt.sqrt from hp).trans (Nat.le_succ _)

theorem zz1h (C : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ C * x ^ 8 * Real.exp (-a * x)) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((8 : ℕ) : ℝ) a ha
  simp only [Real.rpow_natCast] at h
  simpa only [mul_zero, mul_assoc] using h.const_mul C



theorem zz31 {ι : Type*} {l : Filter ι} (p : ι → ℕ)
    [∀ i, NeZero (p i)] (hp : Tendsto p l atTop)
    (Ps : (i : ι) → Finset (Finset (ZMod (p i)))) {M ζ C D : ℝ}
    (hM : 0 ≤ M) (hζ : 0 < ζ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hsize : ∀ᶠ i in l, ∀ P ∈ Ps i, (P.card : ℝ) ≤ M * ((p i).sqrt : ℝ))
    (hlist : ∀ᶠ i in l, Real.log (1 + ((Ps i).card : ℝ)) ≤ C * Real.log (p i : ℝ) ^ D) :
    Tendsto (fun i ↦ probability (p i) (p i).sqrt
      (fun A ↦ ∀ P ∈ Ps i, CoversOutside P (p i).sqrt ζ A)) l (𝓝 1) := by
  let δ := min (ζ / 2) (1 / 2)
  let a := decay M δ
  let x (i : ι) : ℝ := scale (p i)
  let k (i : ι) : ℕ := (p i).sqrt
  let E (i : ι) (A : Finset (ZMod (p i))) := ∀ P ∈ Ps i, CoversOutside P (k i) ζ A
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hratio : 1 - ζ ≤ (1 - δ) / (1 + δ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have h := min_le_left (ζ / 2) (1 / 2 : ℝ)
    change δ ≤ ζ / 2 at h
    nlinarith [mul_nonneg hδ.le hζ.le]
  have ha : 0 < a := decay_pos M hδ
  have hx : Tendsto x l atTop := tendsto_scale.comp hp
  have hk : Tendsto k l atTop := tendsto_nat_sqrt.comp hp
  have hkr : Tendsto (fun i ↦ (k i : ℝ)) l atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hk
  have hSmall : ∀ᶠ i in l, uniformBound M δ (x i) ≤ δ * densityLower M / 4 := by
    have hlim := (zz1h (Real.exp (2 * M) + 2) ha).comp hx
    have hc : 0 < δ * densityLower M / 4 := by unfold densityLower; positivity
    exact (hlim.eventually (Iio_mem_nhds hc)).mono fun i hi ↦ hi.le
  have hfinite : ∀ᶠ i in l, probability (p i) (k i) (fun A ↦ ¬ E i A) ≤
      ((Ps i).card : ℝ) * uniformBound M δ (x i) := by
    filter_upwards [hk.eventually_ge_atTop 2, hsize, hkr.eventually_ge_atTop (2 * (1 + M)),
      hkr.eventually_ge_atTop (4 * M / δ), hSmall] with i hi hs h₁ h₂ h₃
    exact zz0d (Ps i) hM hδ hi hs h₁ h₂ h₃ hratio
  have hlogLittle : (fun y : ℝ ↦ C * (8 : ℝ) ^ D * Real.log y ^ D) =o[atTop]
      (fun y : ℝ ↦ y) := by
    have h := (isLittleO_log_rpow_rpow_atTop D (s := 1) zero_lt_one).const_mul_left
      (C * (8 : ℝ) ^ D)
    simpa only [Real.rpow_one] using h
  have hlogUpper : ∀ᶠ i in l, Real.log (1 + ((Ps i).card : ℝ)) ≤ a * x i / 2 := by
    have hlo := hx.eventually (hlogLittle.def (show 0 < a / 2 by positivity))
    filter_upwards [hx.eventually_ge_atTop 1, hlo, hlist] with i hxi hl hi
    have hp1 : 1 ≤ (p i : ℝ) := by
      exact_mod_cast (show 1 ≤ p i from Nat.pos_of_ne_zero (NeZero.ne (p i)))
    have hpX : (p i : ℝ) ≤ x i ^ 8 := by
      dsimp only [x]
      exact_mod_cast zz26 (p i)
    have hlog : Real.log (p i : ℝ) ≤ 8 * Real.log (x i) := by
      calc
        _ ≤ Real.log (x i ^ 8) := Real.log_le_log (zero_lt_one.trans_le hp1) hpX
        _ = _ := by norm_num [Real.log_pow]
    calc
      _ ≤ C * Real.log (p i : ℝ) ^ D := hi
      _ ≤ C * (8 * Real.log (x i)) ^ D :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.log_nonneg hp1) hlog hD) hC
      _ = C * (8 : ℝ) ^ D * Real.log (x i) ^ D := by
        rw [Real.mul_rpow (by norm_num) (Real.log_nonneg hxi), mul_assoc]
      _ ≤ _ := by
        have hxl : 0 ≤ x i := zero_le_one.trans hxi
        change ‖C * (8 : ℝ) ^ D * Real.log (x i) ^ D‖ ≤ (a / 2) * ‖x i‖ at hl
        rw [Real.norm_of_nonneg hxl] at hl
        have hh := (le_abs_self (C * (8 : ℝ) ^ D * Real.log (x i) ^ D)).trans
          (by simpa only [Real.norm_eq_abs] using hl)
        linarith
  have hcounts : ∀ᶠ i in l, ((Ps i).card : ℝ) ≤ Real.exp (a * x i / 2) :=
    hlogUpper.mono fun i hi ↦ by
      have hpos : 0 < 1 + ((Ps i).card : ℝ) := by positivity
      have h := (Real.log_le_iff_le_exp hpos).mp hi
      linarith
  have hlim : Tendsto (fun i ↦ (Real.exp (2 * M) + 2) * x i ^ 8 *
      Real.exp (-(a / 2) * x i)) l (𝓝 0) :=
    (zz1h _ (by positivity : 0 < a / 2)).comp hx
  have hfail : Tendsto (fun i ↦ probability (p i) (k i) (fun A ↦ ¬ E i A)) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact Eventually.of_forall fun _ ↦ zz1c _ _ _
    · filter_upwards [hfinite, hcounts] with i hfin hcount
      refine hfin.trans ((mul_le_mul_of_nonneg_right hcount (zz4x _ _ _)).trans_eq ?_)
      unfold uniformBound
      change Real.exp (a * x i / 2) *
          ((Real.exp (2 * M) + 2) * x i ^ 8 * Real.exp (-a * x i)) = _
      rw [show ∀ z w v : ℝ, z * (w * v) = w * (z * v) by intros; ring, ← Real.exp_add]
      congr 2
      ring
  have hsuccess : Tendsto (fun i ↦ 1 - probability (p i) (k i) (fun A ↦ ¬ E i A))
      l (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hfail
  convert hsuccess using 1
  funext i
  have hki : k i ≤ (Finset.univ : Finset (ZMod (p i))).card := by
    simpa only [Finset.card_univ, ZMod.card] using Nat.sqrt_le_self (p i)
  change probability (p i) (k i) (E i) = 1 - probability (p i) (k i) (fun A ↦ ¬ E i A)
  exact eq_sub_of_add_eq (zz04 _ hki (E i))



theorem zz1f
    (Ps : (p : {n : ℕ // n.Prime}) → Finset (Finset (ZMod p.val))) {M ζ C D : ℝ}
    (hM : 0 ≤ M) (hζ : 0 < ζ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hsize : ∀ᶠ p in atTop, ∀ P ∈ Ps p, (P.card : ℝ) ≤ M * (p.val.sqrt : ℝ))
    (hlist : ∀ᶠ p in atTop, Real.log (1 + ((Ps p).card : ℝ)) ≤ C * Real.log (p.val : ℝ) ^ D) :
    Tendsto (fun p : {n : ℕ // n.Prime} ↦
      letI : NeZero p.val := ⟨p.property.ne_zero⟩
      probability p.val p.val.sqrt (fun A ↦ ∀ P ∈ Ps p, CoversOutside P p.val.sqrt ζ A))
      atTop (𝓝 1) := by
  have hp : Tendsto (fun p : {n : ℕ // n.Prime} ↦ p.val) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes b
    exact (eventually_ge_atTop (⟨q, hprime⟩ : {n : ℕ // n.Prime})).mono
      fun _ h ↦ hq.trans h
  exact @zz31 _ _ (fun p : {n : ℕ // n.Prime} ↦ p.val)
    (fun p ↦ ⟨p.property.ne_zero⟩) hp Ps _ _ _ _ hM hζ hC hD hsize hlist

end

end Green39.Terminal

end TerminalLimit



section SliceWeights

open scoped BigOperators Classical
open Green39.Concentration

namespace Green39.Smooth
noncomputable section
variable {α ι : Type*} [DecidableEq α]

def incProb (s : Finset α) (k : ℕ) (t : Finset α) : ℝ :=
  (((s.powersetCard k).filter (fun A ↦ t ⊆ A)).card : ℝ) / (s.powersetCard k).card

theorem inc_empty {s : Finset α} {k : ℕ} (hk : k ≤ s.card) :
    incProb s k ∅ = 1 := by
  simp [incProb, (Nat.choose_pos hk).ne']

theorem count_insert (s t : Finset α) (k : ℕ) {x : α} (hx : x ∈ s) (ht : x ∉ t) :
    ((s.powersetCard (k+1)).filter (fun A ↦ insert x t ⊆ A)).card =
      (((s.erase x).powersetCard k).filter (fun A ↦ t ⊆ A)).card := by
  apply Finset.card_bij (fun A _ ↦ A.erase x)
  · intro A h
    obtain ⟨ha, hxt⟩ := Finset.mem_filter.mp h
    obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp ha
    obtain ⟨hxA, htA⟩ := Finset.insert_subset_iff.mp hxt
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase x hs,
      by simp [Finset.card_erase_of_mem hxA, hc]⟩, fun y hy ↦
      Finset.mem_erase.mpr ⟨fun he ↦ ht (he ▸ hy), htA hy⟩⟩
  · intro A hA B hB he
    have hmem (C : Finset α) (hC : C ∈ (s.powersetCard (k+1)).filter (fun D ↦ insert x t ⊆ D)) :
        x ∈ C := (Finset.mem_filter.mp hC).2 (Finset.mem_insert_self _ _)
    simpa [Finset.insert_erase (hmem _ hA), Finset.insert_erase (hmem _ hB)] using
      congrArg (insert x) he
  · intro B hB
    obtain ⟨hb, htB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hb
    have hn : x ∉ B := fun h ↦ Finset.notMem_erase x s (hs h)
    exact ⟨insert x B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset_iff.mpr ⟨hx, hs.trans (Finset.erase_subset _ _)⟩,
       by simp [Finset.card_insert_of_notMem hn, hc]⟩, Finset.insert_subset_insert _ htB⟩,
      Finset.erase_insert hn⟩

theorem inc_insert {s t : Finset α} {k : ℕ} {x : α}
    (hk : k+1 ≤ s.card) (hx : x ∈ s) (ht : x ∉ t) :
    incProb s (k+1) (insert x t) =
      ((k+1 : ℕ) : ℝ) / s.card * incProb (s.erase x) k t := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem hx)
  have hk' : k ≤ n := by omega
  have h : (n+1 : ℕ) * n.choose k = (n+1).choose (k+1) * (k+1) := Nat.add_one_mul_choose_eq n k
  unfold incProb
  rw [count_insert s t k hx ht, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_erase_of_mem hx, hn, Nat.succ_sub_one]
  have h' : ((n+1 : ℕ) : ℝ) * n.choose k = ((n+1).choose (k+1) : ℝ) * (k+1 : ℕ) := by exact_mod_cast h
  have h1 := Nat.choose_pos hk'
  have h2 := Nat.choose_pos (Nat.succ_le_succ hk')
  rw [div_mul_div_comm, div_eq_div_iff (by exact_mod_cast h2.ne') (by positivity)]
  push_cast at h' ⊢
  linear_combination (↑(((s.erase x).powersetCard k).filter (fun A ↦ t ⊆ A)).card : ℝ) * h'

theorem inc_singleton {s : Finset α} {k : ℕ} (hk : k ≤ s.card) {x : α} (hx : x ∈ s) :
    incProb s k {x} = (k : ℝ)/s.card := by
  cases k with
  | zero => simp [incProb, Finset.powersetCard_zero]
  | succ k =>
    rw [← Finset.insert_empty (a := x), inc_insert hk hx (Finset.notMem_empty _),
      inc_empty (by rw [Finset.card_erase_of_mem hx]; omega), mul_one]


theorem inc_le_pow {s t : Finset α} {k : ℕ} (hk : k ≤ s.card) (ht : t ⊆ s) :
    incProb s k t ≤ ((k : ℝ)/s.card)^t.card := by
  induction t using Finset.induction_on generalizing s k with
  | empty => simp [inc_empty hk]
  | @insert x t hxt ih =>
    obtain ⟨hx, hts⟩ := Finset.insert_subset_iff.mp ht
    cases k with
    | zero => simp [incProb, Finset.powersetCard_zero]
    | succ k =>
      have hcard := Finset.card_erase_of_mem hx
      have hk' : k ≤ (s.erase x).card := by omega
      have hts' : t ⊆ s.erase x := fun y hy ↦ Finset.mem_erase.mpr
        ⟨fun he ↦ hxt (he ▸ hy), hts hy⟩
      have hratio : (k : ℝ)/(s.erase x).card ≤ ((k+1 : ℕ) : ℝ)/s.card := by
        by_cases he : (s.erase x).card = 0
        · simp [he]; positivity
        have hp : 0 < ((s.erase x).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
        have hs : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨x,hx⟩
        have hsc : s.card = (s.erase x).card + 1 := by omega
        rw [div_le_div_iff₀ hp hs, hsc, Nat.cast_add, Nat.cast_one, Nat.cast_succ]
        have hk'' : (k : ℝ) ≤ (s.erase x).card := by exact_mod_cast hk'
        nlinarith
      rw [inc_insert hk hx hxt, Finset.card_insert_of_notMem hxt, pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right ((ih hk' hts').trans (pow_le_pow_left₀
        (by positivity) hratio _)) (by positivity)

end
end Green39.Smooth

end SliceWeights



section SliceMoments

open scoped BigOperators Classical
open Green39.Concentration

namespace Green39.Smooth
noncomputable section
variable {α ι : Type*} [DecidableEq α]

omit [DecidableEq α] in
theorem sm_congr {s : Finset α} {k : ℕ} {f g : Finset α → ℝ}
    (h : ∀ A ∈ s.powersetCard k, f A = g A) : sliceMean s k f = sliceMean s k g := by
  unfold sliceMean mean
  rw [Finset.sum_congr rfl h]

omit [DecidableEq α] in
theorem sm_mono {s : Finset α} {k : ℕ} {f g : Finset α → ℝ}
    (h : ∀ A ∈ s.powersetCard k, f A ≤ g A) : sliceMean s k f ≤ sliceMean s k g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (by positivity)

omit [DecidableEq α] in
theorem sm_sum (s : Finset α) (k : ℕ) (d : Finset ι) (f : ι → Finset α → ℝ) :
    sliceMean s k (fun A ↦ ∑ i ∈ d, f i A) = ∑ i ∈ d, sliceMean s k (f i) := by
  unfold sliceMean mean
  rw [Finset.sum_comm, Finset.sum_div]

theorem sm_inc (s t : Finset α) (k : ℕ) (c : ℝ) :
    sliceMean s k (fun A ↦ if t ⊆ A then c else 0) = incProb s k t * c := by
  unfold sliceMean mean incProb
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

theorem sm_const {s : Finset α} {k : ℕ} (hk : k ≤ s.card) (c : ℝ) :
    sliceMean s k (fun _ ↦ c) = c := by simpa [inc_empty hk] using sm_inc s ∅ k c

theorem restrict_sum {A s : Finset α} (h : A ⊆ s) (f : α → ℝ) :
    ∑ x ∈ A, f x = ∑ x ∈ s, if x ∈ A then f x else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun hx ↦ ⟨h hx, hx⟩, And.right⟩

theorem sm_weight {s : Finset α} {k : ℕ} (hk : k ≤ s.card) (w : α → ℝ) :
    sliceMean s k (fun A ↦ ∑ x ∈ A, w x) = ((k : ℝ)/s.card) * ∑ x ∈ s, w x := by
  calc
    _ = sliceMean s k (fun A ↦ ∑ x ∈ s, if {x} ⊆ A then w x else 0) := by
      apply sm_congr
      intro A hA
      simpa using restrict_sum (Finset.mem_powersetCard.mp hA).1 w
    _ = _ := by
      rw [sm_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x hx ↦ by rw [sm_inc, inc_singleton hk hx])

theorem sm_variance {s : Finset α} {k : ℕ} (hk : k ≤ s.card) (w : α → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) :
    sliceMean s k (fun A ↦ ((∑ x ∈ A, w x) - ((k : ℝ)/s.card) * ∑ x ∈ s, w x)^2)
      ≤ ((k : ℝ)/s.card) * ∑ x ∈ s, w x ^ 2 := by
  let q : ℝ := k / (s.card : ℝ)
  let m := q * ∑ x ∈ s, w x
  let X (A : Finset α) := ∑ x ∈ A, w x
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hsecond : sliceMean s k (fun A ↦ X A ^ 2) ≤
      q * (∑ x ∈ s, w x ^ 2) + m ^ 2 := by
    calc
      _ = sliceMean s k (fun A ↦ ∑ x ∈ s, ∑ y ∈ s,
          if {x,y} ⊆ A then w x * w y else 0) := by
        apply sm_congr
        intro A hA
        dsimp [X]
        rw [sq, restrict_sum (Finset.mem_powersetCard.mp hA).1 w, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [Finset.insert_subset_iff,hx,hy]
      _ = ∑ x ∈ s, ∑ y ∈ s, incProb s k {x,y} * (w x * w y) := by
        rw [sm_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [sm_sum]
        simp_rw [sm_inc]
      _ ≤ ∑ x ∈ s, ∑ y ∈ s, ((if x = y then q * w x ^ 2 else 0) +
          (q*w x)*(q*w y)) := by
        apply Finset.sum_le_sum
        intro x hx
        apply Finset.sum_le_sum
        intro y hy
        by_cases he : x = y
        · subst y
          rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self x), inc_singleton hk hx, if_pos rfl]
          change q * _ ≤ _
          nlinarith [sq_nonneg (q * w x)]
        · have hxy : ({x,y} : Finset α) ⊆ s := by simp [Finset.insert_subset_iff,hx,hy]
          have hi := inc_le_pow hk hxy
          have hn : x ∉ ({y} : Finset α) := by simpa using he
          rw [Finset.card_insert_of_notMem hn, Finset.card_singleton] at hi
          rw [if_neg he, zero_add]
          calc
            _ ≤ q^2 * (w x*w y) := mul_le_mul_of_nonneg_right hi (mul_nonneg (hw _ hx) (hw _ hy))
            _ = _ := by ring
      _ = _ := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [m, Finset.sum_ite_eq, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
  have hmean : sliceMean s k X = m := sm_weight hk w
  have hconst := sm_const hk (m^2)
  change sliceMean s k (fun A ↦ (X A - m)^2) ≤ _
  have he : sliceMean s k (fun A ↦ (X A - m)^2) =
      sliceMean s k (fun A ↦ X A^2) - 2*m*sliceMean s k X + sliceMean s k (fun _ ↦ m^2) := by
    unfold sliceMean mean
    simp_rw [show ∀ z : ℝ, (z-m)^2 = z^2 - 2*m*z + m^2 by intro z; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [he,hmean,hconst]
  linarith


theorem sm_weight_exp {s : Finset α} {k : ℕ} (hk : k ≤ s.card) (w : α → ℝ)
    {b : ℝ} (hb : 0 < b) (hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ b) :
    sliceMean s k (fun A ↦ Real.exp ((∑ x ∈ A, w x)/b)) ≤
      Real.exp ((Real.exp 1 - 1) * (((k : ℝ)/s.card) * ∑ x ∈ s, w x) / b) := by
  let d (x : α) := Real.exp (w x/b) - 1
  let q : ℝ := k / (s.card : ℝ)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hd (x) (hx : x ∈ s) : 0 ≤ d x := sub_nonneg.mpr
    (Real.one_le_exp (div_nonneg (hw x hx).1 hb.le))
  have hch (x) (hx : x ∈ s) : d x ≤ (Real.exp 1 - 1) * (w x/b) := by
    let u := w x/b
    have hu : 0 ≤ u := div_nonneg (hw x hx).1 hb.le
    have hv : u ≤ 1 := (div_le_one₀ hb).mpr (hw x hx).2
    have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ))
      (sub_nonneg.mpr hv) hu (show 1-u+u=1 by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h
    change Real.exp u - 1 ≤ (Real.exp 1 - 1)*u
    linarith
  calc
    _ = sliceMean s k (fun A ↦ ∑ t ∈ s.powerset, if t ⊆ A then ∏ x ∈ t, d x else 0) := by
      apply sm_congr
      intro A hA
      have hsub := (Finset.mem_powersetCard.mp hA).1
      rw [Finset.sum_div, Real.exp_sum]
      simp_rw [show ∀ x, Real.exp (w x/b) = 1 + d x by intro x; dsimp [d]; ring]
      rw [Finset.prod_one_add, ← Finset.sum_filter]
      congr 1
      ext t
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.trans hsub,h⟩, And.right⟩
    _ = ∑ t ∈ s.powerset, incProb s k t * ∏ x ∈ t, d x := by
      rw [sm_sum]; simp_rw [sm_inc]
    _ ≤ ∑ t ∈ s.powerset, ∏ x ∈ t, (q*d x) := by
      apply Finset.sum_le_sum
      intro t ht
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      exact mul_le_mul_of_nonneg_right (inc_le_pow hk (Finset.mem_powerset.mp ht))
        (Finset.prod_nonneg (fun x hx ↦ hd x ((Finset.mem_powerset.mp ht) hx)))
    _ = ∏ x ∈ s, (1+q*d x) := (Finset.prod_one_add _).symm
    _ ≤ ∏ x ∈ s, Real.exp (q*d x) := by
      apply Finset.prod_le_prod₀
      · intro x hx; linarith [mul_nonneg hq (hd x hx)]
      · intro x _; linarith [Real.add_one_le_exp (q*d x)]
    _ ≤ _ := by
      rw [← Real.exp_sum, Real.exp_le_exp]
      calc
        _ ≤ ∑ x ∈ s, q*((Real.exp 1-1)*(w x/b)) :=
          Finset.sum_le_sum (fun x hx ↦ mul_le_mul_of_nonneg_left (hch x hx) hq)
        _ = _ := by simp_rw [← Finset.mul_sum, ← Finset.sum_div]; dsimp [q]; ring

end
end Green39.Smooth

end SliceMoments



section SmoothConvolution

open scoped BigOperators Classical
open Green39.Concentration

namespace Green39.Smooth
noncomputable section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def conv (μ : G → ℝ) (A : Finset G) (z : G) := ∑ a ∈ A, μ (z-a)

def l1 (μ : G → ℝ) (k : ℕ) (A : Finset G) :=
  ∑ z : G, |conv μ A z - k/(Fintype.card G : ℝ)|

theorem conv_variance (μ : G → ℝ) (hn : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    {k : ℕ} (hk : k ≤ Fintype.card G) (z : G) :
    sliceMean Finset.univ k (fun A ↦ (conv μ A z - k/(Fintype.card G : ℝ))^2) ≤
      (k/(Fintype.card G : ℝ)) * ∑ x, μ x ^ 2 := by
  have h := sm_variance (s := Finset.univ) (by simpa using hk) (fun a ↦ μ (z-a))
    (fun a _ ↦ hn _)
  have h1 : ∑ a, μ (z-a) = 1 := ((Equiv.subLeft z).sum_comp μ).trans hm
  have h2 : ∑ a, μ (z-a)^2 = ∑ x, μ x^2 := (Equiv.subLeft z).sum_comp (fun a ↦ μ a^2)
  simpa only [conv, Finset.card_univ, h1, h2, mul_one] using h


theorem sm_l1 (μ : G → ℝ) (hn : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    {k : ℕ} (hk : k ≤ Fintype.card G) :
    sliceMean Finset.univ k (l1 μ k) ≤ Real.sqrt ((Fintype.card G : ℝ)*k*∑ x, μ x^2) := by
  let p : ℝ := Fintype.card G
  have hp : 0 < p := by dsimp [p]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  let v : ℝ := k/p * ∑ x, μ x^2
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hz (z : G) : sliceMean Finset.univ k (fun A ↦ |conv μ A z - k/p|) ≤ Real.sqrt v := by
    apply Real.le_sqrt_of_sq_le
    calc
      _ ≤ sliceMean Finset.univ k (fun A ↦ |conv μ A z - k/p|^2) := sum_div_card_sq_le_sum_sq_div_card
      _ ≤ v := by simpa only [sq_abs] using conv_variance μ hn hm hk z
  change sliceMean Finset.univ k (fun A ↦ ∑ z : G, |conv μ A z - k/p|) ≤ _
  rw [sm_sum]
  calc
    _ ≤ ∑ _z : G, Real.sqrt v := Finset.sum_le_sum (fun z _ ↦ hz z)
    _ = p * Real.sqrt v := by simp [p,nsmul_eq_mul]
    _ ≤ _ := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, Real.sq_sqrt hv]
      change p^2 * ((k:ℝ)/p * _) ≤ p * k * _
      exact le_of_eq (by field_simp)

omit [DecidableEq G] in
theorem conv_mass (μ : G → ℝ) (hm : ∑ x, μ x = 1) (A : Finset G) :
    ∑ z, conv μ A z = A.card := by
  unfold conv
  rw [Finset.sum_comm]
  have h (a : G) : ∑ z, μ (z-a) = 1 := ((Equiv.subRight a).sum_comp μ).trans hm
  simp_rw [h]
  simp

theorem l1_exchange (μ : G → ℝ) (hn : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    (s : Finset G) (k : ℕ) : ExchangeLipschitz s k (l1 μ k) 2 := by
  intro A hA B hB hd
  let c := (k : ℝ)/Fintype.card G
  have hBA : (B \ A).card ≤ 1 := by
    rw [Finset.card_sdiff_comm ((Finset.mem_powersetCard.mp hB).2.trans (Finset.mem_powersetCard.mp hA).2.symm)]
    exact hd
  have hdiff (z : G) : conv μ A z - conv μ B z = conv μ (A \ B) z - conv μ (B \ A) z := by
    have h₁ := Finset.sum_inter_add_sum_sdiff A B (fun a ↦ μ (z-a))
    have h₂ := Finset.sum_inter_add_sum_sdiff B A (fun a ↦ μ (z-a))
    rw [Finset.inter_comm B A] at h₂
    unfold conv
    linarith
  change abs ((∑ z : G, |conv μ A z - c|) - ∑ z : G, |conv μ B z - c|) ≤ 2
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ z : G, abs (|conv μ A z - c| - |conv μ B z - c|) := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z : G, (conv μ (A \ B) z + conv μ (B \ A) z) := by
      apply Finset.sum_le_sum
      intro z _
      apply (abs_abs_sub_abs_le_abs_sub _ _).trans
      rw [sub_sub_sub_cancel_right, hdiff]
      have hnon (D : Finset G) : 0 ≤ conv μ D z := Finset.sum_nonneg (fun _ _ ↦ hn _)
      exact abs_le.mpr ⟨by linarith [hnon (A \ B)], by linarith [hnon (B \ A)]⟩
    _ ≤ 2 := by
      rw [Finset.sum_add_distrib, conv_mass μ hm, conv_mass μ hm]
      exact_mod_cast (show (A \ B).card + (B \ A).card ≤ 2 by omega)

omit [AddCommGroup G] [DecidableEq G] in
theorem law_sum_sq_le_cap (μ : G → ℝ) (hn : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    {b : ℝ} (hb : ∀ x, μ x ≤ b) : ∑ x, μ x^2 ≤ b := by
  calc
    _ ≤ ∑ x, b * μ x := Finset.sum_le_sum (fun x _ ↦ by rw [sq]; exact mul_le_mul_of_nonneg_right (hb x) (hn x))
    _ = _ := by rw [← Finset.mul_sum, hm, mul_one]

end
end Green39.Smooth

end SmoothConvolution



section SplitSlice

open scoped BigOperators Classical
open Green39.Concentration

namespace Green39.Smooth
noncomputable section
variable {α ι : Type*} [DecidableEq α]


def splitMean (s : Finset α) (a b : ℕ) (f : Finset α → Finset α → ℝ) :=
  sliceMean s a (fun A ↦ sliceMean (s \ A) b (f A))

theorem disj_slice (s A : Finset α) (b : ℕ) :
    (s \ A).powersetCard b = (s.powersetCard b).filter (fun B ↦ Disjoint B A) := by
  ext B
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff]
  tauto

theorem pair_sum (s : Finset α) (a b : ℕ) (f : Finset α → Finset α → ℝ) :
    (∑ A ∈ s.powersetCard a, ∑ B ∈ (s \ A).powersetCard b, f A B) =
      ∑ B ∈ s.powersetCard b, ∑ A ∈ (s \ B).powersetCard a, f A B := by
  simp_rw [disj_slice, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp_rw [disjoint_comm]

theorem card_rest {s A : Finset α} {a : ℕ} (hA : A ∈ s.powersetCard a) :
    (s \ A).card = s.card - a := by
  rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hA).1,
    (Finset.mem_powersetCard.mp hA).2]

theorem split_formula (s : Finset α) (a b : ℕ) (f : Finset α → Finset α → ℝ) :
    splitMean s a b f =
    (∑ A ∈ s.powersetCard a, ∑ B ∈ (s \ A).powersetCard b, f A B) /
      ((s.card-a).choose b * (s.card.choose a : ℝ)) := by
  unfold splitMean sliceMean mean
  rw [← div_div, Finset.card_powersetCard]
  congr 1
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro A hA
  simp only [Finset.card_powersetCard, card_rest hA]

theorem split_swap (s : Finset α) (a b : ℕ) (f : Finset α → Finset α → ℝ) :
    splitMean s a b f = splitMean s b a (fun B A ↦ f A B) := by
  have count (i j : ℕ) :
      (∑ A ∈ s.powersetCard i, ∑ _B ∈ (s \ A).powersetCard j, (1:ℝ)) =
        (s.card-i).choose j * (s.card.choose i : ℝ) := by
    calc
      _ = ∑ _A ∈ s.powersetCard i, ((s.card-i).choose j : ℝ) := by
        apply Finset.sum_congr rfl
        intro A hA
        simp [card_rest hA]
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  rw [split_formula, split_formula, pair_sum s a b f]
  rw [← count a b, ← count b a, pair_sum s a b (fun _ _ ↦ 1)]

theorem split_fst {s : Finset α} {a b : ℕ} (hk : a+b ≤ s.card) (f : Finset α → ℝ) :
    splitMean s a b (fun A _ ↦ f A) = sliceMean s a f := by
  apply sm_congr
  intro A hA
  exact sm_const (by rw [card_rest hA]; omega) _

theorem split_snd {s : Finset α} {a b : ℕ} (hk : a+b ≤ s.card) (f : Finset α → ℝ) :
    splitMean s a b (fun _ B ↦ f B) = sliceMean s b f := by
  rw [split_swap, split_fst (by omega : b+a ≤ s.card)]

omit [DecidableEq α] in
theorem sm_event (s : Finset α) (k : ℕ) (E : Finset α → Prop) :
    sliceMean s k (fun A ↦ if E A then 1 else 0) = sliceProbability s k E := by
  unfold sliceProbability sliceMean mean
  rw [← Finset.sum_filter]
  simp

omit [DecidableEq α] in
theorem prob_mono {s : Finset α} {k : ℕ} {E F : Finset α → Prop}
    (h : ∀ A ∈ s.powersetCard k, E A → F A) :
    sliceProbability s k E ≤ sliceProbability s k F := by
  rw [← sm_event, ← sm_event]
  apply sm_mono
  intro A hA
  by_cases he : E A
  · simp [he,h A hA he]
  · simp [he]; split <;> norm_num

omit [DecidableEq α] in
theorem prob_union (s : Finset α) (k : ℕ) (d : Finset ι) (E : ι → Finset α → Prop) :
    sliceProbability s k (fun A ↦ ∃ i ∈ d, E i A) ≤ ∑ i ∈ d, sliceProbability s k (E i) := by
  simp_rw [← sm_event]
  rw [← sm_sum]
  apply sm_mono
  intro A _
  split
  · rename_i he
    obtain ⟨i,hi,hei⟩ := he
    simpa [hei] using (Finset.single_le_sum (f := fun j ↦ if E j A then (1:ℝ) else 0)
      (fun _ _ ↦ by split <;> norm_num) hi)
  · exact Finset.sum_nonneg (fun _ _ ↦ by split <;> norm_num)

theorem weight_tail {s : Finset α} {k : ℕ} (hk : k ≤ s.card) (w : α → ℝ)
    {b : ℝ} (hb : 0 < b) (hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ b) (t : ℝ) :
    sliceProbability s k (fun A ↦ t ≤ ∑ x ∈ A, w x) ≤
      Real.exp (((Real.exp 1-1) * (((k:ℝ)/s.card)*∑ x ∈ s, w x) - t)/b) := by
  let c := Real.exp (t/b)
  have hc : 0 < c := Real.exp_pos _
  have hm := sm_weight_exp hk w hb hw
  have h : c * sliceProbability s k (fun A ↦ t ≤ ∑ x ∈ A, w x) ≤
      sliceMean s k (fun A ↦ Real.exp ((∑ x ∈ A, w x)/b)) := by
    rw [← sm_event]
    calc
      _ = sliceMean s k (fun A ↦ c * (if t ≤ ∑ x ∈ A, w x then 1 else 0)) := by
        unfold sliceMean mean; rw [← Finset.mul_sum]; ring
      _ ≤ _ := by
        apply sm_mono
        intro A _
        split
        · rename_i h
          simpa [c] using Real.exp_le_exp.mpr (div_le_div_of_nonneg_right h hb.le)
        · simpa only [mul_zero] using Real.exp_nonneg ((∑ x ∈ A, w x)/b)
  apply le_of_le_of_eq ((le_div_iff₀ hc).mpr ((mul_comm _ c).le.trans (h.trans hm)))
  rw [← Real.exp_sub]
  congr 1
  ring

end
end Green39.Smooth

end SplitSlice



section SplitEvents

open scoped BigOperators Classical
open Green39.Concentration

namespace Green39.Smooth
noncomputable section
variable {α ι : Type*} [DecidableEq α]

omit [DecidableEq α] in
theorem sm_add (s : Finset α) (k : ℕ) (f g : Finset α → ℝ) :
    sliceMean s k (fun A ↦ f A + g A) = sliceMean s k f + sliceMean s k g := by
  unfold sliceMean mean
  rw [Finset.sum_add_distrib, add_div]

omit [DecidableEq α] in
theorem prob_or (s : Finset α) (k : ℕ) (E F : Finset α → Prop) :
    sliceProbability s k (fun A ↦ E A ∨ F A) ≤ sliceProbability s k E + sliceProbability s k F := by
  simp_rw [← sm_event]
  rw [← sm_add]
  apply sm_mono
  intro A _
  by_cases he : E A <;> by_cases hf : F A <;> simp [he,hf]

omit [DecidableEq α] in
theorem prob_one {s : Finset α} {k : ℕ} (hk : k ≤ s.card) (E : Finset α → Prop) :
    sliceProbability s k E ≤ 1 := by
  rw [← sm_event]
  calc
    _ ≤ sliceMean s k (fun _ ↦ 1) := by
      apply sm_mono
      intro A _
      split <;> norm_num
    _ = _ := sm_const hk 1


def splitProb (s : Finset α) (a b : ℕ) (E : Finset α → Finset α → Prop) :=
  splitMean s a b (fun A B ↦ if E A B then 1 else 0)

theorem split_union (s : Finset α) (a b : ℕ) (I : Finset ι) (E : ι → Finset α → Finset α → Prop) :
    splitProb s a b (fun A B ↦ ∃ i ∈ I, E i A B) ≤ ∑ i ∈ I, splitProb s a b (E i) := by
  unfold splitProb splitMean
  rw [← sm_sum]
  apply sm_mono
  intro A _
  simpa only [sm_event] using prob_union (s \ A) b I (fun i ↦ E i A)

theorem split_bad_le {s : Finset α} {a b : ℕ} (hk : a+b ≤ s.card)
    (EA EB : Finset α → Prop) (E : Finset α → Finset α → Prop) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ A ∈ s.powersetCard a, ¬EA A → sliceProbability (s \ A) b (E A) ≤ q) :
    splitProb s a b (fun A B ↦ EB B ∨ E A B) ≤
      sliceProbability s b EB + sliceProbability s a EA + q := by
  let u (A : Finset α) := sliceProbability (s \ A) b EB
  let v (A : Finset α) := sliceProbability (s \ A) b (E A)
  have hu : sliceMean s a u = sliceProbability s b EB := by
    simpa only [splitMean, sm_event, u] using split_snd hk (fun B ↦ if EB B then (1:ℝ) else 0)
  have hv : sliceMean s a v ≤ sliceProbability s a EA + q := by
    calc
      _ ≤ sliceMean s a (fun A ↦ (if EA A then 1 else 0) + q) := by
        apply sm_mono
        intro A hA
        by_cases he : EA A
        · rw [if_pos he]
          have hc : b ≤ (s \ A).card := by
            rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hA).1,
              (Finset.mem_powersetCard.mp hA).2]; omega
          exact (prob_one hc _).trans (by linarith)
        · simpa [he] using h A hA he
      _ = _ := by rw [sm_add, sm_event, sm_const (by omega : a ≤ s.card)]
  calc
    _ ≤ sliceMean s a (fun A ↦ u A + v A) := by
      apply sm_mono
      intro A _
      rw [sm_event]
      exact prob_or _ _ _ _
    _ ≤ _ := by rw [sm_add, hu]; linarith

end
end Green39.Smooth

end SplitEvents



section SmoothLaw

open scoped BigOperators Classical
open Green39.Concentration

namespace Green39.Smooth
noncomputable section
variable {G ι : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]


def excess (μ : G → ℝ) (A : Finset G) (c : ℝ) (v z : G) :=
  max (conv (fun x ↦ μ (-x)) A (z-v) - c) 0

def l1Tail (n : ℕ) (u : ℝ) := Real.exp (-u^2 / (2*(n:ℝ)*2^2))

theorem l1_tail (μ : G → ℝ) (hn : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    {a : ℕ} (ha : a ≤ Fintype.card G) {m D u : ℝ} (hb : ∀ x, μ x ≤ m)
    (hu : 0 ≤ u) (hD : Real.sqrt ((Fintype.card G : ℝ)*a*m) + u ≤ D) :
    sliceProbability Finset.univ a (fun A ↦ D < l1 μ a A) ≤ l1Tail a u := by
  have hE := sm_l1 μ hn hm ha
  have hcap := law_sum_sq_le_cap μ hn hm hb
  have hupper := hE.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcap
    (by positivity : 0 ≤ (Fintype.card G : ℝ)*a)))
  apply (prob_mono (s := Finset.univ) (F := fun A ↦ u ≤ l1 μ a A - sliceMean Finset.univ a (l1 μ a))
    (E := fun A ↦ D < l1 μ a A) (fun A _ h ↦ by linarith)).trans
  exact zz05 (by simpa using ha) (l1_exchange μ hn hm _ a) (by norm_num) hu

theorem conv_max_tail (μ : G → ℝ) (hn : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    {a : ℕ} (ha : a ≤ Fintype.card G) {m : ℝ} (hm0 : 0 < m) (hb : ∀ x, μ x ≤ m) (t : ℝ) :
    sliceProbability Finset.univ a (fun A ↦ ∃ z, t < conv μ A z) ≤
      (Fintype.card G : ℝ)*Real.exp (((Real.exp 1-1)*(a/(Fintype.card G:ℝ))-t)/m) := by
  let E (z : G) (A : Finset G) := t < conv μ A z
  have hz (z : G) : sliceProbability Finset.univ a (E z) ≤
      Real.exp (((Real.exp 1-1)*(a/(Fintype.card G:ℝ))-t)/m) := by
    have h := weight_tail (s := Finset.univ) (by simpa using ha) (fun x ↦ μ (z-x)) hm0
      (fun x _ ↦ ⟨hn _, hb _⟩) t
    have he : ∑ x, μ (z-x) = 1 := ((Equiv.subLeft z).sum_comp μ).trans hm
    apply (prob_mono (F := fun A ↦ t ≤ conv μ A z) (fun _ _ ha ↦ le_of_lt ha)).trans
    simpa only [conv, he, Finset.card_univ, mul_one] using h
  calc
    _ ≤ ∑ z, sliceProbability Finset.univ a (E z) := by
      simpa only [Finset.mem_univ, true_and] using prob_union Finset.univ a Finset.univ E
    _ ≤ _ := (Finset.sum_le_sum (fun z _ ↦ hz z)).trans_eq (by simp [nsmul_eq_mul])

theorem excess_tail (μ : G → ℝ) {a b : ℕ} (hab : a+b ≤ Fintype.card G)
    {A : Finset G} (hA : A.card = a) {c t D T : ℝ} (ht : 0 < t)
    (hc : (a:ℝ)/Fintype.card G ≤ c)
    (hD : l1 (fun x ↦ μ (-x)) a A ≤ D)
    (hcap : ∀ z, conv (fun x ↦ μ (-x)) A z ≤ t) :
    sliceProbability (Finset.univ \ A) b (fun B ↦ ∃ v, T < ∑ z ∈ B, excess μ A c v z) ≤
      (Fintype.card G:ℝ)*Real.exp (((Real.exp 1-1)*
        ((b:ℝ)/(Fintype.card G-a : ℕ)*D)-T)/t) := by
  let S := Finset.univ \ A
  have hN : S.card = Fintype.card G-a := by
    simp [S, Finset.card_sdiff_of_subset (Finset.subset_univ A), hA]
  have hb : b ≤ S.card := by rw [hN]; omega
  have hc0 : 0 ≤ c := (by positivity : 0 ≤ (a:ℝ)/Fintype.card G).trans hc
  have he0 (v z : G) : 0 ≤ excess μ A c v z := le_max_right _ _
  have het (v z : G) : excess μ A c v z ≤ t := max_le (by linarith [hcap (z-v)]) ht.le
  have hmass (v : G) : ∑ z ∈ S, excess μ A c v z ≤ D := by
    calc
      _ ≤ ∑ z, excess μ A c v z := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun z _ _ ↦ he0 _ z)
      _ ≤ ∑ z, |conv (fun x ↦ μ (-x)) A (z-v) - (a:ℝ)/Fintype.card G| := by
        apply Finset.sum_le_sum
        intro z _
        apply max_le _ (abs_nonneg _)
        exact (sub_le_sub_left hc _).trans (le_abs_self _)
      _ = l1 (fun x ↦ μ (-x)) a A := (Equiv.subRight v).sum_comp
        (fun z ↦ |conv (fun x ↦ μ (-x)) A z - (a:ℝ)/Fintype.card G|)
      _ ≤ _ := hD
  let E (v : G) (B : Finset G) := T < ∑ z ∈ B, excess μ A c v z
  have he (v : G) : sliceProbability S b (E v) ≤ Real.exp (((Real.exp 1-1)*
        ((b:ℝ)/(Fintype.card G-a : ℕ)*D)-T)/t) := by
    apply (prob_mono (F := fun B ↦ T ≤ ∑ z ∈ B, excess μ A c v z)
      (fun _ _ h ↦ le_of_lt h)).trans
    apply (weight_tail hb _ ht (fun z _ ↦ ⟨he0 v z, het v z⟩) T).trans
    rw [hN, Real.exp_le_exp]
    gcongr
    · exact sub_nonneg.mpr (Real.one_le_exp (by norm_num))
    · exact hmass v
  calc
    _ ≤ ∑ v, sliceProbability S b (E v) := by
      simpa only [Finset.mem_univ, true_and] using prob_union S b Finset.univ E
    _ ≤ _ := (Finset.sum_le_sum (fun v _ ↦ he v)).trans_eq (by simp [nsmul_eq_mul])



theorem equation_four (I : Finset ι) (μ : ι → G → ℝ) {m : ℝ} (hm : 0 < m)
    (hn : ∀ i ∈ I, ∀ x, 0 ≤ μ i x) (hmass : ∀ i ∈ I, ∑ x, μ i x = 1)
    (hcap : ∀ i ∈ I, ∀ x, μ i x ≤ m)
    {a b : ℕ} (hab : a+b ≤ Fintype.card G) {c t D T u v : ℝ}
    (hc : (a:ℝ)/Fintype.card G ≤ c) (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (haD : Real.sqrt ((Fintype.card G:ℝ)*a*m) + u ≤ D)
    (hbD : Real.sqrt ((Fintype.card G:ℝ)*b*m) + v ≤ D) :
    splitProb Finset.univ a b (fun A B ↦ ∃ i ∈ I,
      D < l1 (μ i) b B ∨ ∃ shift, T < ∑ z ∈ B, excess (μ i) A c shift z) ≤
      (I.card:ℝ) * (l1Tail b v + l1Tail a u +
        (Fintype.card G:ℝ) * Real.exp (((Real.exp 1-1)*(a/(Fintype.card G:ℝ))-t)/m) +
        (Fintype.card G:ℝ) * Real.exp (((Real.exp 1-1)*((b:ℝ)/(Fintype.card G-a:ℕ)*D)-T)/t)) := by
  apply (split_union _ _ _ I _).trans
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i hi
  let ν (x : G) := μ i (-x)
  have hν : ∑ x, ν x = 1 := (Equiv.sum_comp (Equiv.neg G) (μ i)).trans (hmass i hi)
  have hνn (x : G) : 0 ≤ ν x := hn i hi _
  have hνb (x : G) : ν x ≤ m := hcap i hi _
  let EA (A : Finset G) := D < l1 ν a A ∨ ∃ z, t < conv ν A z
  have hA := prob_or Finset.univ a (fun A ↦ D < l1 ν a A) (fun A ↦ ∃ z, t < conv ν A z)
  have hA' := hA.trans (add_le_add (l1_tail ν hνn hν (by omega) hνb hu haD)
    (conv_max_tail ν hνn hν (by omega) hm hνb t))
  have hB := l1_tail (μ i) (hn i hi) (hmass i hi) (by omega) (hcap i hi) hv hbD
  apply (split_bad_le (by simpa using hab) EA (fun B ↦ D < l1 (μ i) b B)
    (fun A B ↦ ∃ shift, T < ∑ z ∈ B, excess (μ i) A c shift z)
    (q := (Fintype.card G:ℝ)*Real.exp (((Real.exp 1-1)*((b:ℝ)/(Fintype.card G-a:ℕ)*D)-T)/t))
    (by positivity) ?_).trans
  · dsimp only [EA]
    linarith only [hA', hB]
  · intro A hA he
    change ¬(_ ∨ _) at he
    obtain ⟨h₁,h₂⟩ := not_or.mp he
    exact excess_tail _ hab (Finset.mem_powersetCard.mp hA).2 ht hc (le_of_not_gt h₁)
      (fun z ↦ le_of_not_gt (fun hz ↦ h₂ ⟨z,hz⟩))

end
end Green39.Smooth

end SmoothLaw



section PaperConstants

open scoped BigOperators Classical
open Green39.Concentration

namespace Green39.Smooth
noncomputable section

theorem numeric_l1 {p k n : ℝ} (hk : 0 < k) (hn : 0 ≤ n)
    (hp' : p ≤ 2*k^2) (hn' : n ≤ k) :
    Real.sqrt (p*n*(2/(10^24*k))) + k/200000000 ≤ k/100000000 := by
  have h : p*n ≤ (2*k^2)*k := mul_le_mul hp' hn' hn (by positivity)
  have hs : Real.sqrt (p*n*(2/(10^24*k))) ≤ k/200000000 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg k, mul_pos (sq_pos_of_pos hk) hk]
  linarith

theorem numeric_tail {k : ℝ} {n : ℕ} (hk : 0 < k) (hn : 0 < n) (hn' : (n:ℝ) ≤ k) :
    l1Tail n (k/200000000) ≤ Real.exp (-k/320000000000000000) := by
  unfold l1Tail
  rw [Real.exp_le_exp, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left hn' hk.le]



theorem paper_equation_four {G ι : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (I : Finset ι) (μ : ι → G → ℝ) {k a b : ℕ}
    (hk : 2 ≤ k) (hab : a+b=k) (ha : 0 < a) (hb : 0 < b) (hhalf : 2*a ≤ k)
    (hlo : k^2 ≤ Fintype.card G) (hhi : Fintype.card G ≤ 2*k^2)
    (hn : ∀ i ∈ I, ∀ x, 0 ≤ μ i x) (hm : ∀ i ∈ I, ∑ x, μ i x = 1)
    (hc : ∀ i ∈ I, ∀ x, μ i x ≤ 2/(10^24*(k:ℝ))) :
    splitProb Finset.univ a b (fun A B ↦ ∃ i ∈ I,
      (k:ℝ)/100000000 < l1 (μ i) b B ∨ ∃ v, (1:ℝ)/1000 <
        ∑ z ∈ B, excess (μ i) A ((51:ℝ)/(100*k)) v z) ≤
      (I.card:ℝ)*(2*Real.exp (-(k:ℝ)/320000000000000000) +
        (Fintype.card G:ℝ)*Real.exp (10^24 - (10^24/2)*Real.sqrt k) +
        (Fintype.card G:ℝ)*Real.exp (-(9:ℝ)/10000*Real.sqrt k)) := by
  let p := Fintype.card G
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have ha' : (a:ℝ) ≤ k := by exact_mod_cast (show a ≤ k by omega)
  have hb' : (b:ℝ) ≤ k := by exact_mod_cast (show b ≤ k by omega)
  have hhalf' : 2*(a:ℝ) ≤ k := by exact_mod_cast hhalf
  have hlo' : (k:ℝ)^2 ≤ p := by exact_mod_cast hlo
  have hhi' : (p:ℝ) ≤ 2*(k:ℝ)^2 := by exact_mod_cast hhi
  have hp0 : 0 < (p:ℝ) := by nlinarith
  have hkp : a+b ≤ Fintype.card G := by rw [hab]; exact (Nat.le_self_pow (by decide) k).trans hlo
  have hs := Real.sq_sqrt hk0.le
  have hs0 := Real.sqrt_pos.mpr hk0
  have hc' : (a:ℝ)/p ≤ 51/(100*k) := by
    rw [div_le_div_iff₀ hp0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hhalf' hk0.le]
  have hE := equation_four I μ (m := 2/(10^24*(k:ℝ))) (by positivity) hn hm hc hkp
    (t := (Real.sqrt k)⁻¹) (T := 1/1000) hc' (inv_pos.mpr hs0)
    (by positivity : 0 ≤ (k:ℝ)/200000000) (by positivity : 0 ≤ (k:ℝ)/200000000)
    (numeric_l1 hk0 (Nat.cast_nonneg a) hhi' ha')
    (numeric_l1 hk0 (Nat.cast_nonneg b) hhi' hb')
  apply hE.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hden : a ≤ p := by change a ≤ Fintype.card G; omega
  have hden' : (0:ℝ) < p-a := by nlinarith
  have hexp : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
  have he0 : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  have hmean : ((a:ℝ)/p)*k ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one₀ hp0]
    nlinarith [mul_le_mul_of_nonneg_right ha' hk0.le]
  have hcoord : ((Real.exp 1-1)*((a:ℝ)/p) - (Real.sqrt k)⁻¹)/(2/(10^24*k)) ≤
      10^24 - (10^24/2)*Real.sqrt k := by
    have hprod := mul_le_mul hexp hmean (by positivity : 0 ≤ ((a:ℝ)/p)*k) (by norm_num : (0:ℝ) ≤ 2)
    have hroot : (Real.sqrt k)⁻¹ * k = Real.sqrt k := by
      field_simp
      nlinarith only [hs]
    rw [div_div_eq_mul_div, div_le_iff₀ (by norm_num)]
    nlinarith [hroot]
  have hmean' : (b:ℝ)/(p-a)*((k:ℝ)/100000000) ≤ 2/100000000 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden']
    nlinarith [mul_le_mul_of_nonneg_right hb' hk0.le]
  have hexc : ((Real.exp 1-1)*((b:ℝ)/(p-a : ℕ)*((k:ℝ)/100000000))-1/1000)/(Real.sqrt k)⁻¹ ≤
      -(9:ℝ)/10000*Real.sqrt k := by
    rw [Nat.cast_sub hden, div_inv_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hs0.le
    have hprod := mul_le_mul hexp hmean' (by positivity : 0 ≤ (b:ℝ)/(p-a)*((k:ℝ)/100000000))
      (by norm_num : (0:ℝ) ≤ 2)
    linarith
  have h1 := numeric_tail hk0 ha ha'
  have h2 := numeric_tail hk0 hb hb'
  have h3 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcoord) (Nat.cast_nonneg p (α := ℝ))
  have h4 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexc) (Nat.cast_nonneg p (α := ℝ))
  change _ ≤ 2*_ + (p:ℝ)*_ + (p:ℝ)*_
  dsimp only [p] at *
  linarith only [h1,h2,h3,h4]

end
end Green39.Smooth

end PaperConstants



section AssemblySmooth



open Finset Real Filter Topology
open scoped Pointwise Classical
namespace Green39.Assembly
noncomputable section
open Split OnePercent.Fourier
variable {p : ℕ} [NeZero p]




theorem power_margin {a b : ℝ} (h : a < b) (M : ℝ) :
    ∀ᶠ y : ℝ in atTop, M*y^a ≤ y^b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h)).eventually_ge_atTop M,
    eventually_gt_atTop (0:ℝ)] with y hM hy
  calc
    _ ≤ y^(b-a)*y^a := mul_le_mul_of_nonneg_right hM (rpow_nonneg hy.le _)
    _ = _ := by rw [←rpow_add hy]; congr 1; ring


end
end Green39.Assembly

end AssemblySmooth



section AssemblyRates



open Filter Topology Real
namespace Green39.Assembly
noncomputable section

abbrev Prime := {p : ℕ // p.Prime}

theorem prime_cofinal : Tendsto (fun p : Prime => p.val) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨n,hn,hp⟩ := Nat.exists_infinite_primes b
  exact (eventually_ge_atTop (⟨n,hp⟩ : Prime)).mono fun _ h => hn.trans h

theorem prime_root : Tendsto (fun p : Prime => p.val.sqrt) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  exact (prime_cofinal.eventually_ge_atTop (b*b)).mono fun _ h => Nat.le_sqrt.mpr h

theorem prime_root_real : Tendsto (fun p : Prime => (p.val.sqrt:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp prime_root

theorem exp_decay (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun p : Prime => exp (-c * (p.val.sqrt:ℝ) ^ a)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_atTop ha).comp prime_root_real
  have hn := tendsto_neg_atTop_atBot.comp (h.const_mul_atTop hc)
  simpa only [Function.comp_def,neg_mul] using tendsto_exp_atBot.comp hn

theorem balance_decay : Tendsto (fun p : Prime => 4*(p.val.sqrt:ℝ)^2 * exp (-(p.val.sqrt:ℝ)/200000000)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℝ) (1/200000000) (by norm_num)).comp prime_root_real
  have h' := h.const_mul (4:ℝ)
  simp only [mul_zero,Function.comp_apply,rpow_two] at h'
  apply h'.congr
  intro p
  rw [mul_assoc]
  congr 2
  ring_nf

end
end Green39.Assembly

end AssemblyRates



