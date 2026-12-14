import Mathlib

namespace RadMass
open MeasureTheory Set

theorem sqInt {a b : ℝ} (h : a ≤ b) :
    (∫ t in Ioo a b, t^2) = (b^3-a^3)/3 := by
  rw [setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume)), ← intervalIntegral.integral_of_le h,
    integral_pow]
  norm_num

theorem sqOk (a b : ℝ) : IntegrableOn (fun t : ℝ => t^2) (Ioo a b) :=
  (show Continuous (fun t : ℝ => t^2) by fun_prop).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem ok {a b M : ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (hu : ∀ t ∈ Ioo a b, 0 ≤ f t ∧ f t ≤ M) (n : ℕ) :
    IntegrableOn (fun t => t^2 * f t^n) (Ioo a b) := by
  refine Integrable.mono' ((sqOk a b).mul_const (M^n)) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  obtain ⟨hl,hh⟩ := hu t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hh _) (sq_nonneg _)

theorem splitInt {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntegrableOn f (Ioo a c)) :
    (∫ t in Ioo a c, f t) = (∫ t in Ioo a b, f t)+(∫ t in Ioo b c, f t) := by
  have hh : IntegrableOn f (Ioc a c) := by
    unfold IntegrableOn at *
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  simp only [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc (hh.mono_set (Ioc_subset_Ioc_right hbc))
      (hh.mono_set (Ioc_subset_Ioc_left hab))]

theorem low {a b d : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : IntegrableOn (fun t => t^2*f t) (Ioo a b)) (hd : ∀ t ∈ Ioo a b, d ≤ f t) :
    (b^3-a^3)*d ≤ 3*(∫ t in Ioo a b, t^2*f t) := by
  have h := setIntegral_mono_on ((sqOk a b).mul_const d) hf measurableSet_Ioo
    (fun t ht => mul_le_mul_of_nonneg_left (hd t ht) (sq_nonneg t))
  rw [integral_mul_const, sqInt hab] at h
  linarith

theorem root {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.rpow x (1/4 : ℝ) ∧ (Real.rpow x (1/4 : ℝ))^4 = x := by
  refine ⟨Real.rpow_nonneg hx _, ?_⟩
  simpa [one_div] using Real.rpow_inv_natCast_pow hx (by decide : (4:ℕ) ≠ 0)

theorem fourth_le {x y : ℝ} (hy : 0 ≤ y) (h : x^4 ≤ y^4) : x ≤ y := by
  by_contra! h'
  exact h.not_gt (pow_lt_pow_left₀ h' hy (by decide))

theorem jensen {x : ℝ → ℝ} {m : ℝ} (hx : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ x t)
    (hi : IntegrableOn (fun t => t^2*x t) (Ioo 0 1))
    (hf : IntegrableOn (fun t => t^2*x t^5) (Ioo 0 1))
    (hm : 0 < m) (he : 3*(∫ t in Ioo (0:ℝ) 1, t^2*x t) = m)
    (hg : 3*(∫ t in Ioo (0:ℝ) 1, t^2*x t^5) = 35*m) : m^4 ≤ 35 := by
  have hh : IntegrableOn (fun t => (t^2*x t^5) + (4*m^5)*t^2) (Ioo 0 1) :=
    hf.add ((sqOk 0 1).const_mul _)
  have h := setIntegral_mono_on (hi.const_mul (5*m^4)) hh measurableSet_Ioo (by
    intro t ht
    have hu := hx t ht
    have hp : 0 ≤ t^2*(x t-m)^2*(x t^3+2*x t^2*m+3*x t*m^2+4*m^3) := by positivity
    linarith only [hp])
  rw [integral_const_mul, integral_add hf ((sqOk 0 1).const_mul _), integral_const_mul,
    sqInt (by norm_num : (0:ℝ) ≤ 1)] at h
  apply le_of_mul_le_mul_left _ hm
  linarith only [h,hg,congrArg (fun z : ℝ => m^4*z) he]

theorem layer {x : ℝ → ℝ} {a L M : ℝ} (hL : 0 ≤ L)
    (hx : AntitoneOn x (Ioo 0 1)) (h : ∀ t ∈ Ioo (0:ℝ) 1, L ≤ x t)
    (hf : IntegrableOn (fun t => t^2*x t^5) (Ioo 0 1))
    (hg : 3*(∫ t in Ioo (0:ℝ) 1, t^2*x t^5) ≤ M) (ha : a ∈ Ioo (0:ℝ) 1) :
    a^3*x a^5 + (1-a^3)*L^5 ≤ M := by
  have h₁ : Ioo (0:ℝ) a ⊆ Ioo 0 1 := Ioo_subset_Ioo_right ha.2.le
  have h₂ : Ioo a 1 ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo_left ha.1.le
  have hA := low (f := fun t => x t^5) (d := x a^5) ha.1.le (hf.mono_set h₁)
    (fun t ht => pow_le_pow_left₀ (hL.trans (h a ha)) (hx (h₁ ht) ha ht.2.le) 5)
  have hB := low (f := fun t => x t^5) (d := L^5) ha.2.le (hf.mono_set h₂)
    (fun t ht => pow_le_pow_left₀ hL (h t (h₂ ht)) 5)
  rw [splitInt ha.1.le ha.2.le hf] at hg
  linarith


theorem avg {f : ℝ → ℝ} {a b d D : ℝ}
    (hi : IntegrableOn (fun s => s^2*f s) (Ioo a b))
    (hf : IntegrableOn (fun s => s^2*f s^5) (Ioo a b))
    (hh : 0 < ∫ s in Ioo a b, s^2*f s)
    (h : ∀ t ∈ Ioo a b, 0 ≤ f t ∧ d ≤ f t^4 ∧ f t^4 ≤ D) :
    d ≤ (∫ s in Ioo a b, s^2*f s^5)/(∫ s in Ioo a b, s^2*f s) ∧
    (∫ s in Ioo a b, s^2*f s^5)/(∫ s in Ioo a b, s^2*f s) ≤ D := by
  rw [le_div_iff₀ hh, div_le_iff₀ hh, ← integral_const_mul, ← integral_const_mul]
  constructor
  · apply setIntegral_mono_on (hi.const_mul d) hf measurableSet_Ioo
    intro t ht
    obtain ⟨hl,hd,_⟩ := h t ht
    linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ t^2*f t by positivity)]
  · apply setIntegral_mono_on hf (hi.const_mul D) measurableSet_Ioo
    intro t ht
    obtain ⟨hl,_,hD⟩ := h t ht
    linarith only [mul_le_mul_of_nonneg_right hD (show 0 ≤ t^2*f t by positivity)]

theorem scale {r R m : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hm : 0 ≤ m)
    (h : (4*Real.pi/3)*R^3*m ≤ 132/25) :
    m ≤ 3*(132/25)/(4*Real.pi*r^3) := by
  apply (le_div_iff₀ (by positivity)).mpr
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrR 3)
    (show 0 ≤ 4*Real.pi*m by positivity)
  linarith only [h,hp]

theorem outer {b L m : ℝ} {y : ℝ → ℝ} (hb : 1 < b) (hL : 0 < L)
    (hi : IntegrableOn (fun t => t^2*y t) (Ioo 0 b))
    (hu : ∀ t ∈ Ioo 0 b, L ≤ y t)
    (ha : AntitoneOn y (Ioo 0 b))
    (he : 3*(∫ t in Ioo (0:ℝ) b, t^2*y t) = m) :
    0 < (∫ t in Ioo (1:ℝ) b, t^2*y t) ∧
    (∀ s ∈ Ioo 1 b, y s ≤ m) ∧
    (∀ d, (∀ t ∈ Ioo (0:ℝ) 1, d ≤ y t) → b^3 ≤ 1+(m-d)/L) := by
  have i : Ioo (0:ℝ) 1 ⊆ Ioo 0 b := Ioo_subset_Ioo_right hb.le
  have j : Ioo (1:ℝ) b ⊆ Ioo 0 b := Ioo_subset_Ioo_left zero_le_one
  have h := low (d := L) hb.le (hi.mono_set j) (fun s hs => hu s (j hs))
  have hs : 0 < (∫ t in Ioo (1:ℝ) b, t^2*y t) := by
    have e := pow_lt_pow_left₀ hb zero_le_one (by decide : (3:ℕ) ≠ 0)
    linarith only [h, mul_pos (sub_pos.mpr e) hL]
  rw [splitInt zero_le_one hb.le hi] at he
  refine ⟨hs, ?_, ?_⟩
  · intro s hs'
    have r := low (d := y s) zero_le_one (hi.mono_set i)
      (fun t ht => ha (i ht) (j hs') (ht.2.trans hs'.1).le)
    linarith
  · intro d hd
    have r := low zero_le_one (hi.mono_set i) hd
    rw [← sub_le_iff_le_add', le_div_iff₀ hL]
    linarith
end RadMass

open RadMass MeasureTheory Set in
theorem Conjectures.Tfc.RadiusMassMomentEnvelope : (by
    classical
    exact
      ∀ (r₀ R b : ℝ) (x y : ℝ → ℝ),
        let I := Set.Ioo (0 : ℝ) 1
        let ball := Set.Ioo (0 : ℝ) b
        let shell := Set.Ioo (1 : ℝ) b
        let L := Real.rpow 5 (1 / 4 : ℝ)
        let M := (391 / 200 : ℝ) ^ 2
        let μ := 3 * (∫ t in I, t ^ 2 * x t)
        let H := ∫ s in shell, s ^ 2 * y s
        let β := (∫ s in shell, s ^ 2 * y s ^ 5) / H
        let Y₀ := Real.rpow β (1 / 4 : ℝ)
        0 < R → 0 ≤ r₀ → r₀ ≤ R → 1 < b → b * R ≤ (917 / 1000 : ℝ) →
        Measurable x → Measurable y → AntitoneOn x I → AntitoneOn y ball →
        (∀ t ∈ I, L ≤ x t ∧ x t ≤ M) → (∀ t ∈ ball, L ≤ y t ∧ y t ≤ M) →
        3 * (∫ s in ball, s ^ 2 * y s) = μ →
        3 * (∫ t in I, t ^ 2 * x t ^ 5) = 35 * μ →
        3 * (∫ s in ball, s ^ 2 * y s ^ 5) = 35 * μ →
        (4 * Real.pi / 3) * R ^ 3 * μ ≤ (132 / 25 : ℝ) →
        0 < H ∧ μ ≤ Real.rpow 35 (1 / 4 : ℝ) ∧
        (0 < r₀ → μ ≤ 3 * (132 / 25 : ℝ) / (4 * Real.pi * r₀ ^ 3)) ∧
        5 ≤ β ∧ β ≤ 35 ∧ β ≤ μ ^ 4 ∧
        b ^ 3 ≤ 1 + (μ - Y₀) / L ∧
        (∀ s ∈ shell, y s ≤ Real.rpow 35 (1 / 4 : ℝ)) ∧
        (∀ t ∈ I, Y₀ ≤ y t ∧
          t ^ 3 * x t ^ 5 + (1 - t ^ 3) * L ^ 5 ≤ 35 * μ ∧
          t ^ 3 * y t ^ 5 + (1 - t ^ 3) * Y₀ ^ 5 ≤ 35 * μ)) := by
  intro r₀ R b x y I ball shell L M μ H β Y₀ _ _ hr hb _ hx hy ax ay bx byy my fx fy mass
  have hL : 0 < L := Real.rpow_pos_of_pos (by norm_num) _
  have hL4 : L^4 = 5 := (root (by norm_num : (0:ℝ) ≤ 5)).2
  have ux : ∀ t ∈ I, 0 ≤ x t ∧ x t ≤ M :=
    fun t ht => ⟨hL.le.trans (bx t ht).1, (bx t ht).2⟩
  have uy : ∀ t ∈ ball, 0 ≤ y t ∧ y t ≤ M :=
    fun t ht => ⟨hL.le.trans (byy t ht).1, (byy t ht).2⟩
  have xi : IntegrableOn (fun t => t^2*x t) I := by simpa only [pow_one] using ok hx ux 1
  have yi : IntegrableOn (fun t => t^2*y t) ball := by simpa only [pow_one] using ok hy uy 1
  have xf := ok hx ux 5
  have yf := ok hy uy 5
  have i : I ⊆ ball := Ioo_subset_Ioo_right hb.le
  have j : shell ⊆ ball := Ioo_subset_Ioo_left zero_le_one
  have hm : 0 < μ := by
    have h := low (d := L) zero_le_one xi (fun t ht => (bx t ht).1)
    dsimp only [μ]
    linarith only [h,hL]
  have hm4 : μ^4 ≤ 35 := jensen (fun t ht => (ux t ht).1) xi xf hm rfl fx
  have hm35 : μ ≤ Real.rpow 35 (1/4 : ℝ) :=
    fourth_le (root (by norm_num : (0:ℝ) ≤ 35)).1
      (hm4.trans (root (by norm_num : (0:ℝ) ≤ 35)).2.ge)
  obtain ⟨hh,hs,hb3⟩ := outer hb hL yi (fun t ht => (byy t ht).1) ay my
  have five (s : ℝ) (h : s ∈ shell) : 5 ≤ y s^4 :=
    hL4.ge.trans (pow_le_pow_left₀ hL.le (byy s (j h)).1 _)
  have he : 5 ≤ β ∧ β ≤ μ^4 := avg (yi.mono_set j) (yf.mono_set j) hh
    (fun s h => ⟨(uy s (j h)).1, five s h, pow_le_pow_left₀ (uy s (j h)).1 (hs s h) _⟩)
  have hβ : 0 ≤ β := le_trans (by norm_num) he.1
  have hcore (t : ℝ) (ht : t ∈ I) : Y₀ ≤ y t := by
    have ht' : 5 ≤ β ∧ β ≤ y t^4 := avg (yi.mono_set j) (yf.mono_set j) hh
      (fun s h => ⟨(uy s (j h)).1, five s h,
        pow_le_pow_left₀ (uy s (j h)).1 (ay (i ht) (j h) (ht.2.trans h.1).le) _⟩)
    exact fourth_le (uy t (i ht)).1 ((root hβ).2.le.trans ht'.2)
  refine ⟨hh,hm35,fun h => scale h hr hm.le mass,he.1,he.2.trans hm4,he.2,
    hb3 Y₀ hcore,fun s h => (hs s h).trans hm35,?_⟩
  intro t ht
  refine ⟨hcore t ht,layer hL.le ax (fun u hu => (bx u hu).1) xf fx.le ht,?_⟩
  apply layer (root hβ).1 (ay.mono i) hcore (yf.mono_set i) _ ht
  have hp : 0 ≤ ∫ s in shell, s^2*y s^5 :=
    setIntegral_nonneg measurableSet_Ioo (fun s h =>
      mul_nonneg (sq_nonneg _) (pow_nonneg (uy s (j h)).1 _))
  have hsplit := splitInt zero_le_one hb.le yf
  change 3*(∫ s in I, s^2*y s^5) ≤ 35*μ
  linarith only [hp,hsplit,fy]
