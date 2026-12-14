import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomEExpand
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomZeroCross
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomShiftedLower

/-!
All frequencies including zero are combined before discarding any signed
moduli. The two positive chart indicators then give a nonnegative integrand.
-/
noncomputable section

open Finset MeasureTheory ComplexConjugate
namespace Dwork.Tau.Mean.Geom

private def signedMods (C : ℝ) : Finset ℤ :=
  (Icc (-⌊200000*C⌋₊ : ℤ) ⌊200000*C⌋₊).erase 0

private theorem cross_eq_filter (r : ℕ) (C : ℝ) :
    crossMods r C = (signedMods C).filter (fun c => r.Coprime c.natAbs) := by
  ext c
  simp only [crossMods, signedMods, mem_filter, mem_erase]
  tauto

private def cell (C M : ℝ) (c : ℤ) (d r : ℕ) (φ : ℝ → ℂ) : JPoint → ℂ :=
  mixedFn β₀ β₀ φ (fun _ => (g M ((d : ℝ) / c) : ℂ))
    (c / C) (crossX r C c d) (crossY C c d)

private theorem cell_int (C M : ℝ) (c : ℤ) (d r : ℕ) (φ : ℝ → ℂ)
    (hφ : Continuous φ) {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) :
    Integrable (cell C M c d r φ) := by
  unfold cell
  apply mixed_integrable β₀_good β₀_good hφ.measurable measurable_const
  · exact ⟨max B ‖(g M ((d : ℝ) / c) : ℂ)‖, fun x =>
      ⟨(hb x).trans (le_max_left _ _), le_max_right _ _⟩⟩
  · unfold crossX Function.uncurry
    fun_prop
  · unfold crossY Function.uncurry
    fun_prop

private def term (C M : ℝ) (c : ℤ) (d r : ℕ) (s : Finset ℤ) (b : ℤ → ℂ)
    (w : JPoint) : ℂ :=
  b 0 * cell C M c d r (fun _ => 1) w + cell C M c d r (trig s b) w

private theorem term_int (C M : ℝ) (c : ℤ) (d r : ℕ) (s : Finset ℤ) (b : ℤ → ℂ) :
    Integrable (term C M c d r s b) := by
  have ho := cell_int C M c d r (fun _ => 1) continuous_const
    (B := 1) (by simp)
  have ht := cell_int C M c d r (trig s b) (trig_continuous s b) (trig_bound s b)
  exact (ho.const_mul _).add ht

private theorem term_eq (C M : ℝ) (c : ℤ) (d r : ℕ) (s : Finset ℤ) (b : ℤ → ℂ) :
    (∫ w, term C M c d r s b w) =
      b 0 * mixed β₀ β₀ (fun _ => 1) (fun _ => (g M ((d:ℝ) / c) : ℂ))
        (c/C) (crossX r C c d) (crossY C c d) +
      mixed β₀ β₀ (trig s b) (fun _ => (g M ((d:ℝ) / c) : ℂ))
        (c/C) (crossX r C c d) (crossY C c d) := by
  have ho := cell_int C M c d r (fun _ => 1) continuous_const
    (B := 1) (by simp)
  have ht := cell_int C M c d r (trig s b) (trig_continuous s b) (trig_bound s b)
  unfold term
  rw [integral_add (ho.const_mul _) ht, integral_const_mul,
    mixed_eq_integral ho, mixed_eq_integral ht]
  rfl

private theorem row_eq (C M : ℝ) (r : ℕ) (s : Finset ℤ) (b : ℤ → ℂ) :
    b 0 * mainCross r C M (fun _ => 1) + mainCross r C M (trig s b) =
      ∑ c ∈ signedMods C, if r.Coprime c.natAbs then
        ∑ d ∈ units c.natAbs, ((C / |(c:ℝ)| : ℝ) : ℂ) * ∫ w, term C M c d r s b w
        else 0 := by
  rw [← sum_filter, ← cross_eq_filter]
  simp only [mainCross, mul_sum, ← sum_add_distrib, term_eq]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  ring

private def combined (a : ℤ) (C M : ℝ) (H U : ℕ) (α : ℕ → ℕ → ℂ)
    (c : ℤ) (d : ℕ) (w : JPoint) : ℝ :=
  (∑ r ∈ (rows U).filter (fun r : ℕ => r.Coprime c.natAbs),
    term C M c d r (ns a U H) (cSum a U H α r) w).re

private theorem re_sum_int (R : Finset ℕ) (F : ℕ → JPoint → ℂ)
    (hi : ∀ r ∈ R, Integrable (F r)) :
    Integrable (fun w => (∑ r ∈ R, F r w).re) :=
  (integrable_finsetSum R hi).re

private theorem complex_real (f : JPoint → ℂ) (hf : Integrable f) :
    (∫ w, f w).re = ∫ w, (f w).re := by
  exact (integral_re (𝕜 := ℂ) (f := f) hf).symm

private theorem eval_re_sum (R : Finset ℕ) (F : ℕ → JPoint → ℂ)
    (hi : ∀ r ∈ R, Integrable (F r)) (x : ℝ) :
    (∑ r ∈ R, (x:ℂ) * ∫ w, F r w).re = x * ∫ w, (∑ r ∈ R, F r w).re := by
  rw [← mul_sum, ← integral_finsetSum R hi, Complex.re_ofReal_mul]
  rw [complex_real _ (integrable_finsetSum R hi)]

private theorem combined_int (a : ℤ) (C M : ℝ) (H U : ℕ) (α : ℕ → ℕ → ℂ)
    (c : ℤ) (d : ℕ) : Integrable (combined a C M H U α c d) := by
  unfold combined
  exact re_sum_int _ (fun r : ℕ => term C M c d r (ns a U H) (cSum a U H α r))
    (fun r _ => term_int C M c d r (ns a U H) (cSum a U H α r))

private theorem sum_rows_eq (a : ℤ) (C M : ℝ) (H U : ℕ) (α : ℕ → ℕ → ℂ) :
    (∑ r ∈ rows U, (cSum a U H α r 0 * mainCross r C M (fun _ => 1) +
      mainCross r C M (trig (ns a U H) (cSum a U H α r))).re) =
      ∑ c ∈ signedMods C, ∑ d ∈ units c.natAbs,
        C / |(c : ℝ)| * ∫ w, combined a C M H U α c d w := by
  rw [← Complex.re_sum]
  simp_rw [row_eq C M]
  rw [sum_comm, Complex.re_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_filter, sum_comm, Complex.re_sum]
  refine sum_congr rfl fun d _ => ?_
  unfold combined
  exact eval_re_sum _ (fun r : ℕ => term C M c d r (ns a U H) (cSum a U H α r))
    (fun r _ => term_int C M c d r (ns a U H) (cSum a U H α r)) _

private theorem term_val (C M : ℝ) (c : ℤ) (d r : ℕ) (s : Finset ℤ) (b : ℤ → ℂ)
    (w : JPoint) :
    term C M c d r s b w =
      (JFn β₀ β₀ (c/C) w * (g M ((d:ℝ)/c) : ℂ)) *
      (b 0 + trig s b (-((d*r).gcdA c.natAbs:ℝ)/(c:ℝ) +
       C * w.1.2 / ((c:ℝ)*w.1.1) / r)) := by
  have hx : crossX r C c d w.1.1 w.1.2 = -((d*r).gcdA c.natAbs:ℝ)/(c:ℝ) +
      C * w.1.2 / ((c:ℝ)*w.1.1) / r := by
    unfold crossX
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  simp only [term, cell, mixedFn, JFn, hx, Complex.conj_ofReal]
  ring

private theorem combined_eq {c : ℤ} {d U : ℕ} (a : ℤ) (C M : ℝ) (H : ℕ)
    (α : ℕ → ℕ → ℂ) (hc : 1 ≤ c.natAbs) (hd : d ∈ units c.natAbs)
    (hU : 1 ≤ U) (w : JPoint) :
    combined a C M H U α c d w =
      (JFn β₀ β₀ (c/C) w).re * g M ((d:ℝ)/c) *
      ‖shifted (if 0 < c then a else -a) c.natAbs d U H α
        (if 0 < c then C * w.1.2 / ((c:ℝ)*w.1.1) else -(C * w.1.2 / ((c:ℝ)*w.1.1)))‖ ^ 2 := by
  unfold combined
  simp_rw [term_val]
  rw [← mul_sum, shifted_eq a H hc hd hU α]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem combined_nonneg {c : ℤ} {d U : ℕ} (a : ℤ) (C M : ℝ) (H : ℕ)
    (α : ℕ → ℕ → ℂ) (hc : 1 ≤ c.natAbs) (hd : d ∈ units c.natAbs)
    (hU : 1 ≤ U) (w : JPoint) :
    0 ≤ combined a C M H U α c d w := by
  rw [combined_eq a C M H α hc hd hU]
  refine mul_nonneg (mul_nonneg ?_ (g_nonneg _ _)) (sq_nonneg _)
  unfold JFn β₀
  split_ifs <;> simp

private theorem units_sub {Q V c : ℕ} (hQV : 256*V ≤ Q)
    (hc : c ∈ Ioc (Q/2) Q) : Recip.units c 0 V ⊆ units c := by
  intro d hd
  obtain ⟨⟨_, hd⟩, hd'⟩ := Recip.mem_units.mp hd
  have := (mem_Ioc.mp hc).1
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), hd'⟩

private theorem mods_sub (Q : ℕ) :
    (Ioc (Q/2) Q).image (fun c : ℕ => (c : ℤ)) ⊆ signedMods Q := by
  intro i hi
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hi
  obtain ⟨hc,hc'⟩ := mem_Ioc.mp hc
  have hfl : Q ≤ ⌊200000 * (Q : ℝ)⌋₊ :=
    Nat.le_floor (by linarith [(Nat.cast_nonneg (α := ℝ) Q)])
  exact mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩

private theorem half_scale {Q c : ℕ} (hc : c ∈ Ioc (Q/2) Q) :
    1/2 ≤ (c:ℝ)/Q ∧ (c:ℝ)/Q ≤ 1 := by
  obtain ⟨hc,hc'⟩ := mem_Ioc.mp hc
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast show 0 < Q by omega
  rw [le_div_iff₀ hQ, div_le_iff₀ hQ, one_mul]
  have h : (Q:ℝ) ≤ 2 * c := by exact_mod_cast show Q ≤ 2*c by omega
  exact ⟨by linarith, by exact_mod_cast hc'⟩

private theorem hJbox {z u t y : ℝ} (hz : 1/2 ≤ z) (hz' : z ≤ 1)
    (hu : u ∈ Set.Icc (1:ℝ) 2) (ht : t ∈ Set.Icc (1:ℝ) 2)
    (hy : y ∈ Set.Icc (0:ℝ) 1) : JFn β₀ β₀ z ((u,z*u*t),y) = 1 := by
  obtain ⟨hu,hu'⟩ := hu
  obtain ⟨ht,ht'⟩ := ht
  obtain ⟨hy,hy'⟩ := hy
  have hz0 : 0 < z := by linarith
  have hu0 : 0 < u := by linarith
  have ht0 : 0 < t := by linarith
  have hu1 : 1/2 ≤ z*u*t := calc
    _ ≤ z*1*1 := by simpa using hz
    _ ≤ z*u*t := by gcongr
  have hu2 : z*u*t ≤ 1*2*2 := by gcongr
  have hd : z / (u*(z*u*t)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ z*u*t by positivity)]
  have hd0 : 0 ≤ z / (u*(z*u*t)) := by positivity
  have hb₁ : β₀ (u,y) = 1 := by
    rw [β₀, ite_eq_left]
    exact ⟨by dsimp; linarith, by dsimp; linarith, abs_le.mpr ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
  have hb₂ : β₀ (z*u*t,y-z/(u*(z*u*t))) = 1 := by
    rw [β₀, ite_eq_left]
    exact ⟨by dsimp; linarith, by dsimp; linarith, abs_le.mpr ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
  simp only [JFn, hb₁, hb₂, map_one, mul_one]

private theorem hgbox {Q V c d : ℕ} (hV : 1 ≤ V) (hQV : 256*V ≤ Q)
    (hc : c ∈ Ioc (Q/2) Q) (hd : d ≤ V) :
    g ((Q:ℝ)/(4*V)) ((d:ℝ)/c) = 1 := by
  have hc0 : 0 < c := by have := (mem_Ioc.mp hc).1; omega
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast show 0 < Q by omega
  have h1 : (Q:ℝ) ≤ 2 * c := by
    have := (mem_Ioc.mp hc).1
    exact_mod_cast show Q ≤ 2*c by omega
  have hV0 : 0 < (V:ℝ) := by positivity
  apply g_one
  · rw [le_div_iff₀ (by positivity)]
    exact_mod_cast show 16*(4*V) ≤ Q by omega
  · rw [abs_of_nonneg (by positivity), div_div_eq_mul_div,
      div_le_div_iff₀ (by positivity) hQ]
    have h2 : (d:ℝ) * Q ≤ (V:ℝ) * (2*c) := by
      gcongr
    nlinarith [(show 0 ≤ (V:ℝ)*c by positivity)]

private theorem combined_target (a : ℤ) {Q V c d U : ℕ} (H : ℕ) (α : ℕ → ℕ → ℂ)
    (hV : 1 ≤ V) (hQV : 256*V ≤ Q) (hU : 1 ≤ U) (hc : c ∈ Ioc (Q/2) Q)
    (hd : d ∈ Recip.units c 0 V) (u : ℝ) (hu : u ∈ Set.Icc (1:ℝ) 2)
    (t : ℝ) (ht : t ∈ Set.Icc (1:ℝ) 2) (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    combined a Q ((Q:ℝ)/(4*V)) H U α c d ((u, (c:ℝ)/Q * u * t),y) =
      ‖shifted a c d U H α t‖ ^ 2 := by
  have hm := half_scale hc
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast show 0 < Q by omega
  have hc0 : 0 < c := by have := (mem_Ioc.mp hc).1; omega
  have hc1 : 1 ≤ (c:ℤ).natAbs := by omega
  have hd1 : d ∈ units (c:ℤ).natAbs := by simpa using units_sub hQV hc hd
  have he : (Q:ℝ) * ((c:ℝ)/Q * u * t) / ((c:ℝ)*u) = t := by
    have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    field_simp
  rw [combined_eq a _ _ H α hc1 hd1 hU]
  simp only [Int.cast_natCast, Int.natAbs_natCast, ite_eq_left (show (0 : ℤ) < c by omega),
    hJbox hm.1 hm.2 hu ht hy, hgbox hV hQV hc (Recip.mem_units.mp hd).1.2,
    Complex.one_re, one_mul, he]

private theorem single_bound (a : ℤ) {Q V c d U : ℕ} (H : ℕ) (α : ℕ → ℕ → ℂ)
    (hV : 1 ≤ V) (hQV : 256*V ≤ Q) (hU : 1 ≤ U) (hc : c ∈ Ioc (Q/2) Q)
    (hd : d ∈ Recip.units c 0 V) :
    (∫ t in Set.Icc (1:ℝ) 2, ‖shifted a c d U H α t‖ ^ 2) ≤
      (Q:ℝ) / |((c:ℤ):ℝ)| * ∫ w, combined a Q ((Q:ℝ)/(4*V)) H U α c d w := by
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast show 0 < Q by omega
  have hc0 : 0 < c := by have := (mem_Ioc.mp hc).1; omega
  have hc1 : 1 ≤ (c:ℤ).natAbs := by omega
  have hd1 : d ∈ units (c:ℤ).natAbs := by simpa using units_sub hQV hc hd
  have hz : 0 < (c:ℝ)/Q := by positivity
  have hl := shifted_lower_aux hz (combined_int a Q ((Q:ℝ)/(4*V)) H U α c d)
    (combined_nonneg a _ _ H α hc1 hd1 hU) (f := fun t => ‖shifted a c d U H α t‖ ^ 2)
    (fun t => sq_nonneg _)
    (fun u hu t ht y hy => (combined_target a H α hV hQV hU hc hd u hu t ht y hy).ge)
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (show 0 ≤ (Q:ℝ)/c by positivity))
  rw [← mul_assoc, div_mul_div_cancel₀ (by positivity : (c:ℝ) ≠ 0), div_self hQ.ne', one_mul]

theorem shifted_le_main (a : ℤ) (Q V H U : ℕ) (hV : 1 ≤ V) (hQV : 256*V ≤ Q)
    (hU : 1 ≤ U) (α : ℕ → ℕ → ℂ) :
    (∑ c ∈ Ioc (Q/2) Q, ∑ d ∈ Recip.units c 0 V,
      ∫ t in Set.Icc (1:ℝ) 2, ‖shifted a c d U H α t‖^2) ≤
      ∑ r ∈ rows U, (cSum a U H α r 0 * mainCross r Q ((Q:ℝ)/(4*V)) (fun _=>1) +
        mainCross r Q ((Q:ℝ)/(4*V)) (trig (ns a U H) (cSum a U H α r))).re := by
  rw [sum_rows_eq]
  let f (c : ℤ) (d : ℕ) := (Q : ℝ) / |(c:ℝ)| *
    ∫ w, combined a Q ((Q:ℝ)/(4*V)) H U α c d w
  have hn (c : ℤ) (hc : c ∈ signedMods Q) (d : ℕ) (hd : d ∈ units c.natAbs) : 0 ≤ f c d := by
    have h := (mem_erase.mp hc).1
    have hc' : 1 ≤ c.natAbs := by omega
    exact mul_nonneg (by positivity) (integral_nonneg (combined_nonneg a _ _ H α hc' hd hU))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (mods_sub Q)
    (fun c hc _ => sum_nonneg (hn c hc)))
  rw [sum_image (show Set.InjOn (fun c : ℕ => (c:ℤ)) (↑(Ioc (Q/2) Q)) by
    intro x _ y _ h; exact Int.ofNat_inj.mp h)]
  refine sum_le_sum fun c hc => ?_
  have hm : (c:ℤ) ∈ signedMods Q := mods_sub Q (mem_image_of_mem _ hc)
  have hs : Recip.units c 0 V ⊆ units (c:ℤ).natAbs := by simpa using units_sub hQV hc
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun d hd _ => hn c hm d hd))
  exact sum_le_sum fun d hd => single_bound a H α hV hQV hU hc hd

end Dwork.Tau.Mean.Geom
