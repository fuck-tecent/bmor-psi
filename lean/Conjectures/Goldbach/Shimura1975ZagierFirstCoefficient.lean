import Mathlib
import Conjectures.Goldbach.Shimura1975NonsquareDiscriminantSeries
import Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Mellin
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.BetaIoi
import Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Strip
import Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Euler

-- Zagier, Modular forms whose Fourier coefficients involve zeta-functions of quadratic fields.
-- Weight twelve, first Fourier coefficient.

-- The weight twelve kernel is a cusp form in each variable. Both spaces have dimension one.
namespace Z05

open scoped MatrixGroups Topology
open UpperHalfPlane ModularForm

noncomputable section

def den (g : SL(2, ℤ)) (z w : ℂ) : ℂ :=
  (g 0 0 : ℂ) * z + (g 0 1 : ℂ) + w * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))

def K (z w : ℂ) := ∑' g : SL(2, ℤ), ((den g z w)^12)⁻¹

def col (g : SL(2, ℤ)) (w : ℂ) (i : Fin 2) : ℂ :=
  (g 1 i : ℂ) * w + (g 0 i : ℂ)

lemma den_col (g : SL(2, ℤ)) (z w : ℂ) :
    den g z w = col g w 0 * z + col g w 1 := by
  unfold den col
  ring

lemma col_det (g : SL(2, ℤ)) (w : ℂ) :
    (col g w 0).re * (col g w 1).im - (col g w 0).im * (col g w 1).re = w.im := by
  have hd : (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    exact_mod_cast (show g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 by
      simpa only [Matrix.det_fin_two] using g.property)
  simp only [col, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im]
  linear_combination w.im * hd

lemma col_ne (g : SL(2, ℤ)) (w : ℍ) :
    col g w 0 ≠ 0 ∧ col g w 1 ≠ 0 := by
  have h := col_det g w
  constructor <;> intro he <;> simp [he] at h <;> exact w.im_ne_zero h.symm

lemma den_norm_sq (g : SL(2, ℤ)) (z w : ℂ) :
    ‖den g z w‖^2 = ‖col g w 0 * z.re + col g w 1‖^2 +
      (‖col g w 0‖ * z.im)^2 + 2 * z.im * w.im := by
  rw [den_col, mul_pow]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination 2 * z.im * col_det g w

lemma den_ne (g : SL(2, ℤ)) (z w : ℍ) : den g z w ≠ 0 := by
  have h := den_norm_sq g z w
  intro he
  rw [he, norm_zero, zero_pow (by decide)] at h
  have hy := z.im_pos
  have hv := w.im_pos
  exact (show (0 : ℝ) < _ from add_pos_of_nonneg_of_pos
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_pos (mul_pos two_pos hy) hv)).ne' h.symm

def major (w : ℍ) (g : SL(2, ℤ)) : ℝ :=
  (‖col g w 0‖^6)⁻¹ * (‖col g w 1‖^6)⁻¹

set_option maxHeartbeats 1000000 in
lemma major_sum (w : ℍ) : Summable (major w) := by
  let f := fun x : Fin 2 → ℤ => (‖(x 0 : ℂ) * w + (x 1 : ℂ)‖^6)⁻¹
  have hf : Summable f := by
    simpa only [EisensteinSeries.eisSummand, zpow_neg, zpow_ofNat, norm_inv, norm_pow, f]
      using EisensteinSeries.summable_norm_eisSummand (k := 6) (by decide) w
  have hn (x : Fin 2 → ℤ) : 0 ≤ f x := by unfold f; positivity
  let ι := fun g : SL(2, ℤ) => (![g 1 0, g 0 0], ![g 1 1, g 0 1])
  have hi : Function.Injective ι := by
    intro g h he
    have h₀ := congrArg Prod.fst he
    have h₁ := congrArg Prod.snd he
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact congrFun h₀ 1
    · exact congrFun h₁ 1
    · exact congrFun h₀ 0
    · exact congrFun h₁ 0
  refine ((hf.mul_of_nonneg hf hn hn).comp_injective hi).congr ?_
  intro g
  simp [f, ι, major, col]

lemma den_bound (g : SL(2, ℤ)) (z w : ℍ) (R h : ℝ)
    (hr : |z.re| ≤ R) (hh : 0 < h) (hz : h ≤ z.im) :
    ‖((den g z w)^12)⁻¹‖ ≤ ((1+R/h)/h)^6 * major w g := by
  have hR := (abs_nonneg _).trans hr
  have hv := mul_nonneg (mul_nonneg zero_le_two z.im_pos.le) w.im_pos.le
  have hsq := den_norm_sq g z w
  have ha : ‖col g w 0‖ ≤ ‖den g z w‖ / h := by
    rw [le_div_iff₀ hh]
    apply (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
    rw [hsq]
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) (le_add_of_nonneg_right hv)
  have hc : ‖col g w 0 * (z.re : ℂ) + col g w 1‖ ≤ ‖den g z w‖ := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
    rw [hsq]
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right hv)
  have hb : ‖col g w 1‖ ≤ (1+R/h)*‖den g z w‖ := by
    calc
      _ ≤ ‖col g w 0 * (z.re : ℂ) + col g w 1‖ + ‖col g w 0 * (z.re : ℂ)‖ := by
        simpa using norm_sub_le (col g w 0 * (z.re : ℂ) + col g w 1) (col g w 0 * (z.re : ℂ))
      _ ≤ ‖den g z w‖ + ‖den g z w‖ / h * R := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add hc (mul_le_mul ha hr (abs_nonneg _) (by positivity))
      _ = _ := by ring
  rw [norm_inv, norm_pow, major, ← mul_inv, ← mul_pow, ← div_eq_mul_inv]
  have hn := norm_pos_iff.mpr (den_ne g z w)
  have h0 := norm_pos_iff.mpr (col_ne g w).1
  have h1 := norm_pos_iff.mpr (col_ne g w).2
  rw [inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div,
    le_div_iff₀ (by positivity), one_mul]
  convert pow_le_pow_left₀ (by positivity)
    (mul_le_mul ha hb (norm_nonneg _) (by positivity)) 6 using 1
  ring

theorem denSum (z w : ℍ) : Summable (fun g : SL(2, ℤ) => ‖((den g z w)^12)⁻¹‖) :=
  ((major_sum w).mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun g => den_bound g z w _ _ le_rfl z.im_pos le_rfl)

lemma K_diff (z w : ℍ) : DifferentiableAt ℂ (fun x => K x w) (z : ℂ) := by
  let R := |z.re| + 1
  let h := z.im / 2
  have hh : 0 < h := half_pos z.im_pos
  let U := {x : ℂ | |x.re| < R ∧ h < x.im}
  have ho : IsOpen U :=
    (isOpen_lt Complex.continuous_re.abs continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hz : (z : ℂ) ∈ U :=
    ⟨lt_add_one _, half_lt_self z.im_pos⟩
  have hd : DifferentiableOn ℂ (fun x => K x w) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := fun g x => ((den g x w)^12)⁻¹)
      ((major_sum w).mul_left (((1+R/h)/h)^6)) ?_ ho ?_
    · intro g x hx
      exact ((show DifferentiableAt ℂ (fun t => den g t w) x by
        unfold den; fun_prop).pow 12).inv (pow_ne_zero _ (den_ne g ⟨x, hh.trans hx.2⟩ w))
        |>.differentiableWithinAt
    · intro g x hx
      exact den_bound g ⟨x, hh.trans hx.2⟩ w R h hx.1.le hh hx.2.le
  exact hd.differentiableAt (ho.mem_nhds hz)

lemma den_mul (g h : SL(2, ℤ)) (z : ℍ) (w : ℂ) :
    den g (h • z : ℍ) w * denom h z = den (g*h) z w := by
  have hn : (h 1 0 : ℂ) * (z : ℂ) + (h 1 1 : ℂ) ≠ 0 := by
    simpa [denom] using denom_ne_zero h z
  rw [den_col, add_mul, mul_assoc, coe_specialLinearGroup_apply]
  simp [den, col, denom, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    div_mul_cancel₀ _ hn]
  ring

lemma K_slash (w : ℍ) (h : SL(2, ℤ)) :
    (fun z : ℍ => K z w) ∣[(12 : ℤ)] h = fun z : ℍ => K z w := by
  ext z : 1
  rw [SL_slash_apply]
  rw [K, K, ← tsum_mul_right, zpow_neg, zpow_ofNat]
  refine Eq.trans (tsum_congr fun g => ?_) ((Equiv.mulRight h).tsum_eq
    (fun g : SL(2, ℤ) => ((den g z w)^12)⁻¹))
  change _ = ((den (g*h) z w)^12)⁻¹
  rw [← mul_inv, ← mul_pow, den_mul]

lemma K_translate (z w : ℍ) (n : ℤ) :
    K (ModularGroup.T ^ n • z : ℍ) w = K z w := by
  have h := congrFun (K_slash w (ModularGroup.T ^ n)) z
  have aux (g : SL(2, ℤ)) : denom g z = (g 1 0 : ℂ) * z + (g 1 1 : ℂ) := by
    simp [denom]
  rw [SL_slash_apply, aux, ModularGroup.coe_T_zpow] at h
  simpa using h

lemma K_cusp (w : ℍ) : IsZeroAtImInfty (fun z : ℍ => K z w) := by
  rw [isZeroAtImInfty_iff]
  let M := ∑' g, major w g
  have hm : 0 ≤ M := tsum_nonneg (fun g => by unfold major; positivity)
  intro ε hε
  refine ⟨max 1 (64 * M / ε), ?_⟩
  intro z hz
  obtain ⟨n, hn⟩ := ModularGroup_T_zpow_mem_verticalStrip z (N := 1) one_pos
  simp only [Nat.cast_one, one_mul] at hn
  let t : ℍ := ModularGroup.T ^ n • z
  have hy : 1 ≤ z.im := (le_max_left _ _).trans hz
  have hp := z.im_pos
  rw [← K_translate z w n]
  calc
    ‖K t w‖ ≤ ∑' g, ‖((den g t w)^12)⁻¹‖ := norm_tsum_le_tsum_norm (denSum t w)
    _ ≤ ∑' g, ((1 + 1/z.im)/z.im)^6 * major w g :=
      (denSum t w).tsum_le_tsum (fun g => den_bound g t w 1 z.im hn.1 hp hn.2)
        ((major_sum w).mul_left _)
    _ = ((1 + 1/z.im)/z.im)^6 * M := tsum_mul_left
    _ ≤ 64 / z.im * M := by
      apply mul_le_mul_of_nonneg_right _ hm
      rw [div_pow]
      refine div_le_div₀ (by norm_num) ?_ hp (le_self_pow₀ hy (by decide))
      have h : 1 + 1 / z.im ≤ 2 := by
        linarith [(div_le_one hp).mpr hy]
      exact (pow_le_pow_left₀ (by positivity) h 6).trans (by norm_num)
    _ ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hp, mul_comm ε]
      exact (div_le_iff₀ hε).mp ((le_max_right _ _).trans hz)

def form (w : ℍ) : CuspForm 𝒮ℒ 12 where
  toFun := fun z => K z w
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact K_slash w A
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine DifferentiableOn.congr (f := fun z => K z w) ?_ ?_
    · exact fun z hz => (K_diff ⟨z, hz⟩ w).differentiableWithinAt
    · intro z hz
      simp [ofComplex_apply_of_im_pos hz]
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [K_slash w γ]
    exact K_cusp w

lemma eigen (w : ℍ) : ∃ c : ℂ, ∀ z : ℍ, K z w = c * ModularForm.discriminant z := by
  obtain ⟨c, h⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve (form w)
  exact ⟨c, fun z => (congrArg (fun f : CuspForm 𝒮ℒ 12 => f z) h).symm⟩

def flipG (g : SL(2, ℤ)) : SL(2, ℤ) :=
  ⟨!![g 1 1, g 0 1; g 1 0, g 0 0], by
    rw [Matrix.det_fin_two_of, mul_comm (g 1 1)]
    simpa only [Matrix.det_fin_two] using g.property⟩

lemma flipG_inv : Function.Involutive flipG := by
  intro g
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma K_comm (z w : ℂ) : K z w = K w z := by
  let e : SL(2, ℤ) ≃ SL(2, ℤ) := ⟨flipG, flipG, flipG_inv, flipG_inv⟩
  refine Eq.trans (tsum_congr fun g => ?_) (e.tsum_eq
    (fun g : SL(2, ℤ) => ((den g w z)^12)⁻¹))
  have he : den g z w = den (e g) w z := by
    change den g z w = den (flipG g) w z
    simp [den, flipG]
    ring
  rw [he]

theorem kernel : ∃ C : ℂ, ∀ z w : ℍ,
    K z w = C * ModularForm.discriminant z * ModularForm.discriminant w := by
  obtain ⟨c, h⟩ := eigen UpperHalfPlane.I
  refine ⟨c / ModularForm.discriminant UpperHalfPlane.I, fun z w => ?_⟩
  obtain ⟨d, hd⟩ := eigen w
  have he := hd UpperHalfPlane.I
  rw [K_comm, h] at he
  rw [hd]
  field_simp [ModularForm.discriminant_ne_zero]
  linear_combination -he

end
end Z05

-- A shell count for determinant one matrices controls the tail at the elliptic point.
namespace Z05
open scoped MatrixGroups
open UpperHalfPlane Finset
noncomputable section

def ht (g : SL(2, ℤ)) := max (max (g 0 0).natAbs (g 0 1).natAbs)
  (max (g 1 0).natAbs (g 1 1).natAbs)

lemma detG (g : SL(2, ℤ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using g.property

lemma face_aux {a b c d e : ℤ} {n : ℕ} (hn : 2 ≤ n) (ha : a.natAbs = n)
    (hb : b.natAbs ≤ n) (hc : c.natAbs ≤ n) (hd : a*d - b*c = e) (he : e.natAbs = 1) :
    b.natAbs < n ∧ c.natAbs < n ∧ b ≠ 0 ∧ c ≠ 0 := by
  have hnot : ¬ a ∣ b*c := by
    intro h
    have had : a ∣ e := hd ▸ dvd_sub (dvd_mul_right a d) h
    have := Int.natAbs_le_of_dvd_ne_zero had (by omega)
    omega
  have h1 : ¬ a ∣ b := fun h => hnot (dvd_mul_of_dvd_left h _)
  have h2 : ¬ a ∣ c := fun h => hnot (dvd_mul_of_dvd_right h _)
  have h3 : b.natAbs ≠ n := fun h => h1 (by
    rcases (show b = a ∨ b = -a by omega) with h'|h' <;> simp [h'])
  have h4 : c.natAbs ≠ n := fun h => h2 (by
    rcases (show c = a ∨ c = -a by omega) with h'|h' <;> simp [h'])
  exact ⟨by omega, by omega, fun h => h1 (h ▸ dvd_zero a), fun h => h2 (h ▸ dvd_zero a)⟩

lemma face_count (S : Finset SL(2, ℤ)) (a b c d : SL(2, ℤ) → ℤ)
    (e : ℤ) (he : e.natAbs = 1)
    (det : ∀ g, a g * d g - b g * c g = e)
    (hi : ∀ g h, a g = a h → b g = b h → c g = c h → d g = d h → g = h)
    (n : ℕ) (hn : 2 ≤ n)
    (hS : ∀ g ∈ S, (b g).natAbs ≤ n ∧ (c g).natAbs ≤ n) :
    (S.filter (fun g => (a g).natAbs = n)).card ≤ 2 * (2*n - 1)^2 := by
  let A : Finset ℤ := {(n:ℤ), -(n:ℤ)}
  let B := Ioo (-(n:ℤ)) (n:ℤ)
  have hc : B.card = 2*n-1 := by unfold B; rw [Int.card_Ioo]; omega
  have ha : A.card ≤ 2 := by
    unfold A
    exact (card_insert_le (n:ℤ) {-(n:ℤ)}).trans (by simp)
  apply le_trans _ (show (A ×ˢ B ×ˢ B).card ≤ 2 * (2*n - 1)^2 by
    rw [card_product, card_product, hc, sq]
    exact Nat.mul_le_mul_right _ ha)
  apply card_le_card_of_injOn (fun g => (a g, b g, c g))
  · intro g hg
    obtain ⟨hg, ha⟩ := mem_filter.mp hg
    obtain ⟨h1,h2,_⟩ := face_aux hn ha (hS g hg).1 (hS g hg).2 (det g) he
    change (a g, b g, c g) ∈ A ×ˢ B ×ˢ B
    simp only [mem_product, A, B, mem_insert, mem_singleton, mem_Ioo]
    omega
  · intro g hg k _ h
    obtain ⟨hx,hy,hz⟩ := (Prod.mk.inj h).imp_right Prod.mk.inj
    apply hi g k hx hy hz
    have h0 := (mem_filter.mp hg).2
    apply mul_left_cancel₀ (show a g ≠ 0 by omega)
    have hk := det k
    rw [← hx, ← hy, ← hz] at hk
    linarith only [det g, hk]

set_option maxHeartbeats 1500000 in
lemma shell_card (S : Finset SL(2, ℤ)) (n : ℕ) (hn : 2 ≤ n)
    (hS : ∀ g ∈ S, ht g = n) : S.card ≤ 8 * (2*n - 1)^2 := by
  let A := fun g : SL(2, ℤ) => g 0 0
  let B := fun g : SL(2, ℤ) => g 0 1
  let C := fun g : SL(2, ℤ) => g 1 0
  let D := fun g : SL(2, ℤ) => g 1 1
  have hs (g) (hg : g ∈ S) :
      max (max (A g).natAbs (B g).natAbs) (max (C g).natAbs (D g).natAbs) = n := hS g hg
  have hdet (g) : A g * D g - B g * C g = 1 := detG g
  have hi (g k) (h1 : A g = A k) (h2 : B g = B k) (h3 : C g = C k) (h4 : D g = D k) : g = k := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  let f (a : SL(2, ℤ) → ℤ) := S.filter (fun g => (a g).natAbs = n)
  have hsub : S ⊆ (f A ∪ f B) ∪ (f C ∪ f D) := by
    intro g hg
    have := hs g hg
    simp only [f, mem_union, mem_filter, hg, true_and]
    omega
  have h1 := face_count S A B C D 1 rfl hdet hi n hn
    (fun g hg => by have := hs g hg; omega)
  have h2 := face_count S B A D C (-1) rfl (fun g => by linarith only [hdet g])
    (fun g k b a d c => hi g k a b c d) n hn (fun g hg => by have := hs g hg; omega)
  have h3 := face_count S C A D B (-1) rfl (fun g => by linarith only [hdet g])
    (fun g k c a d b => hi g k a b c d) n hn (fun g hg => by have := hs g hg; omega)
  have h4 := face_count S D B C A 1 rfl (fun g => by linarith only [hdet g])
    (fun g k d b c a => hi g k a b c d) n hn (fun g hg => by have := hs g hg; omega)
  have hu := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le (f A) (f B)) (card_union_le (f C) (f D))))
  unfold f at hu
  omega

end
end Z05

namespace Z05
open scoped MatrixGroups
open UpperHalfPlane Finset
noncomputable section

def baseTerm (g : SL(2, ℤ)) : ℂ := ((den g Complex.I Complex.I)^12)⁻¹

lemma den_diag (g : SL(2, ℤ)) :
    den g Complex.I Complex.I =
      (((g 0 1 - g 1 0 : ℤ) : ℂ) + ((g 0 0 + g 1 1 : ℤ) : ℂ) * Complex.I) := by
  unfold den
  push_cast
  linear_combination (g 1 0 : ℂ) * Complex.I_sq

lemma diag_int (g : SL(2, ℤ)) :
    (g 0 1 - g 1 0)^2 + (g 0 0 + g 1 1)^2 =
      (g 0 0)^2 + (g 0 1)^2 + (g 1 0)^2 + (g 1 1)^2 + 2 := by
  linear_combination 2 * detG g

lemma face_sq {a b c d e : ℤ} {n : ℕ} (hn : 2 ≤ n) (ha : a.natAbs = n)
    (hb : b.natAbs ≤ n) (hc : c.natAbs ≤ n) (hd : a*d - b*c = e) (he : e.natAbs = 1) :
    (n:ℤ)^2 + 4 ≤ a^2+b^2+c^2+d^2+2 := by
  obtain ⟨_, _, h1, h2⟩ := face_aux hn ha hb hc hd he
  have h3 : a^2 = (n:ℤ)^2 := by
    rcases (show a = n ∨ a = -(n:ℤ) by omega) with h|h <;> rw [h]
    ring
  have h4 := sq_pos_of_ne_zero h1
  have h5 := sq_pos_of_ne_zero h2
  have := sq_nonneg d
  omega

set_option maxHeartbeats 600000 in
lemma ht_sq (g : SL(2, ℤ)) (n : ℕ) (hn : 2 ≤ n) (h : ht g = n) :
    (n:ℤ)^2 + 4 ≤ (g 0 1 - g 1 0)^2 + (g 0 0 + g 1 1)^2 := by
  rw [diag_int]
  unfold ht at h
  obtain ha|hb|hc|hd : (g 0 0).natAbs = n ∨ (g 0 1).natAbs = n ∨
      (g 1 0).natAbs = n ∨ (g 1 1).natAbs = n := by omega
  · exact face_sq hn ha (by omega) (by omega) (detG g) rfl
  · have h1 : g 0 1 * g 1 0 - g 0 0 * g 1 1 = -1 := by linarith only [detG g]
    linarith only [face_sq hn hb (by omega) (by omega) h1 rfl]
  · have h1 : g 1 0 * g 0 1 - g 0 0 * g 1 1 = -1 := by linarith only [detG g]
    linarith only [face_sq hn hc (by omega) (by omega) h1 rfl]
  · have h1 : g 1 1 * g 0 0 - g 0 1 * g 1 0 = 1 := by linarith only [detG g]
    linarith only [face_sq hn hd (by omega) (by omega) h1 rfl]

lemma ht_bound (g : SL(2, ℤ)) (n : ℕ) (hn : 2 ≤ n) (h : ht g = n) :
    ‖baseTerm g‖ ≤ (((n:ℝ)^2 + 4)^6)⁻¹ := by
  have hs : (n:ℝ)^2 + 4 ≤ ‖den g Complex.I Complex.I‖^2 := by
    rw [den_diag, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero,
      sub_zero, zero_add]
    simp only [← sq]
    exact_mod_cast ht_sq g n hn h
  rw [baseTerm, norm_inv, norm_pow, show (12:ℕ) = 2 * 6 from rfl, pow_mul]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hs 6)

lemma ht_cost (n : ℕ) (hn : 2 ≤ n) :
    (8 * ((2*n-1:ℕ):ℝ)^2) * (((n:ℝ)^2 + 4)^6)⁻¹ ≤
      (1/1200:ℝ) * (1/((n:ℝ)-1) - 1/n) := by
  by_cases h : n = 2 ∨ n = 3
  · rcases h with rfl|rfl <;> norm_num
  have hn4 : 4 ≤ (n:ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
  have hp : 0 < (n:ℝ)-1 := by linarith
  have hq : 0 < (n:ℝ) := by linarith
  have he : 1/((n:ℝ)-1) - 1/n = 1/((n:ℝ)*((n:ℝ)-1)) := by field_simp; ring
  rw [he, ← div_eq_mul_inv, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (8 * (2*(n:ℝ))^2) * (1200 * ((n:ℝ)*n)) := by
      have h1 : ((2*n-1:ℕ):ℝ) ≤ 2*n := by exact_mod_cast Nat.sub_le (2*n) 1
      gcongr
      linarith
    _ = 38400 * (n:ℝ)^4 := by ring
    _ ≤ (n:ℝ)^8 * (n:ℝ)^4 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_trans (by norm_num : (38400:ℝ) ≤ 4^8) (pow_le_pow_left₀ (by norm_num) hn4 _)
    _ = ((n:ℝ)^2)^6 := by ring
    _ ≤ _ := by rw [one_mul, one_mul]; gcongr; linarith

lemma tail_finite (S : Finset SL(2, ℤ)) (hS : ∀ g ∈ S, 2 ≤ ht g) :
    (∑ g ∈ S, ‖baseTerm g‖) ≤ (1/1200:ℝ) := by
  let N := S.sup ht + 1
  let f := fun i : ℕ => (1:ℝ) / ((i:ℝ)+1)
  have hm (g) (hg : g ∈ S) : ht g - 2 ∈ range N := by
    rw [mem_range]
    have := le_sup (f := ht) hg
    unfold N
    omega
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ i ∈ range N, (1/1200:ℝ) * (f i - f (i+1)) := by
      refine sum_le_sum fun i _ => ?_
      let T := S.filter (fun g => ht g - 2 = i)
      have ht' (g) (hg : g ∈ T) : ht g = i+2 := by
        obtain ⟨hg, he⟩ := mem_filter.mp hg
        have := hS g hg
        omega
      have hcard := shell_card T (i+2) (by omega) ht'
      have hb := ht_cost (i+2) (by omega)
      rw [show f i = 1 / (((i+2:ℕ):ℝ)-1) by unfold f; push_cast; ring,
        show f (i+1) = 1 / ((i+2:ℕ):ℝ) by unfold f; push_cast; ring]
      apply le_trans _ hb
      apply le_trans (sum_le_sum (s := T)
        (fun g hg => ht_bound g (i+2) (by omega) (ht' g hg)))
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, sum_range_sub']
      have hf : 0 ≤ f N := by unfold f; positivity
      have h0 : f 0 = 1 := by simp [f]
      linarith
end
end Z05

namespace Z05
open scoped MatrixGroups ComplexConjugate
open UpperHalfPlane Finset Filter
noncomputable section

lemma power_re (z : ℂ) :
    (z^12).re = let a := (z.re^2 - z.im^2)^2
                let b := (2*z.re*z.im)^2
                (a-b) * ((a-b)^2 - 12*a*b) := by
  rw [show (12:ℕ) = 2*2*3 from rfl, pow_mul, pow_mul]
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
  ring

set_option maxHeartbeats 1000000 in
lemma small_aux (x y : ℤ) (h : 4 ≤ x^2+y^2) (h' : x^2+y^2 ≤ 6) :
    0 ≤ (((x:ℂ) + y * Complex.I)^12).re := by
  have hx : -2 ≤ x ∧ x ≤ 2 := by
    constructor <;> by_contra! he <;> nlinarith [sq_nonneg y]
  have hy : -2 ≤ y ∧ y ≤ 2 := by
    constructor <;> by_contra! he <;> nlinarith [sq_nonneg x]
  rw [power_re]
  simp only [Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero,
    sub_zero, zero_add]
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hy₁,hy₂⟩ := hy
  interval_cases x <;> interval_cases y <;> norm_num at *

lemma small_pos (g : SL(2, ℤ)) (h : ht g ≤ 1) : 0 ≤ (baseTerm g).re := by
  rw [baseTerm, Complex.inv_re, den_diag]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  apply small_aux
  · rw [diag_int]
    nlinarith only [sq_nonneg (g 0 0 - g 1 1), sq_nonneg (g 0 1 + g 1 0), detG g]
  · rw [diag_int]
    have hup (x : ℤ) (hx : x.natAbs ≤ 1) : x^2 ≤ 1 := by
      have h₁ : -1 ≤ x := by omega
      have h₂ : x ≤ 1 := by omega
      interval_cases x <;> decide
    unfold ht at h
    linarith only [hup (g 0 0) (by omega), hup (g 0 1) (by omega),
      hup (g 1 0) (by omega), hup (g 1 1) (by omega)]

def seed : Finset SL(2, ℤ) := {1, -1, ModularGroup.S, -ModularGroup.S}

lemma seed_ht (g : SL(2, ℤ)) (hg : g ∈ seed) :
    ht g ≤ 1 ∧ (baseTerm g).re = (1:ℝ)/4096 := by
  simp only [seed, mem_insert, mem_singleton] at hg
  have hi : Complex.I^12 = 1 := by
    rw [show 12 = 4*3 by decide, pow_mul, Complex.I_pow_four, one_pow]
  rcases hg with rfl|rfl|rfl|rfl
  all_goals
    rw [baseTerm, den_diag]
    norm_num [ht, ModularGroup.S, mul_pow, hi]

lemma seed_card : seed.card = 4 := by decide

lemma base_sum : Summable baseTerm := by
  unfold baseTerm
  simpa only [UpperHalfPlane.coe_I] using (denSum UpperHalfPlane.I UpperHalfPlane.I).of_norm

lemma lower_seed (S : Finset SL(2, ℤ)) (hS : seed ⊆ S) :
    (4:ℝ) / 4096 ≤ ∑ g ∈ S.filter (fun g => ht g ≤ 1), (baseTerm g).re := by
  have hs : seed ⊆ S.filter (fun g => ht g ≤ 1) :=
    fun g hg => mem_filter.mpr ⟨hS hg, (seed_ht g hg).1⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
    (fun g hg _ => small_pos g (mem_filter.mp hg).2))
  rw [sum_congr rfl (fun g hg => (seed_ht g hg).2), sum_const, seed_card]
  norm_num

lemma lower_finite (S : Finset SL(2, ℤ)) (hS : seed ⊆ S) :
    (4:ℝ) / 4096 - 1/1200 ≤ ∑ g ∈ S, (baseTerm g).re := by
  have h₁ := lower_seed S hS
  have h₂ := tail_finite (S.filter (fun g => ¬ ht g ≤ 1))
    (fun g hg => by have := (mem_filter.mp hg).2; omega)
  have h₃ := sum_le_sum (s := S.filter (fun g => ¬ ht g ≤ 1))
    (fun g _ => (abs_le.mp (Complex.abs_re_le_norm (baseTerm g))).1)
  rw [sum_neg_distrib] at h₃
  rw [← sum_filter_add_sum_filter_not S (fun g => ht g ≤ 1)]
  linarith only [h₁, h₂, h₃]

lemma kernel_pos_real : 0 < (K Complex.I Complex.I).re := by
  have hreal := Complex.hasSum_re base_sum.hasSum
  apply lt_of_lt_of_le (show (0:ℝ) < 4 / 4096 - 1/1200 by norm_num)
  have he : (4:ℝ) / 4096 - 1/1200 ≤ (∑' g, baseTerm g).re :=
    ge_of_tendsto hreal (Filter.eventually_atTop.2 ⟨seed, lower_finite⟩)
  simpa only [K, baseTerm] using he

end
end Z05

namespace Z05
open scoped MatrixGroups ComplexConjugate
open UpperHalfPlane

lemma k_real : conj (K Complex.I Complex.I) = K Complex.I Complex.I := by
  change conj (∑' g, baseTerm g) = ∑' g, baseTerm g
  rw [Complex.conj_tsum]
  refine Eq.trans (tsum_congr fun g => ?_) ((Equiv.inv _).tsum_eq baseTerm)
  change conj (baseTerm g) = baseTerm g⁻¹
  have h : den g⁻¹ Complex.I Complex.I = -conj (den g Complex.I Complex.I) := by
    rw [den_diag, den_diag, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp
    ring
  rw [baseTerm, baseTerm, h, map_inv₀, map_pow, Even.neg_pow (by decide : Even 12)]

lemma delta_real :
    conj (ModularForm.discriminant UpperHalfPlane.I) = ModularForm.discriminant UpperHalfPlane.I := by
  have ht (f : ℕ → ℂ) : conj (∏' n, f n) = ∏' n, conj (f n) :=
    Function.LeftInverse.map_tprod f Complex.continuous_conj Complex.continuous_conj
      (fun z => by simp)
  have hq : conj (Function.Periodic.qParam 1 Complex.I) = Function.Periodic.qParam 1 Complex.I := by
    simp [Function.Periodic.qParam, ← Complex.exp_conj, map_ofNat]
  rw [ModularForm.discriminant_eq_q_prod, map_mul, ht]
  simp only [ModularForm.eta_q, map_pow, map_sub, map_one, UpperHalfPlane.coe_I, hq]

theorem kernel_pos : ∃ C : ℝ, 0 < C ∧ ∀ z w : ℍ,
    K z w = (C:ℂ) * ModularForm.discriminant z * ModularForm.discriminant w := by
  obtain ⟨C, hC⟩ := kernel
  let i := UpperHalfPlane.I
  have hd := ModularForm.discriminant_ne_zero i
  have he : K Complex.I Complex.I = C * ModularForm.discriminant i * ModularForm.discriminant i :=
    hC i i
  have hcc : conj C = C := by
    have h := k_real
    rw [he, map_mul, map_mul, show conj (ModularForm.discriminant i) =
      ModularForm.discriminant i from delta_real] at h
    exact mul_right_cancel₀ hd (mul_right_cancel₀ hd h)
  obtain ⟨c, hc⟩ := Complex.conj_eq_iff_real.mp hcc
  obtain ⟨d, hd'⟩ := Complex.conj_eq_iff_real.mp delta_real
  refine ⟨c, ?_, hc ▸ hC⟩
  have hh := kernel_pos_real
  rw [he, hc, show ModularForm.discriminant i = (d:ℂ) from hd',
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, mul_assoc] at hh
  exact pos_of_mul_pos_left hh (mul_self_nonneg _)

end Z05

-- Parametrize each nonzero lower left entry by trace, a congruence root and a translate.
namespace Z05

open scoped MatrixGroups

def roots (t : ℤ) (q : ℕ) : Finset ℕ :=
  (Finset.range (2*q)).filter (fun b => Int.ModEq (4*(q : ℤ)) ((b : ℤ)^2+4) (t^2))

abbrev NZC := {c : ℤ // c ≠ 0}

abbrev Rows := Σ c : NZC, Σ t : ℤ, ↥(roots t c.val.natAbs) × ℤ

theorem diagonal_split (c : NZC) (t : ℤ) (b : ↥(roots t c.val.natAbs)) (n : ℤ) :
    let m := (b.val : ℤ) + 2 * (c.val.natAbs : ℤ) * n
    let a := (t + m) / 2
    let d := (t - m) / 2
    a + d = t ∧ a - d = m ∧ c.val ∣ a*d-1 := by
  intro m a d
  have h : 4 * (c.val.natAbs : ℤ) ∣ t^2 - (m^2+4) := by
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp (Finset.mem_filter.mp b.property).2
    refine ⟨k - (b.val : ℤ)*n - (c.val.natAbs : ℤ)*n^2, ?_⟩
    unfold m
    linear_combination hk
  obtain ⟨k,hk⟩ := h
  have hp : (2 : ℤ) ∣ (t+m)*(t-m) := by
    refine ⟨2 * ((c.val.natAbs : ℤ)*k + 1), ?_⟩
    linear_combination hk
  have he := Int.prime_two.dvd_mul.mp hp
  have ha : a * 2 = t+m := by unfold a; omega
  have hd : d * 2 = t-m := by unfold d; omega
  refine ⟨by omega, by omega, Int.natAbs_dvd.mp ?_⟩
  refine ⟨k, ?_⟩
  apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
  linear_combination (2*d)*ha + (t+m)*hd + hk

def rowG (c : NZC) (t : ℤ) (b : ↥(roots t c.val.natAbs)) (n : ℤ) : SL(2,ℤ) :=
  let m := (b.val : ℤ) + 2 * (c.val.natAbs : ℤ) * n
  let a := (t + m) / 2
  let d := (t - m) / 2
  ⟨!![a, (a*d-1)/c.val; c.val, d], by
    have h : c.val ∣ a*d-1 := (diagonal_split c t b n).2.2
    rw [Matrix.det_fin_two_of, Int.ediv_mul_cancel h]
    ring⟩

theorem rowG_c (c : NZC) (t : ℤ) (b : ↥(roots t c.val.natAbs)) (n : ℤ) :
    rowG c t b n 1 0 = c.val := rfl

theorem rowG_trace (c : NZC) (t : ℤ) (b : ↥(roots t c.val.natAbs)) (n : ℤ) :
    rowG c t b n 0 0 + rowG c t b n 1 1 = t :=
  (diagonal_split c t b n).1

theorem rowG_diff (c : NZC) (t : ℤ) (b : ↥(roots t c.val.natAbs)) (n : ℤ) :
    rowG c t b n 0 0 - rowG c t b n 1 1 = (b.val : ℤ) + 2*(c.val.natAbs : ℤ)*n :=
  (diagonal_split c t b n).2.1

def rowMap (r : Rows) : {g : SL(2,ℤ) // g 1 0 ≠ 0} :=
  ⟨rowG r.1 r.2.1 r.2.2.1 r.2.2.2, r.1.property⟩

theorem rowMap_injective : Function.Injective rowMap := by
  rintro ⟨c,t,b,n⟩ ⟨c',t',b',n'⟩ h
  have gh : rowG c t b n = rowG c' t' b' n' := congrArg Subtype.val h
  have ec : c = c' := Subtype.ext (congrArg (fun g : SL(2,ℤ) => g 1 0) gh)
  subst c'
  have et : t = t' := by
    rw [← rowG_trace c t b n, gh, rowG_trace]
  subst t'
  have ed := congrArg (fun g : SL(2,ℤ) => g 0 0 - g 1 1) gh
  rw [rowG_diff, rowG_diff] at ed
  have hb (r : ↥(roots t c.val.natAbs)) :
      (r.val : ℤ) < 2*(c.val.natAbs : ℤ) := by
    exact_mod_cast Finset.mem_range.mp (Finset.mem_filter.mp r.property).1
  have eb : b = b' := by
    have em := congrArg (fun x : ℤ => x % (2 * (c.val.natAbs : ℤ))) ed
    rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (hb b),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (hb b')] at em
    exact Subtype.ext (Int.ofNat_inj.mp em)
  subst b'
  have hp := hb b
  have en := mul_left_cancel₀ (show 2*(c.val.natAbs : ℤ) ≠ 0 by omega) (add_left_cancel ed)
  subst n'
  rfl

theorem det_one (g : SL(2,ℤ)) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 :=
  (Matrix.det_fin_two _).symm.trans g.2

theorem row_unique (g h : SL(2,ℤ)) (hc : h 1 0 ≠ 0) (h₁ : g 1 0 = h 1 0)
    (h₂ : g 0 0 + g 1 1 = h 0 0 + h 1 1)
    (h₃ : g 0 0 - g 1 1 = h 0 0 - h 1 1) : g = h := by
  have ha : g 0 0 = h 0 0 := by omega
  have hd : g 1 1 = h 1 1 := by omega
  have hb : g 0 1 = h 0 1 := by
    apply mul_right_cancel₀ hc
    have hg := det_one g
    rw [ha, hd, h₁] at hg
    linarith only [hg, det_one h]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact h₁
  · exact hd

theorem rowMap_surjective : Function.Surjective rowMap := by
  rintro ⟨g,hg⟩
  let c : NZC := ⟨g 1 0,hg⟩
  let t := g 0 0 + g 1 1
  let m := g 0 0 - g 1 1
  let q : ℤ := c.val.natAbs
  have hq : 0 < 2*q := by
    have hp : 0 < c.val.natAbs := Int.natAbs_pos.mpr c.property
    unfold q
    positivity
  let n := m / (2*q)
  let b := (m % (2*q)).toNat
  have hb : (b : ℤ) = m % (2*q) := Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')
  have hm : (b : ℤ) + 2*q*n = m := by
    rw [hb]
    exact Int.emod_add_mul_ediv m (2*q)
  have hr : b ∈ roots t c.val.natAbs := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Int.modEq_iff_dvd.mpr ?_⟩
    · have hl := Int.emod_lt_of_pos m hq
      have hlt : (b : ℤ) < 2*(c.val.natAbs : ℤ) := hb.trans_lt hl
      exact_mod_cast hlt
    · have h : q ∣ g 0 0 * g 1 1 - 1 := by
        apply Int.natAbs_dvd.mpr
        exact ⟨g 0 1, by change _ = g 1 0 * g 0 1; linear_combination det_one g⟩
      obtain ⟨k,hk⟩ := h
      change 4*q ∣ t^2 - ((b : ℤ)^2+4)
      refine ⟨k + b*n + q*n^2, ?_⟩
      have he : t^2 - (m^2+4) = 4*q*k := by
        unfold t m
        linear_combination 4*hk
      rw [← hm] at he
      linear_combination he
  refine ⟨⟨c,t,⟨b,hr⟩,n⟩, Subtype.ext ?_⟩
  change rowG c t ⟨b,hr⟩ n = g
  exact row_unique _ _ hg rfl (rowG_trace c t ⟨b,hr⟩ n) ((rowG_diff c t ⟨b,hr⟩ n).trans hm)

noncomputable def rowEquiv : Rows ≃ {g : SL(2,ℤ) // g 1 0 ≠ 0} :=
  Equiv.ofBijective rowMap ⟨rowMap_injective, rowMap_surjective⟩

theorem rowEquiv_apply (c : NZC) (t : ℤ) (b : ↥(roots t c.val.natAbs)) (n : ℤ) :
    (rowEquiv ⟨c,t,b,n⟩).val = rowG c t b n := rfl

end Z05

-- Integrate the horizontal resolvent on the slit plane, differentiating eleven times.
noncomputable section
open Complex MeasureTheory Set Filter Topology
namespace Z05

def body (n : ℕ) (q : ℂ) (x : ℝ) := ((q + (x:ℂ)^2)^(n+1))⁻¹
def avg (n : ℕ) (q : ℂ) := ∫ x : ℝ, body n q x

lemma decay {q : ℂ} (hq : q ∈ slitPlane) :
    ∃ (C : ℝ) (U : Set ℂ), U ∈ 𝓝 q ∧ ∀ z ∈ U, ∀ x : ℝ,
      z + (x:ℂ)^2 ≠ 0 ∧ ∀ n : ℕ, ‖body n z x‖ ≤ C^(n+1) * (1+x^2)⁻¹ := by
  obtain ⟨d,hd,hU⟩ := Metric.isOpen_iff.mp isOpen_slitPlane q hq
  let B := 1 + ‖q‖ + d
  let C := 1 + B/(d/2)
  refine ⟨C, Metric.ball q (d/2), Metric.ball_mem_nhds _ (half_pos hd), ?_⟩
  intro z hz x
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hn : d ≤ ‖q + (x:ℂ)^2‖ := by
    by_contra! hh
    have hneg : -((x:ℂ)^2) ∈ Metric.ball q d := by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm, sub_neg_eq_add]
      exact hh
    have hbad := hU hneg
    rw [mem_slitPlane_iff] at hbad
    simp [pow_two] at hbad
    nlinarith
  let t := ‖z + (x:ℂ)^2‖
  have ht : d/2 ≤ t := by
    have e := norm_add_le (q-z) (z+(x:ℂ)^2)
    rw [show q-z+(z+(x:ℂ)^2) = q+(x:ℂ)^2 by ring, norm_sub_rev] at e
    unfold t
    linarith
  have ht0 := lt_of_lt_of_le (half_pos hd) ht
  refine ⟨norm_pos_iff.mp ht0, fun n => ?_⟩
  have hc : 1+x^2 ≤ C*t := by
    have h1 := norm_sub_le (z+(x:ℂ)^2) z
    rw [add_sub_cancel_left, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    have h2 := norm_add_le (z-q) q
    rw [sub_add_cancel] at h2
    have hb : B ≤ B/(d/2) * t :=
      (div_mul_cancel₀ B (half_pos hd).ne').symm.le.trans
        (mul_le_mul_of_nonneg_left ht (by unfold B; positivity))
    rw [show C*t = t + B/(d/2)*t by unfold C; ring]
    unfold B t at *
    linarith
  rw [body, norm_inv, norm_pow]
  change (t^(n+1))⁻¹ ≤ _
  rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← mul_pow]
  exact hc.trans (le_self_pow₀ (by nlinarith) (by omega))

theorem derivative (n : ℕ) {q : ℂ} (hq : q ∈ slitPlane) :
    Integrable (body n q) ∧ HasDerivAt (avg n) (-((n:ℂ)+1) * avg (n+1) q) q := by
  obtain ⟨C,U,hU,h⟩ := decay hq
  have hmeas (z : ℂ) (m : ℕ) : AEStronglyMeasurable (body m z) volume := by
    unfold body
    fun_prop
  have hint : Integrable (body n q) :=
    (integrable_inv_one_add_sq.const_mul (C^(n+1))).mono' (hmeas _ _)
      (.of_forall fun x => (h q (mem_of_mem_nhds hU) x).2 n)
  refine ⟨hint, ?_⟩
  let F' (z : ℂ) (x : ℝ) := -((n:ℂ)+1) * body (n+1) z x
  have hd (x : ℝ) (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun w => body n w x) (F' z x) z := by
    have hn := (h z hz x).1
    have he := (((hasDerivAt_id' z).add_const ((x:ℂ)^2)).pow (n+1)).inv
      (pow_ne_zero _ hn)
    convert! he using 1
    dsimp [F',body]
    push_cast
    rw [pow_succ, pow_succ]
    field_simp

  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := body n) (F' := F') hU (.of_forall fun z => hmeas z n) hint
    ((hmeas _ _).const_mul (-((n:ℂ)+1)))
    (bound := fun x => ‖-((n:ℂ)+1)‖ * (C^(n+1+1) * (1+x^2)⁻¹))
    (.of_forall fun x z hz => by
      dsimp only [F']
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((h z hz x).2 _) (norm_nonneg _))
    ((integrable_inv_one_add_sq.const_mul _).const_mul _) (.of_forall hd)
  have hz := hD.2
  dsimp only [F'] at hz
  rw [integral_const_mul] at hz
  exact hz

lemma avg_real (y : ℝ) (hy : 0 < y) :
    avg 0 y = (Real.pi:ℂ) * (y:ℂ)^(-(1/2:ℂ)) := by
  let b := (Real.sqrt y)⁻¹
  have hb : 0 < b := inv_pos.mpr (Real.sqrt_pos.2 hy)
  have e (x : ℝ) : body 0 y x =
      (↑(y⁻¹ * (1+(b*x)^2)⁻¹) : ℂ) := by
    rw [body, pow_one, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      ← Complex.ofReal_inv, Complex.ofReal_inj]
    rw [mul_pow, show b^2 = y⁻¹ by unfold b; rw [inv_pow, Real.sq_sqrt hy.le],
      ← mul_inv, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hy.ne', one_mul]
  rw [avg]
  simp_rw [e]
  rw [integral_complex_ofReal, integral_const_mul, integral_univ_inv_one_add_mul_sq,
    abs_of_pos hb, cpow_neg]
  have hp : (y:ℂ)^(1/2:ℂ) = ↑(Real.sqrt y) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hy.le]
    push_cast
    rfl
  rw [hp, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_inj]
  unfold b
  rw [div_inv_eq_mul]
  have ht := Real.sq_sqrt hy.le
  have hh := Real.sqrt_pos.mpr hy
  field_simp
  rw [ht]

lemma avg_zero : EqOn (avg 0) (fun q : ℂ => (Real.pi:ℂ)*q^(-(1/2:ℂ))) slitPlane := by
  have df : DifferentiableOn ℂ (avg 0) slitPlane :=
    fun z hz => (derivative 0 hz).2.differentiableAt.differentiableWithinAt
  have dg : DifferentiableOn ℂ (fun q : ℂ => (Real.pi:ℂ)*q^(-(1/2:ℂ))) slitPlane :=
    fun z hz => (((differentiableAt_id (𝕜 := ℂ)).cpow_const hz).const_mul _).differentiableWithinAt
  have ht : Tendsto Complex.ofReal (𝓝[>] (1:ℝ)) (𝓝[≠] ((1:ℝ):ℂ)) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun x hx =>
      fun h => (show 1 < x from hx).ne' (Complex.ofReal_injective h)
  have h1 : (1:ℂ) ∈ slitPlane := by simp [mem_slitPlane_iff]
  refine (df.analyticOnNhd isOpen_slitPlane).eqOn_of_preconnected_of_frequently_eq
    (dg.analyticOnNhd isOpen_slitPlane) (starConvex_one_slitPlane.isPathConnected h1).isConnected.isPreconnected
    (show ((1:ℝ):ℂ) ∈ slitPlane by simp) (ht.frequently ?_)
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with x hx using avg_real x (zero_lt_one.trans hx)

def cg (n : ℕ) : ℂ := Gamma ((n:ℂ)+1/2) * Gamma (1/2) / Gamma ((n:ℂ)+1)

lemma avg_eq (n : ℕ) (q : ℂ) (hq : q ∈ slitPlane) :
    avg n q = cg n * q^(-((n:ℂ)+1/2)) := by
  induction n generalizing q with
  | zero =>
    have h0 : cg 0 = Real.pi := by
      simp only [cg, Nat.cast_zero, zero_add, Gamma_one, div_one, Gamma_one_half_eq]
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr Real.pi_ne_zero),
        show (1:ℂ)/2+1/2=1 by norm_num,cpow_one]
    simpa only [h0,Nat.cast_zero,zero_add] using avg_zero hq
  | succ n ih =>
    have e : avg n =ᶠ[𝓝 q] fun z : ℂ => cg n * z^(-((n:ℂ)+1/2)) := by
      filter_upwards [isOpen_slitPlane.mem_nhds hq] with z hz using ih z hz
    have h := ((hasDerivAt_id' q).cpow_const (c := -((n:ℂ)+1/2)) hq).const_mul (cg n)
    have hh := (derivative n hq).2.unique (h.congr_of_eventuallyEq e)
    have hn : (n:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hn' : (n:ℂ) + 1/2 ≠ 0 := by
      intro ht
      have hh' := congrArg Complex.re ht
      simp at hh'
      linarith [Nat.cast_nonneg (α := ℝ) n]
    apply mul_left_cancel₀ (neg_ne_zero.mpr hn)
    rw [hh, cg, cg, Nat.cast_succ, show (n:ℂ)+1+1/2=(n:ℂ)+1/2+1 by ring,
      Gamma_add_one _ hn', Gamma_add_one _ hn,
      show -((n:ℂ)+1/2+1) = -((n:ℂ)+1/2)-1 by ring]
    field_simp

lemma Qslit (t : ℤ) {y : ℝ} (hy : 0 < y) : Shim.Q t y ∈ slitPlane := by
  rw [mem_slitPlane_iff, Shim.Q]
  by_cases ht : t = 0
  · left
    simp [ht, pow_two]
    nlinarith
  · right
    simp [pow_two, ht, hy.ne']

theorem horizontal (t : ℤ) {y : ℝ} (hy : 0 < y) :
    Integrable (body 11 (Shim.Q t y)) ∧
    (∫ x : ℝ, body 11 (Shim.Q t y) x) = Shim.G * Shim.ker t y := by
  refine ⟨(derivative 11 (Qslit t hy)).1, ?_⟩
  rw [← avg, avg_eq _ _ (Qslit t hy), cg, Shim.G, Shim.ker, cpow_neg]
  norm_num

end Z05
end

open MeasureTheory Set
open scoped MatrixGroups
noncomputable section
namespace Z05

lemma partition (f : ℝ → ℂ) (hf : Integrable f) :
    (∑' n : ℤ, ∫ x in Ico (0:ℝ) 1, f (x + n)) = ∫ x, f x := by
  have hd : Pairwise (fun i j : ℤ => Disjoint (Ico (i:ℝ) (i+1)) (Ico (j:ℝ) (j+1))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨h1,h2⟩ ⟨h3,h4⟩
    rcases lt_or_gt_of_ne hij with h|h
    · have : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (show i+1 ≤ j by omega)
      linarith
    · have : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast (show j+1 ≤ i by omega)
      linarith
  have a := integral_iUnion (s := fun n : ℤ => Ico (n:ℝ) (n+1))
    (fun _ => measurableSet_Ico) hd hf.integrableOn
  rw [iUnion_Ico_intCast, setIntegral_univ] at a
  rw [a]
  refine tsum_congr fun n => ?_
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_add_right, zero_add, add_comm (1:ℝ),
      intervalIntegral.integral_of_le (by linarith), integral_Ico_eq_integral_Ioc]

def diagK (g : SL(2,ℤ)) (y x : ℝ) :=
  ((den g ((x:ℂ)+y*Complex.I) (-(x:ℂ)+y*Complex.I))^12)⁻¹

lemma det_form (g : SL(2,ℤ)) (y x : ℝ) :
    -(g 1 0 : ℂ) * den g ((x:ℂ)+y*Complex.I) (-(x:ℂ)+y*Complex.I) =
      ((g 1 0 : ℂ)*x - ((g 0 0:ℂ) - (g 1 1:ℂ))/2)^2 +
      ((g 1 0 : ℂ)*y)^2 - Complex.I * ((g 0 0:ℂ) + (g 1 1:ℂ)) * ((g 1 0 : ℂ)*y) -
      (((g 0 0:ℂ) + (g 1 1:ℂ))^2 - 4)/4 := by
  have h : (g 0 0:ℂ) * (g 1 1:ℂ) - (g 0 1:ℂ)*(g 1 0:ℂ) = 1 := by exact_mod_cast det_one g
  unfold den
  linear_combination h - (g 1 0 : ℂ)^2 * (y:ℂ)^2 * Complex.I_sq

def tilt (c : NZC) (t : ℤ) := if 0 < c.val then -t else t

lemma row_eq (c : NZC) (t : ℤ) (b : ↥(roots t c.val.natAbs)) (n : ℤ) (y x : ℝ) :
    diagK (rowG c t b n) y x =
    (c.val.natAbs : ℂ)^12 *
      body 11 (Shim.Q (tilt c t) (c.val.natAbs*y))
        ((c.val : ℝ)*(x + (if 0 < c.val then -n else n : ℤ)) - (b.val:ℝ)/2) := by
  let g := rowG c t b n
  have tr : (g 0 0:ℂ) + (g 1 1:ℂ) = (t:ℂ) := by exact_mod_cast rowG_trace c t b n
  have df : (g 0 0:ℂ) - (g 1 1:ℂ) =
      (b.val:ℂ) + 2*(c.val.natAbs:ℂ)*n := by
        have e := congrArg (Int.cast : ℤ → ℂ) (rowG_diff c t b n)
        push_cast at e
        rw [show (c.val.natAbs:ℂ) = (↑|c.val|:ℂ) by
          rw [← Int.cast_natCast,Int.natCast_natAbs]]
        exact e
  have hn : (c.val:ℂ) ≠ 0 := by exact_mod_cast c.property
  have h := det_form g y x
  rw [tr,df,show g 1 0 = c.val from rfl] at h
  have hc : ((c.val.natAbs : ℂ))^12 = (-(c.val:ℂ))^12 := by
    rcases le_total 0 c.val with hc|hc
    · rw [Even.neg_pow (by decide : Even 12)]
      exact congrArg (·^12) (by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hc])
    · exact congrArg (·^12) (by rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hc, Int.cast_neg])
  have he : Shim.Q (tilt c t) (c.val.natAbs*y) +
      (((c.val : ℝ)*(x + (if 0 < c.val then -n else n : ℤ)) - (b.val:ℝ)/2 : ℝ):ℂ)^2 =
      -(c.val:ℂ) * den g ((x:ℂ)+y*Complex.I) (-(x:ℂ)+y*Complex.I) := by
    rw [h,Shim.Q,tilt]
    split_ifs with hp
    · have hq : (c.val.natAbs:ℂ) = (c.val:ℂ) := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hp.le]
      push_cast
      rw [hq]
      ring
    · have hq : (c.val.natAbs:ℂ) = -(c.val:ℂ) := by
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (le_of_not_gt hp), Int.cast_neg]
      push_cast
      rw [hq]
      ring
  rw [body,he,mul_pow,mul_inv,hc,← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr hn)), one_mul]
  rfl

lemma rowIntegral (c : NZC) (t : ℤ) (b : ↥(roots t c.val.natAbs)) (y : ℝ) (hy : 0 < y) :
    (∑' n : ℤ, ∫ x in Ico (0:ℝ) 1, diagK (rowG c t b n) y x) =
     (c.val.natAbs:ℂ)^11 * (Shim.G * Shim.ker (tilt c t) (c.val.natAbs*y)) := by
  have hp : 0 < (c.val.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr c.property
  have hn : (c.val:ℝ) ≠ 0 := by exact_mod_cast c.property
  let f := body 11 (Shim.Q (tilt c t) (c.val.natAbs*y))
  let k := fun x : ℝ => f ((c.val:ℝ)*x - (b.val:ℝ)/2)
  have ha := horizontal (tilt c t) (mul_pos hp hy)
  have hk : Integrable k :=
    (integrable_comp_mul_left_iff (fun x : ℝ => f (x - (b.val:ℝ)/2)) hn).mpr
      (ha.1.comp_sub_right _)
  have hv : (∫ x, k x) = (c.val.natAbs:ℂ)⁻¹ * (Shim.G * Shim.ker (tilt c t) (c.val.natAbs*y)) := by
    unfold k
    rw [Measure.integral_comp_mul_left (fun x : ℝ => f (x - (b.val:ℝ)/2)),
      integral_sub_right_eq_self, abs_inv, show |(c.val:ℝ)| = (c.val.natAbs:ℝ) by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast], Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    exact congrArg _ ha.2
  have hper : (∑' n : ℤ, ∫ x in Ico (0:ℝ) 1,
      k (x + (if 0 < c.val then -n else n : ℤ))) = ∫ x, k x := by
    split_ifs with h
    · exact ((Equiv.neg ℤ).tsum_eq (fun n => ∫ x in Ico (0:ℝ) 1, k (x + (n:ℤ)))).trans
        (partition k hk)
    · exact partition k hk
  simp_rw [row_eq, integral_const_mul]
  rw [tsum_mul_left]
  change _ * (∑' n : ℤ, ∫ x in Ico (0:ℝ) 1, k (x + (if 0 < c.val then -n else n : ℤ))) = _
  rw [hper,hv]
  have hne : (c.val.natAbs:ℂ) ≠ 0 := by exact_mod_cast (Int.natAbs_pos.mpr c.property).ne'
  field_simp

end Z05
end

-- Use the Fourier expansion before the Mellin integral on the parabolic rows.
namespace Z05

open MeasureTheory Complex
open UpperHalfPlane hiding I

noncomputable def para (y : ℝ) :=
  2 * ∑' b : ℤ, (((2 : ℂ)*y*Complex.I + (b : ℂ))^12)⁻¹

noncomputable def paraA : ℂ :=
  2 * ((-2 * (Real.pi : ℂ) * I)^12 / (Nat.factorial 11 : ℂ))

noncomputable def paraP (n : ℕ) : ℝ := 4 * Real.pi * n

theorem para_expansion (y : ℝ) (hy : 0 < y) :
    HasSum (fun n : ℕ => paraA * (n : ℂ)^11 * Real.exp (-paraP n * y)) (para y) := by
  let z : ℍ := ⟨(2 : ℂ)*y*I, by simp [mul_im]; positivity⟩
  have hz : (z : ℂ) = 2*y*I := rfl
  let q := Complex.exp (2 * (Real.pi : ℂ) * I * z)
  have hq : Summable (fun n : ℕ => (n : ℂ)^11 * q^n) := by
    simpa only [PNat.one_coe, Nat.cast_one, mul_one, q] using summable_pow_mul_cexp 11 1 z
  have he : para y = paraA * ∑' n : ℕ, (n : ℂ)^11 * q^n := by
    have h := EisensteinSeries.qExpansion_identity (k := 11) (by decide) z
    simp only [one_div, hz, show 11 + 1 = (12 : ℕ) by decide] at h
    rw [para, h, paraA]
    exact (mul_assoc _ _ _).symm
  rw [he]
  refine HasSum.congr_fun (hq.hasSum.mul_left paraA) (fun n => ?_)
  rw [← mul_assoc]
  congr 1
  unfold q paraP
  rw [← Complex.exp_nat_mul, ofReal_exp, hz]
  push_cast
  congr 1
  ring_nf
  rw [I_sq]
  ring

theorem para_coeff {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    paraA * (n : ℂ)^11 / (paraP n : ℂ)^(s+11) =
      paraA / (↑(4*Real.pi) : ℂ)^(s+11) * (1/(n : ℂ)^s) := by
  by_cases hn : n = 0
  · have hs' : s ≠ 0 := by intro h; norm_num [h] at hs
    simp [hn, Complex.zero_cpow hs']
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [paraP, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity)
    (Nat.cast_nonneg n), Complex.ofReal_natCast, Complex.cpow_add _ _ hn',
    Complex.cpow_ofNat, ← mul_assoc, mul_div_mul_right _ _ (pow_ne_zero _ hn')]
  ring

theorem para_summable {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ => ‖paraA * (n : ℂ)^11‖ / (paraP n) ^ (s+11).re := by
  refine ((Real.summable_one_div_nat_rpow.mpr hs).mul_left
    ‖paraA / (↑(4*Real.pi) : ℂ)^(s+11)‖).congr (fun n => ?_)
  by_cases hn : n = 0
  · simp [hn, Real.zero_rpow (show s.re ≠ 0 by linarith)]
  have hp : 0 < paraP n := by unfold paraP; positivity
  have h := congrArg norm (para_coeff hs n)
  rw [norm_mul (paraA / _), norm_div, norm_div (1 : ℂ), norm_one,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
    Complex.norm_cpow_eq_rpow_re_of_pos hp] at h
  exact h.symm

theorem para_scalar (s : ℂ) :
    paraA / (↑(4*Real.pi) : ℂ)^(s+11) =
      1 / ((2 : ℂ)^(2*s+9) * (Real.pi : ℂ)^(s-1) * Complex.Gamma 12) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I^12 = 1 := by rw [show 12 = 2*6 by decide, pow_mul, I_sq]; norm_num
  have ha : paraA = 2 * (2 * (Real.pi : ℂ))^12 / Complex.Gamma 12 := by
    rw [paraA, mul_pow, hI, mul_one, Complex.Gamma_ofNat_eq_factorial 11]
    ring
  have h4 : (↑(4 : ℝ) : ℂ)^(s+11) = (2 : ℂ)^(2*s+9) * (2 : ℂ)^13 := by
    have hh := Complex.natCast_cpow_natCast_mul 2 2 (s+11)
    norm_num at hh
    rw [Complex.ofReal_ofNat, ← hh, show 2*(s+11) = (2*s+9)+13 by ring,
      Complex.cpow_add _ _ (by norm_num), Complex.cpow_ofNat]
  have hπ : (Real.pi : ℂ)^(s+11) = (Real.pi : ℂ)^(s-1) * (Real.pi : ℂ)^12 := by
    rw [show s+11 = (s-1)+12 by ring, Complex.cpow_add _ _ hpi, Complex.cpow_ofNat]
  rw [ha, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num) Real.pi_pos.le,
    h4, hπ, div_div]
  have hx : 2 * (2 * (Real.pi : ℂ))^12 ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hpi))
  rw [show Complex.Gamma 12 * (2^(2*s+9) * 2^13 * ((Real.pi : ℂ)^(s-1) * (Real.pi : ℂ)^12)) =
    1 * ((2 : ℂ)^(2*s+9) * (Real.pi : ℂ)^(s-1) * Complex.Gamma 12) *
      (2 * (2 * (Real.pi : ℂ))^12) by ring, one_mul, mul_comm _ (2 * (2 * (Real.pi : ℂ))^12),
    div_mul_eq_div_div, div_self hx]

theorem parabolic {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun y : ℝ => (y : ℂ)^(s+10) * para y) (Set.Ioi 0) ∧
    (riemannZeta (2*s) / riemannZeta s) *
        (∫ y : ℝ in Set.Ioi 0, (y : ℂ)^(s+10) * para y) =
      Complex.Gamma (s+11) * riemannZeta (2*s) /
        ((2 : ℂ)^(2*s+9) * (Real.pi : ℂ)^(s-1) * Complex.Gamma 12) := by
  have hp (n : ℕ) : paraA * (n : ℂ)^11 = 0 ∨ 0 < paraP n := by
    by_cases h : n = 0
    · left; simp [h]
    · right; unfold paraP; positivity
  have hs' : 0 < (s+11).re := by norm_num; linarith
  have ht : s + 11 - 1 = s + 10 := by ring
  have hi := DeltaRankin.mellinInt hp hs' para_expansion (para_summable hs)
  rw [ht] at hi
  refine ⟨hi, ?_⟩
  have hm := (hasSum_mellin hp hs' para_expansion (para_summable hs)).tsum_eq
  simp only [mellin, smul_eq_mul, ht, mul_div_assoc (Complex.Gamma _),
    para_coeff hs, tsum_mul_left, ← zeta_eq_tsum_one_div_nat_cpow hs] at hm
  rw [← hm, para_scalar]
  have hz := riemannZeta_ne_zero_of_one_lt_re hs
  field_simp

end Z05

-- Evaluate the exceptional traces by continuing the beta integral.
namespace Z05

open Set MeasureTheory Complex Filter Topology

noncomputable section

def bk (u : ℂ) (b : ℝ) (z : ℂ) (y : ℝ) :=
  (y : ℂ)^(u-1) * (z+y)^(-(b : ℂ))

def bk' (u : ℂ) (b : ℝ) (z : ℂ) (y : ℝ) :=
  (y : ℂ)^(u-1) * (-(b : ℂ) * (z+y)^(-(b : ℂ)-1) * 1)

def sect (e : ℝ) := {z : ℂ | 1 < z.re + e * z.im}

lemma sect_open (e : ℝ) : IsOpen (sect e) :=
  isOpen_lt continuous_const (continuous_re.add (continuous_const.mul continuous_im))

lemma sect_cvx (e : ℝ) : Convex ℝ (sect e) :=
  convex_halfSpace_gt (reLm + e • imLm).isLinear 1

lemma sect_slit {e : ℝ} {z : ℂ} (hz : z ∈ sect e) : z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  change 1 < z.re + e * z.im at hz
  by_cases h : z.im = 0
  · rw [h, mul_zero, add_zero] at hz
    exact Or.inl (zero_lt_one.trans hz)
  exact Or.inr h

lemma sect_add {e : ℝ} {z : ℂ} (hz : z ∈ sect e) {y : ℝ} (hy : 0 < y) :
    z+y ∈ sect e := by
  simp only [sect, mem_ofPred_eq, add_re, ofReal_re, add_im, ofReal_im, add_zero] at *
  linarith

lemma sect_norm {e : ℝ} (he : |e| = 1) {z : ℂ} (hz : z ∈ sect e) (y : ℝ) :
    (1+y)/2 ≤ ‖z+y‖ := by
  have h := Complex.re_le_norm (z+y)
  have h' := Complex.abs_im_le_norm (z+y)
  have ha : e * (z+y).im ≤ ‖z+y‖ :=
    (le_abs_self _).trans (by rw [abs_mul, he, one_mul]; exact h')
  change 1 < z.re + e * z.im at hz
  simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero] at ha h
  linarith

lemma beta_dom {e b : ℝ} (he : |e| = 1) (hb : 0 < b) {z : ℂ} (hz : z ∈ sect e)
    (u : ℂ) {y : ℝ} (hy : 0 < y) :
    ‖bk u b z y‖ ≤ ((2:ℝ)^(-b))⁻¹ * ‖GouBetaIoi.integrand u b y‖ := by
  have hn (w : ℂ) : ‖w ^ (-(b:ℂ))‖ = ‖w‖ ^ (-b) := by
    rw [← Complex.ofReal_neg, Complex.norm_cpow_real]
  have hw : ‖1+(y:ℂ)‖ = 1+y := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg]
    positivity
  unfold bk GouBetaIoi.integrand
  rw [norm_mul, norm_mul, hn, hn, hw]
  have h := Real.rpow_le_rpow_of_nonpos (by positivity) (sect_norm he hz y) (neg_nonpos.mpr hb.le)
  rw [Real.div_rpow (by positivity) (by positivity)] at h
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)

lemma beta_dom' {e b : ℝ} (he : |e| = 1) (hb : 0 < b) {z : ℂ} (hz : z ∈ sect e)
    (u : ℂ) {y : ℝ} (hy : 0 < y) :
    ‖bk' u b z y‖ ≤ (2*b*((2:ℝ)^(-b))⁻¹) * ‖GouBetaIoi.integrand u b y‖ := by
  have hle : 1/2 ≤ ‖z+y‖ := by linarith [sect_norm he hz y]
  have hp : 0 < ‖z+y‖ := by linarith
  have hn := norm_pos_iff.mp hp
  have eq : bk' u b z y = -(b:ℂ) * bk u b z y / (z+y) := by
    unfold bk' bk
    rw [cpow_sub _ _ hn, cpow_one]
    ring
  rw [eq, norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hb.le]
  calc
    _ ≤ b * ‖bk u b z y‖ / (1 / 2) := by gcongr
    _ ≤ b * (((2:ℝ)^(-b))⁻¹ * ‖GouBetaIoi.integrand u b y‖) / (1 / 2) := by
      gcongr
      exact beta_dom he hb hz u hy
    _ = _ := by ring

lemma beta_diff {e b : ℝ} (he : |e| = 1) {u : ℂ} (hu : 0 < u.re) (hub : u.re < b) :
    DifferentiableOn ℂ (fun z => ∫ y in Ioi (0 : ℝ), bk u b z y) (sect e) := by
  have hb := hu.trans hub
  have hi : IntegrableOn (GouBetaIoi.integrand u b) (Ioi 0) :=
    GouBetaIoi.beta_integrable hu (by simpa using hub)
  intro z hz
  have hm (w : ℂ) : Measurable (bk u b w) := by unfold bk; fun_prop
  have hm' : Measurable (bk' u b z) := by unfold bk'; fun_prop
  have hi' : IntegrableOn (bk u b z) (Ioi 0) := by
    refine (hi.norm.const_mul (((2:ℝ)^(-b))⁻¹)).mono' (hm z).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact beta_dom he hb hz u hy
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := bk u b) (F' := bk' u b)
    ((sect_open e).mem_nhds hz) (Eventually.of_forall fun w => (hm w).aestronglyMeasurable)
    hi' hm'.aestronglyMeasurable ?_ (hi.norm.const_mul (2*b*((2:ℝ)^(-b))⁻¹)) ?_).2.differentiableAt.differentiableWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    intro w hw
    exact beta_dom' he hb hw u hy
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  intro w hw
  exact (((hasDerivAt_id' w).add_const (y:ℂ)).cpow_const
    (c := -(b : ℂ)) (sect_slit (sect_add hw hy))).const_mul ((y : ℂ)^(u-1))

lemma beta_positive {b : ℝ} {u : ℂ} (hu : 0 < u.re) (hub : u.re < b) {x : ℝ} (hx : 0 < x) :
    (∫ y in Ioi (0:ℝ), bk u b x y) =
      (x:ℂ)^(u-b) * (Gamma u * Gamma (b-u) / Gamma b) := by
  have sub := integral_comp_mul_left_Ioi' (bk u b x) 0 hx
  rw [mul_zero, Complex.real_smul] at sub
  rw [← sub, ← GouBetaIoi.beta_eq_gamma hu (show u.re < (b:ℂ).re by simpa using hub),
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro y hy
  have hy' : 0 < y := hy
  have hx' := Complex.ofReal_ne_zero.mpr hx.ne'
  have eq : (x:ℂ) + ↑(x*y) = (x:ℂ) * ((1 + y : ℝ) : ℂ) := by push_cast; ring
  dsimp only [bk, GouBetaIoi.integrand]
  rw [eq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le hy'.le,
    Complex.mul_cpow_ofReal_nonneg hx.le (by positivity), Complex.ofReal_add, Complex.ofReal_one]
  have he : (x:ℂ)^(u-b) = (x:ℂ) * (x:ℂ)^(u-1) * (x:ℂ)^(-(b:ℂ)) := by
    rw [show u - (b:ℂ) = 1 + (u-1) + -(b:ℂ) by ring, cpow_add _ _ hx',
      cpow_add _ _ hx', cpow_one]
  rw [he]
  ring

lemma beta_complex {e b : ℝ} (he : |e| = 1) {u : ℂ} (hu : 0 < u.re) (hub : u.re < b)
    {z : ℂ} (hz : z ∈ sect e) :
    (∫ y in Ioi (0:ℝ), bk u b z y) =
      z^(u-b) * (Gamma u * Gamma (b-u) / Gamma b) := by
  have hd : DifferentiableOn ℂ (fun w : ℂ => w^(u-b) * (Gamma u * Gamma (b-u) / Gamma b))
      (sect e) := by
    intro w hw
    exact (((differentiableAt_id (𝕜 := ℂ)).cpow_const (sect_slit hw)).mul_const _).differentiableWithinAt
  have ht : Tendsto Complex.ofReal (𝓝[>] (2:ℝ)) (𝓝[≠] ((2:ℝ):ℂ)) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun x hx =>
      fun h => (show 2 < x from hx).ne' (Complex.ofReal_injective h)
  refine ((beta_diff he hu hub).analyticOnNhd (sect_open e)).eqOn_of_preconnected_of_frequently_eq
    (hd.analyticOnNhd (sect_open e)) (sect_cvx e).isPreconnected
    (show ((2:ℝ):ℂ) ∈ sect e by norm_num [sect]) (ht.frequently ?_) hz
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact beta_positive hu hub (by linarith [show 2 < x from hx])

lemma scale_cpow {x : ℝ} (hx : 0 < x) (z s : ℂ) :
    ((x:ℂ)*z)^s = (x:ℂ)^s * z^s :=
  Complex.mul_cpow (by rw [arg_ofReal_of_nonneg hx.le, zero_add]; exact arg_mem_Ioc z) _

lemma reduce_exceptional (s : ℂ) (t : ℤ) (ht : t^2 = 4) :
    Shim.I t s = Shim.G * ∫ y in Ioi (0:ℝ), bk (s-1/2) (23/2) (I*t) y := by
  unfold Shim.I
  apply congrArg (Shim.G * ·)
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro y hy
  have hy' : 0 < y := hy
  have hq : Shim.Q t y = (y:ℂ) * (I*t+y) := by
    have he : (t:ℂ)^2 = 4 := by exact_mod_cast ht
    unfold Shim.Q
    rw [he]
    ring
  dsimp only [bk]
  rw [hq, scale_cpow hy', div_mul_eq_div_div, ← cpow_sub _ _ (ofReal_ne_zero.mpr hy'.ne'),
    show s + 10 - 23 / 2 = s - 1/2 - 1 by ring]
  push_cast
  rw [cpow_neg, div_eq_mul_inv]

lemma eval_exceptional (s : ℂ) (hs : 1 < s.re) (hs' : s.re < 2)
    (t : ℤ) (ht : t^2 = 4) (e : ℝ) (he : |e| = 1) (h : I*t ∈ sect e) :
    Shim.I t s = Shim.G * ((I*t)^(s-12) *
      (Gamma (s-1/2) * Gamma (12-s) / Gamma (23/2))) := by
  have hu : 0 < (s-1/2).re := by rw [sub_re]; norm_num; linarith
  have hb : (s-1/2).re < (23/2:ℝ) := by rw [sub_re]; norm_num; linarith
  rw [reduce_exceptional s t ht, beta_complex he hu hb h]
  push_cast
  rw [show s - 1/2 - 23/2 = s-12 by ring, show 23/2-(s-1/2) = 12-s by ring]

lemma angle_sum (s : ℂ) :
    (I*(2:ℤ))^(s-12) + (I*(-2:ℤ))^(s-12) =
      (2:ℂ)^(s-12) * (2 * Complex.cos ((Real.pi : ℂ)*s/2)) := by
  have hp : 0 < (2:ℝ) := by norm_num
  rw [show I*(2:ℤ) = ((2:ℝ):ℂ)*I by push_cast; ring,
      show I*(-2:ℤ) = ((2:ℝ):ℂ)*(-I) by push_cast; ring,
      scale_cpow hp, scale_cpow hp, ← mul_add, Complex.ofReal_ofNat]
  congr 1
  rw [cpow_def_of_ne_zero I_ne_zero, cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero),
    Complex.log_I, Complex.log_neg_I]
  have hc : Complex.cos ((Real.pi : ℂ)*(s-12)/2) = Complex.cos ((Real.pi : ℂ)*s/2) := by
    rw [show (Real.pi : ℂ)*(s-12)/2 =
      (Real.pi : ℂ)*s/2 - ((3:ℤ):ℂ)*(2*(Real.pi : ℂ)) by push_cast; ring,
      Complex.cos_sub_int_mul_two_pi]
  rw [← hc, Complex.cos, show (Real.pi : ℂ)/2 * I * (s-12) =
    ((Real.pi : ℂ)*(s-12)/2)*I by ring, show -((Real.pi : ℂ)/2)*I*(s-12) =
    -((Real.pi : ℂ)*(s-12)/2)*I by ring]
  ring

theorem exceptional (s : ℂ) (hs : 1 < s.re) (hs' : s.re < 2) :
    Shim.I 2 s + Shim.I (-2) s = 2 * (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * s / 2) *
      Complex.Gamma (s-1/2) * Complex.Gamma (12-s) * (2 : ℂ)^(s-12) /
        (Complex.Gamma 12 * Complex.Gamma (1/2)) := by
  rw [eval_exceptional s hs hs' 2 (by norm_num) 1 (by norm_num) (by norm_num [sect]),
    eval_exceptional s hs hs' (-2) (by norm_num) (-1) (by norm_num) (by norm_num [sect]),
    ← mul_add, ← add_mul, angle_sum, Shim.G]
  have hpi : Gamma (1/2) ^ 2 = (Real.pi : ℂ) := by
    rw [sq, Complex.Gamma_one_half_eq, ← cpow_add _ _ (ofReal_ne_zero.mpr Real.pi_pos.ne'),
      show (1/2:ℂ) + 1/2 = 1 by norm_num, cpow_one]
  have h1 : Gamma (1/2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have h2 : Gamma (23/2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have h3 : Gamma 12 ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  field_simp
  rw [hpi]

end
end Z05

-- For discriminant zero, sort the roots by the reduced denominator.
namespace Z05

open Finset Complex

noncomputable section

def powDiv (k n : ℕ) := n.divisors.filter fun d => d^k ∣ n
def pCoeff (k n : ℕ) := ∑ d ∈ powDiv k n, d.totient

lemma rho_zero_disc (t : ℤ) (ht : t^2 = 4) (q : ℕ) :
    Shim.rho t q = ((range q).filter fun x => q ∣ x^2).card := by
  have hc (b : ℕ) :
      Int.ModEq (4*(q:ℤ)) ((b:ℤ)^2+4) (t^2) ↔ 4*q ∣ b^2 := by
    rw [Int.modEq_iff_dvd, ht, show 4 - ((b:ℤ)^2+4) = -((b:ℤ)^2) by ring, dvd_neg]
    exact_mod_cast Iff.rfl
  have hd (x : ℕ) : 4*q ∣ (2*x)^2 ↔ q ∣ x^2 := by
    rw [mul_pow, show 2^2 = (4:ℕ) by norm_num, Nat.mul_dvd_mul_iff_left (by norm_num)]
  have he (b : ℕ) (hb : 4*q ∣ b^2) : 2 ∣ b :=
    Nat.prime_two.dvd_of_dvd_pow ((dvd_mul_of_dvd_left (by decide : 2 ∣ 4) q).trans hb)
  unfold Shim.rho
  symm
  apply Finset.card_bij (fun x _ => 2*x)
  · intro x hx
    refine mem_filter.mpr ⟨mem_range.mpr ?_, (hc _).mpr ((hd x).mpr (mem_filter.mp hx).2)⟩
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp (mem_filter.mp hx).1) (by decide)
  · intro x _ y _ h
    exact Nat.mul_left_cancel (by decide) h
  · intro b hb
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hb
    have h := (hc b).mp h₂
    obtain ⟨x, rfl⟩ := he b h
    exact ⟨x, mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp h₁; omega),
      (hd x).mp h⟩, rfl⟩

lemma square_gcd {q : ℕ} (hq : 0 < q) (x : ℕ) :
    q ∣ x^2 ↔ (q / q.gcd x)^2 ∣ q := by
  have hd := Nat.gcd_dvd_left q x
  have hc := Nat.div_dvd_of_dvd hd
  rw [sq, sq, ← Nat.dvd_div_iff_mul_dvd hc, Nat.div_div_self hd hq.ne']
  constructor
  · intro h
    have he : x * x ≡ 0 * x [MOD q] := by rw [zero_mul, Nat.modEq_zero_iff_dvd]; exact h
    exact Nat.dvd_gcd hc (Nat.modEq_zero_iff_dvd.mp (he.cancel_right_div_gcd hq))
  · intro h
    have hx := h.trans (Nat.gcd_dvd_right q x)
    have h₁ := (Nat.div_dvd_iff_dvd_mul hd (Nat.gcd_pos_of_pos_left x hq)).mp hx
    exact h₁.trans (mul_dvd_mul_right (Nat.gcd_dvd_right q x) x)

lemma rho_coeff (t : ℤ) (ht : t^2 = 4) (q : ℕ) : Shim.rho t q = pCoeff 2 q := by
  rw [rho_zero_disc t ht]
  by_cases hq : q = 0
  · simp [hq,pCoeff,powDiv]
  let S := (range q).filter fun x => q ∣ x^2
  have hmap : Set.MapsTo (Nat.gcd q) (S : Set ℕ) (q.divisors : Set ℕ) :=
    fun x _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q x, hq⟩
  change S.card = _
  rw [Finset.card_eq_sum_card_fiberwise hmap, pCoeff, powDiv, Finset.sum_filter,
    ← Nat.sum_div_divisors q (fun d => if d^2 ∣ q then d.totient else 0)]
  refine sum_congr rfl ?_
  intro d hd
  by_cases h : (q/d)^2 ∣ q
  · rw [ite_eq_left h, Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd)]
    apply congrArg Finset.card
    ext x
    simp only [S, mem_filter, square_gcd (Nat.pos_of_ne_zero hq)]
    exact ⟨fun a => ⟨a.1.1,a.2⟩, fun a => ⟨⟨a.1,a.2.symm ▸ h⟩,a.2⟩⟩
  rw [ite_eq_right h, card_eq_zero, filter_eq_empty_iff]
  intro x hx hd'
  apply h
  rw [← hd']
  exact (square_gcd (Nat.pos_of_ne_zero hq) x).mp (mem_filter.mp hx).2

lemma pCoeff_one (q : ℕ) : pCoeff 1 q = q := by
  have h : powDiv 1 q = q.divisors := by
    apply filter_eq_self.mpr
    intro d hd
    rw [pow_one]
    exact Nat.dvd_of_mem_divisors hd
  rw [pCoeff, h, Nat.sum_totient]

def tf (s : ℂ) (n : ℕ) : ℂ := (n.totient:ℂ) * Shim.X n s
def zf (s : ℂ) (n : ℕ) : ℂ := Shim.X n s
def cf (k : ℕ) (s : ℂ) (n : ℕ) : ℂ := (pCoeff k n:ℂ) * Shim.X n s

lemma zf_has {s : ℂ} (hs : 1 < s.re) : HasSum (zf s) (riemannZeta s) := by
  rw [zeta_eq_tsum_one_div_nat_cpow hs]
  exact (Complex.summable_one_div_nat_cpow.mpr hs).hasSum.congr_fun
    fun n => by simp [zf, Shim.X, cpow_neg]

lemma shifted (s : ℂ) (hs : s ≠ 1) (n : ℕ) : (n:ℂ) * Shim.X n s = zf (s-1) n := by
  unfold zf Shim.X
  by_cases hn : n = 0
  · subst n
    simp only [Nat.cast_zero, zero_mul]
    rw [zero_cpow (neg_ne_zero.mpr (sub_ne_zero.mpr hs))]
  rw [show -(s-1) = 1 + -s by ring, cpow_add _ _ (by exact_mod_cast hn), cpow_one]

lemma tf_sum {s : ℂ} (hs : 1 < (s-1).re) : Summable (tf s) := by
  have h1 : s ≠ 1 := by intro h; norm_num [h] at hs
  refine Summable.of_norm_bounded (zf_has hs).summable.norm ?_
  intro n
  rw [← shifted s h1 n, tf, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le n) (norm_nonneg _)

def multIdx (k : ℕ) (p : ℕ × ℕ) := p.1^k * p.2

def pairEquiv (k : ℕ) (hk : k ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    ↥(powDiv k n) ≃ ↥((multIdx k) ⁻¹' {n}) where
  toFun d := ⟨(d.val, n/d.val^k), Nat.mul_div_cancel' (mem_filter.mp d.property).2⟩
  invFun p := ⟨p.val.1, by
    have h : p.val.1^k * p.val.2 = n := p.property
    have hd : p.val.1^k ∣ n := ⟨_,h.symm⟩
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_pow_self _ hk).trans hd,hn⟩,hd⟩⟩
  left_inv _ := rfl
  right_inv p := by
    have h : p.val.1^k * p.val.2 = n := p.property
    have hp : p.val.1^k ≠ 0 := by intro he; rw [he,zero_mul] at h; exact hn h.symm
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact (Nat.eq_div_of_mul_eq_left hp ((mul_comm _ _).trans h)).symm

lemma tf_mul_zf (k : ℕ) (s : ℂ) (p : ℕ × ℕ) :
    tf ((k:ℂ)*s) p.1 * zf s p.2 = (p.1.totient:ℂ) * Shim.X (multIdx k p) s := by
  unfold tf zf Shim.X multIdx
  rw [show -((k:ℂ)*s) = (k:ℂ)*(-s) by ring, natCast_cpow_natCast_mul,
    Nat.cast_mul, natCast_mul_natCast_cpow, Nat.cast_pow, mul_assoc]

lemma fibre (k : ℕ) (hk : k ≠ 0) (s : ℂ) (hs : s ≠ 0) (n : ℕ) :
    cf k s n = ∑' p : ↥((multIdx k) ⁻¹' {n}), tf ((k:ℂ)*s) p.val.1 * zf s p.val.2 := by
  by_cases hn : n = 0
  · subst n
    have hv : ∀ p : ↥((multIdx k) ⁻¹' {0}), tf ((k:ℂ)*s) p.val.1 * zf s p.val.2 = 0 := by
      intro p
      have hp : p.val.1^k * p.val.2 = 0 := p.property
      rcases mul_eq_zero.mp hp with h|h
      · have he : p.val.1 = 0 := by by_contra hne; exact pow_ne_zero _ hne h
        simp [tf,he]
      simp [zf, Shim.X, h, hs]
    simp [cf,pCoeff,powDiv,hv]
  rw [← (pairEquiv k hk n hn).tsum_eq, cf, pCoeff, Nat.cast_sum, Finset.sum_mul,
    ← Finset.tsum_subtype' (powDiv k n) (fun d => (d.totient:ℂ) * Shim.X n s)]
  apply tsum_congr
  intro d
  rw [tf_mul_zf, show multIdx k (pairEquiv k hk n hn d).val = n from
    (pairEquiv k hk n hn d).property]
  rfl

lemma cf_sum (k : ℕ) (hk : k ≠ 0) (s : ℂ) (hs : 1 < s.re)
    (hs' : 1 < ((k:ℂ)*s-1).re) :
    HasSum (cf k s) ((∑' n, tf ((k:ℂ)*s) n) * riemannZeta s) := by
  have ht := tf_sum hs'
  have hz := zf_has hs
  have hm := ht.hasSum.mul hz (summable_mul_of_summable_norm ht.norm hz.summable.norm)
  exact (hm.tsum_fiberwise (multIdx k)).congr_fun (fibre k hk s (ne_zero_of_one_lt_re hs))

theorem sq_ds (t : ℤ) (ht : t^2 = 4) (s : ℂ) (hs : 1 < s.re) :
    Summable (Shim.ds t s) ∧ riemannZeta (2*s) / riemannZeta s *
      (∑' n, Shim.ds t s n) = riemannZeta (2*s-1) := by
  have h2 : 1 < (2*s).re := by simp; linarith
  have h2' : 1 < (2*s-1).re := by simp; linarith
  have h2n : 2*s ≠ 1 := by intro h; simp [h] at h2
  have he : HasSum (cf 2 s) ((∑' n, tf (2*s) n) * riemannZeta s) := by
    simpa only [Nat.cast_ofNat] using cf_sum 2 (by decide) s hs (by simpa using h2')
  have h1 : HasSum (cf 1 (2*s)) ((∑' n, tf (2*s) n) * riemannZeta (2*s)) := by
    simpa only [Nat.cast_one, one_mul] using cf_sum 1 (by decide) (2*s) h2 (by simpa using h2')
  have hv : (∑' n, tf (2*s) n) * riemannZeta (2*s) = riemannZeta (2*s-1) := by
    apply h1.unique
    exact (zf_has h2').congr_fun fun n => by rw [cf,pCoeff_one,shifted _ h2n]
  have hd : HasSum (Shim.ds t s) ((∑' n, tf (2*s) n) * riemannZeta s) := by
    rw [← hasSum_nat_add_iff' 1, sum_range_one, show cf 2 s 0 = 0 by simp [cf,pCoeff,powDiv],
      sub_zero] at he
    exact he.congr_fun fun n => by rw [Shim.ds_eq, Shim.raw, rho_coeff t ht]; rfl
  refine ⟨hd.summable, ?_⟩
  rw [hd.tsum_eq, ← hv]
  have hne := riemannZeta_ne_zero_of_one_le_re hs.le
  field_simp

end
end Z05

-- Absolute convergence after horizontal integration. Bounds adapted from the verified work of quietsmile.
namespace Z05

open MeasureTheory Set Filter

noncomputable def vterm (t : ℤ) (s : ℂ) (n : ℕ) (y : ℝ) :=
  (y:ℂ)^(s+10) * ((Shim.frozen t (n+1):ℂ) * ((n:ℂ)+1)^11 *
    (Shim.G * Shim.ker t (((n:ℝ)+1)*y)))

noncomputable def vcore (t : ℤ) (s : ℂ) (y : ℝ) :=
  (y : ℂ)^(s+10) * (Shim.G * Shim.ker t y)

theorem vterm_scale (t : ℤ) (s : ℂ) (n : ℕ) (y : ℝ) (hy : 0 < y) :
    vterm t s n y = (Shim.ds t s n * ((n : ℂ)+1)) * vcore t s (((n:ℝ)+1)*y) := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hp : ((n : ℂ)+1)^s ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hn]
  rw [vterm, Shim.ds, vcore, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (by positivity) hy.le, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one, Complex.cpow_add _ _ hn,
    Complex.cpow_ofNat, Complex.cpow_neg]
  field_simp

theorem vcore_power (t : ℤ) (s : ℂ) (y a : ℝ) (hy : 0 < y) (ha : y^a ≤ ‖Shim.Q t y‖) :
    ‖vcore t s y‖ ≤ ‖Shim.G‖ * y^((s+10).re - a*(23/2)) := by
  rw [vcore, Shim.ker, norm_mul, norm_mul, norm_inv,
    Complex.norm_cpow_eq_rpow_re_of_pos hy, show (23/2:ℂ) = ((23/2:ℝ):ℂ) by push_cast; rfl,
    Complex.norm_cpow_real, Real.rpow_sub hy, Real.rpow_mul hy.le]
  have hb : (‖Shim.Q t y‖^(23/2:ℝ))⁻¹ ≤ ((y^a)^(23/2:ℝ))⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow (by positivity) ha (by norm_num))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (norm_nonneg Shim.G)) (Real.rpow_nonneg hy.le (s+10).re)).trans_eq ?_
  ring

theorem vcore_int (t : ℤ) (s : ℂ) (hs : 1 < s.re) (hs' : s.re < 2) :
    IntegrableOn (vcore t s) (Set.Ioi 0) := by
  have hm : Measurable (vcore t s) := by unfold vcore Shim.ker Shim.Q; fun_prop
  have hq (y : ℝ) :
      ‖Shim.Q t y‖^2 = y^4 + 2*y^2 + ((t:ℝ)*y)^2 / 2 + ((t:ℝ)^2-4)^2 / 16 := by
    rw [Shim.Q_norm]
    ring
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  apply IntegrableOn.union
  · have hi : IntegrableOn (fun y : ℝ => y^((s+10).re - 1*(23/2))) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num; linarith)
    refine (hi.const_mul ‖Shim.G‖).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    apply vcore_power t s y 1 hy.1
    rw [Real.rpow_one]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hq]
    nlinarith only [sq_nonneg (y^2), sq_nonneg y, sq_nonneg ((t:ℝ)*y),
      sq_nonneg ((t:ℝ)^2-4)]
  · have hi : IntegrableOn (fun y : ℝ => y^((s+10).re - 2*(23/2))) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num; linarith) zero_lt_one
    refine (hi.const_mul ‖Shim.G‖).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    apply vcore_power t s y 2 (zero_lt_one.trans hy)
    rw [Real.rpow_two]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hq]
    nlinarith only [sq_nonneg y, sq_nonneg ((t:ℝ)*y), sq_nonneg ((t:ℝ)^2-4)]

noncomputable def vcost (t : ℤ) (s : ℂ) :=
  ∫ y in Ioi (0:ℝ), ‖vcore t s y‖

theorem vcost_nonneg (t : ℤ) (s : ℂ) : 0 ≤ vcost t s :=
  integral_nonneg (fun _ => norm_nonneg _)

theorem vterm_norm (t : ℤ) (s : ℂ) (n : ℕ) :
    (∫ y in Ioi (0:ℝ), ‖vterm t s n y‖) = ‖Shim.ds t s n‖ * vcost t s := by
  have hp : 0 < (n : ℝ) + 1 := by positivity
  have hn : ‖(n : ℂ)+1‖ = (n : ℝ)+1 := by
    simpa using Complex.norm_of_nonneg hp.le
  calc
    _ = ∫ y in Ioi (0:ℝ), ‖Shim.ds t s n‖ * ((n:ℝ)+1) *
        ‖vcore t s (((n:ℝ)+1)*y)‖ := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
      rw [vterm_scale t s n y hy, norm_mul, norm_mul, hn]
    _ = _ := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi (fun y => ‖vcore t s y‖) _ hp,
        mul_zero, smul_eq_mul, vcost]
      field_simp

-- This estimate and the divisor majorant below adapt Shim.I_bound and
-- Shim.raw_sum by quietsmile, Shimura1975NonsquareDiscriminantSeries.
theorem vcost_bound {t : ℤ} (ht : t^2 ≠ 4) {s : ℂ} (hs : 1 < s.re) (hs' : s.re < 2) :
    vcost t s ≤ Shim.Iconst / (Shim.A t)^4 := by
  have ha := Shim.A_pos t
  have hL := Shim.Lpos
  have hi := (integrable_inv_one_add_sq.const_mul
    (‖Shim.G‖ * (Shim.L / Shim.A t ^ 4))).integrableOn (s := Ioi 0)
  refine (integral_mono_ae (vcore_int t s hs hs').norm hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    change 0 < y at hy
    have hb := Shim.A_pos y
    have hnum : y ^ (s+10).re ≤ Shim.A y ^ 6 := by
      rcases le_total y 1 with h|h
      · exact (Real.rpow_le_rpow_of_exponent_ge hy h
          (show (0:ℝ) ≤ (s+10).re by norm_num; linarith)).trans
          ((Real.rpow_zero y).le.trans (one_le_pow₀ (Shim.A_ge y)))
      · refine (Real.rpow_le_rpow_of_exponent_le h
          (show (s+10).re ≤ (12:ℝ) by norm_num; linarith)).trans ?_
        rw [Real.rpow_ofNat, show y^12 = (y^2)^6 by ring]
        exact pow_le_pow_left₀ (sq_nonneg _) (Shim.sqA y) _
    change ‖vcore t s y‖ ≤ ‖Shim.G‖ * (Shim.L / Shim.A t ^ 4) * (Shim.A y)⁻¹
    rw [vcore, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
    refine (mul_le_mul hnum (mul_le_mul_of_nonneg_left (Shim.ker_est ht y)
      (norm_nonneg _)) (by positivity) (by positivity)).trans_eq ?_
    field_simp
  · rw [integral_const_mul, Shim.Iconst]
    ring

theorem vterm_int (t : ℤ) (s : ℂ) (n : ℕ) (hs : 1 < s.re) (hs' : s.re < 2) :
    IntegrableOn (vterm t s n) (Ioi 0) := by
  have hp : 0 < (n : ℝ) + 1 := by positivity
  have hi := (integrableOn_Ioi_comp_mul_left_iff (vcore t s) 0 hp).mpr
    (by rw [mul_zero]; exact vcore_int t s hs hs')
  exact IntegrableOn.congr_fun (hi.const_mul (Shim.ds t s n * ((n : ℂ)+1)))
    (fun y hy => (vterm_scale t s n y hy).symm) measurableSet_Ioi

noncomputable def vdiv (s : ℂ) (n : ℕ) :=
  ((n+1).divisors.card : ℂ) * Shim.X (n+1) s

-- Divisor majorant from Shim.raw_sum with the parameter left separate.
theorem vdiv_sum {s : ℂ} (hs : 1 < s.re) : Summable (vdiv s) := by
  have h := LSeriesSummable_one_iff.mpr hs
  have h' : Summable fun n : ℕ => (n.divisors.card:ℂ) * Shim.X n s := by
    have he := h.convolution h
    unfold LSeriesSummable at he
    refine he.congr (fun n => ?_)
    rw [LSeries.term_of_ne_zero' (Complex.ne_zero_of_one_lt_re hs), LSeries.convolution_def]
    dsimp only
    rw [Nat.sum_divisorsAntidiagonal (fun i j => (1 : ℕ → ℂ) i * (1 : ℕ → ℂ) j)]
    simp [Shim.X,Complex.cpow_neg,div_eq_mul_inv]
  exact (summable_nat_add_iff 1).mpr h'

theorem vdiv_bound {t : ℤ} (ht : t^2 ≠ 4) (s : ℂ) (n : ℕ) :
    ‖Shim.ds t s n‖ ≤ (3 * (Shim.M t : ℝ)) * ‖vdiv s n‖ := by
  rw [Shim.ds_eq, Shim.raw, vdiv, norm_mul, norm_mul, Complex.norm_natCast,
    Complex.norm_natCast, ← mul_assoc, mul_comm (3 * _)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Shim.globalBound ht (n+1)) (norm_nonneg _)

theorem vtotal_bound {t : ℤ} (ht : t^2 ≠ 4) {s : ℂ} (hs : 1 < s.re) (hs' : s.re < 2) :
    ((∑' n, ‖Shim.ds t s n‖) * vcost t s) ≤
      (51 * Shim.Iconst * (∑' n, ‖vdiv s n‖)) * (1 / Shim.A t) := by
  have h₁ : (∑' n, ‖Shim.ds t s n‖) ≤
      (3 * (Shim.M t : ℝ)) * (∑' n, ‖vdiv s n‖) := by
    rw [← tsum_mul_left]
    exact (Shim.ds_sum hs t ht).norm.tsum_le_tsum (vdiv_bound ht s)
      ((vdiv_sum hs).norm.mul_left _)
  have h₀ : 0 ≤ (∑' n, ‖vdiv s n‖) := tsum_nonneg (fun _ => norm_nonneg _)
  have hm : 3 * (Shim.M t : ℝ) ≤ 51 * Shim.A t := by linarith [Shim.M_bound t]
  have ha := Shim.A_pos t
  have hI := Shim.IC_nonneg
  have h₂ := (vcost_bound ht hs hs').trans (div_le_div_of_nonneg_left hI
    (sq_pos_of_pos ha) (pow_le_pow_right₀ (Shim.A_ge t) (by decide : 2 ≤ (4 : ℕ))))
  refine (mul_le_mul (h₁.trans (mul_le_mul_of_nonneg_right hm h₀)) h₂
    (vcost_nonneg _ _) (by positivity)).trans_eq ?_
  field_simp

theorem vsum_A : Summable (fun t : ℤ => 1 / Shim.A t) := by
  refine (Real.summable_one_div_int_pow.mpr (by decide : 1 < (2:ℕ))).of_norm_bounded_eventually ?_
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with t ht
  rw [Real.norm_of_nonneg (one_div_nonneg.mpr (Shim.A_pos t).le)]
  exact one_div_le_one_div_of_le (by positivity) (Shim.sqA t)

theorem vmajor (s : ℂ) (hs : 1 < s.re) (hs' : s.re < 2)
    (he : ∀ t : ℤ, t^2 = 4 → Summable (Shim.ds t s)) :
    (∀ t n, IntegrableOn (vterm t s n) (Set.Ioi 0)) ∧
    Summable (fun p : ℤ × ℕ => ∫ y in Set.Ioi (0:ℝ), ‖vterm p.1 s p.2 y‖) := by
  refine ⟨fun t n => vterm_int t s n hs hs', ?_⟩
  simp only [vterm_norm]
  refine (summable_prod_of_nonneg (fun p => mul_nonneg (norm_nonneg _) (vcost_nonneg _ _))).mpr
    ⟨fun t => ?_, ?_⟩
  · have ht : Summable (Shim.ds t s) := by
      by_cases h : t^2 = 4
      · exact he t h
      · exact Shim.ds_sum hs t h
    exact ht.norm.mul_right (vcost t s)
  · simp only [tsum_mul_right]
    refine (vsum_A.mul_left (51 * Shim.Iconst * (∑' n, ‖vdiv s n‖))).of_norm_bounded_eventually ?_
    filter_upwards [eventually_cofinite_ne (2:ℤ), eventually_cofinite_ne (-2:ℤ)] with t hp hm
    have ht : t^2 ≠ 4 := by
      intro h
      have heq : t^2 = (2:ℤ)^2 := by norm_num; exact h
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp heq).elim hp hm
    rw [Real.norm_of_nonneg (mul_nonneg (tsum_nonneg (fun _ => norm_nonneg _)) (vcost_nonneg t s))]
    exact vtotal_bound ht hs hs'

end Z05

namespace Z05

open Set MeasureTheory
open scoped ENNReal

noncomputable section

def bulk (t : ℤ) (n : ℕ) (y : ℝ) :=
  (Shim.frozen t (n+1):ℂ) * ((n:ℂ)+1)^11 * (Shim.G * Shim.ker t (((n:ℝ)+1)*y))

def bulkSum (s : ℂ) (y : ℝ) := ∑' p : ℤ × ℕ, vterm p.1 s p.2 y

lemma bulk_integrable {ι : Type} [Countable ι] {μ : Measure ℝ} (F : ι → ℝ → ℂ)
    (hi : ∀ i, Integrable (F i) μ) (hs : Summable fun i => ∫ y, ‖F i y‖ ∂μ) :
    Integrable (fun y => ∑' i, F i y) μ := by
  have hm (i : ι) := (hi i).aestronglyMeasurable
  refine ⟨AEStronglyMeasurable.tsum hm,
    (lintegral_mono (fun y => eNorm_tsum_le_tsum_eNorm)).trans_lt ?_⟩
  rw [lintegral_tsum (fun i => (hm i).eNorm)]
  have he (i : ι) := (ofReal_integral_norm_eq_lintegral_eNorm (hi i)).symm
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun _ => norm_nonneg _) hs]
  exact ENNReal.ofReal_lt_top

lemma core_eq (t : ℤ) (s : ℂ) : (∫ y in Ioi (0:ℝ), vcore t s y) = Shim.I t s := by
  rw [Shim.I, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
  simp only [vcore, Shim.ker, div_eq_mul_inv]
  ring

lemma vterm_mellin (t : ℤ) (s : ℂ) (n : ℕ) :
    (∫ y in Ioi (0:ℝ), vterm t s n y) = Shim.I t s * Shim.ds t s n := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  calc
    _ = ∫ y in Ioi (0:ℝ), (Shim.ds t s n * ((n:ℂ)+1)) * vcore t s (((n:ℝ)+1)*y) :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy => vterm_scale t s n y hy
    _ = _ := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi (vcore t s) 0 hp,
        mul_zero, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_add,
        Complex.ofReal_natCast, Complex.ofReal_one, core_eq]
      field_simp

def imoment (s : ℂ) (t : ℤ) := Shim.I t s * ∑' n, Shim.ds t s n

lemma bulk_has (s : ℂ) (hs : 1 < s.re) (ht : s.re < 2) :
    IntegrableOn (bulkSum s) (Ioi 0) ∧
      HasSum (imoment s) (∫ y in Ioi (0:ℝ), bulkSum s y) := by
  have he (t : ℤ) (ht' : t^2 = 4) := (sq_ds t ht' s hs).1
  obtain ⟨hi,hb⟩ := vmajor s hs ht he
  let F := fun p : ℤ × ℕ => vterm p.1 s p.2
  have hf (p : ℤ × ℕ) : IntegrableOn (F p) (Ioi 0) := hi p.1 p.2
  refine ⟨bulk_integrable F hf hb, ?_⟩
  have hsum := hasSum_integral_of_summable_integral_norm (F := F) hf hb
  apply hsum.prod_fiberwise
  intro t
  have hds : Summable (Shim.ds t s) := by
    by_cases h : t^2 = 4
    · exact he t h
    exact Shim.ds_sum hs t h
  exact (hds.hasSum.mul_left (Shim.I t s)).congr_fun (fun n => vterm_mellin t s n)

lemma ds_neg (s : ℂ) (t : ℤ) : Shim.ds (-t) s = Shim.ds t s := by
  funext n
  simp only [Shim.ds_eq, Shim.raw, Shim.rho, neg_sq]

def extra (s : ℂ) := (Shim.I 2 s + Shim.I (-2) s) * riemannZeta (2*s-1)

lemma imoment_split (s : ℂ) (hs : 1 < s.re) (t : ℤ) :
    riemannZeta (2*s) / riemannZeta s * (imoment s t + imoment s (-t)) =
      Shim.original s t + ((if t = 2 then extra s else 0) +
        (if t = -2 then extra s else 0)) := by
  unfold imoment
  rw [ds_neg, ← add_mul, mul_left_comm, Shim.original]
  by_cases h : t^2 = 4
  · rw [ite_eq_left h, zero_add, (sq_ds t h s hs).2]
    have ht : t^2 = (2:ℤ)^2 := by norm_num; exact h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with rfl|rfl
    · norm_num [extra]
    · norm_num [extra,add_comm]
  have h1 : t ≠ 2 := fun e => h (by norm_num [e])
  have h2 : t ≠ -2 := fun e => h (by norm_num [e])
  rw [ite_eq_right h, ite_eq_right h1, ite_eq_right h2, add_zero, add_zero]

lemma bulk_twice (s : ℂ) (hs : 1 < s.re) (ht : s.re < 2) {a : ℂ}
    (ha : HasSum (imoment s) a) :
    riemannZeta (2*s) / riemannZeta s * (a+a) = Shim.U s + (extra s + extra s) := by
  have hn := (Equiv.neg ℤ).hasSum_iff.mpr ha
  have ho : HasSum (Shim.original s) (Shim.U s) := by
    rw [Shim.orig_eq hs]
    exact Shim.has_W (zero_lt_one.trans hs) ht
  have he := ho.add ((hasSum_ite_eq (2:ℤ) (extra s)).add (hasSum_ite_eq (-2:ℤ) (extra s)))
  apply ((ha.add hn).mul_left (riemannZeta (2*s) / riemannZeta s)).unique
  exact he.congr_fun (imoment_split s hs)

theorem bulk_mellin (s : ℂ) (hs : 1 < s.re) (ht : s.re < 2) :
    let f := fun y : ℝ => (y:ℂ)^(s+10) * ∑' p : ℤ × ℕ, bulk p.1 p.2 y +
      (y:ℂ)^(s+10) * ∑' p : ℤ × ℕ, bulk (-p.1) p.2 y
    IntegrableOn f (Set.Ioi 0) ∧ (riemannZeta (2*s) / riemannZeta s) *
      (∫ y in Set.Ioi (0:ℝ), f y) = Shim.U s + 4 * (Real.pi : ℂ) *
        Complex.cos ((Real.pi : ℂ) * s / 2) * Complex.Gamma (s-1/2) *
        Complex.Gamma (12-s) * (2 : ℂ)^(s-12) * riemannZeta (2*s-1) /
        (Complex.Gamma 12 * Complex.Gamma (1/2)) := by
  intro f
  have hf : f = fun y => bulkSum s y + bulkSum s y := by
    funext y
    have he : (∑' p : ℤ × ℕ, bulk (-p.1) p.2 y) = ∑' p : ℤ × ℕ, bulk p.1 p.2 y :=
      (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℕ)).tsum_eq
        (fun p : ℤ × ℕ => bulk p.1 p.2 y)
    dsimp only [f]
    rw [he, ← tsum_mul_left]
    rfl
  obtain ⟨hi,h⟩ := bulk_has s hs ht
  rw [hf]
  refine ⟨hi.add hi, ?_⟩
  rw [integral_add hi hi, bulk_twice s hs ht h, extra, exceptional s hs ht]
  ring

end
end Z05

-- Group both signs of the lower left entry, keeping all integer translates.
namespace Z05
open scoped MatrixGroups
open UpperHalfPlane EisensteinSeries

set_option maxHeartbeats 1200000 in
theorem uniform (y : ℝ) (hy : 0 < y) :
    ∃ B : SL(2, ℤ) → ℝ, Summable B ∧ ∀ (g : SL(2, ℤ)) (x : ℝ), x ∈ Set.Icc 0 1 →
      ‖((den g ((x:ℂ)+y*Complex.I) (-(x:ℂ)+y*Complex.I))^12)⁻¹‖ ≤ B g := by
  let u : ℍ := ⟨⟨1, y⟩, hy⟩
  let f := fun v : Fin 2 → ℤ => r u ^ (-(6 : ℝ)) * ‖v‖ ^ (-(6 : ℝ))
  have hf : Summable f := (summable_one_div_norm_rpow (by norm_num : (2 : ℝ) < 6)).mul_left _
  have hn (v : Fin 2 → ℤ) : 0 ≤ f v := by
    have hr := r_pos u
    unfold f
    positivity
  let ι := fun g : SL(2, ℤ) => (![g 1 0, g 0 0], ![g 1 1, g 0 1])
  have hi : Function.Injective ι := by
    intro g h he
    have h₀ := congrArg Prod.fst he
    have h₁ := congrArg Prod.snd he
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact congrFun h₀ 1
    · exact congrFun h₁ 1
    · exact congrFun h₀ 0
    · exact congrFun h₁ 0
  refine ⟨_, ((hf.mul_of_nonneg hf hn hn).comp_injective hi).mul_left (((1+1/y)/y)^6), ?_⟩
  intro g x hx
  let z : ℍ := ⟨(x:ℂ)+y*Complex.I, by simpa using hy⟩
  let w : ℍ := ⟨-(x:ℂ)+y*Complex.I, by simpa using hy⟩
  have hr : |z.re| ≤ 1 := by simpa [z, abs_of_nonneg hx.1] using hx.2
  have hw : w ∈ verticalStrip 1 y := by
    simp [mem_verticalStrip_iff, w, abs_of_nonneg hx.1, hx.2]
  have hb (v : Fin 2 → ℤ) : (‖(v 0:ℂ)*w + v 1‖^6)⁻¹ ≤ f v := by
    rw [show (‖(v 0:ℂ)*w + v 1‖^6)⁻¹ = ‖(v 0:ℂ)*w + v 1‖ ^ (-(6:ℝ)) by
      rw [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat]]
    exact summand_bound_of_mem_verticalStrip (by norm_num) v hy hw
  refine (den_bound g z w 1 y hr hy (by simp [z])).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact mul_le_mul (hb (ι g).1) (hb (ι g).2) (by positivity) (hn _)

end Z05

namespace Z05

open scoped MatrixGroups

def zeroG (p : Bool × ℤ) : {g : SL(2,ℤ) // g 1 0 = 0} :=
  let e : ℤ := if p.1 then 1 else -1
  ⟨⟨!![e, e * p.2; 0, e], by
    rw [Matrix.det_fin_two_of]
    unfold e
    split <;> ring⟩, rfl⟩

theorem zeroG_bijective : Function.Bijective zeroG := by
  constructor
  · rintro ⟨e,m⟩ ⟨d,n⟩ h
    have h₁ := congrArg (fun g : {g : SL(2,ℤ) // g 1 0 = 0} => g.val 0 0) h
    have h₂ := congrArg (fun g : {g : SL(2,ℤ) // g 1 0 = 0} => g.val 0 1) h
    cases e <;> cases d <;> simp [zeroG] at h₁ h₂ ⊢ <;> omega
  · rintro ⟨g,hg⟩
    have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 :=
      (Matrix.det_fin_two _).symm.trans g.2
    rw [hg, mul_zero, sub_zero] at hd
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hd with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · refine ⟨(true, g 0 1), Subtype.ext (Matrix.SpecialLinearGroup.ext _ _ ?_)⟩
      intro i j
      fin_cases i <;> fin_cases j <;> simp [zeroG, h₀, h₁, hg]
    · refine ⟨(false, -g 0 1), Subtype.ext (Matrix.SpecialLinearGroup.ext _ _ ?_)⟩
      intro i j
      fin_cases i <;> fin_cases j <;> simp [zeroG, h₀, h₁, hg]

theorem twice_tsum (f : ℤ → ℂ) :
    (∑' p : Bool × ℤ, f p.2) = 2 * ∑' b, f b := by
  by_cases hf : Summable f
  · have hs : Summable (fun p : Bool × ℤ => f p.2) := by
      apply Summable.of_norm
      simpa only [one_mul] using
        (hasSum_fintype (fun _ : Bool => (1 : ℝ))).summable.mul_of_nonneg hf.norm
          (fun _ => zero_le_one) (fun _ => norm_nonneg _)
    rw [hs.tsum_prod, tsum_fintype, Fintype.sum_bool, two_mul]
  · have hs : ¬ Summable (fun p : Bool × ℤ => f p.2) := fun h => hf (h.prod_factor true)
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hf, mul_zero]

theorem row_zero_sum (z w : ℂ) (y : ℝ) (h : z+w = 2*y*Complex.I) :
    (∑' g : {g : SL(2,ℤ) // g 1 0 = 0}, ((den g.val z w)^12)⁻¹) = para y := by
  rw [← (Equiv.ofBijective zeroG zeroG_bijective).tsum_eq, para, ← twice_tsum]
  refine tsum_congr ?_
  rintro ⟨e,b⟩
  change ((den (zeroG (e,b)).val z w)^12)⁻¹ =
    ((2 * (y : ℂ) * Complex.I + (b : ℂ))^12)⁻¹
  rw [← h]
  cases e
  · have he : den (zeroG (false,b)).val z w = -(z+w+b) := by
      simp [den, zeroG]
      ring
    rw [he, Even.neg_pow (by decide : Even 12)]
  · have he : den (zeroG (true,b)).val z w = z+w+b := by
      simp [den, zeroG]
      ring
    rw [he]

end Z05

namespace Z05
open MeasureTheory Set
open scoped MatrixGroups
noncomputable section

abbrev SignIndex := (ℤ × ℕ) ⊕ (ℤ × ℕ)

def cs : SignIndex → NZC
  | .inl (_,n) => ⟨-((n : ℤ)+1), by omega⟩
  | .inr (_,n) => ⟨(n : ℤ)+1, by omega⟩

def ts : SignIndex → ℤ
  | .inl (t,_) | .inr (t,_) => t

def signed : SignIndex ≃ NZC × ℤ where
  toFun p := (cs p, ts p)
  invFun p := if p.1.val > 0 then .inr (p.2,p.1.val.natAbs-1) else .inl (p.2,p.1.val.natAbs-1)
  left_inv p := by
    rcases p with ⟨t,n⟩|⟨t,n⟩
    · simp only [cs, ts, ite_eq_right (show ¬(-((n:ℤ)+1)>0) by omega),
        show (-((n:ℤ)+1)).natAbs - 1 = n by omega]
    · simp only [cs, ts, ite_eq_left (show (n:ℤ)+1>0 by omega),
        show ((n:ℤ)+1).natAbs-1 = n by omega]
  right_inv p := by
    rcases p with ⟨⟨c,hc⟩,t⟩
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      split <;> simp only [cs] <;> omega
    · dsimp only
      split <;> rfl

abbrev fiber (p : SignIndex) := ↥(roots (ts p) (cs p).val.natAbs) × ℤ

def signedRows : (Σ p : SignIndex, fiber p) ≃ Rows :=
  (Equiv.sigmaCongrLeft (β := fun v : NZC × ℤ => ↥(roots v.2 v.1.val.natAbs) × ℤ) signed).trans
    { toFun := fun ⟨⟨c,t⟩,b⟩ => ⟨c,t,b⟩
      invFun := fun ⟨c,t,b⟩ => ⟨(c,t),b⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def coeff (p : SignIndex) (y : ℝ) :=
  (Shim.frozen (ts p) (cs p).val.natAbs : ℂ) * ((cs p).val.natAbs:ℂ)^11 *
    (Shim.G * Shim.ker (tilt (cs p) (ts p)) ((cs p).val.natAbs*y))

lemma coeff_neg (p : ℤ × ℕ) (y : ℝ) : coeff (.inl p) y = bulk p.1 p.2 y := by
  rcases p with ⟨t,n⟩
  have h : (-((n:ℤ)+1)).natAbs = n+1 := by omega
  have ht : tilt (cs (.inl (t,n))) (ts (.inl (t,n))) = t := by
    unfold tilt
    rw [ite_eq_right (show ¬ 0 < (cs (.inl (t,n))).val by simp only [cs]; omega)]
    rfl
  rw [coeff,ht]
  simp only [cs,ts,bulk,h,Nat.cast_add,Nat.cast_one]

lemma coeff_pos (p : ℤ × ℕ) (y : ℝ) : coeff (.inr p) y = bulk (-p.1) p.2 y := by
  rcases p with ⟨t,n⟩
  have h : ((n:ℤ)+1).natAbs = n+1 := by omega
  have he : Shim.frozen (-t) (n+1) = Shim.frozen t (n+1) := by simp [Shim.frozen]
  simp [coeff,cs,ts,tilt,bulk,h,he,show 0 < (n:ℤ)+1 by omega]

def lineInt (y : ℝ) (g : SL(2,ℤ)) := ∫ x in Ico (0:ℝ) 1, diagK g y x

lemma exchange {ι : Type} [Countable ι] (e : ι → SL(2,ℤ)) (he : Function.Injective e)
    (y : ℝ) (hy : 0 < y) :
    HasSum (fun i => lineInt y (e i))
      (∫ x in Ico (0:ℝ) 1, ∑' i, diagK (e i) y x) := by
  obtain ⟨B, hb, hB⟩ := uniform y hy
  have h := hb.comp_injective he
  refine hasSum_integral_of_dominated_convergence
    (F := fun i => diagK (e i) y) (fun i _ => B (e i)) ?_ ?_
    (.of_forall fun _ => h) (integrableOn_const (by simp)) ?_
  · intro i
    unfold diagK den
    fun_prop
  · exact fun i => (ae_restrict_mem measurableSet_Ico).mono
      fun x hx => hB (e i) x (Ico_subset_Icc_self hx)
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    exact (h.of_norm_bounded (fun i => hB (e i) x (Ico_subset_Icc_self hx))).hasSum

def bigRow := signedRows.trans rowEquiv

lemma countG : Countable SL(2,ℤ) := by
  refine Function.Injective.countable (f := fun g : SL(2,ℤ) => fun i j : Fin 2 => g i j) ?_
  intro g h he
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  exact congrFun (congrFun he i) j

set_option maxHeartbeats 1600000 in
lemma row_coeff (p : SignIndex) (y : ℝ) (hy : 0 < y) :
    HasSum (fun u : fiber p => lineInt y (bigRow ⟨p,u⟩).val) (coeff p y) := by
  let : Countable SL(2,ℤ) := countG
  have hall : Summable (lineInt y) := (exchange id Function.injective_id y hy).summable
  have hh : Summable (fun u : fiber p => lineInt y (bigRow ⟨p,u⟩).val) :=
    hall.comp_injective (i := fun u : fiber p => (bigRow ⟨p,u⟩).val)
      (Subtype.val_injective.comp (bigRow.injective.comp sigma_mk_injective))
  apply hh.hasSum_iff.mpr
  rw [hh.tsum_prod, tsum_fintype]
  have eq (b : ↥(roots (ts p) (cs p).val.natAbs)) :
      (∑' n : ℤ, lineInt y (bigRow ⟨p,b,n⟩).val) =
        ((cs p).val.natAbs:ℂ)^11 * (Shim.G * Shim.ker (tilt (cs p) (ts p)) ((cs p).val.natAbs*y)) :=
    rowIntegral (cs p) (ts p) b y hy
  rw [Finset.sum_congr rfl (fun b _ => eq b)]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,Fintype.card_coe, ← mul_assoc]
  have hr (t : ℤ) (r : ℕ) : (roots t r).card = Shim.frozen t r := by
    exact (Shim.frozen_eq t r).symm
  rw [hr]
  rfl

theorem splitK (y : ℝ) (hy : 0 < y) :
    (∫ x in Ico (0:ℝ) 1, K ((x:ℂ)+y*Complex.I) (-(x:ℂ)+y*Complex.I)) =
      para y + ((∑' p : ℤ × ℕ, bulk p.1 p.2 y) + ∑' p : ℤ × ℕ, bulk (-p.1) p.2 y) := by
  let : Countable SL(2,ℤ) := countG
  have ha : HasSum (lineInt y)
      (∫ x in Ico (0:ℝ) 1, K ((x:ℂ)+y*Complex.I) (-(x:ℂ)+y*Complex.I)) :=
    exchange id Function.injective_id y hy
  rw [← ha.tsum_eq, ← ha.summable.tsum_subtype_add_tsum_subtype_compl {g | g 1 0 = 0}]
  congr 1
  · change (∑' g : {g : SL(2,ℤ) // g 1 0 = 0}, lineInt y g.val) = _
    rw [(exchange (fun g : {g : SL(2,ℤ) // g 1 0 = 0} => g.val) Subtype.val_injective y hy).tsum_eq]
    have he (x : ℝ) : (∑' g : {g : SL(2,ℤ) // g 1 0 = 0}, diagK g.val y x) = para y :=
      row_zero_sum _ _ y (by ring)
    simp [he]
  · have hu := ha.summable.comp_injective (Subtype.val_injective (p := fun g : SL(2,ℤ) => g 1 0 ≠ 0))
    have hp := (bigRow.summable_iff.mpr hu).hasSum.sigma (g := fun p => coeff p y)
      (fun p => row_coeff p y hy)
    change (∑' g : {g : SL(2,ℤ) // g 1 0 ≠ 0}, lineInt y g.val) = _
    rw [← bigRow.tsum_eq (fun g => lineInt y g.val)]
    exact hp.tsum_eq.symm.trans (by
      rw [Summable.tsum_sum (hp.summable.comp_injective Sum.inl_injective)
        (hp.summable.comp_injective Sum.inr_injective)]
      simp_rw [coeff_neg, coeff_pos])

end
end Z05

-- The Fourier diagonal of the kernel gives the symmetric square Euler product.
namespace Z05

open MeasureTheory
open scoped UpperHalfPlane ComplexConjugate
open Conjectures.QuadraticPrimes.LpfBaselineMatrices

theorem delta_mirror (z : ℂ) :
    DeltaRankin.delta (-conj z) = conj (DeltaRankin.delta z) := by
  rw [DeltaRankin.delta, DeltaRankin.delta, Complex.conj_tsum]
  refine tsum_congr (fun n => ?_)
  simp only [map_mul, map_intCast, ← Complex.exp_conj, map_add, map_one,
    map_natCast, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  congr 2
  ring

theorem kernel_diag (C : ℝ)
    (he : ∀ z w : ℍ, K z w = (C:ℂ) * ModularForm.discriminant z * ModularForm.discriminant w)
    (x y : ℝ) (hy : 0 < y) :
    K ((x:ℂ)+y*Complex.I) (-(x:ℂ)+y*Complex.I) =
      (C:ℂ) * (DeltaRankin.A (upperHalfPlaneAt (x,y)):ℂ) := by
  have hw : -(x:ℂ)+y*Complex.I = ((upperHalfPlaneAt (-x,y):ℍ):ℂ) := by
    rw [DRMeasure.upperHalfPlaneAt_coe hy, Complex.ofReal_neg]
  have hw' : ((upperHalfPlaneAt (-x,y):ℍ):ℂ) =
      -conj ((upperHalfPlaneAt (x,y):ℍ):ℂ) := by
    rw [DRMeasure.upperHalfPlaneAt_coe hy, DRMeasure.upperHalfPlaneAt_coe hy]
    simp [map_add, map_mul, Complex.conj_I, add_comm]
  rw [hw, ← DRMeasure.upperHalfPlaneAt_coe hy, he, ← DeltaRankin.delta_eq (upperHalfPlaneAt (-x,y)),
    hw', delta_mirror, DeltaRankin.delta_eq, mul_assoc, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, DeltaRankin.A]

theorem spectral (C : ℝ)
    (he : ∀ z w : ℍ, K z w = (C:ℂ) * ModularForm.discriminant z * ModularForm.discriminant w)
    (s : ℂ) (hs : 1 < s.re) :
    ∃ l : ℂ, HasProd (DeltaRankin.fac s) l ∧
      (riemannZeta (2*s) / riemannZeta s) *
        (∫ y : ℝ in Set.Ioi 0, (y:ℂ)^(s+10) * ∫ x : ℝ in Set.Ico 0 1,
          K ((x:ℂ)+y*Complex.I) (-(x:ℂ)+y*Complex.I)) =
        (C : ℂ) * Complex.Gamma (s+11) / (4 * (Real.pi : ℂ))^(s+11) * l := by
  refine ⟨_, DeltaRankin.euler hs, ?_⟩
  have havg (y : ℝ) (hy : 0 < y) :
      (∫ x : ℝ in Set.Ico 0 1, K ((x:ℂ)+y*Complex.I) (-(x:ℂ)+y*Complex.I)) =
        (C:ℂ) * (DeltaRankin.avg y : ℂ) := by
    simp_rw [fun x => kernel_diag C he x y hy, integral_const_mul, integral_complex_ofReal]
    rfl
  have hv :
      (∫ y : ℝ in Set.Ioi 0, (y:ℂ)^(s+10) * ∫ x : ℝ in Set.Ico 0 1,
        K ((x:ℂ)+y*Complex.I) (-(x:ℂ)+y*Complex.I)) =
      (C:ℂ) * (DeltaRankin.M s * DeltaRankin.series s) := by
    rw [← (DeltaRankin.avgInt hs).2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    rw [havg y hy, DeltaRankin.Y, show s + 11 - 1 = s + 10 by ring, mul_left_comm]
  have h4 : (4 * (Real.pi : ℂ))^(s+11) = (4:ℂ)^(s+11) * (Real.pi : ℂ)^(s+11) := by
    simpa using Complex.mul_cpow_ofReal_nonneg (by norm_num : (0:ℝ) ≤ 4)
      Real.pi_pos.le (s+11)
  rw [hv, h4, DeltaRankin.M, Complex.cpow_neg]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end Z05

open Z05 MeasureTheory Set

theorem Conjectures.Goldbach.Shimura1975ZagierFirstCoefficient : (by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    let rho := fun (t : ℤ) (q : ℕ) => ((Finset.range (2*q)).filter
      (fun b => Int.ModEq (4*(q : ℤ)) ((b : ℤ)^2+4) (t^2))).card
    let ds := fun (t : ℤ) (s : ℂ) (n : ℕ) => (rho t (n+1) : ℂ) * ((n : ℂ)+1)^(-s)
    let Z := fun (t : ℤ) (s : ℂ) => riemannZeta (2*s) / riemannZeta s * ∑' n : ℕ, ds t s n
    let I := fun (t : ℤ) (s : ℂ) => Complex.Gamma (23/2) * Complex.Gamma (1/2) / Complex.Gamma 12 *
      (∫ y : ℝ in Set.Ioi 0, (y : ℂ)^(s+10) /
        (((y : ℂ)^2 + Complex.I * (t : ℂ) * (y : ℂ) - ((t : ℂ)^2-4)/4) ^ (23/2 : ℂ)))
    let term := fun (s : ℂ) (t : ℤ) =>
      if t^2 = 4 then (0 : ℂ) else (I t s + I (-t) s) * Z t s
    let P := fun s : ℂ =>
      4 * (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * s / 2) *
        Complex.Gamma (s-1/2) * Complex.Gamma (12-s) * (2 : ℂ)^(s-12) * riemannZeta (2*s-1) /
        (Complex.Gamma 12 * Complex.Gamma (1/2)) +
      Complex.Gamma (s+11) * riemannZeta (2*s) /
        ((2 : ℂ)^(2*s+9) * (Real.pi : ℂ)^(s-1) * Complex.Gamma 12)
    ∃ a : ℝ, 0 < a ∧ ∀ s : ℂ, 1 < s.re → s.re < 2 →
      ∃ l : ℂ, HasProd (fac s) l ∧
        HasSum (term s)
          ((a : ℂ) * Complex.Gamma (s+11) / (4 * (Real.pi : ℂ))^(s+11) * l - P s)) := by
  obtain ⟨C,hC,he⟩ := Z05.kernel_pos
  refine ⟨C,hC,?_⟩
  intro s hs ht
  obtain ⟨l,hl,hv⟩ := Z05.spectral C he s hs
  refine ⟨l,hl,?_⟩
  have hu : HasSum (Shim.original s) (Shim.U s) := by
    rw [Shim.orig_eq hs]
    exact Shim.has_W (zero_lt_one.trans hs) ht
  obtain ⟨hi,ep⟩ := Z05.parabolic hs
  obtain ⟨hj,eb⟩ := Z05.bulk_mellin s hs ht
  let a := fun y : ℝ => (y:ℂ)^(s+10) * Z05.para y
  let b := fun y : ℝ => (y:ℂ)^(s+10) * (∑' p : ℤ × ℕ, Z05.bulk p.1 p.2 y) +
    (y:ℂ)^(s+10) * ∑' p : ℤ × ℕ, Z05.bulk (-p.1) p.2 y
  have hx : (∫ y : ℝ in Ioi 0, (y:ℂ)^(s+10) * ∫ x : ℝ in Ico 0 1,
      K ((x:ℂ)+y*Complex.I) (-(x:ℂ)+y*Complex.I)) =
      (∫ y : ℝ in Ioi 0, a y) + (∫ y : ℝ in Ioi 0, b y) := by
    have hi' : Integrable a (volume.restrict (Ioi 0)) := hi
    have hj' : Integrable b (volume.restrict (Ioi 0)) := hj
    rw [← integral_add hi' hj']
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    dsimp only [a,b]
    rw [Z05.splitK y hy,mul_add,mul_add]
  rw [hx, mul_add] at hv
  dsimp only [a,b] at hv
  rw [ep,eb] at hv
  rw [← hv]
  convert! hu using 1
  ring
