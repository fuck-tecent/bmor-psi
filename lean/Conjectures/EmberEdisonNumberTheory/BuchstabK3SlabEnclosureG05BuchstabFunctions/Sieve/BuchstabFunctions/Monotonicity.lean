import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG05BuchstabFunctions.Sieve.BuchstabFunctions.BJSWeight
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG05BuchstabFunctions.Sieve.BuchstabFunctions.DelayEquation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

namespace BuchstabSwitching

open MeasureTheory intervalIntegral Set Filter
open scoped Topology

section BuchstabFunctions

noncomputable def buchstabDiff (c s : ℝ) : ℝ := buchstabF c s - buchstabf c s

theorem buchstabDiff_integral_eq (c : ℝ) {a s : ℝ} (ha : 2 ≤ a) (has : a ≤ s) :
    s * buchstabDiff c s - a * buchstabDiff c a = - ∫ t in a..s, buchstabDiff c (t - 1) := by
  have hF := buchstabF_integral_eq c ha has
  have hf := buchstabf_integral_eq c ha has
  have hiF : IntervalIntegrable (fun t => buchstabF c (t - 1)) volume a s :=
    buchstab_intervalIntegrable_shift (buchstabF_continuousOn c) (by linarith) (by linarith)
  have hif : IntervalIntegrable (fun t => buchstabf c (t - 1)) volume a s :=
    buchstab_intervalIntegrable_shift (buchstabf_continuousOn c) (by linarith) (by linarith)
  have hsub := intervalIntegral.integral_sub hiF hif
  dsimp [buchstabDiff]
  linarith

/- ### Auxiliary lemmas for `buchstabDiff_self_integral` -/

private theorem buchstabDiff_mul_continuousOn (c : ℝ) :
    ContinuousOn (fun t => t * buchstabDiff c t) (Set.Ioi 0) :=
  continuousOn_id.mul ((buchstabF_continuousOn c).sub (buchstabf_continuousOn c))

private theorem buchstabDiff_mul_eq_of_mem_Icc (c : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) :
    t * buchstabDiff c t = c := by
  dsimp [buchstabDiff]
  rw [buchstabF_on_zero_two c (by linarith [ht.1]) ht.2, buchstabf_le_two c ht.2, sub_zero]
  have ht0 : t ≠ 0 := by linarith [ht.1]
  field_simp

private theorem buchstabDiff_mul_eq_of_ge_two (c : ℝ) {t : ℝ} (ht : 2 ≤ t) :
    t * buchstabDiff c t =
      c - ∫ u in (2 : ℝ)..t, (u - 1) * buchstabDiff c (u - 1) / (u - 1) := by
  have hd := buchstabDiff_integral_eq c (le_refl 2) ht
  have hg2 : 2 * buchstabDiff c 2 = c :=
    buchstabDiff_mul_eq_of_mem_Icc c ⟨by norm_num, le_refl 2⟩
  have hcongr : ∫ u in (2 : ℝ)..t, buchstabDiff c (u - 1) =
      ∫ u in (2 : ℝ)..t, (u - 1) * buchstabDiff c (u - 1) / (u - 1) := by
    refine integral_congr fun u hu => ?_
    rw [uIcc_of_le ht] at hu
    have hu1 : u - 1 ≠ 0 := by linarith [hu.1]
    field_simp
  rw [hcongr] at hd
  linarith [hg2]

private theorem buchstabDiff_shift_div_continuousOn (c : ℝ) :
    ContinuousOn (fun u => (u - 1) * buchstabDiff c (u - 1) / (u - 1)) (Set.Ioi 1) := by
  refine ContinuousOn.div ?_ (continuousOn_id.sub continuousOn_const) fun u hu => ?_
  · refine (buchstabDiff_mul_continuousOn c).comp (continuousOn_id.sub continuousOn_const)
      fun v hv => ?_
    have hv1 : 1 < v := Set.mem_Ioi.mp hv
    show 0 < v - 1
    linarith
  · have hu1 : 1 < u := Set.mem_Ioi.mp hu
    show u - 1 ≠ 0
    linarith

private theorem buchstabDiff_mul_hasDerivAt (c : ℝ) {t : ℝ} (ht : 2 < t) :
    HasDerivAt (fun x => x * buchstabDiff c x)
      (-((t - 1) * buchstabDiff c (t - 1) / (t - 1))) t := by
  have ht1 : 1 < t := by linarith
  have hi : IntervalIntegrable (fun u => (u - 1) * buchstabDiff c (u - 1) / (u - 1)) volume 2 t :=
    ((buchstabDiff_shift_div_continuousOn c).mono
      (fun u hu => by
        rw [Set.mem_uIcc] at hu
        rcases hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ioi] <;> linarith :
        uIcc 2 t ⊆ Set.Ioi 1)).intervalIntegrable
  have hca : ContinuousAt (fun u => (u - 1) * buchstabDiff c (u - 1) / (u - 1)) t :=
    (buchstabDiff_shift_div_continuousOn c).continuousAt (Ioi_mem_nhds ht1)
  have hmeas : StronglyMeasurableAtFilter
      (fun u => (u - 1) * buchstabDiff c (u - 1) / (u - 1)) (𝓝 t) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (buchstabDiff_shift_div_continuousOn c) t ht1
  have hI := intervalIntegral.integral_hasDerivAt_right hi hmeas hca
  have hsub := (hasDerivAt_const t c).sub hI
  have hsub' : HasDerivAt (fun x => c - ∫ u in (2 : ℝ)..x,
      (u - 1) * buchstabDiff c (u - 1) / (u - 1))
      (-((t - 1) * buchstabDiff c (t - 1) / (t - 1))) t := by
    convert hsub using 1
    ring
  refine hsub'.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with x hx
  exact buchstabDiff_mul_eq_of_ge_two c hx.le

private theorem hasDerivAt_sub_one_mul {g : ℝ → ℝ} {s t : ℝ} (ht : t ∈ Set.Ioo 2 s)
    (hg_d : HasDerivAt g (-(g (t - 1) / (t - 1))) t) :
    HasDerivAt (fun x => (x - 1) * g x) (g t - g (t - 1)) t := by
  have hlin : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (1 : ℝ)
  have hmul := hlin.mul hg_d
  convert hmul using 1
  have ht1_ne : t - 1 ≠ 0 := by linarith [ht.1]
  field_simp
  ring

private theorem buchstabDiff_mul_intervalIntegrable (c : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t => t * buchstabDiff c t) volume a b :=
  ((buchstabDiff_mul_continuousOn c).mono
    (fun t ht => by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ioi] <;> linarith :
      uIcc a b ⊆ Set.Ioi 0)).intervalIntegrable

private theorem buchstabDiff_mul_shift_intervalIntegrable (c : ℝ) {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t => (t - 1) * buchstabDiff c (t - 1)) volume a b :=
  ((buchstabDiff_mul_continuousOn c).comp
    (continuousOn_id.sub continuousOn_const : ContinuousOn (fun x : ℝ => x - 1) (uIcc a b))
    (fun t ht => by
      rw [Set.mem_uIcc] at ht
      show 0 < t - 1
      rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith :
      ∀ t ∈ uIcc a b, (fun x : ℝ => x - 1) t ∈ Set.Ioi 0)).intervalIntegrable

theorem buchstabDiff_self_integral (c : ℝ) {s : ℝ} (hs : 2 ≤ s) :
    (s - 1) * (s * buchstabDiff c s) = ∫ t in (s - 1)..s, t * buchstabDiff c t := by
  have hcont_prod : ContinuousOn (fun x => (x - 1) * (x * buchstabDiff c x)) (Set.Icc 2 s) :=
    (continuousOn_id.sub continuousOn_const).mul
      ((buchstabDiff_mul_continuousOn c).mono fun x hx => by
        simp only [Set.mem_Ioi]; linarith [hx.1])
  have hderiv : ∀ t ∈ Set.Ioo 2 s,
      HasDerivAt (fun x => (x - 1) * (x * buchstabDiff c x))
        (t * buchstabDiff c t - (t - 1) * buchstabDiff c (t - 1)) t :=
    fun _ ht => hasDerivAt_sub_one_mul ht (buchstabDiff_mul_hasDerivAt c (by linarith [ht.1]))
  have hint_g2s : IntervalIntegrable (fun t => t * buchstabDiff c t) volume 2 s :=
    buchstabDiff_mul_intervalIntegrable c (by norm_num) (by linarith)
  have hint_gshift : IntervalIntegrable (fun t => (t - 1) * buchstabDiff c (t - 1)) volume 2 s :=
    buchstabDiff_mul_shift_intervalIntegrable c (by norm_num) (by linarith)
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hs hcont_prod hderiv (hint_g2s.sub hint_gshift)
  have hi_g12 : IntervalIntegrable (fun t => t * buchstabDiff c t) volume 1 2 :=
    buchstabDiff_mul_intervalIntegrable c (by norm_num) (by norm_num)
  have hi_g1s1 : IntervalIntegrable (fun t => t * buchstabDiff c t) volume 1 (s - 1) :=
    buchstabDiff_mul_intervalIntegrable c (by norm_num) (by linarith)
  have hi_gs1s : IntervalIntegrable (fun t => t * buchstabDiff c t) volume (s - 1) s :=
    buchstabDiff_mul_intervalIntegrable c (by linarith) (by linarith)
  rw [intervalIntegral.integral_sub hint_g2s hint_gshift] at hFTC
  have hshift := intervalIntegral.integral_comp_sub_right (fun t => t * buchstabDiff c t) 1
    (a := 2) (b := s)
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at hshift
  rw [hshift] at hFTC
  have hadd1 := integral_add_adjacent_intervals hi_g12 hint_g2s
  have hadd2 := integral_add_adjacent_intervals hi_g1s1 hi_gs1s
  have hI12 : ∫ t in (1 : ℝ)..2, t * buchstabDiff c t = c := by
    have hcongr : EqOn (fun t => t * buchstabDiff c t) (fun _ => c) (uIcc 1 2) := fun t ht => by
      rw [uIcc_of_le (by norm_num)] at ht
      exact buchstabDiff_mul_eq_of_mem_Icc c ht
    rw [integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hg2 : 2 * buchstabDiff c 2 = c := buchstabDiff_mul_eq_of_mem_Icc c ⟨by norm_num, le_refl 2⟩
  linarith

/- ### Auxiliary lemmas for `buchstabf_lt_buchstabF` -/

private theorem buchstabDiff_mul_continuousOn_Ici (c : ℝ) :
    ContinuousOn (fun t => t * buchstabDiff c t) (Set.Ici 1) :=
  (continuousOn_id.mul ((buchstabF_continuousOn c).sub (buchstabf_continuousOn c))).mono
    fun t ht => by simp only [Set.mem_Ioi]; linarith [Set.mem_Ici.mp ht]

private theorem buchstabDiff_mul_eq_of_Icc (c : ℝ) {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    t * buchstabDiff c t = c := by
  dsimp [buchstabDiff]
  rw [buchstabF_on_zero_two c (by linarith) ht2, buchstabf_le_two c ht2, sub_zero]
  have ht0 : t ≠ 0 := by linarith
  field_simp

private theorem sInf_buchstabDiff_mul_props (c : ℝ) {S : Set ℝ} (hS_ne : S.Nonempty)
    (hS_bdd : BddBelow S) (hS_closed : IsClosed S) (hS_ge : ∀ x ∈ S, 1 ≤ x)
    (hS_le : ∀ x ∈ S, x * buchstabDiff c x ≤ 0)
    (hS_of : ∀ x, 1 ≤ x → x * buchstabDiff c x ≤ 0 → x ∈ S) :
    1 ≤ sInf S ∧ sInf S * buchstabDiff c (sInf S) ≤ 0 ∧
      ∀ t, 1 ≤ t → t < sInf S → 0 < t * buchstabDiff c t := by
  refine ⟨le_csInf hS_ne fun _ hx => hS_ge _ hx,
    hS_le _ (hS_closed.csInf_mem hS_ne hS_bdd), ?_⟩
  intro t ht1 htt₀
  by_contra hle
  exact absurd (csInf_le hS_bdd (hS_of t ht1 (le_of_not_gt hle))) (not_le.mpr htt₀)

private theorem two_lt_of_buchstabDiff_mul_props {c : ℝ} (hc : 0 < c) {S : Set ℝ}
    (hge : 1 ≤ sInf S) (hle : sInf S * buchstabDiff c (sInf S) ≤ 0) : 2 < sInf S := by
  by_contra hle2
  have ht₀_le2 : sInf S ≤ 2 := le_of_not_gt hle2
  have hgt₀_eq := buchstabDiff_mul_eq_of_Icc c hge ht₀_le2
  linarith

private theorem buchstabDiff_mul_nonneg_of_tendsto {c s : ℝ} (hs : 1 < s)
    (hlt : ∀ t, 1 ≤ t → t < s → 0 < t * buchstabDiff c t) :
    0 ≤ s * buchstabDiff c s := by
  have htend : Tendsto (fun t => t * buchstabDiff c t) (𝓝[<] s) (𝓝 (s * buchstabDiff c s)) :=
    ((buchstabDiff_mul_continuousOn_Ici c).continuousAt (Ici_mem_nhds hs)).tendsto.mono_left
      nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT hs] with x hx
  exact (hlt x hx.1.le hx.2).le

private theorem buchstabDiff_mul_self_integral_eq_zero (c : ℝ) {s : ℝ} (hs : 2 ≤ s)
    (h0 : (s - 1) * (s * buchstabDiff c s) = 0) :
    ∫ t in (s - 1)..s, t * buchstabDiff c t = 0 := by
  have hself := buchstabDiff_self_integral c hs
  linarith

private theorem buchstabDiff_mul_nonneg_on_Ioc {c s : ℝ} (hs : 2 ≤ s)
    (hlt : ∀ t, 1 ≤ t → t < s → 0 < t * buchstabDiff c t) :
    ∀ t ∈ Set.Ioc (s - 1) s, 0 ≤ t * buchstabDiff c t := by
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt'
  · exact buchstabDiff_mul_nonneg_of_tendsto (by linarith [hs]) hlt
  · exact (hlt t (by linarith [ht.1]) hlt').le

private theorem buchstabDiff_mul_integral_pos {c s : ℝ} (hs : 2 ≤ s)
    (hlt : ∀ t, 1 ≤ t → t < s → 0 < t * buchstabDiff c t) :
    0 < ∫ t in (s - 1)..s, t * buchstabDiff c t := by
  have hpos_mid : 0 < (s - 1 / 2) * buchstabDiff c (s - 1 / 2) :=
    hlt (s - 1 / 2) (by linarith) (by linarith)
  have hcont_sub : ContinuousOn (fun t => t * buchstabDiff c t) (Set.Icc (s - 1) s) :=
    (buchstabDiff_mul_continuousOn_Ici c).mono fun t ht => by
      simp only [Set.mem_Ici]; linarith [ht.1]
  exact integral_pos (by linarith) hcont_sub (buchstabDiff_mul_nonneg_on_Ioc hs hlt)
    ⟨s - 1 / 2, ⟨by linarith, by linarith⟩, hpos_mid⟩

private theorem buchstabDiff_mul_pos_of_ge_one {c : ℝ} (hc : 0 < c) :
    ∀ t, 1 ≤ t → 0 < t * buchstabDiff c t := by
  by_contra hbad
  push Not at hbad
  let g : ℝ → ℝ := fun t => t * buchstabDiff c t
  let S : Set ℝ := Set.Ici (1 : ℝ) ∩ g ⁻¹' Set.Iic 0
  have hS_ne : S.Nonempty := by
    rcases hbad with ⟨t, ht1, hgt⟩
    exact ⟨t, ht1, hgt⟩
  have hS_bdd : BddBelow S := ⟨1, fun _ hx => hx.1⟩
  have hS_closed : IsClosed S :=
    (buchstabDiff_mul_continuousOn_Ici c).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
  obtain ⟨hge1, hle0, hlt⟩ := sInf_buchstabDiff_mul_props c hS_ne hS_bdd hS_closed
    (fun _ hx => hx.1) (fun _ hx => hx.2) (fun _ ht1 hle => ⟨ht1, hle⟩)
  have hs2 : 2 < sInf S := two_lt_of_buchstabDiff_mul_props hc hge1 hle0
  have hs1 : 1 < sInf S := by linarith
  have hge0 : 0 ≤ sInf S * buchstabDiff c (sInf S) :=
    buchstabDiff_mul_nonneg_of_tendsto hs1 hlt
  have hzero : (sInf S - 1) * (sInf S * buchstabDiff c (sInf S)) = 0 := by
    rw [le_antisymm hle0 hge0, mul_zero]
  have hI0 : ∫ u in (sInf S - 1)..sInf S, u * buchstabDiff c u = 0 :=
    buchstabDiff_mul_self_integral_eq_zero c hs2.le hzero
  have hIpos : 0 < ∫ u in (sInf S - 1)..sInf S, u * buchstabDiff c u :=
    buchstabDiff_mul_integral_pos hs2.le hlt
  linarith

theorem buchstabf_lt_buchstabF {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    buchstabf c s < buchstabF c s := by
  by_cases hs2 : s ≤ 2
  · rw [buchstabf_le_two c hs2, buchstabF_on_zero_two c hs hs2]
    exact div_pos hc hs
  · have hs2' : 2 < s := lt_of_not_ge hs2
    have hgs : 0 < s * buchstabDiff c s := buchstabDiff_mul_pos_of_ge_one hc s (by linarith)
    have hdiff : 0 < buchstabDiff c s := pos_of_mul_pos_right hgs (by linarith)
    dsimp [buchstabDiff] at hdiff
    linarith

/- ### Auxiliary lemmas for `buchstabF_antitoneOn_and_buchstabf_monotoneOn` -/

private theorem buchstabF_antitoneOn_of_lt {c s₀ : ℝ} (hs₀_pos : 0 < s₀)
    (hgood_lt : ∀ s, s < s₀ → AntitoneOn (buchstabF c) (Set.Ioc 0 s)) :
    AntitoneOn (buchstabF c) (Set.Ioc 0 s₀) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hy.2 with hyeq | hylt
  · rw [hyeq] at hxy ⊢
    rcases eq_or_lt_of_le hxy with rfl | hxlt
    · exact le_refl _
    · have hca := (buchstabF_continuousOn c).continuousAt (Ioi_mem_nhds hs₀_pos)
      have hle_ev : ∀ᶠ z in 𝓝[<] s₀, buchstabF c z ≤ buchstabF c x := by
        filter_upwards [Ioo_mem_nhdsLT hxlt] with z hz
        exact hgood_lt z hz.2 ⟨hx.1, hz.1.le⟩ ⟨by linarith [hx.1, hz.1], le_refl z⟩ hz.1.le
      exact le_of_tendsto (hca.tendsto.mono_left nhdsWithin_le_nhds) hle_ev
  · exact hgood_lt y hylt ⟨hx.1, hxy⟩ ⟨hy.1, le_refl y⟩ hxy

private theorem buchstabf_monotoneOn_of_lt {c s₀ : ℝ} (hs₀_pos : 0 < s₀)
    (hgood_lt : ∀ s, s < s₀ → MonotoneOn (buchstabf c) (Set.Ioc 0 s)) :
    MonotoneOn (buchstabf c) (Set.Ioc 0 s₀) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hy.2 with hyeq | hylt
  · rw [hyeq] at hxy ⊢
    rcases eq_or_lt_of_le hxy with rfl | hxlt
    · exact le_refl _
    · have hca := (buchstabf_continuousOn c).continuousAt (Ioi_mem_nhds hs₀_pos)
      have hle_ev : ∀ᶠ z in 𝓝[<] s₀, buchstabf c x ≤ buchstabf c z := by
        filter_upwards [Ioo_mem_nhdsLT hxlt] with z hz
        exact hgood_lt z hz.2 ⟨hx.1, hz.1.le⟩ ⟨by linarith [hx.1, hz.1], le_refl z⟩ hz.1.le
      exact ge_of_tendsto (hca.tendsto.mono_left nhdsWithin_le_nhds) hle_ev
  · exact hgood_lt y hylt ⟨hx.1, hxy⟩ ⟨hy.1, le_refl y⟩ hxy

private theorem buchstabF_antitone_buchstabf_monotone_of_gap {c s₀ a b m : ℝ}
    (hs₀_pos : 0 < s₀) (hsa : s₀ ≤ a) (hab : a ≤ b) (hb2 : 2 ≤ a) (hb0 : 0 < b)
    (hgood : AntitoneOn (buchstabF c) (Set.Ioc 0 s₀) ∧ MonotoneOn (buchstabf c) (Set.Ioc 0 s₀))
    (hm1 : buchstabf c s₀ < m) (hm2 : m < buchstabF c s₀)
    (hFa : m < buchstabF c a) (hfa : buchstabf c a < m)
    (htop : ∀ t, a ≤ t → t ≤ b → t - 1 ≤ s₀) :
    buchstabF c b ≤ buchstabF c a ∧ buchstabf c a ≤ buchstabf c b := by
  have hIF := buchstabF_integral_eq c hb2 hab
  have hIf := buchstabf_integral_eq c hb2 hab
  have hi_f : IntervalIntegrable (fun t => buchstabf c (t - 1)) volume a b :=
    buchstab_intervalIntegrable_shift (buchstabf_continuousOn c) (by linarith) (by linarith)
  have hi_F : IntervalIntegrable (fun t => buchstabF c (t - 1)) volume a b :=
    buchstab_intervalIntegrable_shift (buchstabF_continuousOn c) (by linarith) (by linarith)
  have hF_le : buchstabF c b ≤ buchstabF c a := by
    have hI_le : ∫ t in a..b, buchstabf c (t - 1) ≤ ∫ _ in a..b, buchstabF c a := by
      refine integral_mono_on hab hi_f intervalIntegrable_const fun t ht => ?_
      have ht1_pos : 0 < t - 1 := by linarith [ht.1]
      have ht1_le : t - 1 ≤ s₀ := htop t ht.1 ht.2
      have hmono_t := hgood.2 ⟨ht1_pos, ht1_le⟩ ⟨hs₀_pos, le_refl s₀⟩ ht1_le
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hI_le
    have hmul : b * buchstabF c b ≤ b * buchstabF c a := by linarith
    exact le_of_mul_le_mul_left hmul hb0
  have hf_le : buchstabf c a ≤ buchstabf c b := by
    have hI_ge : ∫ _ in a..b, buchstabf c a ≤ ∫ t in a..b, buchstabF c (t - 1) := by
      refine integral_mono_on hab intervalIntegrable_const hi_F fun t ht => ?_
      have ht1_pos : 0 < t - 1 := by linarith [ht.1]
      have ht1_le : t - 1 ≤ s₀ := htop t ht.1 ht.2
      have hanti_t := hgood.1 ⟨ht1_pos, ht1_le⟩ ⟨hs₀_pos, le_refl s₀⟩ ht1_le
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hI_ge
    have hmul : b * buchstabf c a ≤ b * buchstabf c b := by linarith
    exact le_of_mul_le_mul_left hmul hb0
  exact ⟨hF_le, hf_le⟩

private theorem antitoneOn_and_monotoneOn_of_gap {c s₀ ε : ℝ} (hs₀_pos : 0 < s₀)
    (hgood_s₀ : AntitoneOn (buchstabF c) (Set.Ioc 0 s₀) ∧ MonotoneOn (buchstabf c) (Set.Ioc 0 s₀))
    (hmono_loc : ∀ a b, s₀ ≤ a → a ≤ b → b ≤ s₀ + ε →
      buchstabF c b ≤ buchstabF c a ∧ buchstabf c a ≤ buchstabf c b) :
    AntitoneOn (buchstabF c) (Set.Ioc 0 (s₀ + ε)) ∧
      MonotoneOn (buchstabf c) (Set.Ioc 0 (s₀ + ε)) := by
  constructor
  · intro x hx y hy hxy
    rcases le_or_gt y s₀ with hys₀ | hs₀y
    · exact hgood_s₀.1 ⟨hx.1, hxy.trans hys₀⟩ ⟨hy.1, hys₀⟩ hxy
    · rcases le_or_gt x s₀ with hxs₀ | hs₀x
      · have h1 := hgood_s₀.1 ⟨hx.1, hxs₀⟩ ⟨hs₀_pos, le_refl s₀⟩ hxs₀
        have h2 := (hmono_loc s₀ y (le_refl s₀) hs₀y.le hy.2).1
        exact h2.trans h1
      · exact (hmono_loc x y hs₀x.le hxy hy.2).1
  · intro x hx y hy hxy
    rcases le_or_gt y s₀ with hys₀ | hs₀y
    · exact hgood_s₀.2 ⟨hx.1, hxy.trans hys₀⟩ ⟨hy.1, hys₀⟩ hxy
    · rcases le_or_gt x s₀ with hxs₀ | hs₀x
      · have h1 := hgood_s₀.2 ⟨hx.1, hxs₀⟩ ⟨hs₀_pos, le_refl s₀⟩ hxs₀
        have h2 := (hmono_loc s₀ y (le_refl s₀) hs₀y.le hy.2).2
        exact h1.trans h2
      · exact (hmono_loc x y hs₀x.le hxy hy.2).2

private theorem not_mem_bad_set_of_gap {c : ℝ} (hc : 0 < c) (n : ℕ) {S : Set ℝ}
    (hS : S.Nonempty) (hS_bdd : BddBelow S)
    (hS_upper : ∀ w ∈ S, w ≤ (n : ℝ) + 3)
    (hs₀_ge : (n : ℝ) + 2 ≤ sInf S) (hs₀_le : sInf S ≤ (n : ℝ) + 3)
    (hgood_s₀ : AntitoneOn (buchstabF c) (Set.Ioc 0 (sInf S)) ∧
      MonotoneOn (buchstabf c) (Set.Ioc 0 (sInf S)))
    (hs₀_not_mem : sInf S ∉ S)
    (hS_bad : ∀ s ∈ S, ¬ (AntitoneOn (buchstabF c) (Set.Ioc 0 s) ∧
      MonotoneOn (buchstabf c) (Set.Ioc 0 s))) :
    False := by
  let s₀ : ℝ := sInf S
  have hs₀_pos : 0 < s₀ := by linarith
  have hs₀_lt : s₀ < (n : ℝ) + 3 := by
    rcases eq_or_lt_of_le hs₀_le with hEq | hlt
    · obtain ⟨w, hw⟩ := hS
      exfalso
      have hws : w = sInf S := le_antisymm ((hS_upper w hw).trans hEq.symm.le) (csInf_le hS_bdd hw)
      rw [hws] at hw
      exact hs₀_not_mem hw
    · exact hlt
  have hgap : buchstabf c s₀ < buchstabF c s₀ := buchstabf_lt_buchstabF hc hs₀_pos
  let m : ℝ := (buchstabf c s₀ + buchstabF c s₀) / 2
  have hm1 : buchstabf c s₀ < m := by dsimp [m]; linarith
  have hm2 : m < buchstabF c s₀ := by dsimp [m]; linarith
  have hcaF : ContinuousAt (buchstabF c) s₀ :=
    (buchstabF_continuousOn c).continuousAt (Ioi_mem_nhds hs₀_pos)
  have hcaf : ContinuousAt (buchstabf c) s₀ :=
    (buchstabf_continuousOn c).continuousAt (Ioi_mem_nhds hs₀_pos)
  have hev : ∀ᶠ v in 𝓝 s₀, m < buchstabF c v ∧ buchstabf c v < m :=
    (hcaF.eventually (Ioi_mem_nhds hm2)).and (hcaf.eventually (Iio_mem_nhds hm1))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let ε : ℝ := min (δ / 2) ((n : ℝ) + 3 - s₀)
  have hε_pos : 0 < ε := lt_min (by positivity) (by linarith)
  have hε_le_top : s₀ + ε ≤ (n : ℝ) + 3 := by
    linarith [min_le_right (δ / 2) ((n : ℝ) + 3 - s₀)]
  have hδ_ball : ∀ v ∈ Set.Icc s₀ (s₀ + ε), m < buchstabF c v ∧ buchstabf c v < m := by
    intro v hv
    refine hδ ?_
    rw [Real.dist_eq, abs_lt]
    have hε_le : ε ≤ δ / 2 := min_le_left _ _
    constructor <;> linarith [hv.1, hv.2]
  have hmono_loc : ∀ a b, s₀ ≤ a → a ≤ b → b ≤ s₀ + ε →
      buchstabF c b ≤ buchstabF c a ∧ buchstabf c a ≤ buchstabf c b := by
    intro a b hsa hab hbs
    exact buchstabF_antitone_buchstabf_monotone_of_gap hs₀_pos hsa hab (by linarith) (by linarith)
      hgood_s₀ hm1 hm2 ((hδ_ball a ⟨hsa, hab.trans hbs⟩).1) ((hδ_ball a ⟨hsa, hab.trans hbs⟩).2)
      (fun t _ ht2 => by linarith [ht2, hbs, hε_le_top, hs₀_lt, hs₀_ge])
  have hgood_ext :
      AntitoneOn (buchstabF c) (Set.Ioc 0 (s₀ + ε)) ∧
      MonotoneOn (buchstabf c) (Set.Ioc 0 (s₀ + ε)) :=
    antitoneOn_and_monotoneOn_of_gap hs₀_pos hgood_s₀ hmono_loc
  have hS_ge : ∀ s ∈ S, s₀ + ε ≤ s := fun s hs => by
    by_contra hlt
    have hs_le : s ≤ s₀ + ε := (not_le.mp hlt).le
    have hcontra : AntitoneOn (buchstabF c) (Set.Ioc 0 s) ∧ MonotoneOn (buchstabf c) (Set.Ioc 0 s) :=
      ⟨hgood_ext.1.mono fun x hx => ⟨hx.1, hx.2.trans hs_le⟩,
       hgood_ext.2.mono fun x hx => ⟨hx.1, hx.2.trans hs_le⟩⟩
    exact hS_bad s hs hcontra
  have hinf : s₀ + ε ≤ sInf S := le_csInf hS hS_ge
  linarith

private theorem buchstabF_antitoneOn_and_buchstabf_monotoneOn_step {c : ℝ} (hc : 0 < c) (n : ℕ)
    (ih : AntitoneOn (buchstabF c) (Set.Ioc 0 ((n : ℝ) + 2)) ∧
      MonotoneOn (buchstabf c) (Set.Ioc 0 ((n : ℝ) + 2))) :
    AntitoneOn (buchstabF c) (Set.Ioc 0 ((n : ℝ) + 3)) ∧
      MonotoneOn (buchstabf c) (Set.Ioc 0 ((n : ℝ) + 3)) := by
  let S : Set ℝ :=
    { s ∈ Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3) |
      ¬ (AntitoneOn (buchstabF c) (Set.Ioc 0 s) ∧ MonotoneOn (buchstabf c) (Set.Ioc 0 s)) }
  by_cases hS : S.Nonempty
  · exfalso
    have hS_bdd : BddBelow S := ⟨(n : ℝ) + 2, fun _ hx => hx.1.1⟩
    have hs₀_ge : (n : ℝ) + 2 ≤ sInf S := le_csInf hS fun _ hx => hx.1.1
    have hs₀_le : sInf S ≤ (n : ℝ) + 3 := by
      obtain ⟨w, hw⟩ := hS
      exact (csInf_le hS_bdd hw).trans hw.1.2
    have hgood_lt : ∀ s, s < sInf S →
        AntitoneOn (buchstabF c) (Set.Ioc 0 s) ∧ MonotoneOn (buchstabf c) (Set.Ioc 0 s) := by
      intro s hss₀
      by_cases hs2 : s ≤ (n : ℝ) + 2
      · exact ⟨ih.1.mono fun x hx => ⟨hx.1, hx.2.trans hs2⟩,
          ih.2.mono fun x hx => ⟨hx.1, hx.2.trans hs2⟩⟩
      · have hs_not : s ∉ S := fun hmem => absurd (csInf_le hS_bdd hmem) (not_le.mpr hss₀)
        have hs_mem : s ∈ Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3) := ⟨by linarith, by linarith⟩
        simp only [S, Set.mem_ofPred_eq, hs_mem, true_and, not_not] at hs_not
        exact hs_not
    have hgood_s₀ :
        AntitoneOn (buchstabF c) (Set.Ioc 0 (sInf S)) ∧
        MonotoneOn (buchstabf c) (Set.Ioc 0 (sInf S)) :=
      ⟨buchstabF_antitoneOn_of_lt (by linarith : 0 < sInf S) fun s hs => (hgood_lt s hs).1,
        buchstabf_monotoneOn_of_lt (by linarith : 0 < sInf S) fun s hs => (hgood_lt s hs).2⟩
    exact not_mem_bad_set_of_gap hc n hS hS_bdd (fun _ hw => hw.1.2) hs₀_ge hs₀_le hgood_s₀
      (fun hmem => hmem.2 hgood_s₀) (fun _ hs => hs.2)
  · have hnot : ((n : ℝ) + 3) ∉ S := fun hmem => hS ⟨(n : ℝ) + 3, hmem⟩
    dsimp only [S] at hnot
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, le_refl, and_true] at hnot
    have hres : AntitoneOn (buchstabF c) (Set.Ioc 0 ((n : ℝ) + 3)) ∧
        MonotoneOn (buchstabf c) (Set.Ioc 0 ((n : ℝ) + 3)) := by
      by_contra hbad
      exact hnot ⟨by linarith, hbad⟩
    exact hres

theorem buchstabF_antitoneOn_and_buchstabf_monotoneOn {c : ℝ} (hc : 0 < c) :
    AntitoneOn (buchstabF c) (Set.Ioi 0) ∧ MonotoneOn (buchstabf c) (Set.Ioi 0) := by
  have hstep : ∀ n : ℕ,
      AntitoneOn (buchstabF c) (Set.Ioc 0 ((n : ℝ) + 2)) ∧
      MonotoneOn (buchstabf c) (Set.Ioc 0 ((n : ℝ) + 2)) := by
    intro n
    induction n with
    | zero =>
      constructor
      · intro a ha b hb hab
        rw [buchstabF_on_zero_two c ha.1 (by simpa using ha.2),
          buchstabF_on_zero_two c hb.1 (by simpa using hb.2)]
        exact div_le_div_of_nonneg_left hc.le ha.1 hab
      · intro a ha b hb _
        rw [buchstabf_le_two c (by simpa using ha.2), buchstabf_le_two c (by simpa using hb.2)]
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 3 by push_cast; ring]
      exact buchstabF_antitoneOn_and_buchstabf_monotoneOn_step hc n ih
  constructor
  · intro x hx y hy hxy
    obtain ⟨n, hn⟩ := exists_nat_gt y
    exact (hstep n).1 ⟨hx, by linarith⟩ ⟨hy, by linarith⟩ hxy
  · intro x hx y hy hxy
    obtain ⟨n, hn⟩ := exists_nat_gt y
    exact (hstep n).2 ⟨hx, by linarith⟩ ⟨hy, by linarith⟩ hxy

theorem buchstabF_antitoneOn {c : ℝ} (hc : 0 < c) : AntitoneOn (buchstabF c) (Set.Ioi 0) :=
  (buchstabF_antitoneOn_and_buchstabf_monotoneOn hc).1

theorem buchstabf_monotoneOn {c : ℝ} (hc : 0 < c) : MonotoneOn (buchstabf c) (Set.Ioi 0) :=
  (buchstabF_antitoneOn_and_buchstabf_monotoneOn hc).2

theorem buchstabF_antitoneOn_one {c : ℝ} (hc : 0 < c) : AntitoneOn (buchstabF c) (Set.Ici 1) :=
  (buchstabF_antitoneOn hc).mono fun _ hx => by simp only [Set.mem_Ioi]; linarith [Set.mem_Ici.mp hx]

theorem buchstabf_monotoneOn_zero {c : ℝ} (hc : 0 < c) : MonotoneOn (buchstabf c) (Set.Ici 0) := by
  intro x hx y hy hxy
  · rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx0
    · rw [buchstabf_le_two c (by norm_num)]
      rcases le_or_gt y 2 with hy2 | hy2
      · rw [buchstabf_le_two c hy2]
      · have h2 := (buchstabf_monotoneOn hc) (by norm_num : (0 : ℝ) < 2)
          (by simp only [Set.mem_Ioi]; linarith) hy2.le
        rw [buchstabf_le_two c (le_refl 2)] at h2
        exact h2
    · exact (buchstabf_monotoneOn hc) hx0 (lt_of_lt_of_le hx0 hxy) hxy

theorem buchstabf_nonneg {c : ℝ} (hc : 0 ≤ c) (s : ℝ) : 0 ≤ buchstabf c s := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [buchstabf_smul, zero_mul]
  · rcases le_or_gt s 2 with hs2 | hs2
    · rw [buchstabf_le_two c hs2]
    · have h := (buchstabf_monotoneOn hc_pos) (by norm_num : (0 : ℝ) < 2)
        (by simp only [Set.mem_Ioi]; linarith) hs2.le
      rw [buchstabf_le_two c (le_refl 2)] at h
      exact h

theorem buchstabF_pos {c s : ℝ} (hc : 0 < c) (hs : 0 < s) : 0 < buchstabF c s :=
  lt_of_le_of_lt (buchstabf_nonneg hc.le s) (buchstabf_lt_buchstabF hc hs)

theorem one_lt_buchstabF_cBuchstab_three : 1 < buchstabF cBuchstab 3 := by
  rw [buchstabF_on_zero_three cBuchstab (by norm_num) (le_refl 3)]
  have h := three_lt_cBuchstab
  linarith

theorem one_lt_buchstabF_cBuchstab_of_le_three {s : ℝ} (hs0 : 0 < s) (hs3 : s ≤ 3) :
    1 < buchstabF cBuchstab s :=
  lt_of_lt_of_le one_lt_buchstabF_cBuchstab_three
    ((buchstabF_antitoneOn cBuchstab_pos) hs0 (by norm_num) hs3)

theorem buchstabF_sandwich {c : ℝ} (hc : 0 < c) {a s : ℝ} (ha : 2 ≤ a) (has : a ≤ s) :
    a * buchstabF c a + (s - a) * buchstabf c (a - 1) ≤ s * buchstabF c s ∧
    s * buchstabF c s ≤ a * buchstabF c a + (s - a) * buchstabf c (s - 1) := by
  have hEq := buchstabF_integral_eq c ha has
  have hi : IntervalIntegrable (fun t => buchstabf c (t - 1)) volume a s :=
    buchstab_intervalIntegrable_shift (buchstabf_continuousOn c) (by linarith) (by linarith)
  have hlo : (s - a) * buchstabf c (a - 1) ≤ ∫ t in a..s, buchstabf c (t - 1) := by
    have hc_int : ∫ _ in a..s, buchstabf c (a - 1) = (s - a) * buchstabf c (a - 1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hc_int]
    refine integral_mono_on has intervalIntegrable_const hi fun t ht => ?_
    exact (buchstabf_monotoneOn hc) (by simp only [Set.mem_Ioi]; linarith)
      (by simp only [Set.mem_Ioi]; linarith [ha, ht.1]) (by linarith [ht.1])
  have hhi : ∫ t in a..s, buchstabf c (t - 1) ≤ (s - a) * buchstabf c (s - 1) := by
    have hc_int : ∫ _ in a..s, buchstabf c (s - 1) = (s - a) * buchstabf c (s - 1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hc_int]
    refine integral_mono_on has hi intervalIntegrable_const fun t ht => ?_
    exact (buchstabf_monotoneOn hc) (by simp only [Set.mem_Ioi]; linarith [ha, ht.1])
      (by simp only [Set.mem_Ioi]; linarith) (by linarith [ht.2])
  constructor <;> linarith

theorem buchstabf_sandwich {c : ℝ} (hc : 0 < c) {a s : ℝ} (ha : 2 ≤ a) (has : a ≤ s) :
    a * buchstabf c a + (s - a) * buchstabF c (s - 1) ≤ s * buchstabf c s ∧
    s * buchstabf c s ≤ a * buchstabf c a + (s - a) * buchstabF c (a - 1) := by
  have hEq := buchstabf_integral_eq c ha has
  have hi : IntervalIntegrable (fun t => buchstabF c (t - 1)) volume a s :=
    buchstab_intervalIntegrable_shift (buchstabF_continuousOn c) (by linarith) (by linarith)
  have hlo : (s - a) * buchstabF c (s - 1) ≤ ∫ t in a..s, buchstabF c (t - 1) := by
    have hc_int : ∫ _ in a..s, buchstabF c (s - 1) = (s - a) * buchstabF c (s - 1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hc_int]
    refine integral_mono_on has intervalIntegrable_const hi fun t ht => ?_
    exact (buchstabF_antitoneOn hc) (by simp only [Set.mem_Ioi]; linarith [ha, ht.1])
      (by simp only [Set.mem_Ioi]; linarith) (by linarith [ht.2])
  have hhi : ∫ t in a..s, buchstabF c (t - 1) ≤ (s - a) * buchstabF c (a - 1) := by
    have hc_int : ∫ _ in a..s, buchstabF c (a - 1) = (s - a) * buchstabF c (a - 1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hc_int]
    refine integral_mono_on has hi intervalIntegrable_const fun t ht => ?_
    exact (buchstabF_antitoneOn hc) (by simp only [Set.mem_Ioi]; linarith)
      (by simp only [Set.mem_Ioi]; linarith [ha, ht.1]) (by linarith [ht.1])
  constructor <;> linarith

end BuchstabFunctions

end BuchstabSwitching
