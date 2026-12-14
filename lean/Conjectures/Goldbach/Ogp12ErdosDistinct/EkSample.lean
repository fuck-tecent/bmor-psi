import Conjectures.Goldbach.Ogp12ErdosDistinct.EkLocalDensity

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_aux
open MeasureTheory Filter Real Finset
noncomputable section

theorem log_lower {radius : ℝ} (hl : 3 ≤ radius) : 1 ≤ Real.log radius := by
  rw [Real.le_log_iff_exp_le (by linarith : 0 < radius)]
  exact Real.exp_one_lt_three.le.trans hl

def radial (first second : ℝ) := ((1 : ℕ) : ℝ) * first ^ 2 + ((1 : ℕ) : ℝ) * second ^ 2

def kernel (divide : Bool) (bound first second : ℝ) : ℝ :=
  let radius := radial first second
  if 3 ≤ radius ∧ radius ≤ bound then
    if divide then 1 / (Real.log first * Real.log radius) else 1 / Real.log first
  else 0

def disk (divide : Bool) (bound : ℝ) : ℝ :=
  ∫ first in Set.Ici (2 : ℝ), ∫ second : ℝ, kernel divide bound first second

theorem radial_eq (first second : ℝ) : radial first second = first ^ 2 + second ^ 2 := by
  simp [radial]

theorem measurable_kernel (divide : Bool) (bound : ℝ) :
    Measurable (Function.uncurry (kernel divide bound)) := by
  have hr : Measurable (fun point : ℝ × ℝ => radial point.1 point.2) := by
    simp only [radial_eq]
    fun_prop
  have hs : MeasurableSet {point : ℝ × ℝ | 3 ≤ radial point.1 point.2 ∧
      radial point.1 point.2 ≤ bound} :=
    (measurableSet_le measurable_const hr).inter (measurableSet_le hr measurable_const)
  change Measurable (fun point : ℝ × ℝ => kernel divide bound point.1 point.2)
  simp only [kernel]
  refine Measurable.ite hs ?_ measurable_const
  cases divide
  · exact measurable_const.div measurable_fst.log
  · exact measurable_const.div (measurable_fst.log.mul hr.log)

def boxMajorant (bound cost arg : ℝ) : ℝ :=
  (Set.Icc (-Real.sqrt bound) (Real.sqrt bound)).indicator (fun _ => cost) arg

theorem integrable_box (bound cost : ℝ) : Integrable (boxMajorant bound cost) := by
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (isCompact_Icc.measure_lt_top.ne))

theorem box_mem {arg bound : ℝ} (hs : arg ^ 2 ≤ bound) :
    arg ∈ Set.Icc (-Real.sqrt bound) (Real.sqrt bound) :=
  ⟨neg_le.mp (Real.le_sqrt_of_sq_le (by rwa [neg_sq])), Real.le_sqrt_of_sq_le hs⟩

theorem kernel_majorant (divide : Bool) (bound : ℝ) {first : ℝ} (hf : 2 ≤ first) (second : ℝ) :
    ‖kernel divide bound first second‖ ≤ boxMajorant bound (1 / Real.log 2) second := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log first := Real.log_le_log (by norm_num) hf
  unfold kernel
  dsimp only
  split
  · rename_i hregion
    have hsub := hregion.2
    rw [radial_eq] at hsub
    rw [boxMajorant, Set.indicator_of_mem (box_mem (by nlinarith : second ^ 2 ≤ bound)),
      Real.norm_eq_abs]
    have hden := log_lower hregion.1
    have hfpos := htwo.trans_le hlog
    split
    · rw [abs_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le htwo (hlog.trans (le_mul_of_one_le_right hfpos.le hden))
    · rw [abs_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le htwo hlog
  · rw [norm_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) _

theorem kernel_inner (divide : Bool) (bound : ℝ) {first : ℝ} (hf : 2 ≤ first) :
    Integrable (kernel divide bound first) := by
  refine (integrable_box bound (1 / Real.log 2)).mono' ?_
    (Eventually.of_forall (kernel_majorant divide bound hf))
  exact ((measurable_kernel divide bound).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable

theorem kernel_outer (divide : Bool) (bound : ℝ) :
    Integrable (fun first => ∫ second : ℝ, kernel divide bound first second)
      (volume.restrict (Set.Ici 2)) := by
  let cost := ∫ second, boxMajorant bound (1 / Real.log 2) second
  refine (integrable_box bound cost).restrict.mono'
    (measurable_kernel divide bound).stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with first hf
  by_cases hs : first ∈ Set.Icc (-Real.sqrt bound) (Real.sqrt bound)
  · rw [boxMajorant, Set.indicator_of_mem hs]
    exact norm_integral_le_of_norm_le (integrable_box bound (1 / Real.log 2))
      (Eventually.of_forall (kernel_majorant divide bound hf))
  · have hout : ∀ second, kernel divide bound first second = 0 := by
      intro second
      have hnot : ¬radial first second ≤ bound := by
        rw [radial_eq]
        exact fun hle => hs (box_mem (by nlinarith))
      simp [kernel, hnot]
    simp [hout, boxMajorant, hs]

lemma kernel_nn {u : ℝ} (hu : 2 ≤ u) (X v : ℝ) : 0 ≤ kernel true X u v := by
  simp only [kernel, ite_true]
  split
  · next hw =>
      have := log_pos (show 1 < u by linarith)
      have := log_pos (show 1 < radial u v by linarith [hw.1])
      positivity
  · exact le_rfl

lemma rectangle {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : IntegrableOn f (Set.Icc a b))
    (hh : ∀ x ∈ Set.Icc a b, c ≤ f x) : (b-a)*c ≤ ∫ x in Set.Icc a b, f x := by
  have hi : IntegrableOn (fun _ => c) (Set.Icc a b) := integrableOn_const isCompact_Icc.measure_lt_top.ne
  have h := setIntegral_mono_on hi hf measurableSet_Icc hh
  simpa [setIntegral_const,Real.volume_real_Icc_of_le hab] using h

theorem disk_lower {X : ℝ} (hx : 64 ≤ X) : X / (16 * log X ^ 2) ≤ disk true X / 2 := by
  have hx0 : 0 < X := by linarith
  let b := √X
  have hb : 8 ≤ b := le_sqrt_of_sq_le (by linarith)
  have hb2 : b^2 = X := sq_sqrt hx0.le
  have hs : Set.Icc (b/4) (b/2) ⊆ Set.Ici (2 : ℝ) := fun u hu => show 2 ≤ u by linarith [hu.1]
  have hi := kernel_outer true X
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ici (2:ℝ))] (fun u => ∫ v, kernel true X u v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
    exact integral_nonneg (kernel_nn hu _)
  have hlow (u : ℝ) (hu : u ∈ Set.Icc (b/4) (b/2)) :
      (b/2-0)*(1/log X^2) ≤ ∫ v, kernel true X u v := by
    have hu2 : 2 ≤ u := hs hu
    have huu := kernel_inner true X hu2
    refine le_trans (rectangle (by linarith) huu.integrableOn ?_)
      (setIntegral_le_integral huu (ae_of_all _ (kernel_nn hu2 _)))
    intro v hv
    have hw : 3 ≤ radial u v ∧ radial u v ≤ X := by
      rw [radial_eq]
      have h₁ := pow_le_pow_left₀ (by linarith : 0 ≤ u) hu.2 2
      have h₂ := pow_le_pow_left₀ hv.1 hv.2 2
      constructor <;> nlinarith [sq_nonneg v]
    simp only [kernel,hw,ite_true]
    apply one_div_le_one_div_of_le (mul_pos (log_pos (by linarith)) (log_pos (by linarith [hw.1])))
    rw [pow_two]
    exact mul_le_mul (log_le_log (by linarith) (by nlinarith [hu.2]))
      (log_le_log (by linarith [hw.1]) hw.2) (log_nonneg (by linarith [hw.1])) (log_nonneg (by linarith))
  have h := (rectangle (by linarith) (IntegrableOn.mono_set hi hs) hlow).trans
    (setIntegral_mono_set hi hn (ae_of_all _ hs))
  unfold disk
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2))
  conv_lhs => lhs; rw [← hb2]
  ring

def primeImage (X : ℝ) (q c : ℕ) := ((pairs X q c).filter fun z => z.1.Prime ∧ (normSq z).Prime).image normSq
def sample (h : ℤ) (X : ℕ) := by
  classical
  exact (Icc 2 X).filter (fun p : ℕ => Nat.Prime p ∧ 0 < (p : ℤ)+h ∧ ∃ a b : ℕ, Nat.Prime a ∧ p=a^2+b^2)
def shift (h : ℤ) (p : ℕ) := ((p : ℤ)+h).toNat
def mods (X : ℕ) := Icc 1 ⌊(X : ℝ) ^ (1/10 : ℝ)⌋₊
def level (X : ℕ) := log (log X)
def observed (h : ℤ) (X : ℕ) (D : ℝ) (q : ℕ) :=
  (((sample h X).filter fun p => q ∣ shift h p).card : ℝ) / D

lemma mem_image_prime {X q c p : ℕ} : p ∈ primeImage X q c ↔
    p ≤ X ∧ p.Prime ∧ p % q = c % q ∧ ∃ a b : ℕ, a.Prime ∧ p = a^2+b^2 := by
  simp only [primeImage,pairs,mem_image,mem_filter,mem_product,mem_Icc,Nat.floor_natCast]
  constructor
  · rintro ⟨⟨u,v⟩,⟨⟨_,h₁,h₂⟩,h₃,h₄⟩,rfl⟩
    exact ⟨h₁,h₄,h₂,u,v.natAbs,h₃,by simp [normSq,form]⟩
  · rintro ⟨hx,hp,hc,u,v,hu,rfl⟩
    have h₁ : u ≤ X := by nlinarith
    have h₂ : v ≤ X := by nlinarith
    refine ⟨(u,(v : ℤ)),?_⟩
    simp only [normSq,form,one_mul,Int.natAbs_natCast]
    exact ⟨⟨⟨⟨⟨hu.one_le,h₁⟩,by omega,by omega⟩,hx,hc⟩,hu,hp⟩,trivial⟩

lemma residue_for (h : ℤ) (X : ℕ) : ∃ c : ℕ, ∀ q : ℕ, 0 < q → q ≤ X → (q : ℤ) ∣ (c : ℤ)+h := by
  let d := (X.factorial : ℤ) * h.natAbs
  have hh : h ≤ d := by
    have hh : (1 : ℤ) ≤ X.factorial := by exact_mod_cast Nat.factorial_pos X
    exact le_trans (by omega : h ≤ (h.natAbs : ℤ)) (le_mul_of_one_le_left (by positivity) hh)
  refine ⟨(d-h).toNat, fun q hq hX => ?_⟩
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr hh), sub_add_cancel]
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hq hX)) _

lemma shift_error {X q c : ℕ} {h : ℤ} (hc : (q : ℤ) ∣ (c : ℤ)+h) :
    |(((sample h X).filter fun p => q ∣ shift h p).card : ℝ) - (primeImage X q c).card| ≤ h.natAbs+1 := by
  classical
  let T := primeImage X q c
  have he : ((sample h X).filter fun p => q ∣ shift h p) = T.filter (fun p : ℕ => 0 < (p : ℤ)+h) := by
    ext p
    have hd (hp : 0 < (p : ℤ)+h) : q ∣ shift h p ↔ p % q = c % q := by
      change _ ↔ Nat.ModEq q p c
      rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd,← Int.natCast_dvd_natCast,shift,Int.toNat_of_nonneg hp.le]
      exact ⟨fun hd => by convert hc.sub hd using 1; ring, fun hd => by convert hc.sub hd using 1; ring⟩
    simp only [T,sample,mem_filter,mem_Icc,mem_image_prime]
    exact ⟨fun ⟨⟨⟨_,hx⟩,hp,ha,hr⟩,hdv⟩ => ⟨⟨hx,hp,(hd ha).mp hdv,hr⟩,ha⟩,
      fun ⟨⟨hx,hp,hc',hr⟩,ha⟩ => ⟨⟨⟨hp.two_le,hx⟩,hp,ha,hr⟩,(hd ha).mpr hc'⟩⟩
  have hsub : T.filter (fun p : ℕ => ¬ 0 < (p : ℤ)+h) ⊆ range (h.natAbs+1) := by
    intro p hp
    have := (mem_filter.mp hp).2
    exact mem_range.mpr (by omega)
  have hn := card_le_card hsub
  rw [card_range] at hn
  rw [he]
  have ht := card_filter_add_card_filter_not (s:=T) (fun p : ℕ => 0 < (p : ℤ)+h)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (card_filter_le ..))),sub_le_iff_le_add]
  change (T.card : ℝ) ≤ _
  exact_mod_cast (show T.card ≤ h.natAbs+1+(T.filter (fun p : ℕ => 0 < (p : ℤ)+h)).card by omega)

set_option maxRecDepth 4000 in
lemma fi_bound (hfi : FiPrimesBound) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ c : ℕ,
    (∑ q ∈ mods X, |(primeImage X q c).card - density q c * (disk true X / 2)|) ≤
      K * X / log X ^ 400 := by
  obtain ⟨K,Y,hk,hh⟩ := hfi (1/10) 400 0 (by norm_num) le_rfl (by norm_num) (by norm_num)
  refine ⟨K,hk,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop Y)] with X hx c
  have ht := hh X hx (fun _ => c) (fun _ => X) (fun _ _ => ⟨by positivity,le_rfl⟩)
  change (∑ q ∈ mods X, (q.divisors.card : ℝ) ^ (0 : ℝ) *
    |(primeImage X q c).card - density q c * (disk true X / 2)|) ≤ K * X / log X ^ (400:ℝ) at ht
  simpa only [Real.rpow_zero,one_mul,Real.rpow_ofNat] using ht

lemma level_top : Tendsto level atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma mods_le {X q : ℕ} (hx : 1 ≤ (X : ℝ)) (hq : q ∈ mods X) : 0 < q ∧ q ≤ X := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hq
  refine ⟨ha, Nat.cast_le.mp ((Nat.le_floor_iff (by positivity)).mp hb |>.trans ?_)⟩
  exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1:ℝ)/10 ≤ 1)).trans_eq (Real.rpow_one _)

def congruent (X : ℕ) (h : ℤ) (c : ℕ) := ∀ q : ℕ, 0 < q → q ≤ X → (q : ℤ) ∣ (c : ℤ)+h
def errorSum (h : ℤ) (X : ℕ) (D : ℝ) (c : ℕ) :=
  ∑ q ∈ mods X, |observed h X D q - law c q|

lemma growth (B : ℝ) (hB : 0 < B) : ∀ᶠ X : ℕ in atTop,
    (X : ℝ)^(1/10 : ℝ) * B ≤ (X : ℝ) / log X ^ 400 := by
  have ht := (isLittleO_log_rpow_rpow_atTop 400 (by norm_num : (0:ℝ)<9/10)).bound (one_div_pos.mpr hB)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht, eventually_ge_atTop 2] with X hx hX
  have hpos : (0:ℝ) < X := by positivity
  have hl := log_pos (show (1:ℝ) < X by exact_mod_cast (show 1 < X by omega))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),abs_of_pos (by positivity),
    Real.rpow_ofNat,one_div,inv_mul_eq_div,le_div_iff₀ hB] at hx
  rw [le_div_iff₀ (by positivity),mul_assoc,mul_comm B]
  refine (mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ (X:ℝ)^(1/10:ℝ))).trans_eq ?_
  rw [← Real.rpow_add hpos]; norm_num

lemma scaled_error {x K V : ℝ} (hx : 64 ≤ x)
    (hl : 16*(1+K)/psi 1 ≤ log x) (hv : x / (16 * log x ^ 2) ≤ V) :
    x/log x^400 + K*x/log x^400 ≤ exp (-200 * log (log x)) * (psi 1 * V) := by
  have hp := psi_one.1
  have hlog := log_lower (show 3 ≤ x by linarith)
  have hpos : 0 < log x := by linarith
  have hx0 : 0 < x := by linarith
  have he : exp (-200 * log (log x)) = (log x ^ 200)⁻¹ := by
    rw [neg_mul, exp_neg, show (200:ℝ) = (↑(200:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log hpos]
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hp.le) (by positivity))
  have hle : 16*(1+K) ≤ log x ^ 198 * psi 1 := by
    rw [div_le_iff₀ hp] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hlog (by decide)) hp.le)
  rw [← add_div, ← one_add_mul]
  field_simp
  nlinarith

theorem distribution (hfi : FiPrimesBound) (h : ℤ) : ∀ᶠ X : ℕ in atTop,
    ∃ (c : ℕ) (D : ℝ), 0 < D ∧ congruent X h c ∧ errorSum h X D c ≤ exp (-200 * level X) := by
  obtain ⟨K,_,he⟩ := fi_bound hfi
  filter_upwards [he,growth (h.natAbs+1) (by positivity),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (64:ℝ)),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop (16*(1+K)/psi 1))] with X hf hg hx hl
  obtain ⟨c,hc⟩ := residue_for h X
  let V := disk true X / 2
  let D := psi 1 * V
  have hp := psi_one.1
  have hlog := log_pos (show (1:ℝ) < X by linarith)
  have hx0 : (0:ℝ) < X := by linarith
  have hv : 0 < V := lt_of_lt_of_le (by positivity) (disk_lower hx)
  have hd : 0 < D := mul_pos hp hv
  refine ⟨c,D,hd,hc,?_⟩
  rw [← mul_le_mul_iff_left₀ hd,errorSum,sum_mul]
  refine le_trans ?_ (scaled_error hx hl (disk_lower hx))
  have hs : (∑ _q ∈ mods X, ((h.natAbs:ℝ)+1)) ≤ (X:ℝ)/log X^400 := by
    rw [sum_const,nsmul_eq_mul]
    apply le_trans _ hg
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa [mods,Nat.card_Icc] using Nat.floor_le (by positivity : (0:ℝ) ≤ (X:ℝ)^(1/10:ℝ))
  refine le_trans ?_ (add_le_add hs (hf c))
  rw [← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hh := mods_le (by linarith) hq
  have hdq : law c q * D = density q c * V := by unfold law D; field_simp
  conv_lhs => rhs; rw [← abs_of_pos hd]
  rw [← abs_mul,sub_mul,hdq,observed,div_mul_cancel₀ _ hd.ne']
  exact (abs_sub_le _ ((primeImage X q c).card : ℝ) _).trans
    (add_le_add_left (shift_error (X:=X) (hc q hh.1 hh.2)) _)

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_aux
