import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticMinor
import Mathlib.NumberTheory.Harmonic.Bounds
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Library.KusminLandau

noncomputable section
open Finset MeasureTheory
open AnalyticNumberTheory.ExponentialSums

namespace KawadaWooley.QuarticPruning

/-- The divisor-harmonic estimate in the logarithmic sharpening of Vaughan's Lemma 2. -/
theorem sum_gcd_div_le {q : ℕ} (hq : 0 < q) (H : ℕ) :
    (∑ h ∈ Icc 1 H, (q.gcd h:ℝ)/h) ≤ (q.divisors.card:ℝ)*(1+Real.log H) := by
  have hmap : ∀ h ∈ Icc 1 H, q.gcd h ∈ q.divisors := fun h _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q h,hq.ne'⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  calc _ ≤ ∑ _d ∈ q.divisors, (harmonic H:ℝ) := by
         apply sum_le_sum
         intro d hd
         let S := (Icc 1 H).filter fun h => q.gcd h=d
         let f := fun h : ℕ => h/d
         have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
         have hdv {h} (hh : h ∈ S) : d ∣ h := (mem_filter.mp hh).2 ▸ Nat.gcd_dvd_right q h
         have hinj : Set.InjOn f S := by
           intro x hx y hy he
           have h := congrArg (fun z : ℕ => z*d) he
           simpa [f,Nat.div_mul_cancel (hdv hx),Nat.div_mul_cancel (hdv hy)] using h
         have hi : S.image f ⊆ Icc 1 H := by
           intro n hn
           obtain ⟨h,hh,rfl⟩ := mem_image.mp hn
           obtain ⟨hh1,hhH⟩ := mem_Icc.mp (mem_filter.mp hh).1
           have hx := Nat.div_mul_cancel (hdv hh)
           have hn : 0 < h/d := Nat.div_pos (Nat.le_of_dvd hh1 (hdv hh)) hd0
           exact mem_Icc.mpr ⟨hn,(Nat.div_le_self h d).trans hhH⟩
         calc _ = ∑ h ∈ S, ((f h:ℕ):ℝ)⁻¹ := by
                  apply sum_congr rfl
                  intro h hh
                  rw [(mem_filter.mp hh).2]
                  have hx : ((h/d:ℕ):ℝ)*(d:ℝ) = (h:ℝ) := by exact_mod_cast Nat.div_mul_cancel (hdv hh)
                  have hh0 : 0 < (h:ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hh).1).1
                  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd0
                  have n0 : ((h/d:ℕ):ℝ) ≠ 0 := by intro hz; rw [hz,zero_mul] at hx; linarith
                  unfold f
                  field_simp
                  nlinarith
              _ = ∑ n ∈ S.image f, (n:ℝ)⁻¹ := by rw [sum_image hinj]
              _ ≤ ∑ n ∈ Icc 1 H, (n:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => by positivity)
              _ = (harmonic H:ℝ) := by simp [harmonic_eq_sum_Icc]
       _ ≤ _ := by
         simp only [sum_const,nsmul_eq_mul]
         exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log H) (Nat.cast_nonneg _)

/-- The damping denominator can be taken at the upper endpoint H, losing one logarithm. -/
theorem sum_gcd_damped {q H : ℕ} (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) :
    (∑ h ∈ Icc 1 H, (q.gcd h:ℝ)/(1+t*h)) ≤
      ((H:ℝ)/(1+t*H)) * (q.divisors.card:ℝ)*(1+Real.log H) := by
  have hf (h : ℕ) (hh : h ∈ Icc 1 H) : (q.gcd h:ℝ)/(1+t*h) ≤
      ((H:ℝ)/(1+t*H)) * ((q.gcd h:ℝ)/h) := by
    obtain ⟨hh1,hhH⟩ := mem_Icc.mp hh
    have hh0 : 0 < (h:ℝ) := Nat.cast_pos.mpr hh1
    have hl : (h:ℝ) ≤ H := by exact_mod_cast hhH
    have hden : 0 < 1+t*(h:ℝ) := by positivity
    have hdenH : 0 < 1+t*(H:ℝ) := by positivity
    field_simp
    nlinarith only [hl]
  calc _ ≤ ∑ h ∈ Icc 1 H, ((H:ℝ)/(1+t*H)) * ((q.gcd h:ℝ)/h) := sum_le_sum hf
       _ = _ := Finset.mul_sum .. |>.symm
       _ ≤ ((H:ℝ)/(1+t*H)) * ((q.divisors.card:ℝ)*(1+Real.log H)) :=
         mul_le_mul_of_nonneg_left (sum_gcd_div_le hq H) (by positivity)
       _ = _ := by ring

private theorem integral_damping {B K : ℝ} (hB : 0 ≤ B) (hK : 0 < K) :
    (∫ β in (0:ℝ)..B, (1+K*β)⁻¹) = Real.log (1+K*B)/K := by
  have hp {β : ℝ} (hβ : β ∈ Set.uIcc 0 B) : 0 < 1+K*β := by
    rw [Set.uIcc_of_le hB] at hβ
    have := hβ.1
    positivity
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := B) (f := fun β => Real.log (1+K*β)/K) (f' := fun β => (1+K*β)⁻¹)
    (fun β hβ => by
      have ha : HasDerivAt (fun y : ℝ => 1+K*y) K β := by
        simpa using (((hasDerivAt_id β).const_mul K).const_add 1)
      convert ((ha.log (hp hβ).ne').div_const K) using 1
      field_simp)
    (by
      apply ContinuousOn.intervalIntegrable
      have hg : Continuous (fun β : ℝ => 1+K*β) := continuous_const.add (continuous_const.mul continuous_id)
      exact hg.continuousOn.inv₀ (fun β hβ => (hp hβ).ne'))
  simpa using h

/-- Integral over a single positive half-arc of the sharp gcd envelope in (4.1).
It has scale P⁻², with one harmonic logarithm and one integration logarithm. -/
theorem local_pruning_integral {q H : ℕ} (hq : 0 < q) (hH : 0 < H)
    {P B : ℝ} (hP : 0 < P) (hB : 0 ≤ B) :
    (∫ β in (0:ℝ)..B, ∑ h ∈ Icc 1 H, (q.gcd h:ℝ)*P/(1+β*h*P^3)) ≤
      (q.divisors.card:ℝ)*(1+Real.log H)*Real.log (1+B*H*P^3)/P^2 := by
  let K := (H:ℝ)*P^3
  let D := (q.divisors.card:ℝ)*(1+Real.log H)
  have hK : 0 < K := mul_pos (Nat.cast_pos.mpr hH) (pow_pos hP 3)
  have hpt (β : ℝ) (hβ : 0 ≤ β) :
      (∑ h ∈ Icc 1 H, (q.gcd h:ℝ)*P/(1+β*h*P^3)) ≤ (P*H*D) * (1+K*β)⁻¹ := by
    have h := mul_le_mul_of_nonneg_left (sum_gcd_damped (H := H) hq (mul_nonneg hβ (pow_nonneg hP.le 3))) hP.le
    rw [Finset.mul_sum] at h
    convert h using 1
    · apply sum_congr rfl
      intro n _
      ring
    · unfold K D
      ring
  have hf : IntervalIntegrable (fun β : ℝ => ∑ h ∈ Icc 1 H, (q.gcd h:ℝ)*P/(1+β*h*P^3)) volume 0 B := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_finsetSum
    intro h _
    have hg : Continuous (fun β : ℝ => 1+β*(h:ℝ)*P^3) :=
      continuous_const.add ((continuous_id.mul continuous_const).mul continuous_const)
    apply ContinuousOn.div continuousOn_const hg.continuousOn
    intro β hβ
    rw [Set.uIcc_of_le hB] at hβ
    have := hβ.1
    positivity
  have hg : IntervalIntegrable (fun β : ℝ => (P*H*D) * (1+K*β)⁻¹) volume 0 B := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul continuousOn_const
    have hk : Continuous (fun β : ℝ => 1+K*β) := continuous_const.add (continuous_const.mul continuous_id)
    apply hk.continuousOn.inv₀
    intro β hβ
    rw [Set.uIcc_of_le hB] at hβ
    have := hβ.1
    positivity
  calc _ ≤ ∫ β in (0:ℝ)..B, (P*H*D) * (1+K*β)⁻¹ :=
         intervalIntegral.integral_mono_on hB hf hg (fun β hβ => hpt β hβ.1)
       _ = _ := by
         rw [intervalIntegral.integral_const_mul,integral_damping hB hK]
         dsimp [K,D]
         rw [show (H:ℝ)*P^3*B = B*H*P^3 by ring]
         have hH' : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
         field_simp

open KawadaWooley.QuarticMinor KawadaWooley.QuarticDifference

def phase (γ h y : ℝ) := γ*(4*y^3+6*h*y^2+4*h^2*y+h^3)

theorem deriv_phase (γ h y : ℝ) :
    deriv (phase γ h) y = γ*4*((y+h)^2+(y+h)*y+y^2) := by
  have hl := ((((((hasDerivAt_id y).pow 3).const_mul 4).add
    (((hasDerivAt_id y).pow 2).const_mul (6*h))).add
    ((hasDerivAt_id y).const_mul (4*h^2))).add_const (h^3)).const_mul γ
  change HasDerivAt (phase γ h) _ y at hl
  rw [hl.deriv]
  simp [id]
  ring

private theorem phase_sum_le {P γ h : ℝ} {a b : ℕ} (hab : a ≤ b) (hP : 0 < P) (hγ : 0 < γ)
    (hsmall : γ*P^2 ≤ 1/100)
    (hbox : ∀ y ∈ Set.Icc (a:ℝ) (b:ℝ), P ≤ y ∧ y ≤ 2*P ∧ P ≤ y+h ∧ y+h ≤ 2*P) :
    ‖∑ x ∈ Icc a b, e (phase γ h x)‖ ≤ 1/(γ*P^2) := by
  let l := γ*P^2
  have hl : 0 < l := mul_pos hγ (sq_pos_of_pos hP)
  have hm : MonotoneOn (deriv (phase γ h)) (Set.Icc (a:ℝ) (b:ℝ)) := by
    intro u hu v hv huv
    rw [deriv_phase,deriv_phase]
    obtain ⟨hu0,_,huh,_⟩ := hbox u hu
    obtain ⟨hv0,_,_,_⟩ := hbox v hv
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ v+(u+h) by linarith)]
  have hd (y : ℝ) (ha : (a:ℝ) ≤ y) (hb : y ≤ (b:ℝ)) :
      l ≤ deriv (phase γ h) y ∧ deriv (phase γ h) y ≤ 1-l := by
    rw [deriv_phase]
    obtain ⟨hy,hy',hs,hs'⟩ := hbox y ⟨ha,hb⟩
    have h1 := mul_le_mul hs' hs' (by linarith : 0 ≤ y+h) (by positivity)
    have h2 := mul_le_mul hs' hy' (by linarith : 0 ≤ y) (by positivity)
    have h3 := mul_le_mul hy' hy' (by linarith : 0 ≤ y) (by positivity)
    have h4 := mul_nonneg (by linarith : 0 ≤ y+h) (by linarith : 0 ≤ y)
    have h5 := mul_le_mul hy hy hP.le (by linarith)
    constructor
    · unfold l
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hγ.le
      nlinarith [sq_nonneg (y+h)]
    · have hh : (y+h)^2+(y+h)*y+y^2 ≤ 12*P^2 := by nlinarith only [h1,h2,h3]
      have hg := mul_le_mul_of_nonneg_left hh (show 0 ≤ γ*4 by positivity)
      dsimp [l]
      nlinarith only [hg,hsmall]
  have hf : ContDiff ℝ 1 (phase γ h) := by unfold phase; fun_prop
  have hk := KusminLandau.continuous_estimate a b hab (phase γ h) hf hm l hl (by dsimp [l]; linarith) hd
  change ‖∑ n ∈ Icc a b, Complex.exp (2*Real.pi*Complex.I*(phase γ h n:ℂ))‖ ≤ 1/l at hk
  convert hk using 3
  unfold e
  congr 1
  ring

theorem slice_box {P : ℝ} (hP : 0 < P) (h : ℤ) {n : ℕ} (hn : 0 < sliceLength P h)
    (hn' : n = sliceStart P h + sliceLength P h) :
    ∀ y ∈ Set.Icc ((sliceStart P h+1:ℕ):ℝ) (n:ℝ), P ≤ y ∧ y ≤ 2*P ∧ P ≤ y+h ∧ y+h ≤ 2*P := by
  intro y hy
  obtain ⟨hal,hbu⟩ := hy
  have htop := Nat.floor_le (show 0 ≤ 2*P by linarith)
  have hbot := Nat.lt_floor_add_one P
  have hstart : ⌊P⌋₊ ≤ sliceStart P h := by unfold sliceStart; omega
  have hend : n ≤ ⌊2*P⌋₊ := by unfold sliceLength sliceStart at *; omega
  have hs : (⌊P⌋₊:ℤ) ≤ (sliceStart P h:ℤ)+h := by unfold sliceStart; omega
  have he : (n:ℤ)+h ≤ ⌊2*P⌋₊ := by unfold sliceLength sliceStart at *; omega
  have hs' : (⌊P⌋₊:ℝ) ≤ (sliceStart P h:ℝ)+(h:ℝ) := by exact_mod_cast hs
  have he' : (n:ℝ)+(h:ℝ) ≤ (⌊2*P⌋₊:ℝ) := by exact_mod_cast he
  have hlo : (⌊P⌋₊:ℝ) ≤ (sliceStart P h:ℝ) := by exact_mod_cast hstart
  have hup : (n:ℝ) ≤ (⌊2*P⌋₊:ℝ) := by exact_mod_cast hend
  push_cast at hal
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩


private theorem signed_slice_norm (β : ℝ) (h : ℤ) (a b : ℕ) :
    ‖∑ n ∈ Icc a b, e (cubic β h (n:ℝ))‖ =
      ‖∑ n ∈ Icc a b, e (phase (β*|((h:ℝ))|) h n)‖ := by
  by_cases hh : 0 ≤ (h:ℝ)
  · rw [abs_of_nonneg hh]
    apply congrArg (fun z : ℂ => ‖z‖)
    apply sum_congr rfl
    intro n _
    apply congrArg e
    unfold phase cubic
    ring
  · rw [abs_of_neg (lt_of_not_ge hh)]
    rw [← norm_star (∑ n ∈ Icc a b, e (phase (β*(-(h:ℝ))) h n)), star_sum]
    apply congrArg (fun z : ℂ => ‖z‖)
    apply sum_congr rfl
    intro n _
    rw [star_e]
    apply congrArg e
    unfold phase cubic
    ring

/-- On the central major arc, each signed quartic difference decays with its own shift. -/
theorem central_slice {P β : ℝ} (hP : 0 < P) (hβ : 0 ≤ β) (h : ℤ)
    (hsmall : β*|(h:ℝ)| *P^2 ≤ 1/100) :
    ‖∑ x ∈ Ioc (sliceStart P h) (sliceStart P h+sliceLength P h), e (cubic β h (x:ℝ))‖ ≤
       4*P/(1+β*|(h:ℝ)| *P^3) := by
  let a := sliceStart P h + 1
  let b := sliceStart P h + sliceLength P h
  let γ := β*|(h:ℝ)|
  have hγ : 0 ≤ γ := mul_nonneg hβ (abs_nonneg _)
  have hden : 0 < 1+γ*P^3 := by positivity
  have hi : Ioc (sliceStart P h) b = Icc a b := by ext x; simp [a]
  change ‖∑ x ∈ Ioc (sliceStart P h) b, e (cubic β h (x:ℝ))‖ ≤ 4*P/(1+γ*P^3)
  rw [hi,signed_slice_norm]
  by_cases hab : a ≤ b
  · have hlen : 0 < sliceLength P h := by unfold a b at hab; omega
    have hbox := slice_box hP h hlen (show b = _ from rfl)
    have ht : ‖∑ x ∈ Icc a b, e (phase γ h (x:ℝ))‖ ≤ 2*P := by
      calc _ ≤ ∑ x ∈ Icc a b, ‖e (phase γ h (x:ℝ))‖ := norm_sum_le _ _
           _ = ((b+1-a:ℕ):ℝ) := by simp [Nat.card_Icc]
           _ ≤ (b:ℝ) := by exact_mod_cast (show b+1-a ≤ b by unfold a; omega)
           _ ≤ _ := (hbox _ ⟨by exact_mod_cast hab,le_rfl⟩).2.1
    by_cases hs : γ*P^3 ≤ 1
    · exact ht.trans ((le_div_iff₀ hden).mpr (by nlinarith [mul_nonneg hP.le (sub_nonneg.mpr hs)]))
    · have hγ' : 0 < γ := lt_of_le_of_ne hγ (by intro he; rw [← he] at hs; simp at hs)
      apply (phase_sum_le hab hP hγ' hsmall hbox).trans
      apply (div_le_div_iff₀ (mul_pos hγ' (sq_pos_of_pos hP)) hden).mpr
      nlinarith only [lt_of_not_ge hs]
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hab),sum_empty,norm_zero]
    positivity

theorem sum_abs_shifts {S : Finset ℤ} {H : ℕ}
    (hn : ∀ h ∈ S, h ≠ 0 ∧ h.natAbs ≤ H) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ h ∈ S, f h.natAbs) ≤ 2*∑ n ∈ Icc 1 H, f n := by
  let F := fun h : ℤ => (h.natAbs,decide (0 ≤ h))
  have hi : Set.InjOn F S := by
    intro x hx y hy he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    simp only [F] at h1 h2
    simp only [decide_eq_decide] at h2
    omega
  have hs : S.image F ⊆ Icc 1 H ×ˢ (univ : Finset Bool) := by
    intro z hz
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hz
    obtain ⟨hh0,hH⟩ := hn h hh
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨by unfold F; exact Nat.pos_of_ne_zero (by omega),hH⟩,mem_univ _⟩
  calc _ = ∑ z ∈ S.image F, f z.1 := (sum_image hi).symm
       _ ≤ ∑ z ∈ Icc 1 H ×ˢ (univ : Finset Bool), f z.1 := sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => hf z.1)
       _ = _ := by rw [sum_product]; simp [← Finset.mul_sum]

/-- All nonconstant coefficients of the differenced quartic are even. On translating by a/2,
each signed shift acquires a constant unit phase. -/
private theorem half_translate_slice (a h : ℤ) (β : ℝ) (A B : ℕ) :
    ‖∑ n ∈ Ioc A B, e (cubic ((a:ℝ)/2+β) h (n:ℝ))‖ =
      ‖∑ n ∈ Ioc A B, e (cubic β h (n:ℝ))‖ := by
  let c := (a:ℝ)*(h:ℝ)^4/2
  have hs : (∑ n ∈ Ioc A B, e (cubic ((a:ℝ)/2+β) h (n:ℝ))) =
      e c * ∑ n ∈ Ioc A B, e (cubic β h (n:ℝ)) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro n _
    let k : ℤ := a*(2*h*(n:ℤ)^3 + 3*h^2*(n:ℤ)^2 + 2*h^3*(n:ℤ))
    have he : cubic ((a:ℝ)/2+β) h (n:ℝ) = (k:ℝ)+(c+cubic β h n) := by
      dsimp [cubic,k,c]
      push_cast
      ring
    rw [he,e_add,e_intCast,one_mul,e_add]
  rw [hs,norm_mul,norm_e,one_mul]

theorem half_integral_kernel (a : ℤ) {P W β : ℝ} (hP : 0 < P) (hβ : 0 ≤ β) {H : ℕ}
    (hH : ⌊cutoff P W⌋ ≤ (H:ℤ)) (hsmall : β*H*P^2 ≤ 1/100) :
    ‖shortKernel P W ((a:ℝ)/2+β)‖ ≤ 8*∑ h ∈ Icc 1 H, P/(1+β*h*P^3) := by
  let S := allowedShifts P W
  have hn (h : ℤ) (hh : h ∈ S) : h ≠ 0 ∧ h.natAbs ≤ H := by
    obtain ⟨h0,hb⟩ := mem_erase.mp hh
    obtain ⟨hl,hu⟩ := mem_Icc.mp hb
    exact ⟨h0,by omega⟩
  let f := fun n : ℕ => P/(1+β*n*P^3)
  have hf (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  rw [kernel_as_slices]
  calc _ ≤ ∑ h ∈ S, ‖∑ x ∈ Ioc (sliceStart P h) (sliceStart P h+sliceLength P h),
              e (cubic ((a:ℝ)/2+β) h (x:ℝ))‖ := norm_sum_le _ _
       _ ≤ ∑ h ∈ S, 4*f h.natAbs := by
           apply sum_le_sum
           intro h hh
           rw [half_translate_slice]
           have hcast : ((h.natAbs:ℕ):ℝ) = |(h:ℝ)| := by rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
           have hh' : |(h:ℝ)| ≤ (H:ℝ) := hcast ▸ (show ((h.natAbs:ℕ):ℝ) ≤ H by exact_mod_cast (hn h hh).2)
           have hsm := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh' hβ)
             (sq_nonneg P)).trans hsmall
           simpa only [f,hcast,mul_div_assoc] using central_slice hP hβ h hsm
       _ = 4 * ∑ h ∈ S, f h.natAbs := (mul_sum ..).symm
       _ ≤ 4*(2*∑ n ∈ Icc 1 H, f n) := mul_le_mul_of_nonneg_left (sum_abs_shifts hn f hf) (by norm_num)
       _ = _ := by dsimp [f]; ring


open KawadaWooley.QuarticRanges
open AnalyticNumberTheory.AdditiveNumberTheory (continuous_genExpSum norm_genExpSum_le continuous_e)

/-- The positive half of the central rational arc, pruned against any tail bounded by T. -/
theorem weighted_half_integral_pruning (a : ℤ) {P W B T : ℝ} {H : ℕ} (hP : 0 < P) (hB : 0 ≤ B)
    (hH : 0 < H) (hcut : ⌊cutoff P W⌋ ≤ (H:ℤ)) (hsmall : B*H*P^2 ≤ 1/100)
    (f : ℝ → ℂ) (hc : Continuous f) (ht : ∀ β ∈ Set.Icc 0 B, ‖f β‖ ≤ T) :
    (∫ β in (0:ℝ)..B, ‖shortKernel P W ((a:ℝ)/2+β)‖ * ‖f β‖^2) ≤
      8*T^2*(1+Real.log H)*Real.log (1+B*H*P^3)/P^2 := by
  let d := fun β : ℝ => ∑ h ∈ Icc 1 H, P/(1+β*h*P^3)
  have hK : Continuous (shortKernel P W) := by
    rw [show shortKernel P W = fun β => ∑ z ∈ shifts P W, e (β * (cubicPhase (z.1:ℤ) z.2:ℝ))
      from funext (kernel_eq_cubic P W)]
    exact continuous_finsetSum _ (fun _ _ => continuous_e.comp (continuous_id.mul continuous_const))
  have hd : ContinuousOn d (Set.uIcc 0 B) := by
    apply continuousOn_finsetSum
    intro h _
    have hg : Continuous (fun β : ℝ => 1+β*(h:ℝ)*P^3) :=
      continuous_const.add ((continuous_id.mul continuous_const).mul continuous_const)
    apply ContinuousOn.div continuousOn_const hg.continuousOn
    intro β hβ
    rw [Set.uIcc_of_le hB] at hβ
    have := hβ.1
    positivity
  have h := local_pruning_integral (q := 1) (by decide) hH hP hB
  simp [Nat.divisors_one] at h
  calc _ ≤ ∫ β in (0:ℝ)..B, (8*T^2)*d β := by
           apply intervalIntegral.integral_mono_on hB (((hK.comp (continuous_const.add continuous_id)).norm.mul (hc.norm.pow 2)).intervalIntegrable _ _)
             ((continuousOn_const.mul hd).intervalIntegrable)
           intro β hβ
           have hz : β*H*P^2 ≤ 1/100 := (mul_le_mul_of_nonneg_right
             (mul_le_mul_of_nonneg_right hβ.2 (Nat.cast_nonneg _)) (sq_nonneg P)).trans hsmall
           have hk := half_integral_kernel a (W := W) hP hβ.1 hcut hz
           have ht' := pow_le_pow_left₀ (norm_nonneg _) (ht β hβ) 2
           have hdβ : 0 ≤ d β := sum_nonneg fun h _ => by have := hβ.1; positivity
           change ‖shortKernel P W ((a:ℝ)/2+β)‖ * ‖f β‖^2 ≤ (8*T^2)*d β
           change ‖shortKernel P W ((a:ℝ)/2+β)‖ ≤ 8*d β at hk
           exact (mul_le_mul hk ht' (sq_nonneg _) (mul_nonneg (by norm_num) hdβ)).trans_eq (by ring)
       _ ≤ (8*T^2)*((1+Real.log H)*Real.log (1+B*H*P^3)/P^2) := by
           rw [intervalIntegral.integral_const_mul]
           exact mul_le_mul_of_nonneg_left h (by positivity)
       _ = _ := by ring

def firstTailMass (P : ℝ) := cardinality (size P 1)*cardinality (size P 2)*
  cardinality (size P 3)*cardinality (size P 4)^3

theorem firstTail_norm_le (P β : ℝ) : ‖firstTail P β‖ ≤ firstTailMass P := by
  have hj (j : Fin 5) : ‖fj P j β‖ ≤ cardinality (size P j) := by
    simpa [fj,cardinality] using norm_genExpSum_le (fun _ => (1:ℂ)) (fun n : ℕ => (n:ℤ)^4) (dyadic (size P j)) β
  change ‖firstTail P β‖ ≤ firstTailMass P
  unfold firstTail firstTailMass
  simp only [norm_mul,norm_pow]
  have h12 := mul_le_mul (hj 1) (hj 2) (norm_nonneg _) ((norm_nonneg _).trans (hj 1))
  have h123 := mul_le_mul h12 (hj 3) (norm_nonneg _) ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans h12)
  exact mul_le_mul h123 (pow_le_pow_left₀ (norm_nonneg _) (hj 4) 3) (pow_nonneg (norm_nonneg _) _)
    ((mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).trans h123)

/-- Pruning the actual six-factor tail of (4.11) at the central rational. -/
theorem first_I5_central_pruning {P B : ℝ} {H : ℕ} (hP : 0 < P) (hB : 0 ≤ B)
    (hH : 0 < H) (hcut : ⌊cutoff P (6*(2*size P 1)^4)⌋ ≤ (H:ℤ)) (hsmall : B*H*P^2 ≤ 1/100) :
    (∫ β in (0:ℝ)..B, ‖shortKernel P (6*(2*size P 1)^4) β‖ * ‖firstTail P β‖^2) ≤
      8*(firstTailMass P)^2*(1+Real.log H)*Real.log (1+B*H*P^3)/P^2 := by
  have hc (i : Fin 5) : Continuous (fj P i) := continuous_genExpSum _ _ _
  have h := weighted_half_integral_pruning (T := firstTailMass P) 0 hP hB hH hcut hsmall (firstTail P)
    ((((hc 1).mul (hc 2)).mul (hc 3)).mul ((hc 4).pow 3))
  simp only [Int.cast_zero,zero_div,zero_add] at h
  apply h
  intro β _
  exact firstTail_norm_le P β

private theorem norm_kernel_neg (P W α : ℝ) :
    ‖shortKernel P W (-α)‖ = ‖shortKernel P W α‖ := by
  rw [kernel_eq_cubic,kernel_eq_cubic,← norm_star (∑ z ∈ shifts P W, AnalyticNumberTheory.AdditiveNumberTheory.e (α * (cubicPhase (z.1:ℤ) z.2:ℝ))),star_sum]
  apply congrArg (fun z : ℂ => ‖z‖)
  apply sum_congr rfl
  intro z _
  rw [AnalyticNumberTheory.AdditiveNumberTheory.star_e,neg_mul]

/-- Full two-sided arcs about a/2, retaining the six actual tail factors. -/
theorem first_I5_half_integral_pruning (a : ℤ) {P B : ℝ} {H : ℕ} (hP : 0 < P) (hB : 0 ≤ B)
    (hH : 0 < H) (hcut : ⌊cutoff P (6*(2*size P 1)^4)⌋ ≤ (H:ℤ)) (hsmall : B*H*P^2 ≤ 1/100) :
    (∫ β in (-B)..B, ‖shortKernel P (6*(2*size P 1)^4) ((a:ℝ)/2+β)‖ * ‖firstTail P ((a:ℝ)/2+β)‖^2) ≤
      16*(firstTailMass P)^2*(1+Real.log H)*Real.log (1+B*H*P^3)/P^2 := by
  let W := 6*(2*size P 1)^4
  let c := (a:ℝ)/2
  let F := fun β : ℝ => ‖shortKernel P W (c+β)‖ * ‖firstTail P (c+β)‖^2
  have hK : Continuous (shortKernel P W) := by
    rw [show shortKernel P W = fun β => ∑ z ∈ shifts P W, e (β * (cubicPhase (z.1:ℤ) z.2:ℝ))
      from funext (kernel_eq_cubic P W)]
    exact continuous_finsetSum _ (fun _ _ => continuous_e.comp (continuous_id.mul continuous_const))
  have hj (i : Fin 5) : Continuous (fj P i) := continuous_genExpSum _ _ _
  have hT : Continuous (firstTail P) := (((hj 1).mul (hj 2)).mul (hj 3)).mul ((hj 4).pow 3)
  have hF : Continuous F := (hK.norm.mul (hT.norm.pow 2)).comp (continuous_const.add continuous_id)
  have hp := weighted_half_integral_pruning a hP hB hH hcut hsmall (fun β => firstTail P (c+β))
    (hT.comp (continuous_const.add continuous_id)) (fun β _ => firstTail_norm_le P (c+β))
  have hn := weighted_half_integral_pruning (-a) hP hB hH hcut hsmall (fun β => firstTail P (c+(-β)))
    (hT.comp (continuous_const.add continuous_neg)) (fun β _ => firstTail_norm_le P (c+(-β)))
  have he (β : ℝ) : ‖shortKernel P W (((-a:ℤ):ℝ)/2+β)‖ = ‖shortKernel P W (c+(-β))‖ := by
    rw [show ((-(a:ℤ):ℤ):ℝ)/2+β = -(c+(-β)) by dsimp [c]; push_cast; ring, norm_kernel_neg]
  change (∫ β in (0:ℝ)..B, F β) ≤ _ at hp
  change (∫ β in (0:ℝ)..B, ‖shortKernel P W (((-a:ℤ):ℝ)/2+β)‖ * ‖firstTail P (c+(-β))‖^2) ≤ _ at hn
  simp_rw [he] at hn
  change (∫ β in (0:ℝ)..B, F (-β)) ≤ _ at hn
  rw [intervalIntegral.integral_comp_neg,neg_zero] at hn
  change (∫ β in (-B)..B, F β) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable (-B) 0) (hF.intervalIntegrable 0 B)]
  exact (add_le_add hn hp).trans_eq (by ring)

end KawadaWooley.QuarticPruning
