import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.OriginBand
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjRowVariation
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjDualDef
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.Quadrature
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjProfile

/- ProjBandRows -/
section SourceProjBandRows

namespace WangSieve.Band
open Finset RPoint DualMath Origin
open scoped Classical
noncomputable section

variable {g a b k e0 e1 e2 : ℕ} {β δ C D T A V : ℝ}
  {I : Finset ℕ} {F : Family} {S : Finset ZPoint}

def rowRate (β δ C T A V : ℝ) (I : Finset ℕ) (F : Family) (g a k i j : ℕ) : ℝ :=
  ((i:ℝ)/j * bandEntry β δ C T A V g a i) * baseMass T I F g a k i

lemma mass_nonneg (T : ℝ) (I : Finset ℕ) (F : Family) (g a k i : ℕ) :
    0 ≤ baseMass T I F g a k i :=
  sum_nonneg fun _ _ => rowEnergy_nonneg _ _

lemma rowRate_nonneg (h : Frame β δ C D T A) (V : ℝ)
    (I : Finset ℕ) (F : Family) (g a k i j : ℕ) :
    0 ≤ rowRate β δ C T A V I F g a k i j :=
  mul_nonneg (mul_nonneg (by positivity) (entry_nonneg h V g a i)) (mass_nonneg _ _ _ _ _ _ _)

lemma row_bound (h : Frame β δ C D T A) (hg : 0 < g) (ha : a ∣ g)
    (he1 : 0 < e1) (he2 : 0 < e2)
    (hn1 : (g:ℝ)*e1 ≤ 2*T) (hn2 : (g:ℝ)*e2 ≤ 2*T)
    (hi : ∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T) (hf : NewOn I F)
    (hS : Shape (8*V^2/A) S) (k : ℕ) :
    Rows S (innerSet T I g a k e1) (innerSet T I g a k e2)
      (fun u x y => (sharedMean F g a x y u).re)
      (rowRate β δ C T A V I F g a k e1 e2 + rowRate β δ C T A V I F g a k e2 e1) := by
  intro X hX Y hY
  simp only [rectangle]
  refine (split S (line_dvd hg ha) (show (0:ℝ) < e1 by positivity)
    (show (0:ℝ) < e2 by positivity) _ _).trans ?_
  unfold rowRate
  rw [mul_assoc,mul_assoc ((e2:ℝ)/e1)]
  exact add_le_add (mul_le_mul_of_nonneg_left (mean_norm_bound h hg ha he1 hn1 hX hi hf hS)
      (by positivity))
    (mul_le_mul_of_nonneg_left (mean_norm_bound h hg ha he2 hn2 hY hi hf hS) (by positivity))

lemma row_scale (hs : BandScale) (h : Frame β δ C D T A)
    (hv : 0 < V) (hv' : V ≤ 4*T^2) (hg : 0 < g) (ha : a ∈ g.divisors)
    (hb : b ∈ a.divisors) (he0 : e0 ∈ (g/a).divisors)
    (he1 : 0 < e1) (he2 : 0 < e2)
    (hn1 : (g:ℝ)*e1 ≤ 2*T) (hn2 : (g:ℝ)*e2 ≤ 2*T)
    (I : Finset ℕ) (F : Family) (k : ℕ) :
    bandWeight T A V g a b e0 e1 e2 * (rowRate β δ C T A V I F g a k e1 e2 +
      rowRate β δ C T A V I F g a k e2 e1) ≤
    bandBudget β δ C D T A * bandPair T I F g a k e1 e2 := by
  have hp := hs h hv hv' hg ha hb he0 he1 he2 hn1
  have hq := hs h hv hv' hg ha hb he0 he2 he1 hn2
  have he : bandWeight T A V g a b e0 e2 e1 = bandWeight T A V g a b e0 e1 e2 := by
    unfold bandWeight
    rw [mul_right_comm _ (e2:ℝ) (e1:ℝ)]
  rw [he] at hq
  unfold rowRate bandPair
  simp only [mul_add,← mul_assoc] at hp hq ⊢
  exact add_le_add (mul_le_mul_of_nonneg_right hp (mass_nonneg _ _ _ _ _ _ _))
    (mul_le_mul_of_nonneg_right hq (mass_nonneg _ _ _ _ _ _ _))

end
end WangSieve.Band

end SourceProjBandRows

/- ProjRayJet -/
section SourceProjRayJet

namespace WangSieve.RayJet
open Finset Block Filter
open scoped Classical
noncomputable section

/-- Extend the common jet estimate to powers through six and order two. -/
lemma jet_six (K : ℕ) {t x : ℝ} (ht : 0 < t) (hx : 1 ≤ x) (hK : x ≤ t*(K+1))
    (n j p : ℕ) (hj : n < j) (hj' : j ≤ 6) (hp : n+p ≤ 2) :
    |jet K t n j p x| ≤ 2 * 16^n := by
  induction n generalizing j p with
  | zero =>
    rw [jet,abs_div,abs_of_pos (by positivity : 0 < x^(p+1)),pow_zero,mul_one]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ hx)).trans
      (pp_quad j K hj ht (zero_lt_one.trans_le hx) hK)
  | succ n ih =>
    rw [jet]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ j),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ j+p+1)]
    have hj6 : (j:ℝ) ≤ 6 := by exact_mod_cast hj'
    have hp2 : (p:ℝ) ≤ 2 := by exact_mod_cast (show p ≤ 2 by omega)
    have h10 : (j:ℝ)+p+1 ≤ 10 := by linarith
    refine le_trans (add_le_add
      (mul_le_mul hj6 (ih (j-1) (p+1) (by omega) (by omega) (by omega)) (abs_nonneg _) (by norm_num))
      (mul_le_mul h10 (ih j (p+1) (by omega) hj' (by omega)) (abs_nonneg _) (by norm_num))) ?_
    rw [pow_succ]
    exact le_of_eq (by ring)

def blend (c a b d e : ℝ) : ℝ :=
  (1-c)^3*a + (3*c*(1-c)^2)*b + (3*c^2*(1-c))*d + c^3*e

lemma blend_bound {c a b d e B : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hd : |d| ≤ B) (he : |e| ≤ B) :
    |blend c a b d e| ≤ B := by
  have hcc := sub_nonneg.mpr hc'
  have hmul {r z : ℝ} (hr : 0 ≤ r) (hz : |z| ≤ B) :
      |r*z| ≤ r*B := by
    rw [abs_mul,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left hz hr
  have hadd {r s R S : ℝ} (hr : |r| ≤ R) (hs : |s| ≤ S) :
      |r+s| ≤ R+S := (abs_add_le _ _).trans (add_le_add hr hs)
  unfold blend
  refine (hadd (hadd (hadd (hmul (by positivity) ha) (hmul (by positivity) hb))
    (hmul (by positivity) hd)) (hmul (by positivity) he)).trans_eq ?_
  ring

lemma profile_blend {c z : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (hz : 0 ≤ z) :
    Line.profile c z = blend c (pp 3 (1-z)) (pp 4 (1-z)) (pp 5 (1-z)) (pp 6 (1-z)) := by
  rcases le_total z 1 with h|h
  · rw [Line.profile,tent3_at hz h,
      tent3_at (mul_nonneg hc hz) ((mul_le_of_le_one_left hz hc').trans h)]
    simp only [blend,pp,max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [Line.profile_zero h]
    simp [blend,pp,max_eq_left (sub_nonpos.mpr h)]

def rayJet (K : ℕ) (c t : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  2 * blend c (jet K t n 3 0 x) (jet K t n 4 0 x)
    (jet K t n 5 0 x) (jet K t n 6 0 x)

lemma rayJet_deriv (K : ℕ) (c : ℝ) {t x : ℝ} (ht : 0 < t) (hx : 0 < x)
    (n : ℕ) (hn : n < 2) :
    HasDerivAt (rayJet K c t n) (rayJet K c t (n+1) x) x := by
  have h3 := (jet_deriv K ht hx n 3 0 (by omega)).const_mul ((1-c)^3)
  have h4 := (jet_deriv K ht hx n 4 0 (by omega)).const_mul (3*c*(1-c)^2)
  have h5 := (jet_deriv K ht hx n 5 0 (by omega)).const_mul (3*c^2*(1-c))
  have h6 := (jet_deriv K ht hx n 6 0 (by omega)).const_mul (c^3)
  exact (((h3.add h4).add h5).add h6).const_mul 2

lemma rayJet_le (K : ℕ) {c t x : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (ht : 0 < t)
    (hx : 1 ≤ x) (hK : x ≤ t * (K+1)) (n : ℕ) (hn : n ≤ 2) :
    |rayJet K c t n x| ≤ 1024 := by
  have he (j : ℕ) (hj : 3 ≤ j) (hj' : j ≤ 6) : |jet K t n j 0 x| ≤ 512 := by
    refine (jet_six K ht hx hK n j 0 (by omega) hj' (by omega)).trans ?_
    have hp : (16:ℝ)^n ≤ 16^2 := pow_le_pow_right₀ (by norm_num) hn
    linarith only [hp]
  rw [rayJet,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := blend_bound hc hc' (he 3 le_rfl (by decide)) (he 4 (by decide) (by decide))
    (he 5 (by decide) (by decide)) (he 6 (by decide) le_rfl)
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by norm_num)

end
end WangSieve.RayJet

end SourceProjRayJet

/- ProjRaySmooth -/
section SourceProjRaySmooth

namespace WangSieve

open Finset Block Filter
open scoped Classical Topology
noncomputable section
namespace RayJet

variable {K : ℕ} {c Y x : ℝ}

lemma blend_sum (K : ℕ) (hc : 0 ≤ c) (hc' : c ≤ 1) (hY : 0 < Y) (hx : 0 < x) :
    (∑ k ∈ Icc 1 K, Line.profile c ((k:ℝ)/(Y*x))) =
      blend c (raw K Y⁻¹ 3 x) (raw K Y⁻¹ 4 x) (raw K Y⁻¹ 5 x) (raw K Y⁻¹ 6 x) := by
  unfold blend raw
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [profile_blend hc hc' (by positivity : 0 ≤ (k:ℝ)/(Y*x)),
    show (k:ℝ)/(Y*x) = Y⁻¹*k/x by field_simp]
  rfl

set_option maxHeartbeats 600000 in
lemma rayJet_identity (K : ℕ) (hc : 0 ≤ c) (hc' : c ≤ 1) (hY : 0 < Y) (hx : 0 < x) :
    rayRem K c (Y*x) / x = rayJet K c Y⁻¹ 0 x := by
  rw [rayRem,blend_sum K hc hc' hY hx]
  simp only [rayJet,blend,jet,errorTerm,rayIntegral,Nat.cast_ofNat]
  norm_num
  field_simp
  ring

lemma rayRem_small (K : ℕ) (c : ℝ) (hY : 0 < Y) (hx : 0 < x) (h : Y*x < 1) :
    rayRem K c (Y*x) / x = -(Y*rayIntegral c) := by
  have he : (∑ k ∈ Icc 1 K, Line.profile c ((k:ℝ)/(Y*x))) = 0 := by
    refine Finset.sum_eq_zero fun k hk => Line.profile_zero ?_ _
    exact (one_le_div (mul_pos hY hx)).mpr
      (h.le.trans (Nat.one_le_cast.mpr (mem_Icc.mp hk).1))
  rw [rayRem,he,mul_zero,zero_sub]
  field_simp

lemma profile_two {f g h : ℝ → ℝ} {B : ℝ}
    (hf : ∀ x : ℝ, 1 ≤ x → x ≤ 16 → |f x| ≤ B)
    (hg : ∀ x : ℝ, 1 ≤ x → x ≤ 16 → |g x| ≤ B)
    (hh : ∀ x : ℝ, 1 ≤ x → x ≤ 16 → |h x| ≤ B)
    (df : ∀ x : ℝ, 1 ≤ x → x ≤ 16 → HasDerivAt f (g x) x)
    (dg : ∀ x : ℝ, 1 ≤ x → x ≤ 16 → HasDerivAt g (h x) x) : Profile 2 B f := by
  simp only [Profile]
  exact ⟨⟨hf,g,hg,df⟩,g,⟨hg,h,hh,dg⟩,df⟩

lemma ray_smooth_small (K : ℕ) (hc : 0 ≤ c) (hc' : c ≤ 1) (hY : 0 < Y)
    (h : 16*Y < 1) :
    Profile 2 (16384 * min 1 Y) (fun x => rayRem K c (Y*x)/x) := by
  have h₁ : Y ≤ 1 := by linarith
  rw [min_eq_right h₁]
  have he (x : ℝ) (hx : x ≤ 16) : Y*x < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx hY.le) (by linarith)
  have hz : ∀ x : ℝ, 1 ≤ x → x ≤ 16 → |(fun _ : ℝ => (0:ℝ)) x| ≤ 16384 * Y := by
    intro x _ _
    rw [abs_zero]
    positivity
  refine profile_two ?_ hz hz ?_ (fun x _ _ => hasDerivAt_const x (0:ℝ))
  · intro x hx hx'
    obtain ⟨hl,hu⟩ := rayIntegral_bounds hc hc'
    rw [rayRem_small K c hY (zero_lt_one.trans_le hx) (he x hx'),abs_neg,abs_mul,
      abs_of_pos hY, abs_of_nonneg hl]
    exact (mul_le_of_le_one_right hY.le hu).trans (le_mul_of_one_le_left hY.le (by norm_num))
  · intro x hx hx'
    have hx0 := zero_lt_one.trans_le hx
    refine (hasDerivAt_const x (-(Y*rayIntegral c))).congr_of_eventuallyEq ?_
    have huv : x < 1/Y := (lt_div_iff₀ hY).mpr (by rw [mul_comm];exact he x hx')
    filter_upwards [lt_mem_nhds hx0,gt_mem_nhds huv] with z hz hz'
    exact rayRem_small K c hY hz (by rw [mul_comm]; exact (lt_div_iff₀ hY).mp hz')

lemma ray_smooth_large (K : ℕ) (hc : 0 ≤ c) (hc' : c ≤ 1) (hY : 0 < Y)
    (hK : 16*Y ≤ K) (h : 1 ≤ 16*Y) :
    Profile 2 (16384 * min 1 Y) (fun x => rayRem K c (Y*x)/x) := by
  have ht := inv_pos.mpr hY
  have hk : 16 ≤ Y⁻¹*((K:ℝ)+1) := by
    rw [inv_mul_eq_div,le_div_iff₀ hY]
    linarith
  have hB : 1024 ≤ 16384 * min 1 Y := by
    rcases le_total 1 Y with hy|hy
    · rw [min_eq_left hy]
      norm_num
    · rw [min_eq_right hy]
      linarith
  have hb (n : ℕ) (hn : n ≤ 2) (x : ℝ) (hx : 1 ≤ x) (hx' : x ≤ 16) :
      |rayJet K c Y⁻¹ n x| ≤ 16384 * min 1 Y :=
    (rayJet_le K hc hc' ht hx (hx'.trans hk) n hn).trans hB
  refine profile_two ?_ (hb 1 (by decide)) (hb 2 le_rfl) ?_ ?_
  · intro x hx hx'
    rw [rayJet_identity K hc hc' hY (zero_lt_one.trans_le hx)]
    exact hb 0 (by decide) x hx hx'
  · intro x hx _
    have hx0 := zero_lt_one.trans_le hx
    refine (rayJet_deriv K c ht hx0 0 (by decide)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx0] with z hz
    exact rayJet_identity K hc hc' hY hz
  · intro x hx _
    exact rayJet_deriv K c ht (zero_lt_one.trans_le hx) 1 (by decide)

end RayJet

theorem ray_smooth : ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : ℕ) (c Y : ℝ),
    0 ≤ c → c ≤ 1 → 0 < Y → 16*Y ≤ K →
    Profile 2 (C*min 1 Y) (fun x => rayRem K c (Y*x) / x) := by
  refine ⟨16384,by norm_num,?_⟩
  intro K c Y hc hc' hY hK
  rcases lt_or_ge (16*Y) 1 with h|h
  · exact RayJet.ray_smooth_small K hc hc' hY h
  · exact RayJet.ray_smooth_large K hc hc' hY hK h

end
end WangSieve

end SourceProjRaySmooth

/- ProjBandSmooth -/
section SourceProjBandSmooth

namespace WangSieve.Band
open Finset RPoint DualMath Origin
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

variable {g a b k e e0 e1 e2 M L : ℕ} {T V : ℝ} {I : Finset ℕ}

def envelope (T V : ℝ) (g b e1 e2 : ℕ) : ℝ :=
  min 1 (T^2 / ((g:ℝ)*b*e1*e2*V))

def taper (T : ℝ) (M L g b e0 e1 e2 : ℕ) (u : ZPoint) (x : ℝ) : ℝ :=
  rayRem ⌈64*T^2⌉₊ (rayRatio M L u) (shareY T (rayLength M L u) g b e0 e1 e2 * x) / x

def SmoothRay (C : ℝ) : Prop :=
  ∀ (K : ℕ) (c Y : ℝ), 0 ≤ c → c ≤ 1 → 0 < Y → 16*Y ≤ K →
    Profile 2 (C*min 1 Y) (fun x => rayRem K c (Y*x) / x)

lemma shaped (hM : 0 < M) (hL : 0 < L) (hv : 0 < V) (T : ℝ) :
    Shape (8*V^2/((M:ℝ)*L)) (band T M L V) := by
  rw [show 8*V^2=2*(2*V)^2 by ring]
  apply (shape_rays (by positivity) hM hL).subset
  intro u hu
  obtain ⟨h₁,_,h₃⟩ := mem_filter.mp hu
  obtain ⟨h₄,h₅,_⟩ := (mem_rays_iff (by positivity) hM hL).mp h₁
  exact (mem_rays_iff (by positivity) hM hL).mpr ⟨h₄,h₅,h₃.le⟩

lemma shareY_bounds {v : ℝ} (ht : 1 ≤ T) (hv : 0 < V) (hv₁ : 1 ≤ v) (hv₂ : V ≤ v)
    (hg : 0 < g) (hb : 0 < b) (he0 : 0 < e0) (he1 : 0 < e1) (he2 : 0 < e2) :
    0 < shareY T v g b e0 e1 e2 ∧ 16 * shareY T v g b e0 e1 e2 ≤ ⌈64*T^2⌉₊ ∧
    min 1 (shareY T v g b e0 e1 e2) ≤ envelope T V g b e1 e2 := by
  have hp : (1:ℝ) ≤ (g:ℝ)*b*e0*e1*e2 := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hg hb) he0) he1) he2
  have h₁ : 1 ≤ (g:ℝ)*b*e0*e1*e2*v := one_le_mul_of_one_le_of_one_le hp hv₁
  have h₂ : (g:ℝ)*b*e1*e2*V ≤ (g:ℝ)*b*e0*e1*e2*v := by
    have h : (1:ℝ) ≤ e0 := by exact_mod_cast he0
    have h' : (g:ℝ)*b ≤ (g:ℝ)*b*e0 := le_mul_of_one_le_right (by positivity) h
    gcongr
  unfold shareY envelope
  refine ⟨by positivity,?_,min_le_min le_rfl (div_le_div_of_nonneg_left
    (sq_nonneg _) (by positivity) h₂)⟩
  exact (mul_le_mul_of_nonneg_left (div_le_self (sq_nonneg T) h₁)
    (by norm_num : (0:ℝ) ≤ 16)).trans ((by nlinarith [sq_nonneg T] : 16*T^2 ≤ 64*T^2).trans
      (Nat.le_ceil _))

lemma smooth_taper {C : ℝ} (hc : 1 ≤ C) (hs : SmoothRay C)
    (ht : 1 ≤ T) (hM : 0 < M) (hL : 0 < L) (hv : 0 < V)
    (hg : 0 < g) (hb : 0 < b) (he0 : 0 < e0) (he1 : 0 < e1) (he2 : 0 < e2) :
    ∀ u ∈ band T M L V,
      Profile 2 (C * envelope T V g b e1 e2) (taper T M L g b e0 e1 e2 u) := by
  intro u hu
  obtain ⟨hu,hv₂,_⟩ := mem_filter.mp hu
  have hv₁ := ((mem_rays_iff (by positivity) hM hL).mp hu).2.1.rayLength_ge_one hM hL
  obtain ⟨hp,hk,hm⟩ := shareY_bounds ht hv hv₁ hv₂ hg hb he0 he1 he2
  obtain ⟨h₁,h₂⟩ := rayRatio_bounds M L u
  exact profile_weaken (hs _ _ _ h₁ h₂ hp hk) (mul_le_mul_of_nonneg_left hm (by linarith))

lemma inner_bound (hi : ∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T) (ht : 1 ≤ T)
    (g a k e : ℕ) :
    ∀ x ∈ innerSet T I g a k e, 1 ≤ (g:ℝ)*x/T ∧ (g:ℝ)*x/T ≤ 2 := by
  intro x hx
  have ht₁ := zero_lt_one.trans_le ht
  rw [← Nat.cast_mul,one_le_div ht₁,div_le_iff₀ ht₁]
  exact hi _ (mem_filter.mp hx).2.1

lemma inner_size (hi : ∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T)
    (hu : (innerSet T I g a k e).Nonempty) : (g:ℝ)*e ≤ 2*T := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨hx,hg,_,_,he,_⟩ := mem_filter.mp hx
  rw [← Nat.cast_mul]
  exact (Nat.cast_le.mpr (Nat.mul_le_mul_left g (Nat.le_of_dvd (mem_Icc.mp hx).1 he))).trans
    (hi _ hg).2

end
end WangSieve.Band

end SourceProjBandSmooth

/- ProjBandProduct -/
section SourceProjBandProduct

namespace WangSieve.Band
open Finset RPoint DualMath Origin
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

variable {g a b k e0 e1 e2 M L : ℕ} {T V A β δ C D B : ℝ} {I : Finset ℕ} {F : Family}

def coeff (T A : ℝ) (g a b e0 e1 e2 : ℕ) : ℝ :=
  (μ e1:ℝ) * (μ e2:ℝ) * (A/T^2 * shareFactor g a b e0)

lemma coeff_bound (hA : 0 < A) (hv : 0 < V) (T : ℝ) (g a b e0 e1 e2 : ℕ) :
    |coeff T A g a b e0 e1 e2| * envelope T V g b e1 e2 ≤
      bandWeight T A V g a b e0 e1 e2 := by
  have hn : 0 ≤ envelope T V g b e1 e2 := by unfold envelope; positivity
  unfold coeff
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) ?_) hn).trans_eq ?_
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_mob _)).trans (abs_mob _)
  · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ A/T^2)]
    rfl

lemma grouped_sum (T V : ℝ) (M L : ℕ) (I : Finset ℕ) (F : Family)
    (g a b e0 k e1 e2 : ℕ) :
    (∑ u ∈ band T M L V, |grouped T M L I F g a b e0 k e1 e2 u|) =
      |coeff T ((M:ℝ)*L) g a b e0 e1 e2| *
        ∑ u ∈ band T M L V,
          |∑ x ∈ innerSet T I g a k e1, ∑ y ∈ innerSet T I g a k e2,
            (sharedMean F g a x y u).re * taper T M L g b e0 e1 e2 u (shareX T g x y)| := by
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← abs_mul,mul_sum]
  unfold grouped
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  unfold groupTerm coeff taper
  dsimp only
  ring

set_option maxHeartbeats 500000 in
lemma product (hs : BandScale) (hB : 1 ≤ B) (hsB : SmoothRay B)
    (h : Frame β δ C D T ((M:ℝ)*L)) (hM : 0 < M) (hL : 0 < L)
    (hv : 0 < V) (hv' : V ≤ 4*T^2)
    (hi : ∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T) (hf : NewOn I F)
    (hg : 0 < g) (ha : a ∈ g.divisors) (hb : b ∈ a.divisors)
    (he0 : e0 ∈ (g/a).divisors) (he1 : 0 < e1) (he2 : 0 < e2)
    (hn1 : (g:ℝ)*e1 ≤ 2*T) (hn2 : (g:ℝ)*e2 ≤ 2*T) (k : ℕ) :
    (∑ u ∈ band T M L V, |grouped T M L I F g a b e0 k e1 e2 u|) ≤
      20*B * bandBudget β δ C D T ((M:ℝ)*L) * bandPair T I F g a k e1 e2 := by
  let A := (M:ℝ)*L
  let W := rowRate β δ C T A V I F g a k e1 e2 + rowRate β δ C T A V I F g a k e2 e1
  let c := coeff T A g a b e0 e1 e2
  let m := envelope T V g b e1 e2
  have hW : 0 ≤ W := add_nonneg (rowRate_nonneg h _ _ _ _ _ _ _ _) (rowRate_nonneg h _ _ _ _ _ _ _ _)
  have hm : 0 ≤ m := by unfold m envelope; positivity
  have h1 := smooth_taper hB hsB h.time hM hL hv hg (Nat.pos_of_mem_divisors hb)
    (Nat.pos_of_mem_divisors he0) he1 he2
  have h2 := row_bound h hg (Nat.mem_divisors.mp ha).1 he1 he2 hn1 hn2 hi hf (shaped hM hL hv T) k
  have h3 := h2.absolute hW (mul_nonneg (zero_le_one.trans hB) hm)
    (inner_bound hi h.time g a k e1) (inner_bound hi h.time g a k e2) h1
  rw [grouped_sum]
  refine (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)).trans ?_
  change |c| * (20 * (B * m) * W) ≤ _
  have hs1 := coeff_bound (by unfold A; positivity : 0 < A) hv T g a b e0 e1 e2
  have hs2 := row_scale hs h hv hv' hg ha hb he0 he1 he2 hn1 hn2 I F k
  rw [show |c| * (20 * (B*m) * W) = 20*B * (|c| * m*W) by ring,mul_assoc (20*B)
    (bandBudget _ _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hs1 hW).trans hs2) (by positivity)

end
end WangSieve.Band

end SourceProjBandProduct

/- ProjBandSum -/
section SourceProjBandSum

namespace WangSieve
open Finset RPoint Band Origin
open scoped Classical
noncomputable section

theorem band_sum (hs : BandScale) : BandSum := by
  obtain ⟨B,hB,hb⟩ := ray_smooth
  refine ⟨20*B,by linarith,?_⟩
  intro β δ C D T V M L I F g a b e0 k e1 e2 h hM hL hv hv' hi hf hg ha hba he0 _ he1 he2
  have hW : 0 ≤ 20*B * bandBudget β δ C D T ((M:ℝ)*L) * bandPair T I F g a k e1 e2 := by
    have h₁ := h.pt
    have h₂ := h.pc
    have h₃ := h.pd
    have h₄ : 0 < ampSize β T ((M:ℝ)*L) := size_pos (by positivity)
    have h₅ := mass_nonneg T I F g a k e1
    have h₆ := mass_nonneg T I F g a k e2
    unfold bandBudget bandPair
    positivity
  rcases (innerSet T I g a k e1).eq_empty_or_nonempty with h₁|h₁
  · simpa [grouped,h₁] using hW
  rcases (innerSet T I g a k e2).eq_empty_or_nonempty with h₂|h₂
  · simpa [grouped,h₂] using hW
  exact Band.product hs hB hb h hM hL hv hv' hi hf hg ha hba he0 he1 he2
    (inner_size hi h₁) (inner_size hi h₂) k

end
end WangSieve

end SourceProjBandSum
