import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Statement
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Selberg
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Spectrum.Bands
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part054
import Mathlib
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Setup

section

/-!
Adapted from WeakChenLi2026S1SieveLower, Goldbach-Proofs contributors,
revision f600e1b8 (Apache-2.0). The level range is extended from
49/100 to 1/2 using the slack in the diagonal estimate.
-/


section

noncomputable section
namespace WeakChenS1.Geo
open MeasureTheory Filter Finset
open scoped ContDiff SchwartzMap FourierTransform
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

/-- A frequency on the first side, an arbitrary finite packet on the second.
The bound on the integral of W is independent of the coefficient vector. -/
def wide_SingleAt (H : ℕ) : Prop :=
  ∀ (r s A : ℕ), Odd r → Odd s → r.Coprime s →
    0 < A → A ≤ H → ((r*s : ℕ) : ℝ) ≤ (H:ℝ)^(1/2:ℝ) →
    (Nat.gcd A (r*s):ℝ) ≤ (H:ℝ)^(1/100000:ℝ) →
    ∀ ε : ℤ, |ε| = 1 → ∀ D Y J : ℝ,
    (H:ℝ)^(-(10:ℝ)) ≤ D → D ≤ (H:ℝ)^(1/20000:ℝ) →
    |Y| ≤ (H:ℝ)^(1/100000:ℝ) → J ≤ (H:ℝ)^4 →
    ∀ S : Finset ℕ, freqBox S J →
    ∃ W : ℂ → ℝ, (∀ ξ, 0 ≤ W ξ) ∧ Integrable W volume ∧
      (∫ ξ, W ξ) ≤ (H:ℝ)^(1/2000:ℝ) ∧
      ∀ (ξ : ℂ) (b : ℕ → ℂ),
        ‖∑ n ∈ S, b n * geom r s ε (geoPhi Y D ξ) A n‖ ≤
          W ξ * max 1 D⁻¹ * (H:ℝ)^(1/4:ℝ) / Real.sqrt ((r*s:ℕ):ℝ) *
            Real.sqrt (1 + J/((r*s:ℕ):ℝ)) * Real.sqrt (coeffSq S b)

def wide_SingleInput : Prop := ∀ᶠ H : ℕ in atTop, wide_SingleAt H

end WeakChenS1.Geo
end

end

section

noncomputable section
namespace WeakChenS1.Geo
open MeasureTheory Filter Finset
open scoped ContDiff SchwartzMap FourierTransform
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

def wide_CompleteAt (H : ℕ) : Prop :=
  ∀ (L ρ σ e N C z : ℕ) (t τ : ℤ) (U V : ℝ),
    H ≤ 2*L → L ≤ H → Odd ρ → Odd σ → Odd e → ρ.Coprime (z*σ) →
    L.Coprime (ρ*σ) → (z = 1 ∨ z = e) →
    (e:ℝ) ≤ (H:ℝ)^(1/100000:ℝ) → ((ρ*(z*σ):ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ) →
    0 < N → 0 < C → C ≤ H^3 → |t| = 1 → |τ| = 1 →
    U ≤ H → V ≤ H →
    xScale ρ (z*σ) 0 ((C:ℝ)/z) U ((L:ℝ)*V) ≤ (H:ℝ)^(1/20000:ℝ) →
    |dualScale τ e (z*σ) ((C:ℝ)/z) N U| ≤ (H:ℝ)^(1/100000:ℝ) →
    ∀ (S T : Finset ℕ), freqBox S U → freqBox T V →
    ∀ (a b : ℕ → ℂ) (B : ℝ), 0 ≤ B →
      (∀ m ∈ S, ‖a m‖ ≤ 1) → (∀ n ∈ T, ‖b n‖ ≤ B) →
      Real.sqrt ρ * ‖r6CompleteBox L ρ σ e N C z t τ S T a b‖ ≤
        (H:ℝ)^(-(249/1000:ℝ)) * C *
          (Real.sqrt ((ρ*σ:ℕ):ℝ) * B + Real.sqrt U * Real.sqrt (coeffSq T b))

def wide_CompleteInput : Prop := ∀ᶠ H : ℕ in atTop, wide_CompleteAt H

end WeakChenS1.Geo
end

end

end

section

/-!
Adapted from WeakChenLi2026S1SieveLower, Goldbach-Proofs contributors,
revision f600e1b8 (Apache-2.0). The level range is extended from
49/100 to 1/2 using the slack in the diagonal estimate.
-/


section

noncomputable section
namespace WeakChenS1.Geo
open Filter Finset
open Goldbach.Dyadic2k.HighModulus

def tiny (H : ℕ) : ℝ := (H:ℝ)^(1/20000:ℝ)

structure Slow (H : ℕ) : Prop where
  big : 4 ≤ H
  const : 8 ≤ tiny H
  log : 1 + Real.log ((2*H:ℕ):ℝ) ≤ tiny H
  tau : ∀ t : ℕ, t≤4*H^2 → (t.divisors.card:ℝ) ≤ tiny H

theorem slow_eventually : ∀ᶠ H : ℕ in atTop, Slow H := by
  obtain ⟨a,ha⟩ := exists_nat_gt (120000:ℝ)
  have hap : 0 < a := by exact_mod_cast (show (0:ℝ) < a by linarith)
  have ht : Tendsto (fun H : ℕ => (H:ℝ)^(1/40000:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/40000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4,ht.eventually (eventually_ge_atTop 120001),
    ht.eventually (eventually_ge_atTop ((a:ℝ)^(2^a:ℕ)))] with H hH h1 h2
  have h : (4:ℝ) ≤ H := by exact_mod_cast hH
  have hH1 : (1:ℝ) ≤ H := by linarith
  have hp : (0:ℝ) < H := by linarith
  have hh : tiny H = (H:ℝ)^(1/40000:ℝ) * (H:ℝ)^(1/40000:ℝ) := by
    rw [tiny,← Real.rpow_add hp]
    norm_num
  have hm : 4*(H:ℝ)^2 ≤ (H:ℝ)^3 := by
    rw [pow_succ]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  have hz {y : ℝ} (hy : 0≤y) (hY : y≤4*(H:ℝ)^2) {δ : ℝ} (hδ : 0≤δ)
      (hu : δ≤1/120000) : y^δ ≤ (H:ℝ)^(1/40000:ℝ) := by
    apply (Real.rpow_le_rpow hy (hY.trans hm) hδ).trans
    rw [← Real.rpow_natCast_mul hp.le]
    apply Real.rpow_le_rpow_of_exponent_le hH1
    norm_num
    linarith
  refine ⟨hH,?_,?_,?_⟩
  · rw [hh]
    nlinarith
  · have h3 : ((2*H:ℕ):ℝ) ≤ 4*(H:ℝ)^2 := by push_cast; nlinarith
    have hc := (Real.log_le_rpow_div (Nat.cast_nonneg (2*H))
      (by norm_num : (0:ℝ) < 1/120000)).trans
      (div_le_div_of_nonneg_right (hz (Nat.cast_nonneg _) h3 (by norm_num) le_rfl)
        (by norm_num))
    rw [hh]
    nlinarith
  · intro t hT
    rw [hh]
    by_cases ht : t = 0
    · rw [ht,Nat.divisors_zero,card_empty,Nat.cast_zero]
      positivity
    apply (card_divisors_le_rpow a t hap ht).trans
    apply mul_le_mul h2 _ (by positivity) (by positivity)
    have hT' : (t:ℝ) ≤ 4*(H:ℝ)^2 := by exact_mod_cast hT
    exact hz (Nat.cast_nonneg _) hT' (by positivity)
      (one_div_le_one_div_of_le (by norm_num) ha.le)

theorem Slow.tiny_one {H : ℕ} (h : Slow H) : 1 ≤ tiny H := by linarith [h.const]
theorem Slow.tiny_pos {H : ℕ} (h : Slow H) : 0 < tiny H := by linarith [h.const]
theorem Slow.huge {H : ℕ} (h : Slow H) : (4:ℝ) ≤ H := by exact_mod_cast h.big
theorem Slow.one {H : ℕ} (h : Slow H) : (1:ℝ) ≤ H := by linarith [h.huge]
theorem Slow.pos {H : ℕ} (h : Slow H) : 0 < H := lt_of_lt_of_le (by decide) h.big

theorem Slow.cost {H : ℕ} (h : Slow H) {L σ : ℕ} (hl : 0 < L) (hs : 0 < σ)
    (hL : L ≤ H) (hσ : σ ≤ H) :
    (L.divisors.card:ℝ) * (∑ d ∈ Icc 1 (2*H), loss L σ d) ≤ tiny H^3 := by
  have hl' : L ≤ 4*H^2 := by nlinarith [h.big]
  have hs' : L*σ ≤ 4*H^2 := (Nat.mul_le_mul hL hσ).trans (by nlinarith)
  have hd := loss_sum (Nat.mul_pos hl hs) (2*H)
  have h0 := h.tiny_pos
  calc
    _ ≤ (L.divisors.card:ℝ) * (tiny H * tiny H) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hd.trans <| (mul_le_mul_of_nonneg_left h.log (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (h.tau _ hs') h0.le)
    _ ≤ tiny H * (tiny H * tiny H) := mul_le_mul_of_nonneg_right (h.tau _ hl') (by positivity)
    _ = _ := by ring

end WeakChenS1.Geo
end

noncomputable section
namespace WeakChenS1.Geo
open MeasureTheory Filter Finset
open scoped ContDiff SchwartzMap FourierTransform
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

def geoProf (Y D : ℝ) (x : ℝ) : 𝓢(ℂ,ℂ) :=
  profile r6_CW_complex ((𝓕 r5DispersionSchwartzTest).smooth ⊤) Y D x

theorem geoProf_zero (Y : ℝ) {D : ℝ} (hd : 0 < D) :
    ∀ x < Real.exp (-6)/2*D, geoProf Y D x = 0 := by
  intro x hx
  exact profile_lower r6_CW_complex ((𝓕 r5DispersionSchwartzTest).smooth ⊤)
    (show (0:ℝ) < 1 by norm_num) (show (0:ℝ) < 2 by norm_num) hd
    (fun _ hA => r5_CW_support (fun h => hA (by simp only [h,Complex.ofReal_zero]))) Y x hx

theorem geoPhi_zero (Y : ℝ) {D : ℝ} (hd : 0 < D) (ξ : ℂ) :
    ∀ x < Real.exp (-6)/2*D, geoPhi Y D ξ x = 0 := by
  intro x hx
  change 𝓕 (geoProf Y D x) ξ = 0
  simp [geoProf_zero Y hd x hx]

theorem freq_dilate {T : Finset ℕ} {V : ℝ} {L : ℕ} (ht : freqBox T V) (hl : 0 < L) :
    freqBox (T.image (L * ·)) (L*V) := by
  have hL : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L from hl)
  have hV : 0 < V := by linarith [ht.1]
  refine ⟨ht.1.trans (le_mul_of_one_le_left hV.le hL),?_⟩
  intro n hn
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
  obtain ⟨h1,h2⟩ := ht.2 _ hk
  rw [Nat.cast_mul]
  exact ⟨mul_lt_mul_of_pos_left h1 (by positivity),
    (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg L)).trans_eq (by ring)⟩

def wave (U V : ℝ) (L : ℕ) (p : ℕ × ℕ) (ξ : ℂ) : ℂ :=
  phase ξ (leftCoord U p.1) * star (phase ξ (rightCoord (L*V) (L*p.2)))

theorem wave_norm (U V : ℝ) (L : ℕ) (p : ℕ × ℕ) (ξ : ℂ) :
    ‖wave U V L p ξ‖ = 1 := by
  rw [wave,norm_mul,norm_star,norm_phase,norm_phase,one_mul]

def physicalEntry (L r s e N : ℕ) (C : ℝ) (t τ : ℤ) (p : ℕ × ℕ) : ℂ :=
  ∑' c, r3GeoWeight e s (fun c => r5CW ((c:ℝ)/C)) r5DispersionSchwartzTest N τ p.1 c *
    geomTerm r s c (τ*t) (fun _ => 1) p.1 (L*p.2)

def entry (L r s : ℕ) (ε : ℤ) (U V Y D : ℝ) (p : ℕ × ℕ) (ξ : ℂ) : ℂ :=
  wave U V L p ξ * geom r s ε (geoPhi Y D ξ) p.1 (L*p.2)

theorem physical_eq {L r s e N : ℕ} {C : ℝ} (hl : 0 < L) (hr : 0 < r)
    (hs : 0 < s) (he : 0 < e) (hn : 0 < N) (hc : 0 < C)
    {U V : ℝ} {S T : Finset ℕ} (hS : freqBox S U) (hT : freqBox T V)
    (t τ : ℤ) {p : ℕ × ℕ} (hp : p ∈ S ×ˢ T) :
    let Y := dualScale τ e s C N U
    let D := xScale r s 0 C U (L*V)
    Integrable (entry L r s (τ*t) U V Y D p) volume ∧
      physicalEntry L r s e N C t τ p = ∫ ξ, entry L r s (τ*t) U V Y D p ξ := by
  let Y := dualScale τ e s C N U
  let D := xScale r s 0 C U (L*V)
  obtain ⟨hm,hk⟩ := mem_product.mp hp
  have hT' := freq_dilate hT hl
  have hU : 0 < U := by linarith [hS.1]
  have hV : 0 < V := by linarith [hT.1]
  have hd : 0 < D := xScale_pos hr hs 0 hc hU (by positivity)
  have hδ : 0 < Real.exp (-6)/2*D := by positivity
  have sep := schwartz_separation hr hs hδ (τ*t) p.1 (L*p.2)
    (leftCoord U p.1) (rightCoord (L*V) (L*p.2)) (geoProf Y D) (geoProf_zero Y hd)
  refine ⟨sep.2.1,Eq.trans ?_ sep.2.2⟩
  refine tsum_congr fun c => ?_
  have hx := profile_evaluation r6_CW_complex ((𝓕 r5DispersionSchwartzTest).smooth ⊤)
    hr hs he hc (show (0:ℝ) < N by positivity) hS hT' τ 0 hm
    (mem_image_of_mem (L * ·) hk) c
  simp only [pow_zero,one_mul] at hx
  exact congrArg (fun z => z * geomTerm r s c (τ*t) (fun _ => 1) p.1 (L*p.2)) hx.symm

def integrand (L r s : ℕ) (ε : ℤ) (U V Y D : ℝ) (S T : Finset ℕ)
    (a b : ℕ → ℂ) (ξ : ℂ) : ℂ :=
  ∑ p ∈ S ×ˢ T, a p.1 * star (b p.2) * entry L r s ε U V Y D p ξ

theorem complete_eq {L r σ e N C z : ℕ} (hl : 0 < L) (hr : 0 < r)
    (hs : 0 < σ) (he : 0 < e) (hn : 0 < N) (hc : 0 < C) (hz : 0 < z)
    {U V : ℝ} {S T : Finset ℕ} (hS : freqBox S U) (hT : freqBox T V)
    (t τ : ℤ) (a b : ℕ → ℂ) :
    let Y := dualScale τ e (z*σ) ((C:ℝ)/z) N U
    let D := xScale r (z*σ) 0 ((C:ℝ)/z) U (L*V)
    let F := integrand L r (z*σ) (τ*t) U V Y D S T a b
    Integrable F volume ∧ r6CompleteBox L r σ e N C z t τ S T a b = ∫ ξ, F ξ := by
  let Y := dualScale τ e (z*σ) ((C:ℝ)/z) N U
  let D := xScale r (z*σ) 0 ((C:ℝ)/z) U (L*V)
  let F := fun (p : ℕ × ℕ) (ξ : ℂ) => a p.1 * star (b p.2) * entry L r (z*σ) (τ*t) U V Y D p ξ
  have sep := fun p (hp : p ∈ S ×ˢ T) => physical_eq hl hr (Nat.mul_pos hz hs) he hn
    (show (0:ℝ) < (C:ℝ)/z by positivity) hS hT t τ hp
  have hi : ∀ p ∈ S ×ˢ T, Integrable (F p) volume :=
    fun p hp => (sep p hp).1.const_mul _
  refine ⟨integrable_finsetSum _ hi,?_⟩
  change _ = ∫ ξ, ∑ p ∈ S ×ˢ T, F p ξ
  rw [integral_finsetSum _ hi,r6CompleteBox,r3_box_tsum]
  · rw [sum_product]
    refine sum_congr rfl fun m hm => sum_congr rfl fun k hk => ?_
    unfold F
    rw [integral_const_mul]
    exact congrArg (_ * ·) (sep (m,k) (mem_product.mpr ⟨hm,hk⟩)).2
  · intro m _ c hc'
    simp only [r3GeoWeight,r6_complete_support hc hz _ hc',Complex.ofReal_zero,zero_mul]

end WeakChenS1.Geo
end

noncomputable section
namespace WeakChenS1.Geo
open MeasureTheory Filter Finset
open scoped ContDiff SchwartzMap FourierTransform
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

/-- An integrable majorant lets us use the same estimate without proving
    separate measurability of coefficients depending on the Fourier variable. -/
def Pay (F : ℂ → ℂ) (C : ℝ) : Prop :=
  ∃ W : ℂ → ℝ, (∀ ξ, ‖F ξ‖ ≤ W ξ) ∧ Integrable W volume ∧ (∫ ξ, W ξ) ≤ C

theorem Pay.zero {C : ℝ} (h : 0 ≤ C) : Pay (fun _ => 0) C :=
  ⟨fun _ => 0,fun _ => by simp,integrable_zero _ _ _,by simpa using h⟩

theorem Pay.mono {F : ℂ → ℂ} {C D : ℝ} (h : Pay F C) (hle : C ≤ D) : Pay F D := by
  obtain ⟨W,hw,hi,hc⟩ := h
  exact ⟨W,hw,hi,hc.trans hle⟩

theorem Pay.add {F G : ℂ → ℂ} {C D : ℝ} (h : Pay F C) (h' : Pay G D) :
    Pay (fun ξ => F ξ + G ξ) (C+D) := by
  obtain ⟨W,hw,hi,hc⟩ := h
  obtain ⟨V,hv,hj,hd⟩ := h'
  exact ⟨fun ξ => W ξ + V ξ,fun ξ =>
    (norm_add_le _ _).trans (add_le_add (hw ξ) (hv ξ)),hi.add hj,by
      rw [integral_add hi hj]
      exact add_le_add hc hd⟩

theorem Pay.sum {α : Type*} (S : Finset α) {F : α → ℂ → ℂ} {c : α → ℝ}
    (h : ∀ x ∈ S, Pay (F x) (c x)) :
    Pay (fun ξ => ∑ x ∈ S, F x ξ) (∑ x ∈ S, c x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Pay.zero (C:=0) le_rfl
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun x hx => h x (mem_insert_of_mem hx))

theorem Pay.integral {F : ℂ → ℂ} {C : ℝ} (h : Pay F C) (hi : Integrable F volume) :
    ‖∫ ξ, F ξ‖ ≤ C := by
  obtain ⟨W,hw,hj,hc⟩ := h
  exact (norm_integral_le_integral_norm F).trans
    ((integral_mono hi.norm hj hw).trans hc)

/-- Size before summation over Selberg divisors. -/
def target (H : ℕ) (U V P B F D : ℝ) :=
  (H:ℝ)^(1/2000:ℝ) * (max 1 D⁻¹ * (H:ℝ)^(1/4:ℝ) *
    (4 * Real.sqrt (tiny H) * Real.sqrt (U*V) / P *
      (Real.sqrt P * B + Real.sqrt U * Real.sqrt F)))

theorem target_nonneg {H : ℕ} {U V P B F D : ℝ} (hp : 0 ≤ P) (hb : 0 ≤ B) :
    0 ≤ target H U V P B F D := by
  unfold target
  positivity

theorem single_pay {H : ℕ} (h : wide_SingleAt H)
    {r s A : ℕ} (hr : Odd r) (hs : Odd s) (hc : r.Coprime s)
    (ha : 0 < A) (hal : A ≤ H) (hp : ((r*s:ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ))
    (hg : ((A.gcd (r*s)):ℝ) ≤ (H:ℝ)^(1/100000:ℝ))
    {ε : ℤ} (he : |ε| = 1) {D Y J : ℝ}
    (hd : (H:ℝ)^(-(10:ℝ)) ≤ D) (hD : D ≤ (H:ℝ)^(1/20000:ℝ))
    (hy : |Y| ≤ (H:ℝ)^(1/100000:ℝ)) (hj : J ≤ (H:ℝ)^4)
    {S : Finset ℕ} (hS : freqBox S J) (a : ℂ → ℕ → ℂ)
    {X : ℝ} (hx : 0 ≤ X)
    (hbound : ∀ ξ, Real.sqrt (1+J/((r*s:ℕ):ℝ)) * Real.sqrt (coeffSq S (a ξ)) /
      Real.sqrt ((r*s:ℕ):ℝ) ≤ X) :
    Pay (fun ξ => ∑ n ∈ S, a ξ n * geom r s ε (geoPhi Y D ξ) A n)
      ((H:ℝ)^(1/2000:ℝ) * (max 1 D⁻¹ * (H:ℝ)^(1/4:ℝ) * X)) := by
  obtain ⟨W,hw,hi,hw',hW⟩ := h _ _ _ hr hs hc ha hal hp hg ε he D Y J hd hD hy hj S hS
  let K := max 1 D⁻¹ * (H:ℝ)^(1/4:ℝ)
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨fun ξ => W ξ * (K * X),?_,hi.mul_const _,?_⟩
  · intro ξ
    apply (hW ξ (a ξ)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hbound ξ) hk) (hw ξ))
    unfold K
    exact le_of_eq (by ring)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hw' (mul_nonneg hk hx)

structure Box (H L r σ z : ℕ) (ε : ℤ) (U V D Y : ℝ) : Prop where
  slow : Slow H
  single : wide_SingleAt H
  Lpos : 0 < L
  Lhigh : L ≤ H
  rodd : Odd r
  sodd : Odd σ
  zodd : Odd z
  coprime : r.Coprime (z * σ)
  Lcop : L.Coprime (r*σ)
  zsize : (z:ℝ) ≤ (H:ℝ)^(1/100000:ℝ)
  psize : ((r*(z*σ):ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ)
  unit : |ε| = 1
  Uhigh : U ≤ H
  Vhigh : V ≤ H
  Dlow : (H:ℝ)^(-(10:ℝ)) ≤ D
  Dhigh : D ≤ (H:ℝ)^(1/20000:ℝ)
  Ysize : |Y| ≤ (H:ℝ)^(1/100000:ℝ)

section
variable {H L r σ z d j : ℕ} {ε : ℤ} {U V D Y B J : ℝ}
  {S T : Finset ℕ} {a : ℂ → ℕ × ℕ → ℂ} {b : ℕ → ℂ}
  {E : Pairs}

theorem Box.hsigma (h : Box H L r σ z ε U V D Y) : σ ≤ H := by
  have hc : σ ≤ r*(z*σ) := (Nat.le_mul_of_pos_left _ h.zodd.pos).trans
      (Nat.le_mul_of_pos_left _ h.rodd.pos)
  apply Nat.cast_le (α:=ℝ) |>.mp
  exact ((Nat.cast_le.mpr hc).trans h.psize).trans
    ((Real.rpow_le_rpow_of_exponent_le h.slow.one (by norm_num : (1/2:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _))

theorem Box.shrink (h : Box H L r σ z ε U V D Y)
    (hd : 0 < d) (hj : j∣L) (hj' : 0 < j) (hu : 0 < U) (hv : 0 < V)
    (hb : 0≤B) {F Z : ℝ} (hf : 0≤F) (hz : 0≤Z)
    (hj0 : 0≤J) (hJ : J ≤ 1+2*band U V L d j)
    (h1 : Z ≤ tiny H * (2*U/d * (2*V/stride L d * B^2)))
    (h2 : Z ≤ tiny H * (2*U/d * F)) :
    Real.sqrt (1+J/((r*moduli (z*σ) d j:ℕ):ℝ)) * Real.sqrt Z /
        Real.sqrt ((r*moduli (z*σ) d j:ℕ):ℝ) ≤
      4 * Real.sqrt (tiny H) * loss L σ d * Real.sqrt (U*V) / ((r*σ:ℕ):ℝ) *
        (Real.sqrt ((r*σ:ℕ):ℝ) * B + Real.sqrt U * Real.sqrt F) := by
  have hs := Nat.mul_pos h.zodd.pos h.sodd.pos
  have hr := h.rodd.pos
  have hp := Nat.mul_pos hr h.sodd.pos
  have hst := stride_pos L hd
  have hR := Nat.mul_pos hr (moduli_pos hs d j)
  have hf' : (d:ℝ)*stride L d ≤ (factor L d j:ℝ) := by
    exact_mod_cast (show d * stride L d ≤ factor L d j from Nat.le_mul_of_pos_right _ hj')
  have hx : 2*band U V L d j ≤ 2*(U*V)/(d*stride L d) := by
    rw [band,← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hf'
  exact scale_bound (P:=((r*σ:ℕ):ℝ)) (R:=((r*moduli (z*σ) d j:ℕ):ℝ))
    (d:=(d:ℝ)) (u:=(stride L d:ℝ)) (g:=((L*σ).gcd d:ℝ)) (by positivity) (by exact_mod_cast (show 1 ≤ r*moduli (z*σ) d j from hR))
    (by positivity) (by exact_mod_cast (show 1 ≤ stride L d from hst)) (Nat.cast_nonneg _)
    hu hv hb h.slow.tiny_pos.le hf hz hj0
    (by exact_mod_cast rejoin h.Lcop hj hd hr hs) (by exact_mod_cast stride_scale L σ hd)
    (hJ.trans (add_le_add_right hx _)) h1 h2

theorem Box.band_high (h : Box H L r σ z ε U V D Y) (hu : 0 < U) (hv : 0 < V)
    (hd : 0 < d) (hj : 0 < j) (hJ : J ≤ 1+2*band U V L d j) : J ≤ (H:ℝ)^4 := by
  have hm : (1:ℝ) ≤ factor L d j := by
    exact_mod_cast (show 1 ≤ factor L d j from factor_pos L hd hj)
  have h' : band U V L d j ≤ (H:ℝ)^2 := by
    exact (div_le_self (mul_nonneg hu.le hv.le) hm).trans
      ((mul_le_mul h.Uhigh h.Vhigh hv.le (by positivity)).trans_eq (by ring))
  have h2 : (4:ℝ) ≤ (H:ℝ)^2 := by nlinarith [h.slow.huge]
  nlinarith

def block (r s L d j : ℕ) (ε : ℤ) (Y D : ℝ) (E : Pairs)
    (a : ℂ → ℕ × ℕ → ℂ) (ξ : ℂ) : ℂ :=
  ∑ p ∈ E, a ξ p * geom r (moduli s d j) ε (geoPhi Y D ξ)
    (sing L d j) (value L d j p)

theorem Box.one_band (h : Box H L r σ z ε U V D Y)
    (hd : 0 < d) (hj : 0 < j) (hj' : j∣L)
    (hs : freqBox S U) (ht : freqBox T V) (hs' : E ⊆ packetSet r L d j S T)
    (hE : freqBox (E.image (value L d j)) J) (hJ : J ≤ 1+2*band U V L d j)
    (hB : 0≤B) (hb : ∀ k ∈ T, ‖b k‖ ≤ B) (ha : ∀ ξ p, p ∈ E → ‖a ξ p‖ ≤ ‖b p.2‖) :
    Pay (block r (z*σ) L d j ε Y D E a)
      (loss L σ d * target H U V ((r*σ:ℕ):ℝ) B (coeffSq T b) D) := by
  by_cases h0 : E.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp h0]
    have ht' := target_nonneg (H:=H) (U:=U) (V:=V) (F:=coeffSq T b) (D:=D)
      (Nat.cast_nonneg (r*σ)) hB
    have hzero : block r (z*σ) L d j ε Y D ∅ a = fun _ => 0 := by
      funext ξ
      simp only [block,sum_empty]
    rw [hzero]
    exact Pay.zero (mul_nonneg (show 0 ≤ loss L σ d by unfold loss; positivity) ht')
  obtain ⟨p,hp⟩ := h0
  have hjc := (packet_mem (hs' hp)).2.2.2.2.2.2.1
  have hu := freq_pos hs
  have hv := freq_pos ht
  have hP := Nat.mul_pos h.zodd.pos h.sodd.pos
  have hrp := Nat.mul_pos h.rodd.pos hP
  have hsmod := moduli_dvd (z*σ) d j
  have hx := (h.zodd.mul h.sodd).of_dvd_nat hsmod
  have hc := h.coprime.coprime_dvd_right hsmod
  have hal := (Nat.le_of_dvd h.Lpos (sing_dvd hjc)).trans h.Lhigh
  have hsm : ((r*moduli (z*σ) d j:ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ) :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hrp (mul_dvd_mul_left _ hsmod))).trans h.psize
  have hsg : ((sing L d j).gcd (r*moduli (z*σ) d j):ℝ) ≤ (H:ℝ)^(1/100000:ℝ) :=
    (Nat.cast_le.mpr (Nat.le_of_dvd h.zodd.pos (level_gcd h.Lcop hjc))).trans h.zsize
  let X := 4 * Real.sqrt (tiny H) * loss L σ d * Real.sqrt (U*V) / ((r*σ:ℕ):ℝ) *
    (Real.sqrt ((r*σ:ℕ):ℝ) * B + Real.sqrt U * Real.sqrt (coeffSq T b))
  have hx0 : 0 ≤ X := by unfold X loss; positivity
  let A := fun ξ => folded (value L d j) E (a ξ)
  have hza : ∀ ξ, Real.sqrt (1+J/((r*moduli (z*σ) d j:ℕ):ℝ)) *
      Real.sqrt (coeffSq (E.image (value L d j)) (A ξ)) /
      Real.sqrt ((r*moduli (z*σ) d j:ℕ):ℝ) ≤ X := by
    intro ξ
    have hz := packet_both hs ht h.Uhigh h.Vhigh hd hs' (a ξ) b (ha ξ) hb h.slow.tiny_pos.le
      h.slow.tau
    exact h.shrink (F:=coeffSq T b) (Z:=coeffSq (E.image (value L d j)) (A ξ))
      hd hj' hj hu hv hB (coeffSq_nonneg _ _) (coeffSq_nonneg _ _)
      (freq_pos hE).le hJ hz.1 hz.2
  have hp' := single_pay h.single h.rodd hx hc (sing_pos h.Lpos hj hjc) hal hsm hsg
    h.unit h.Dlow h.Dhigh h.Ysize (h.band_high hu hv hd hj hJ) hE A hx0 hza
  have heq : block r (z*σ) L d j ε Y D E a =
      fun ξ => ∑ n ∈ E.image (value L d j),
        A ξ n * geom r (moduli (z*σ) d j) ε (geoPhi Y D ξ) (sing L d j) n := by
    funext ξ
    exact (folded_mul _ _ _ _).symm
  rw [heq]
  apply hp'.mono
  unfold target X
  exact le_of_eq (by ring)

end

section
variable {H L r σ z d j : ℕ} {ε : ℤ} {U V D Y B : ℝ}
  {S T : Finset ℕ} {a : ℂ → ℕ × ℕ → ℂ} {b : ℕ → ℂ}

theorem Box.bands (h : Box H L r σ z ε U V D Y)
    (hd : 0 < d) (hj : 0 < j) (hj' : j∣L)
    (hs : freqBox S U) (ht : freqBox T V)
    (hB : 0≤B) (hb : ∀ k ∈ T, ‖b k‖ ≤ B)
    (ha : ∀ ξ p, p ∈ packetSet r L d j S T → ‖a ξ p‖ ≤ ‖b p.2‖) :
    Pay (block r (z*σ) L d j ε Y D (packetSet r L d j S T) a)
      (2 * (loss L σ d * target H U V ((r*σ:ℕ):ℝ) B (coeffSq T b) D)) := by
  let E := packetSet r L d j S T
  let J := band U V L d j
  let f := value L d j
  let low := fun (p : ℕ × ℕ) => (f p:ℝ) ≤ 2*J
  let P := E.filter low
  let Q := E.filter (fun p => ¬low p)
  have hp : P ⊆ E := filter_subset _ _
  have hq : Q ⊆ E := filter_subset _ _
  have hu := freq_pos hs
  have hv := freq_pos ht
  have hM := factor_pos L hd hj
  have hJ : 0 < J := by unfold J band; positivity
  have hP : freqBox (P.image f) (max (1/2) J) := by
    exact dyadic_image hJ fun p h' => ⟨(packet_value hs ht hd hj (hp h')).1,(mem_filter.mp h').2⟩
  have hQ : freqBox (Q.image f) (max (1/2) (2*J)) := by
    refine dyadic_image (by positivity) fun p h' => ⟨lt_of_not_ge (mem_filter.mp h').2,?_⟩
    exact (packet_value hs ht hd hj (hq h')).2.trans_eq (show 4*J = 2*(2*J) by ring)
  have h1 := h.one_band (a:=a) hd hj hj' hs ht hp hP
    (show max (1/2) J ≤ 1+2*J from max_le (by linarith) (by linarith))
    hB hb (fun ξ p h' => ha ξ p (hp h'))
  have h2 := h.one_band (a:=a) hd hj hj' hs ht hq hQ
    (show max (1/2) (2*J) ≤ 1+2*J from max_le (by linarith) (by linarith))
    hB hb (fun ξ p h' => ha ξ p (hq h'))
  have hsum := h1.add h2
  have heq : block r (z*σ) L d j ε Y D E a =
      fun ξ => block r (z*σ) L d j ε Y D P a ξ + block r (z*σ) L d j ε Y D Q a ξ := by
    funext ξ
    exact (sum_filter_add_sum_filter_not E low _).symm
  rw [two_mul,heq]
  exact hsum

def packetCoef (L j : ℕ) (U V : ℝ) (a b : ℕ → ℂ)
    (ξ : ℂ) (p : ℕ × ℕ) : ℂ :=
  a p.1 * star (b p.2) * wave U V L p ξ * coeff true j

theorem packetCoef_norm {a : ℕ → ℂ} (ha : ∀ m ∈ S, ‖a m‖ ≤ 1)
    (ξ : ℂ) (p : ℕ × ℕ) (hp : p ∈ packetSet r L d j S T) :
    ‖packetCoef L j U V a b ξ p‖ ≤ ‖b p.2‖ := by
  rw [packetCoef,norm_mul,norm_mul,norm_mul,norm_star,wave_norm,mul_one]
  exact (mul_le_of_le_one_right (by positivity) (coeff_norm true j)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (ha _ (packet_mem hp).1))

def sliced (L r σ z : ℕ) (ε : ℤ) (U V D Y : ℝ)
    (S T : Finset ℕ) (a b : ℕ → ℂ) (d j : ℕ) :=
  block r (z*σ) L d j ε Y D (packetSet r L d j S T) (packetCoef L j U V a b)

theorem Box.split (h : Box H L r σ z ε U V D Y)
    (hs : freqBox S U) (_ht : freqBox T V) (a b : ℕ → ℂ) :
    integrand L r (z*σ) ε U V Y D S T a b =
      fun ξ => ∑ d ∈ Icc 1 (2*H), ∑ j ∈ L.divisors, sliced L r σ z ε U V D Y S T a b d j ξ := by
  have hD := lt_of_lt_of_le (show 0 < (H:ℝ)^(-(10:ℝ)) by
    have hh := h.slow.pos
    positivity) h.Dlow
  have hδ : 0 < Real.exp (-6)/2*D := by positivity
  funext ξ
  simp only [sliced,block,packetSet,sum_filter]
  rw [sum_comm_cycle]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hm,hk⟩ := mem_product.mp hp
  rw [entry,shift (k:=p.2) h.rodd.pos (Nat.mul_pos h.zodd.pos h.sodd.pos)
    h.Lpos (freq_int_pos hs hm) (freq_le hs h.Uhigh hm) ε h.unit hδ (geoPhi_zero Y hD ξ)]
  simp only [mul_sum]
  refine sum_congr rfl fun d _ => sum_congr rfl fun j _ => ?_
  change _ * (_ * (if Good r L d j p then _ else _)) = _
  split
  · unfold packetCoef
    ring
  · rw [mul_zero,mul_zero]

theorem Box.pay (h : Box H L r σ z ε U V D Y)
    (hs : freqBox S U) (ht : freqBox T V) {a : ℕ → ℂ} (hB : 0≤B)
    (ha : ∀ m ∈ S, ‖a m‖ ≤ 1) (hb : ∀ k ∈ T, ‖b k‖ ≤ B) :
    Pay (integrand L r (z*σ) ε U V Y D S T a b)
      (2 * tiny H^3 * target H U V ((r*σ:ℕ):ℝ) B (coeffSq T b) D) := by
  let C := target H U V ((r*σ:ℕ):ℝ) B (coeffSq T b) D
  have hC : 0 ≤ C := target_nonneg (Nat.cast_nonneg _) hB
  let f := sliced L r σ z ε U V D Y S T a b
  have hb1 (d : ℕ) (hd : d ∈ Icc 1 (2*H)) (j : ℕ) (hj : j ∈ L.divisors) :
      Pay (f d j) (2 * (loss L σ d * C)) :=
    h.bands (a:=packetCoef L j U V a b) (mem_Icc.mp hd).1 (Nat.pos_of_mem_divisors hj)
      (Nat.dvd_of_mem_divisors hj) hs ht hB hb (packetCoef_norm ha)
  let c := fun (d j : ℕ) => 2 * (loss L σ d * C)
  have hp := Pay.sum (Icc 1 (2*H))
    (F:=fun d ξ => ∑ j ∈ L.divisors, f d j ξ)
    (c:=fun d => ∑ j ∈ L.divisors, c d j)
    (fun d hd => Pay.sum L.divisors (F:=f d) (c:=c d) (hb1 d hd))
  rw [h.split hs ht]
  apply hp.mono
  have hc := h.slow.cost h.Lpos h.sodd.pos h.Lhigh h.hsigma
  unfold c
  simp only [sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)) hC)

end

end WeakChenS1.Geo
end

noncomputable section
namespace WeakChenS1.Geo
open MeasureTheory Filter Finset
open scoped ContDiff SchwartzMap FourierTransform
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

theorem scale_exact {L r σ z C : ℕ} (hr : 0 < r) (hs : 0 < σ) (hz : 0 < z) (hc : 0 < C)
    {U V : ℝ} (hu : 0 < U) (hv : 0 < V) :
    (C:ℝ)*((r*σ:ℕ):ℝ)*xScale r (z*σ) 0 ((C:ℝ)/z) U (L*V) =
      (4*Real.pi*Real.sqrt L)*Real.sqrt r*Real.sqrt (U*V) := by
  have hr' : 0 < (r:ℝ) := by positivity
  have h' := Real.sqrt_pos.mpr hr'
  rw [xScale,pow_zero,one_mul,mul_left_comm U,Real.sqrt_mul (Nat.cast_nonneg L)]
  push_cast
  conv_lhs =>
    arg 1
    arg 2
    arg 1
    rw [← Real.sq_sqrt hr'.le]
  field_simp

theorem scale_min {H L r σ z C : ℕ} (_h : Slow H) (hL : H ≤ 2*L)
    (hr : 0 < r) (hs : 0 < σ) (hz : 0 < z) (hc : 0 < C)
    {U V : ℝ} (hu : 0 < U) (hv : 0 < V) :
    Real.sqrt H*Real.sqrt r*Real.sqrt (U*V) ≤
      (C:ℝ)*((r*σ:ℕ):ℝ)*xScale r (z*σ) 0 ((C:ℝ)/z) U (L*V) := by
  rw [scale_exact hr hs hz hc hu hv]
  have hL' : (H:ℝ) ≤ 2 * L := by exact_mod_cast hL
  have hx : Real.sqrt H ≤ 4*Real.pi*Real.sqrt L := by
    apply (Real.sqrt_le_sqrt hL').trans
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h₂ : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_iff]
      norm_num
    linarith [Real.pi_gt_three]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (by positivity)) (by positivity)

theorem scale_low {H L r σ z C : ℕ} (h : Slow H) (hL : H ≤ 2*L)
    (hr : 0 < r) (hs : 0 < σ) (hz : 0 < z) (hc : 0 < C) (hC : C ≤ H^3)
    (hp : ((r*(z*σ):ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ))
    {U V : ℝ} (hu : 1/2 ≤ U) (hv : 1/2 ≤ V) :
    (H:ℝ)^(-(10:ℝ)) ≤ xScale r (z*σ) 0 ((C:ℝ)/z) U (L*V) := by
  let D := xScale r (z*σ) 0 ((C:ℝ)/z) U (L*V)
  have hH := h.pos
  have hhu : 0 < U := by linarith
  have hhv : 0 < V := by linarith
  have hL' : 0 < L := by omega
  have hd : 0 < D := xScale_pos hr (Nat.mul_pos hz hs) 0 (by positivity) hhu (by positivity)
  have h0 : (1:ℝ) ≤ (C:ℝ) * ((r*σ:ℕ):ℝ) * D := by
    apply le_trans _ (scale_min h hL hr hs hz hc hhu hhv)
    have h1 : 2 ≤ Real.sqrt H := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      norm_num
      exact h.big
    have h2 : 1 ≤ Real.sqrt r := by
      rw [Real.le_sqrt (by norm_num) (by positivity),one_pow]
      exact_mod_cast (show 1≤r from hr)
    have h3 : 1/2 ≤ Real.sqrt (U*V) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      exact (le_of_eq (sq _)).trans (mul_le_mul hu hv (by norm_num) hhu.le)
    exact le_trans (by norm_num : (1:ℝ) ≤ 2*1*(1/2))
      (mul_le_mul (mul_le_mul h1 h2 (by norm_num) (by positivity)) h3
        (by norm_num) (by positivity))
  have hP : ((r*σ:ℕ):ℝ) ≤ H :=
    ((Nat.cast_le.mpr (Nat.mul_le_mul_left r (Nat.le_mul_of_pos_left σ hz))).trans hp).trans
      ((Real.rpow_le_rpow_of_exponent_le h.one (by norm_num : (1/2:ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _))
  have hC' : (C:ℝ) ≤ (H:ℝ)^3 := by exact_mod_cast hC
  have hCP : (C:ℝ) * ((r*σ:ℕ):ℝ) ≤ (H:ℝ)^10 := by
    apply (mul_le_mul hC' hP (by positivity) (by positivity)).trans
    rw [← pow_succ]
    exact pow_le_pow_right₀ h.one (by norm_num)
  rw [Real.rpow_neg (Nat.cast_nonneg H),show ((H:ℝ)^(10:ℝ)) = (H:ℝ)^10 by norm_cast]
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  exact h0.trans (mul_le_mul_of_nonneg_right hCP hd.le)

theorem slow_scale {H : ℕ} (h : Slow H) :
    (2 * tiny H^3 * (H:ℝ)^(1/2000:ℝ) * tiny H * (H:ℝ)^(1/4:ℝ) *
        (4*Real.sqrt (tiny H))) ≤ (H:ℝ)^(-(249/1000:ℝ)) * Real.sqrt H := by
  have hk := h.tiny_pos
  have hH : 0 < (H:ℝ) := by exact_mod_cast h.pos
  have h₁ : Real.sqrt (tiny H) ≤ tiny H := by
    rw [Real.sqrt_le_iff]
    exact ⟨hk.le,by nlinarith [h.tiny_one]⟩
  calc
    _ = 8 * Real.sqrt (tiny H) * tiny H^4 *
      ((H:ℝ)^(1/2000:ℝ) * (H:ℝ)^(1/4:ℝ)) := by ring
    _ ≤ tiny H * tiny H * tiny H^4 *
      ((H:ℝ)^(1/2000:ℝ) * (H:ℝ)^(1/4:ℝ)) := by
        gcongr
        exact h.const
    _ = tiny H^6 * ((H:ℝ)^(1/2000:ℝ) * (H:ℝ)^(1/4:ℝ)) := by ring
    _ ≤ _ := by
      rw [tiny,← Real.rpow_mul_natCast hH.le,Real.sqrt_eq_rpow,← Real.rpow_add hH,
        ← Real.rpow_add hH,← Real.rpow_add hH]
      exact Real.rpow_le_rpow_of_exponent_le h.one (by norm_num)

theorem normalized {H : ℕ} (h : Slow H) {P R C U V D F B : ℝ}
    (hp : 0 < P) (hd : 0 < D) (hb : 0≤B)
    (hD : D ≤ tiny H) (hx : Real.sqrt H*Real.sqrt R*Real.sqrt (U*V) ≤ C*P*D) :
    Real.sqrt R * (2 * tiny H^3 * target H U V P B F D) ≤
      (H:ℝ)^(-(249/1000:ℝ)) * C * (Real.sqrt P * B + Real.sqrt U * Real.sqrt F) := by
  let W := Real.sqrt P * B + Real.sqrt U * Real.sqrt F
  have hw : 0 ≤ W := by unfold W; positivity
  have hk := h.tiny_pos
  have hm : max 1 D⁻¹ ≤ tiny H / D := by
    exact max_le ((one_le_div hd).mpr hD) (by
      rw [← one_div]
      exact div_le_div_of_nonneg_right h.tiny_one hd.le)
  have he : Real.sqrt H * Real.sqrt R * Real.sqrt (U*V) / (P*D) ≤ C := by
    exact (div_le_iff₀ (by positivity : 0 < P*D)).mpr (hx.trans_eq (mul_assoc _ _ _))
  let K := 2 * tiny H^3 * (H:ℝ)^(1/2000:ℝ) * max 1 D⁻¹ * (H:ℝ)^(1/4:ℝ) *
        (4*Real.sqrt (tiny H))
  have hK : K ≤ (H:ℝ)^(-(249/1000:ℝ)) * Real.sqrt H / D := by
    apply le_trans _ (div_le_div_of_nonneg_right (slow_scale h) hd.le)
    unfold K
    calc
      _ ≤ 2 * tiny H^3 * (H:ℝ)^(1/2000:ℝ) * (tiny H/D) * (H:ℝ)^(1/4:ℝ) *
        (4*Real.sqrt (tiny H)) := by gcongr
      _ = _ := by ring
  calc
    _ = K * (Real.sqrt R * Real.sqrt (U*V) / P * W) := by
      unfold K W target
      ring
    _ ≤ ((H:ℝ)^(-(249/1000:ℝ)) * Real.sqrt H / D) *
        (Real.sqrt R * Real.sqrt (U*V) / P * W) :=
      mul_le_mul_of_nonneg_right hK (by positivity)
    _ = (H:ℝ)^(-(249/1000:ℝ)) *
      (Real.sqrt H * Real.sqrt R * Real.sqrt (U*V) / (P*D)) * W := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hw

theorem complete_at {H : ℕ} (h : Slow H) (hsingle : wide_SingleAt H) : wide_CompleteAt H := by
  intro L r σ e N C z t τ U V hL' hL hr hσ he hcop hco hze he' hp hn hc hC ht hτ hu hv
    hx hy S T hS hT a b B hB ha hb
  have h0 := h.pos
  have hz : Odd z := by rcases hze with rfl|rfl; exact odd_one; exact he
  have hz' : (z:ℝ) ≤ (H:ℝ)^(1/100000:ℝ) := by
    rcases hze with rfl|rfl
    · exact (Nat.cast_le.mpr (show 1≤e from he.pos)).trans he'
    · exact he'
  have hl : 0 < L := by omega
  have hε : |τ*t| = 1 := by rw [abs_mul,hτ,ht,one_mul]
  let Y := dualScale τ e (z*σ) ((C:ℝ)/z) N U
  let D := xScale r (z*σ) 0 ((C:ℝ)/z) U (L*V)
  have hmin := scale_low h hL' hr.pos hσ.pos hz.pos hc hC hp hS.1 hT.1
  have hbox : Box H L r σ z (τ*t) U V D Y :=
    ⟨h,hsingle,hl,hL,hr,hσ,hz,hcop,hco,hz',hp,hε,hu,hv,hmin,hx,hy⟩
  obtain ⟨hi,hg⟩ := complete_eq hl hr.pos hσ.pos he.pos hn hc hz.pos hS hT t τ a b
  rw [hg]
  have hi' := (hbox.pay hS hT hB ha hb).integral hi
  apply (mul_le_mul_of_nonneg_left hi' (Real.sqrt_nonneg _)).trans
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hmin
  exact normalized h (Nat.cast_pos.mpr (Nat.mul_pos hr.pos hσ.pos)) hD hB hx
    (scale_min h hL' hr.pos hσ.pos hz.pos hc (freq_pos hS) (freq_pos hT))

theorem wide_complete_of_single (h : wide_SingleInput) : wide_CompleteInput := by
  unfold wide_CompleteInput
  unfold wide_SingleInput at h
  filter_upwards [slow_eventually,h] with H hH h'
  exact complete_at hH h'

end WeakChenS1.Geo
end

end

end

section

/-!
Adapted from WeakChenLi2026S1SieveLower, Goldbach-Proofs contributors,
revision f600e1b8 (Apache-2.0). The level range is extended from
49/100 to 1/2 using the slack in the diagonal estimate.
-/


section

/-!
Adapted from Dyadic2kLitHighModulusGhClosure, logtrusoul,
commit ff8607e35d06ec684a7780f05b7d294d93a72f90. Specific changes
retain the divisibility by the level in the single-frequency estimate.
-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

variable {r s : ℕ} [NeZero (r*s)] {ε : ℤ} {A : ℝ} {L : ℕ} {P : R7Resolution r s ε A L}
    {S T : Finset ℕ} {a b : ℕ → ℂ}
    {M D X C : ℝ} {h k j ℓ w n m : ℕ}
    {x : ℕ} {J : ℝ}

theorem SoloResolved.block (p : SoloResolved P) (he : |ε| = 1)
    (hx : 0 < x) (hT : ∀ n ∈ T, 0 < n) (q : SingleRating (r*s) x M)
    (hd : 0 ≤ D) (d : Dominates (r*s) (2^(2*h)) T b D) :
    let _ := P.mΩ
    let μ := P.μd h+P.μc h
    ∀ K : P.Ω → ℂ, AEStronglyMeasurable K μ → ∀ W : ℝ, 0 ≤ W →
      (∀ᵐ i ∂μ, ‖K i‖ ≤ W) →
      Integrable (paired P.B P.B' {x} T (fun _ => 1) b 0 0 0 K) μ ∧
      (∫ i, ‖paired P.B P.B' {x} T (fun _ => 1) b 0 0 0 K i‖ ∂μ) ≤
        W * (bandCost h * (Real.sqrt M * Real.sqrt D)) := by
  let _ := P.mΩ
  intro _ μ K hm W hW hK
  have hL : Paid μ (packet P.B {x} (fun _ => 1) 0) (bandCost h * M) :=
    p.1 h x hx M q
  have hR : Paid μ (packet P.B' T b 0) (bandCost h * D) :=
    p.2.apply he hd hT d
  have hm' : AEStronglyMeasurable (paired P.B P.B' {x} T (fun _ => 1) b 0 0 0 K) μ :=
    hm.mul (hL.1.aestronglyMeasurable.mul
      (continuous_star.comp_aestronglyMeasurable hR.1.aestronglyMeasurable))
  have hb : ∀ᵐ i ∂μ, ‖paired P.B P.B' {x} T (fun _ => 1) b 0 0 0 K i‖ ≤
      W * (Real.sqrt (‖packet P.B {x} (fun _ => 1) 0 i‖^2) *
        Real.sqrt (‖packet P.B' T b 0 i‖^2)) := by
    filter_upwards [hK] with i hi
    simp only [paired,Nat.add_zero,norm_mul,norm_star,Real.sqrt_sq (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right hi (by positivity)
  obtain ⟨hi,hq⟩ := integrated_majorant hL.int hR.int (fun _ => sq_nonneg _)
    (fun _ => sq_nonneg _) hL.2 hR.2 hW hm' hb
  refine ⟨hi,hq.trans_eq ?_⟩
  rw [Real.sqrt_mul (bandCost_pos h).le,Real.sqrt_mul (bandCost_pos h).le,
    mul_mul_mul_comm (Real.sqrt (bandCost h)),←sq,Real.sq_sqrt (bandCost_pos h).le]

set_option maxHeartbeats 450000 in
theorem unshifted_identity (C X M D : ℝ) (L n m h : ℕ) (ξ : ℂ) :
    weight C X L n m h ξ *
      (bandCost h * (Real.sqrt (allowance n m h ξ*M) * Real.sqrt (allowance n m h ξ*D))) =
    (kernelFee C X L n * (priceConstant * (Real.sqrt M * Real.sqrt D)) *
      r7FourierWeight ξ) * (1/2)^h := by
  have hh := zero_le_one.trans (allowance_ge n m h ξ)
  rw [Real.sqrt_mul hh,Real.sqrt_mul hh,mul_mul_mul_comm (Real.sqrt (allowance n m h ξ)),
    ←sq,Real.sq_sqrt hh]
  unfold weight allowance bandCost kernelFee r7FourierWeight
  rw [pow_add _ m 4,pow_add _ (4*n) 7,mul_comm 2 h,pow_mul (2:ℝ) h 2,div_pow (1:ℝ) 2 h,one_pow]
  field_simp

theorem single_identity (C X M D : ℝ) (L h : ℕ) (ξ : ℂ) :
    weight C X L 0 0 h ξ * (bandCost h * (Real.sqrt M * Real.sqrt D)) =
    (kernelFee C X L 0 * (priceConstant * (Real.sqrt M * Real.sqrt D)) *
      r7FourierWeight ξ) * (1/2)^h := by
  simpa [allowance] using unshifted_identity C X M D L 0 0 h ξ

def singleFee (C X : ℝ) (L : ℕ) (M D : ℝ) : ℝ :=
  kernelFee C X L 0 * (priceConstant * (Real.sqrt M * Real.sqrt D)) * 2

theorem SoloResolved.total (p : SoloResolved P) (ha : ∀ i, P.a i ≤ 1/4)
    (he : |ε| = 1) (ho : Odd (r*s))
    (hx : 0 < x) (hT : ∀ z ∈ T, 0 < z) (q : SingleRating (r*s) x M)
    (hJ : 0 < J) (ht : ∀ z ∈ T, J/2 ≤ (z:ℝ) ∧ (z:ℝ) ≤ 2*J)
    (c : Decay A L 0 0 C) (hX : 0 < X) (Y : ℝ) (ξ : ℂ) (b : ℕ → ℂ) :
    let _ := P.mΩ
    let μ := Measure.sum (fun h => P.μd h+P.μc h)
    let K := fun i => r7Transform X Y (P.K i) ξ
    Integrable (paired P.B P.B' {x} T (fun _ => 1) b 0 0 0 K) μ ∧
    (∫ i, ‖paired P.B P.B' {x} T (fun _ => 1) b 0 0 0 K i‖ ∂μ) ≤
      singleFee C X L M (ordinary (r*s) J T b) * r7FourierWeight ξ := by
  let _ := P.mΩ
  have hC := c.1
  have hm := (r7_trace_profile P (Nat.pos_of_mul_pos_right ho.pos) hX Y ξ).1
  have hb := fun h => p.block (h:=h) he hx hT q (ordinary_nn _ hJ T b)
    (ordinary_bound _ _ hJ ht b) _ (hm h) _
    (by unfold weight; positivity : 0 ≤ weight C X L 0 0 h ξ) (c.kernel ha hX Y ξ h)
  simp_rw [single_identity] at hb
  obtain ⟨hi,hq⟩ := integral_norm_dyadic hb
  exact ⟨hi,hq.trans_eq (by unfold singleFee;ring)⟩

theorem SoloResolved.entry (p : SoloResolved P) (ha : ∀ i, P.a i ≤ 1/4)
    (he : |ε| = 1) (ho : Odd (r*s))
    (c : Decay A L 0 0 C) (hX : 0 < X) (Y : ℝ) (ξ : ℂ)
    {y : ℕ} (hx : 0 < x) (hy : 0 < y) (q : SingleRating (r*s) x M) :
    let _ := P.mΩ
    let μ := Measure.sum (fun h => P.μd h+P.μc h)
    let K := fun i => r7Transform X Y (P.K i) ξ
    Integrable (atom P.B P.B' K x (2^0*y)) μ := by
  let _ := P.mΩ
  have hy' : 0 < (y:ℝ) := by positivity
  have ht : ∀ z ∈ ({y}:Finset ℕ), (y:ℝ)/2 ≤ (z:ℝ) ∧ (z:ℝ) ≤ 2*y := by
    intro z hz
    obtain rfl := mem_singleton.mp hz
    constructor <;> linarith
  have hi := (p.total ha he ho hx (by simpa using hy : ∀ z ∈ ({y}:Finset ℕ),0<z)
    q hy' ht c hX Y ξ (fun _ => 1)).1
  rwa [pair_atom] at hi

theorem SoloResolved.geom (p : SoloResolved P) (ha : ∀ i, P.a i ≤ 1/4)
    (he : |ε| = 1) (ho : Odd (r*s))
    (hx : 0 < x) (hT : ∀ z ∈ T, 0 < z) (q : SingleRating (r*s) x M)
    (hJ : 0 < J) (ht : ∀ z ∈ T, J/2 ≤ (z:ℝ) ∧ (z:ℝ) ≤ 2*J)
    (c : Decay A L 0 0 C) (hX : 0 < X) (Y : ℝ) (ξ : ℂ) (b : ℕ → ℂ) :
    ‖∑ y ∈ T, b y * geom r s ε (r7ProfileFourier X Y ξ) x y‖ ≤
      singleFee C X L M (ordinary (r*s) J T b) * r7FourierWeight ξ := by
  let _ := P.mΩ
  have h := (p.total ha he ho hx hT q hJ ht c hX Y ξ (fun n => star (b n))).2
  have hf := (r7_trace_profile P (Nat.pos_of_mul_pos_right ho.pos) hX Y ξ).2
  have hd : ordinary (r*s) J T (fun n => star (b n)) = ordinary (r*s) J T b := by
    simp only [ordinary,coeffSq,norm_star]
  rw [hd] at h
  refine le_trans ?_ ((norm_integral_le_integral_norm _).trans h)
  rw [integrate_paired (fun _ => 1) (fun n => star (b n)) 0
    (fun u hu v hv => by
      obtain rfl := mem_singleton.mp hu
      exact p.entry ha he ho c hX Y ξ hx (hT v hv) q)]
  simp only [Finset.sum_singleton,one_mul,star_star,pow_zero]
  exact le_of_eq (congrArg norm (sum_congr rfl fun v hv => by rw [hf x v hx (hT v hv)]))

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

end

section

/-!
All estimates in this file use real parameters. The small loss inside
the first square root is 0.00011, and the fourth power of the test
scale costs at most 0.0002. The two losses are paid uniformly in H.
-/

noncomputable section
namespace WeakChenS1.Spectral
open Filter MeasureTheory

variable {A G J H P D K C R Z d F : ℝ}

theorem log_scale (hH : 1 ≤ H) (hl : H^(-(10:ℝ)) ≤ D)
    (hu : D ≤ H^(1/20000:ℝ)) : 1 + |Real.log D| ≤ 1 + 10 * Real.log H := by
  have h : 0 < H := by linarith
  have hp : 0 < D := lt_of_lt_of_le (by positivity) hl
  have hlo := Real.log_le_log (by positivity) hl
  have hhi := Real.log_le_log hp hu
  rw [Real.log_rpow h] at hlo hhi
  exact add_le_add le_rfl (abs_le.mpr ⟨by linarith,by linarith [Real.log_nonneg hH]⟩)

theorem fourth_scale (hH : 1 ≤ H) (hd : 0 < D) (hu : D ≤ H^(1/20000:ℝ)) :
    (1 + D)^4 ≤ 16 * H^(20/100000:ℝ) := by
  have hp : 0 < H := by linarith
  have h₁ : 1 ≤ H^(1/20000:ℝ) := Real.one_le_rpow hH (by norm_num)
  calc
    _ ≤ (2 * H^(1/20000:ℝ))^4 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast hp.le]
      norm_num

theorem bessel_scale (hd : 0 < D) :
    (max 1 ((4*Real.pi/D)^2))^(1/4:ℝ) ≤ (1+4*Real.pi) * max 1 D⁻¹ := by
  have hx : 0 ≤ 4*Real.pi/D := by positivity
  refine (Real.rpow_le_rpow_of_exponent_le (le_max_left (1:ℝ) _)
    (by norm_num : (1/4:ℝ) ≤ 1/2)).trans ?_
  rw [← Real.sqrt_eq_rpow]
  have h₁ : 1 ≤ max 1 D⁻¹ := le_max_left _ _
  have h₂ : D⁻¹ ≤ max 1 D⁻¹ := le_max_right _ _
  have he : 0 ≤ 4*Real.pi := by positivity
  rcases le_total 1 ((4*Real.pi/D)^2) with h | h
  · rw [max_eq_right h,Real.sqrt_sq hx,div_eq_mul_inv]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one) h₂ (by positivity) (by positivity)
  rw [max_eq_left h,Real.sqrt_one]
  exact one_le_mul_of_one_le_of_one_le (by linarith) h₁

theorem diag_scale (hH : 1 ≤ H) (hP : 0 < P) (ha : 0 ≤ A) (ha' : A ≤ H)
    (hp : P ≤ H^(1/2:ℝ)) (hg : G ≤ H^(1/100000:ℝ)) (hk : 0 ≤ K) :
    Real.sqrt (K * (1 + A^(1/2+1/10000+1/10000:ℝ) * Real.sqrt G/P)) ≤
      Real.sqrt (K * 2) * (H^(1/4:ℝ) * H^(11/100000:ℝ)) / Real.sqrt P := by
  have h : 0 < H := by linarith
  have h₁ : P ≤ H^(50022/100000:ℝ) := hp.trans
    (Real.rpow_le_rpow_of_exponent_le hH (by norm_num))
  have h₂ : A^(1/2+1/10000+1/10000:ℝ) * Real.sqrt G ≤ H^(50022/100000:ℝ) := by
    calc
      _ ≤ H^(1/2+1/10000+1/10000:ℝ) * Real.sqrt (H^(1/100000:ℝ)) :=
        mul_le_mul (Real.rpow_le_rpow ha ha' (by norm_num)) (Real.sqrt_le_sqrt hg)
          (Real.sqrt_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [Real.sqrt_eq_rpow,← Real.rpow_mul h.le,← Real.rpow_add h]
        exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
  have he : 1 + A^(1/2+1/10000+1/10000:ℝ) * Real.sqrt G/P ≤
      2 * H^(50022/100000:ℝ) / P := by
    rw [le_div_iff₀ hP,add_mul,one_mul,div_mul_cancel₀ _ hP.ne']
    linarith
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he hk)).trans_eq ?_
  rw [← mul_div_assoc,← mul_assoc,Real.sqrt_div (by positivity),
    Real.sqrt_mul (by positivity : 0 ≤ K*2),Real.sqrt_eq_rpow (H^(_ : ℝ)),
    ← Real.rpow_mul h.le,← Real.rpow_add h]
  norm_num

def ordinaryFactor (d : ℝ) := 18 * (2 + 16*Real.pi/(d*Real.exp (-8)))

theorem ordinaryFactor_pos (hd : 0 < d) : 0 < ordinaryFactor d := by
  unfold ordinaryFactor
  positivity

theorem right_scale (hP : 0 < P) (hd : 0 < d) (hj : 0 < J) (hz : 0 ≤ Z) :
    Real.sqrt ((2+4/(P*(d * Real.exp (-8) / (4*Real.pi*J)))) * (18*Z)) ≤
      Real.sqrt (ordinaryFactor d) * Real.sqrt (1+J/P) * Real.sqrt Z := by
  let T := 16*Real.pi/(d*Real.exp (-8))
  have ht : 0 < T := by unfold T; positivity
  have h : 4/(P*(d * Real.exp (-8) / (4*Real.pi*J))) = T * (J/P) := by
    unfold T
    field_simp
    ring
  rw [h,← Real.sqrt_mul (ordinaryFactor_pos hd).le,← Real.sqrt_mul (by
    have := ordinaryFactor_pos hd; positivity)]
  apply Real.sqrt_le_sqrt
  change (2+T*(J/P))*(18*Z) ≤ (18*(2+T))*(1+J/P)*Z
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hz
  linarith [div_pos hj hP]

def envelope (C K R d H : ℝ) :=
  (C * 16 * (1+4*Real.pi) * R * Real.sqrt (K*2) * Real.sqrt (ordinaryFactor d) * 2) *
    (1+10*Real.log H) * H^(31/100000:ℝ)

theorem envelope_nn (hc : 0 ≤ C) (_hk : 0 ≤ K) (hr : 0 ≤ R) (hH : 1 ≤ H) (d : ℝ) :
    0 ≤ envelope C K R d H := by
  have := Real.log_nonneg hH
  have : 0 < H := by linarith
  unfold envelope
  positivity

set_option maxHeartbeats 1500000 in
theorem envelope_bound (hc : 0 ≤ C) (hk : 0 ≤ K) (hr : 0 ≤ R)
    (hd : 0 < d) (hH : 1 ≤ H) (hP : 0 < P)
    (ha : 0 ≤ A) (ha' : A ≤ H) (hp : P ≤ H^(1/2:ℝ)) (hg : G ≤ H^(1/100000:ℝ))
    (hl : H^(-(10:ℝ)) ≤ D) (hu : D ≤ H^(1/20000:ℝ))
    (hj : 0 < J) (hz : 0 ≤ Z) (hf : 0 ≤ F) :
    C * (1 + |Real.log D|) * (1+D)^4 * (max 1 ((4*Real.pi/D)^2))^(1/4:ℝ) *
      (R * (Real.sqrt (K * (1 + A^(1/2+1/10000+1/10000:ℝ) * Real.sqrt G/P)) *
        Real.sqrt ((2+4/(P*(d * Real.exp (-8) / (4*Real.pi*J)))) * (18*Z)))) * 2 * F ≤
      envelope C K R d H * F * max 1 D⁻¹ * H^(1/4:ℝ) / Real.sqrt P *
        Real.sqrt (1 + J/P) * Real.sqrt Z := by
  have h : 0 < H := by linarith
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hl
  have hy := Real.log_nonneg hH
  have hq := ordinaryFactor_pos hd
  calc
    _ ≤ C * (1+10*Real.log H) * (16*H^(20/100000:ℝ)) * ((1+4*Real.pi) * max 1 D⁻¹) *
        (R * (Real.sqrt (K * 2) * (H^(1/4:ℝ) * H^(11/100000:ℝ)) / Real.sqrt P *
          (Real.sqrt (ordinaryFactor d) * Real.sqrt (1+J/P) * Real.sqrt Z))) * 2 * F := by
      have h₁ := log_scale hH hl hu
      have h₂ := fourth_scale hH hD hu
      have h₃ := bessel_scale hD
      have h₄ := diag_scale hH hP ha ha' hp hg hk
      have h₅ := right_scale hP hd hj hz
      gcongr ?_ * 2 * F
      exact mul_le_mul
        (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hc) h₂
          (by positivity) (by positivity)) h₃ (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul h₄ h₅ (by positivity) (by positivity)) hr)
        (by positivity) (by positivity)
    _ = _ := by
      unfold envelope
      rw [show (31/100000:ℝ) = 20/100000 + 11/100000 by norm_num,Real.rpow_add h]
      ring

theorem envelope_integral (C K R d : ℝ) (hc : 0 ≤ C) (hr : 0 ≤ R)
    (f : ℂ → ℝ) (hf : ∀ ξ, 0 ≤ f ξ) :
    ∀ᶠ H : ℕ in atTop,
      (∫ ξ, envelope C K R d H * f ξ) ≤ (H:ℝ)^(1/2000:ℝ) := by
  let U := C * 16 * (1+4*Real.pi) * R * Real.sqrt (K*2) * Real.sqrt (ordinaryFactor d) * 2
  let V := ∫ ξ, f ξ
  have hu : 0 ≤ U := by unfold U; positivity
  have hv : 0 ≤ V := integral_nonneg hf
  have hx := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlog := (isLittleO_log_rpow_atTop (show (0:ℝ) < 10/100000 by norm_num)).bound
    (show (0:ℝ) < 1 by norm_num)
  have hp := (tendsto_rpow_atTop (show (0:ℝ) < 9/100000 by norm_num)).comp hx
  filter_upwards [hx.eventually_ge_atTop 1, hx.eventually hlog,
    hp.eventually_ge_atTop (11*U*V)] with H hH h₁ h₂
  have h : 0 < (H:ℝ) := by linarith
  change 11*U*V ≤ (H:ℝ)^(9/100000:ℝ) at h₂
  have h₃ := Real.one_le_rpow hH (show (0:ℝ) ≤ 10/100000 by norm_num)
  have h₄ : Real.log H ≤ (H:ℝ)^(10/100000:ℝ) := by
    simpa only [Real.norm_of_nonneg (Real.log_nonneg hH),
      Real.norm_of_nonneg (by positivity : 0 ≤ (H:ℝ)^(10/100000:ℝ)),one_mul] using h₁
  rw [integral_const_mul]
  change U * (1+10*Real.log H) * (H:ℝ)^(31/100000:ℝ) * V ≤ _
  calc
    _ ≤ U * (11*(H:ℝ)^(10/100000:ℝ)) * (H:ℝ)^(31/100000:ℝ) * V := by
      have he : 1+10*Real.log H ≤ 11*(H:ℝ)^(10/100000:ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he hu) (by positivity)) hv
    _ = 11*U*V * (H:ℝ)^(10/100000:ℝ) * (H:ℝ)^(31/100000:ℝ) := by ring
    _ ≤ (H:ℝ)^(9/100000:ℝ) * (H:ℝ)^(10/100000:ℝ) * (H:ℝ)^(31/100000:ℝ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂
        (by positivity)) (by positivity)
    _ = _ := by rw [← Real.rpow_add h,← Real.rpow_add h]; norm_num

end WeakChenS1.Spectral
end

end

section

/-!
A single first frequency against an arbitrary packet at the second cusp.
The logarithmic and scale factors are contained in a common integrable
majorant that does not depend on the coefficients of the packet.
-/

noncomputable section
namespace WeakChenS1.Geo
open MeasureTheory Filter Finset
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.R15Spec
open WeakChenS1.Spectral

theorem wide_single_input : wide_SingleInput := by
  obtain ⟨A,hA,hTrace⟩ := solo_resolution
  obtain ⟨C,hC⟩ := decay hA 1 0 0
  obtain ⟨K,hK,hRate⟩ := rating_uniform (B:=10000) (by norm_num)
  have hp := priceConstant_pos
  have hf (ξ : ℂ) : 0 ≤ r7FourierWeight ξ := by unfold r7FourierWeight; positivity
  have hi := envelope_integral C K priceConstant small hC.1 hp.le r7FourierWeight hf
  unfold wide_SingleInput
  filter_upwards [hi,eventually_ge_atTop 1] with H hI hH
  have hH' : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  intro r s x hr hs hrs hx hxh hlevel hg ε he D Y J hD hD' _ _ S hS
  let : NeZero (r*s) := ⟨(hr.mul hs).pos.ne'⟩
  obtain ⟨P,hP,p⟩ := hTrace r s hr hs hrs ε he
  have hq := hRate (hr.mul hs).pos hx
  let E := envelope C K priceConstant small H
  have hE : 0 ≤ E := envelope_nn hC.1 hK hp.le hH' _
  refine ⟨fun ξ => E * r7FourierWeight ξ,fun ξ => mul_nonneg hE (hf ξ),
    r7_fourier_integrable.const_mul E, hI,?_⟩
  intro ξ b
  have hj : 0 < J := by linarith [hS.1]
  have hpos (n : ℕ) (hn : n ∈ S) : 0 < n :=
    (Nat.cast_pos (α:=ℝ)).mp (hj.trans (hS.2 _ hn).1)
  have ht (n : ℕ) (hn : n ∈ S) : J/2 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*J :=
    ⟨by linarith [(hS.2 _ hn).1],(hS.2 _ hn).2⟩
  have h₀ : 0 < (H:ℝ) := by linarith
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
  refine (p.geom hP he (hr.mul hs) hx hpos hq hj ht hC hd Y ξ b).trans ?_
  have hL : 0 < ((r*s:ℕ):ℝ) := by exact_mod_cast (hr.mul hs).pos
  have hG : ((r*s).gcd x:ℝ) ≤ (H:ℝ)^(1/100000:ℝ) := by rwa [Nat.gcd_comm]
  have hub := envelope_bound hC.1 hK hp.le small_pos hH' hL (Nat.cast_nonneg x)
    (Nat.cast_le.mpr hxh) hlevel hG hD hD' hj (coeffSq_nonneg S b) (hf ξ)
  simpa only [singleFee,kernelFee,pow_one,ordinary,lowHeight,charge,
    Nat.cast_ofNat,Nat.cast_one,E] using hub

end WeakChenS1.Geo
end

end

end

section

noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus


def hybridShape : Shape := fun H ν α W T U =>
  ∀ q a b c, α q ≠ 0 → W a ≠ 0 → T b ≠ 0 → U c ≠ 0 →
    (2*r6Log H a + r6Log H b ≤ 1-2*ν-5/100000 ∨ a=1 ∧ b=1) ∧
      (r6Log H b/2 + r6Log H c ≤ 83051/1000000 ∨
        (r6Log H b/2 + r6Log H c ≤ 12401/100000 ∧
          r6Log H b/2 + r6Log H c +
            2*(r6Log H q + r6Log H a + r6Log H b + r6Log H c) - 1 +
            3/2*(ν-r6Log H q) ≤ 24889/100000)) ∧
      r6Log H q + r6Log H a + r6Log H b + r6Log H c ≤ 582505/1000000

theorem hybrid_stable : Stable hybridShape := by
  intro H ν α W T U α' W' T' U' h hq hw ht hu q a b c q' a' b' c'
  exact h q a b c (hq _ q') (hw _ a') (ht _ b') (hu _ c')

end WangS7
end

end

section

/-!
Transfer a second left factor before Fourier inversion.
Adapted from r5_first_integral in Dyadic2kLitHighModulusGhClosure,
logtrusoul and Goldbach-Proofs contributors, Apache-2.0.
-/
noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

open MeasureTheory
open scoped FourierTransform SchwartzMap
namespace Block

def hybridAmp (H u : ℕ) (G : 𝓢(ℝ, ℂ)) (M : ℝ) (x : ℝ) (p : R3Outer) : ℂ :=
  G ((p.q:ℝ)*p.w*u*x + (H:ℝ)/(M*p.n))

theorem transfer_integral (u : ℕ) (hu : 0 < u) {d : ℕ} (hd : 0 < d) (H e : ℕ) (t : ℤ)
    (G : 𝓢(ℝ, ℂ)) (hg : ∀ x ∉ Set.Icc (1/2:ℝ) (5/2), G x = 0)
    {M R Q Y : ℝ} (hM : 0 < M) (hR : 0 < R) (hQ : 0 < Q)
    (p : R3Outer) (hn : 0 < p.n) (hq : Q/2 ≤ (p.q:ℝ)*p.w*u)
    (hY : |(H:ℝ)/(M*p.n)| ≤ Y) (r : ℕ × ℕ) (hr : 0 < r.1 ∧ 0 < r.2)
    (c : ℕ × ℕ → ℂ) (j : ℤ) :
    c r * r5First H d e t G M p (u*r.1,r.2) j = ((M/((d:ℝ)*R):ℝ):ℂ) *
      ∫ x in r5Window Q Y, hybridAmp H u G M x p *
        (r5Xi d M R c x j r *
          dispersionInversePhase (p.v.1*r.2) ((H:ℤ)*e*t*p.f*j) (p.v.2*(u*r.1))) := by
  have h₁ := hr.1
  have h₂ := hr.2
  have hqw := (half_pos hQ).trans_le hq
  have hq' : 0 < (p.q:ℝ) := pos_of_mul_pos_left (pos_of_mul_pos_left hqw (by positivity)) (by positivity)
  have hw : 0 < (p.w:ℝ) := pos_of_mul_pos_right (pos_of_mul_pos_left hqw (by positivity)) (by positivity)
  have hmain := abl_moving_reciprocity_integral (G : ℝ → ℂ) hg
    (q := (p.q:ℝ)*p.w*u) (M := M) (n := (p.n:ℝ)) (d := (d:ℝ))
    (r₁ := (r.1:ℝ)) (r₂ := (r.2:ℝ)) (a := (H:ℝ)) (h := (j:ℝ)) hQ hq hM
    (by positivity) (by positivity) (by positivity) (by positivity) hY
  have hx : (j:ℝ) / r5Length d M p (u*r.1,r.2) = (j:ℝ)*M/((p.q:ℝ)*p.w*u*d*r.1*r.2) := by
    simp only [r5Length, Nat.cast_mul]; rw [div_div_eq_mul_div]; ring
  have hy : ((p.q*d:ℕ):ℝ)*((u*r.1:ℕ):ℝ)*((p.w*r.2:ℕ):ℝ)*p.n =
      (p.q:ℝ)*p.w*u*d*r.1*r.2*p.n := by push_cast; ring
  have hz : (r5Length d M p (u*r.1,r.2))⁻¹ =
      M/((d:ℝ)*R) * (R/((r.1:ℝ)*r.2)) * ((p.q:ℝ)*p.w*u)⁻¹ := by
    simp only [r5Length, Nat.cast_mul]
    field_simp
  let D := dispersionInversePhase (p.v.1*r.2) ((H:ℤ)*e*t*p.f*j) (p.v.2*(u*r.1))
  have hint : (∫ x in r5Window Q Y, hybridAmp H u G M x p * (r5Xi d M R c x j r * D)) =
      (c r * ((R/((r.1:ℝ)*r.2):ℝ):ℂ) * D) *
      ∫ x in r5Window Q Y, hybridAmp H u G M x p * crossCuspExp (-((j:ℝ)*M/((d:ℝ)*r.1*r.2))*x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    unfold r5Xi
    ring
  rw [hint]
  unfold r5Window hybridAmp
  rw [← hmain, r5First, r5Phase]
  rw [hx,hy,hz]
  simp only [D, Complex.ofReal_mul]
  ring
 
end Block

end WangS7
end

end

section

/-!
Row arithmetic after the outer factors are moved across the phase.
Based on the Wang S4 distribution argument, using the modules
MoveBranch of FouvryIwaniec1983GoldbachUpperBound34over9 and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus


namespace Block

def Outer.s (v : Outer) := v.b*v.u
def Outer.c (v : Outer) := v.n*v.w

variable {x : Block} {v : Outer} {r t : ℕ}

theorem outer_pos (hv : v ∈ x.left) :
    0 < v.q ∧ 0 < v.n ∧ 0 < v.b ∧ 0 < v.u ∧ 0 < v.w := by
  obtain ⟨⟨hq,hn,hb,hu,hw⟩,_⟩ := left_iff.mp hv
  exact ⟨(mem_filter.mp (mem_filter.mp hq).1).2.1.pos,
    Nat.zero_lt_of_lt (mem_Ioc.mp hn).1,Nat.zero_lt_of_lt (mem_Ioc.mp hb).1,
    (slice_info hu).2.1.pos,(slice_info hw).2.1.pos⟩

theorem inner_pos (hp : (r,t) ∈ x.right) : 0 < r ∧ 0 < t := by
  obtain ⟨⟨hr,ht⟩,_⟩ := right_iff.mp hp
  exact ⟨(slice_info hr).2.1.pos,(slice_info ht).2.1.pos⟩

def normQ (x : Block) := x.Q*(x.X*x.Y)*x.X

def bigN (x : Block) := x.N*(x.X*x.Y)
def bigC (x : Block) := x.N*x.X

theorem Positive.normQ_pos (hp : x.Positive) : 0 < x.normQ :=
  Nat.mul_pos (Nat.mul_pos hp.Q (Nat.mul_pos hp.X hp.Y)) hp.X

theorem triple_bounds (hv : v ∈ x.left) :
    x.normQ ≤ v.q*v.u*v.w ∧ v.q*v.u*v.w ≤ 16*x.normQ := by
  obtain ⟨⟨hq,_,_,hu,hw⟩,_⟩ := left_iff.mp hv
  have hq' := mem_Ico.mp (mem_filter.mp (mem_filter.mp hq).1).1
  have h₁ := us_box hu
  have h₂ := ws_box hw
  exact ⟨Nat.mul_le_mul (Nat.mul_le_mul hq'.1 h₁.1) h₂.1,
    (Nat.mul_le_mul (Nat.mul_le_mul hq'.2.le h₁.2.le) h₂.2.le).trans_eq
      (by unfold normQ; ring)⟩

def Allowed (x : Block) (E : ℕ) : Prop :=
  ∀ v ∈ x.left, v.c.Coprime E ∧ v.s % E = v.c % E

theorem one_allowed (x : Block) : x.Allowed 1 := by
  intro v _
  exact ⟨Nat.coprime_one_right _, Nat.mod_one _ |>.trans (Nat.mod_one _).symm⟩

theorem self_allowed {x : Block} (hu : ∀ u ∈ x.us, u = 1) (hw : ∀ w ∈ x.ws, w = 1) :
    x.Allowed x.e := by
  intro v hv
  obtain ⟨⟨_,_,_,hu',hw'⟩,_,hn,_,_,_,_,_,he,_⟩ := left_iff.mp hv
  simpa only [Outer.c,Outer.s,hu _ hu',hw _ hw',mul_one] using And.intro hn he.symm


def retained (x : Block) := if x.X = 1 ∧ x.Y = 1 then x.e else 1
def omitted (x : Block) := if x.X = 1 ∧ x.Y = 1 then 1 else x.e

theorem retained_mul (x : Block) : x.retained * x.omitted = x.e := by
  unfold retained omitted
  split <;> simp

theorem ret_pos (x : Block) : 0 < x.retained := by
  unfold retained
  split
  · exact x.he
  · decide

theorem om_pos (x : Block) : 0 < x.omitted := by
  unfold omitted
  split
  · decide
  · exact x.he

def index (x : Block) (v : Outer) := x.omitted * v.f x.e

theorem index_pos (hv : v ∈ x.left) : 0 < x.index v := Nat.mul_pos x.om_pos (shift_pos hv)

theorem ret_index (x : Block) (v : Outer) :
    x.retained * x.index v = x.e * v.f x.e := by rw [index,← mul_assoc,retained_mul]

theorem index_mul (hv : v ∈ x.left) :
    v.q*x.retained*x.index v = ((v.n:ℤ)-v.b).natAbs := by
  rw [mul_assoc,ret_index,← mul_assoc,shift_mul hv]

theorem index_eq (hv : v ∈ x.left) :
    (v.n:ℤ) = v.b + v.σ * x.retained * x.index v * v.q := by
  rw [mul_assoc v.σ,← Nat.cast_mul,ret_index,Nat.cast_mul,← mul_assoc,← shift_eq hv]

theorem index_bound (hv : v ∈ x.left) : x.Q*x.retained*x.index v < x.N := by
  rw [mul_assoc,ret_index,← mul_assoc]
  exact shift_bound hv

theorem allowed (x : Block) : x.Allowed x.retained := by
  unfold retained
  split
  next h =>
    apply self_allowed
    · intro u hu
      obtain ⟨i,j,hi,hj,he⟩ := pair_nonzero (a:=x.W) (b:=x.T) (slice_info hu).2.2.2
      have h₁ := x.boxW _ hi
      have h₂ := x.boxT _ hj
      rw [← he,show i=1 by omega,show j=1 by omega,one_mul]
    · intro w hw
      have := ws_box hw
      omega
  · exact one_allowed x

def group (x : Block) (σ : ℤ) (f : ℕ) := x.left.filter fun v =>
  v.σ = σ ∧ x.index v = f

def maxF (x : Block) := x.N / (x.Q*x.retained)

def Outer.pt (v : Outer) := (v.s,v.c)



theorem Positive.f_range (hp : x.Positive) (hv : v ∈ x.left) :
    x.index v ∈ Icc 1 x.maxF := by
  refine mem_Icc.mpr ⟨index_pos hv,(Nat.le_div_iff_mul_le (Nat.mul_pos hp.Q x.ret_pos)).mpr ?_⟩
  rw [mul_comm]
  exact (index_bound hv).le

theorem group_card (x : Block) (σ : ℤ) (f : ℕ) :
    (x.group σ f).card ≤ 16*x.N*x.normQ := by
  let S := range (2*x.Q) ×ˢ Ioc x.N (2*x.N) ×ˢ range (4*(x.X*x.Y)) ×ˢ range (2*x.X)
  have hc : S.card = 16*x.N*x.normQ := by
    simp only [S,normQ,card_product,card_range,Nat.card_Ioc,show 2*x.N-x.N=x.N by omega]
    ring
  rw [← hc]
  refine card_le_card_of_injOn (fun v => (v.q,v.n,v.u,v.w)) ?_ ?_
  · intro v hv
    obtain ⟨⟨hq,hn,_,hu,hw⟩,_⟩ := left_iff.mp (mem_filter.mp hv).1
    exact mem_product.mpr ⟨mem_range.mpr (mem_Ico.mp (mem_filter.mp (mem_filter.mp hq).1).1).2,
      mem_product.mpr ⟨hn,mem_product.mpr ⟨mem_range.mpr (us_box hu).2,mem_range.mpr (ws_box hw).2⟩⟩⟩
  · rintro ⟨q,n,b,u,w⟩ ha ⟨q',n',b',u',w'⟩ hb he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    unfold group at ha hb
    obtain ⟨ha,hs,hf⟩ := mem_filter.mp ha
    obtain ⟨hb,hs',hf'⟩ := mem_filter.mp hb
    have h₁ := index_eq ha
    have h₂ := index_eq hb
    rw [hs,hf] at h₁
    rw [hs',hf'] at h₂
    dsimp only at h₁ h₂
    have : b = b' := by omega
    rw [this]

theorem outer_bounds (hv : v ∈ x.left) :
    (x.bigN ≤ v.s ∧ v.s ≤ 8*x.bigN) ∧ (x.bigC ≤ v.c ∧ v.c ≤ 4*x.bigC) := by
  obtain ⟨⟨_,hn,hb,hu,hw⟩,_⟩ := left_iff.mp hv
  have hn' := mem_Ioc.mp hn
  have hb' := mem_Ioc.mp hb
  have hx := us_box hu
  have hy := ws_box hw
  exact ⟨⟨Nat.mul_le_mul hb'.1.le hx.1,
    (Nat.mul_le_mul hb'.2 hx.2.le).trans_eq (by unfold bigN; ring)⟩,
    ⟨Nat.mul_le_mul hn'.1.le hy.1,
    (Nat.mul_le_mul hn'.2 hy.2.le).trans_eq (by unfold bigC; ring)⟩⟩

theorem outer_coprime (hv : v ∈ x.left) : v.s.Coprime v.c := by
  obtain ⟨_,_,_,_,_,_,hnu,hbw,_,_,hnb,huw⟩ := left_iff.mp hv
  exact (hnb.symm.mul_right (Nat.coprime_mul_iff_right.mp hbw).2).mul_left
      ((Nat.coprime_mul_iff_right.mp hnu).2.symm.mul_right huw)


theorem fiber_size (x : Block) (σ : ℤ) (f : ℕ) (p : ℕ × ℕ) :
    ((x.group σ f).filter fun v => v.pt = p).card ≤ p.1.divisors.card*p.2.divisors.card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun v => (v.u,v.w)) ?_ ?_
  · intro v hv
    obtain ⟨hgroup,rfl⟩ := mem_filter.mp hv
    have hv₁ : v ∈ x.left := (mem_filter.mp hgroup).1
    obtain ⟨_,hn,hb,hu,hw⟩ := outer_pos hv₁
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,(Nat.mul_pos hb hu).ne'⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,(Nat.mul_pos hn hw).ne'⟩⟩
  · rintro ⟨q,n,b,u,w⟩ ha ⟨q',n',b',u',w'⟩ hb h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    obtain ⟨hb,he'⟩ := mem_filter.mp hb
    have heq := he.trans he'.symm
    simp only [Outer.pt,Outer.s,Outer.c,Prod.mk.injEq] at heq
    unfold group at ha hb
    obtain ⟨ha,hs,hf⟩ := mem_filter.mp ha
    obtain ⟨hb,hs',hf'⟩ := mem_filter.mp hb
    obtain ⟨_,_,_,hu,hw⟩ := outer_pos ha
    cases mul_right_cancel₀ hu.ne' heq.1
    cases mul_right_cancel₀ hw.ne' heq.2
    have h₁ := index_mul ha
    have h₂ := index_mul hb
    rw [hf] at h₁
    rw [hf'] at h₂
    have hpos := (index_pos ha).trans_eq hf
    have hq : q = q' := mul_right_cancel₀ x.ret_pos.ne'
      (mul_right_cancel₀ hpos.ne' (h₁.trans h₂.symm))
    rw [hq]

end Block

end WangS7
end

end

section

/-!
The unsmoothed cutoff is kept until the zero mode and the tail have been removed.
Uses Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/
noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

namespace Block

def ca (x : Block) (v : Outer) := x.A v.n * x.A v.b * x.WT v.u * x.W v.w
def cb (x : Block) (p : ℕ × ℕ) := x.U p.1 * x.TU p.2

def po (x : Block) (v : Outer) : R3Outer := ⟨v.f x.e,v.q,v.n,v.b,v.w⟩
def Outer.pr (v : Outer) (p : ℕ × ℕ) := (v.u*p.1,p.2)
def harmonic (x : Block) (v : Outer) (p : ℕ × ℕ) (j : ℤ) :=
  r5First x.L 1 x.e v.σ r5DispersionSchwartzTest x.M (x.po v) (v.pr p) j
def order (x : Block) := r6DispB x.M x.Q 1 x.R (r6BoxU x.H)
def approx (x : Block) (z : Point) : ℂ :=
  (x.ca z.1:ℂ) * x.cb z.2 * ∑ j ∈ r3SignedFrequencies x.order, x.harmonic z.1 z.2 j
def gap (x : Block) (v : Outer) (p : ℕ × ℕ) :=
  r5Sharp x.L 1 x.e x.he (r5MS x.M) r5DispersionSchwartzTest x.M (x.po v) (v.pr p) -
    r5Zero 1 r5DispersionSchwartzTest x.M (x.po v) (v.pr p)
def length (x : Block) (v : Outer) (p : ℕ × ℕ) :=
  r5Length 1 x.M (x.po v) (v.pr p)

variable {x : Block} {v : Outer} {p : ℕ × ℕ}

theorem admissible (hv : v ∈ x.left) :
    R3Admissible 1 x.e v.σ {v.f x.e} {v.q} {v.n} {v.w} (x.po v) := by
  obtain ⟨_,_,_,_,_,_,_,hb,_,_,hc,_⟩ := left_iff.mp hv
  obtain ⟨_,hn,_,_,hw⟩ := outer_pos hv
  refine ⟨mem_singleton_self _,mem_singleton_self _,mem_singleton_self _,mem_singleton_self _,
    shift_pos hv,hn,hw,hc,(Nat.coprime_mul_iff_right.mp hb).2.symm,?_⟩
  simp only [po,Nat.cast_one]
  linarith only [shift_eq hv]

theorem item_eq (hz : (v,p) ∈ x.dom) :
    x.item (v,p) = (x.ca v:ℂ) * x.cb p * x.gap v p := by
  obtain ⟨⟨hv,hp⟩,_⟩ := dom_iff.mp hz
  obtain ⟨_,_,_,hu,hw⟩ := outer_pos hv
  obtain ⟨hr,ht⟩ := inner_pos hp
  have h₁ := Nat.mul_pos hu hr
  have h₂ := Nat.mul_pos hw ht
  have he : v.n ≡ v.b [MOD v.q] := (left_iff.mp hv).2.2.2.2.2.2.2.2.2.1
  have hj : r5JJ x.L x.M v.q (v.n,v.u*p.1) (v.b,v.w*p.2) =
      ((v.u*p.1:ℕ):ℂ)*((v.w*p.2:ℕ):ℂ)*x.gap v p := by
    have h := r5_JJ_unfold (H:=x.L) (M:=x.M) (d:=1) x.he
      ⟨v.q,v.n,v.b,v.w⟩ (v.pr p) h₁ h₂
    simp only [Outer.pr,mul_one,he,ite_true] at h
    exact h
  have hu' : ((v.u*p.1:ℕ):ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
  have hw' : ((v.w*p.2:ℕ):ℂ) ≠ 0 := by exact_mod_cast h₂.ne'
  simp only [item,value,base,encode,hj,ca,cb,star_div₀,star_mul,star_natCast,
    Complex.ofReal_mul,Complex.star_def,Complex.conj_ofReal]
  field_simp

theorem length_cap (hz : (v,p) ∈ x.cut) :
    x.length v p ≤ r5LengthCap x.M x.Q 1 x.R := by
  obtain ⟨hd,h₁,h₂⟩ := mem_filter.mp hz
  have hv := (dom_iff.mp hd).1.1
  have hq := (mem_Ico.mp (mem_filter.mp (mem_filter.mp (left_iff.mp hv).1.1).1).1).2
  simp only [length,r5Length,po,Outer.pr,r5LengthCap,mul_one,Nat.cast_one]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := Nat.mul_le_mul (Nat.mul_le_mul hq.le h₁.2.le) h₂.2.le
  exact_mod_cast h.trans (show 2*x.Q*(2*x.R)*(2*x.R) ≤ 32*x.Q*x.R*x.R by
    nlinarith [Nat.zero_le (x.Q*x.R*x.R)])

theorem Positive.truncate (hx : x.Positive) (hz : (v,p) ∈ x.cut) (k : ℕ)
    (hδ : 0 < r6BoxU x.H) :
    ‖x.gap v p - ∑ j ∈ r3SignedFrequencies x.order, x.harmonic v p j‖ ≤
      r3TailCost r5DispersionSchwartzTest k 1 (x.length v p) (r6BoxU x.H) := by
  obtain ⟨⟨hv,hp⟩,hc,hs⟩ := dom_iff.mp (mem_filter.mp hz).1
  obtain ⟨hq,_,_,hu,_⟩ := outer_pos hv
  obtain ⟨hr,ht⟩ := inner_pos hp
  have hrt := (right_iff.mp hp).2.2.2
  obtain ⟨_,_,_,_,_,_,hnu,_,_,_,_,huw⟩ := left_iff.mp hv
  have hu' := (Nat.coprime_mul_iff_right.mp hnu).2
  have hb : r6BoxU x.H * x.length v p ≤ x.order :=
    (mul_le_mul_of_nonneg_left (length_cap hz) hδ.le).trans (Nat.le_ceil _)
  rw [gap,sub_sub]
  exact r5_first_trunc (admissible hv) (by decide) x.he hq x.L (v.pr p)
    ⟨Nat.mul_pos hu hr,ht,((Nat.coprime_mul_iff_left.mp hs).2.mul_left hrt)⟩
    ⟨(hu'.mul_left huw.symm).mul_right hc,(Nat.coprime_mul_iff_left.mp hs).1⟩
    r5DispersionSchwartzTest (by exact_mod_cast hx.M) (r5MS x.M)
    (r5_sample_support hx.M) x.order k hδ hb

end Block

end WangS7
end

end

section

/-!
Control the divisor weights on both sides of the correlation.
Uses Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/
noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

namespace Block

def front (v : Outer) := (v.s.divisors.card:ℝ)*v.c.divisors.card
def rear (p : ℕ × ℕ) := (p.2.divisors.card:ℝ)*p.1.divisors.card

structure Small (x : Block) (T : ℝ) : Prop where
  huge : 120 ≤ T
  log : 1 ≤ Real.log x.H
  short : Real.log x.H ≤ T
  range : 2*x.R ≤ x.H
  a : ∀ v ∈ x.left, |x.ca v| ≤ T^20
  b : ∀ p ∈ x.right, |x.cb p| ≤ T^4
  front : ∀ v ∈ x.left, Block.front v ≤ T^2
  rear : ∀ p ∈ x.right, Block.rear p ≤ T^2


structure Caps (x : Block) (j : ℕ) (T : ℝ) : Prop where
  huge : 120 ≤ T
  log : 1 ≤ Real.log x.H
  short : Real.log x.H ≤ T
  range : 2*x.R ≤ x.H
  length : x.N ≤ x.H
  tau : ∀ n : ℕ, 0 < n → n ≤ (2*x.H)^2 →
    (n.divisors.card:ℝ) ≤ T ∧ (n.divisors.card:ℝ)^j ≤ T

variable {x : Block} {T : ℝ} {j P k : ℕ} {shape : Shape}

theorem Caps.short_tau (h : x.Caps j T) {m : ℕ} (hm : 0 < m) (hl : m ≤ 2*x.H) :
    (m.divisors.card:ℝ) ≤ T ∧ (m.divisors.card:ℝ)^j ≤ T :=
  h.tau _ hm (hl.trans (Nat.le_self_pow (by decide) _))

theorem Caps.pair (ht : x.Caps j T) {a b : ℕ → ℝ}
    (ha : ∀ n, |a n| ≤ (n.divisors.card:ℝ)^j)
    (hb : ∀ n, |b n| ≤ (n.divisors.card:ℝ)^j)
    {m : ℕ} (hm : 0 < m) (hl : m ≤ 2*x.H) :
    |divisorConvolution a b m| ≤ T^3 := by
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) ht.huge
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ m.divisors, T*T := by
      refine sum_le_sum fun d hd => ?_
      have hd' := Nat.pos_of_mem_divisors hd
      have hd₁ := Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)
      have hd₂ := Nat.div_pos hd₁ hd'
      rw [abs_mul]
      exact mul_le_mul ((ha _).trans (ht.short_tau hd' (hd₁.trans hl)).2)
        ((hb _).trans (ht.short_tau hd₂ ((Nat.div_le_self ..).trans hl)).2)
        (abs_nonneg _) hT.le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,show T^3=T*(T*T) by ring]
      exact mul_le_mul_of_nonneg_right (ht.short_tau hm hl).1 (by positivity)

theorem Caps.small (ht : x.Caps j T) (hr : Ready shape j P k x) : x.Small T := by
  obtain ⟨_,hph⟩ := hr.physical
  obtain ⟨_,hw,_⟩ := hr.plan
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) ht.huge
  have hw' (n : ℕ) := (hw.size n).1
  have ht' (n : ℕ) := (hw.size n).2.1
  have hu' (n : ℕ) := (hw.size n).2.2
  have hn (m : ℕ) (hm : m ∈ Ioc x.N (2*x.N)) :
      0 < m ∧ m ≤ 2*x.H :=
    ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hm).1,
      (mem_Ioc.mp hm).2.trans (Nat.mul_le_mul_left _ ht.length)⟩
  have hv (m : ℕ) (hm : m < 2*x.R) : m ≤ 2*x.H := (hm.le.trans ht.range).trans (by omega)
  have hA (m : ℕ) (hm : m ∈ Ioc x.N (2*x.N)) : |x.A m| ≤ T^8 := by
    have h := hn m hm
    refine (hph.shortWeight m).trans ?_
    rw [show T^8=(T*T)^4 by ring]
    exact pow_le_pow_left₀ (mul_nonneg (Real.log_natCast_nonneg _) (by positivity))
      (mul_le_mul ht.short (ht.short_tau h.1 h.2).1 (by positivity) hT.le) _
  refine ⟨ht.huge,ht.log,ht.short,ht.range,?_,?_,?_,?_⟩
  · intro v hm
    obtain ⟨⟨_,hvn,hvb,hvu,hvw⟩,_⟩ := left_iff.mp hm
    have h₁ := slice_info hvu
    have h₂ := slice_info hvw
    have h₃ : |x.WT v.u| ≤ T^3 := ht.pair hw' ht' h₁.2.1.pos (hv _ h₁.1)
    have h₄ : |x.W v.w| ≤ T := (hw' _).trans (ht.short_tau h₂.2.1.pos (hv _ h₂.1)).2
    simp only [ca,abs_mul]
    rw [show T^20=T^8*T^8*T^3*T by ring]
    exact mul_le_mul (mul_le_mul (mul_le_mul (hA _ hvn) (hA _ hvb) (abs_nonneg _) (by positivity))
      h₃ (abs_nonneg _) (by positivity)) h₄ (abs_nonneg _) (by positivity)
  · intro p hm
    obtain ⟨⟨hr,hs⟩,_⟩ := right_iff.mp hm
    have h₁ := slice_info hr
    have h₂ := slice_info hs
    have h₃ : |x.U p.1| ≤ T := (hu' _).trans (ht.short_tau h₁.2.1.pos (hv _ h₁.1)).2
    have h₄ : |x.TU p.2| ≤ T^3 := ht.pair ht' hu' h₂.2.1.pos (hv _ h₂.1)
    rw [cb,abs_mul,show T^4=T*T^3 by ring]
    exact mul_le_mul h₃ h₄ (abs_nonneg _) hT.le
  · intro v hm
    obtain ⟨⟨_,hvn,hvb,hvu,hvw⟩,_⟩ := left_iff.mp hm
    have h₁ := slice_info hvu
    have h₂ := slice_info hvw
    have hs : v.s ≤ (2*x.H)^2 := by
      rw [sq]; exact Nat.mul_le_mul (hn _ hvb).2 (hv _ h₁.1)
    have hc : v.c ≤ (2*x.H)^2 := by
      rw [sq]; exact Nat.mul_le_mul (hn _ hvn).2 (hv _ h₂.1)
    rw [front,sq]
    exact mul_le_mul (ht.tau _ (Nat.mul_pos (hn _ hvb).1 h₁.2.1.pos) hs).1
      (ht.tau _ (Nat.mul_pos (hn _ hvn).1 h₂.2.1.pos) hc).1 (by positivity) hT.le
  · intro p hm
    obtain ⟨⟨hr,hs⟩,_⟩ := right_iff.mp hm
    have h₁ := slice_info hr
    have h₂ := slice_info hs
    rw [rear,sq]
    exact mul_le_mul (ht.short_tau h₂.2.1.pos (hv _ h₂.1)).1
      (ht.short_tau h₁.2.1.pos (hv _ h₁.1)).1 (by positivity) hT.le


structure Quiet (j P a k H : ℕ) : Prop where
  large : R6Large H
  slow : R6Slow H k j
  huge : 120 ≤ (H:ℝ)^r6ι
  log : 1 ≤ Real.log H
  power : (Real.log H)^a ≤ (H:ℝ)^r6ι
  boost : 8*(Real.log H)^P ≤ (H:ℝ)^r6ι

theorem quiet_eventual (j P a : ℕ) : ∀ᶠ k : ℕ in atTop, Quiet j P a k (2^k) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hn := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ht
  filter_upwards [ht.eventually r6_large,r6_slow j,
    hn.eventually ((tendsto_rpow_atTop r6_ιpos).eventually_ge_atTop 120),
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 1,
    hn.eventually (abl_eventually_logPower_mul_le_rpow a (C:=1) (by norm_num) r6_ιpos),
    hn.eventually (abl_eventually_logPower_mul_le_rpow P (C:=8) (by norm_num) r6_ιpos)]
    with k hg hs hh hl ha hp
  exact ⟨hg,hs,hh,hl,by simpa only [Function.comp_apply,one_mul] using ha,hp⟩

variable {x : Block} {j P a k H : ℕ} {shape : Shape}

theorem Quiet.tau (hq : Quiet j P a k H) {n : ℕ} (hn : 0 < n) (hle : n ≤ (2*H)^2) :
    (n.divisors.card:ℝ) ≤ (H:ℝ)^r6ι ∧ (n.divisors.card:ℝ)^j ≤ (H:ℝ)^r6ι := by
  let : R6Large H := hq.large
  have h : R6Up H n 10 := by
    have hu := ((r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times
      (r6_exact H 1)).power 2
    refine (hu.raise (by unfold r6ι; norm_num : (r6ι+1)*((2:ℕ):ℝ) ≤ 10)).of_le
      (Nat.cast_nonneg _) ?_
    rw [Real.rpow_one]
    exact_mod_cast hle
  have ht : (n.divisors.card:ℝ) ≤ (r3Tau n:ℝ) := Nat.cast_le.mpr (r3Tau_bound hn le_rfl)
  exact ⟨ht.trans (hq.slow.tau _ h).le,
    (pow_le_pow_left₀ (by positivity) ht j).trans (hq.slow.tauJ _ h).le⟩

theorem Quiet.caps (hq : Quiet j P a k x.H) (hr : Ready shape j P k x) :
    x.Caps j ((x.H:ℝ)^r6ι) := by
  let : R6Large x.H := hq.large
  obtain ⟨_,hp⟩ := hr.physical
  have hM := hr.pos.M
  have hN := hr.pos.N
  have hx : 332/1000 ≤ r4X x.H x.N :=
    (hbSplit_admissible (by linarith only [hp.exponent.1]) hp.exponent.2).1
  have hg : 2*x.R ≤ x.H := by
    have hR : R6Up x.H x.R (limit-r4X x.H x.N) := ⟨by positivity,hr.scale.rmax⟩
    have hu := (r6_cst (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times hR
    have hh := (hu.raise (b:=1) (by unfold limit r6ι; linarith only [hx])).le
    rw [Real.rpow_one] at hh
    exact_mod_cast hh
  refine ⟨hq.huge,hq.log,hq.slow.log.le,hg,
    (Nat.le_mul_of_pos_left x.N hM).trans hp.upper,fun _ h h' => hq.tau h h'⟩

end Block

end WangS7
end

end
