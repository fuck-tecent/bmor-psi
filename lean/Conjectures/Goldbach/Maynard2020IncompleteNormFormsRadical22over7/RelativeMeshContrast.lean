import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.MeshSupport
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.RoughOrbitBrun
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.QuantitativeEuler
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.SliceOscillation
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.PartialPrimeContrast

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.RelativeMeshContrast (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardBilinear

open NumberField Finset Filter MaynardTruncated MaynardQuantitativeBrun
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w X R C τ u l B : ℝ} {H : ℕ} {A V : Finset (Ideal (𝓞 K))} {d : Ideal (𝓞 K)}

private theorem sum_mesh_two_errors (hw : 0 < w) (hw' : w ≤ 1) (hX : 0 ≤ X)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (T : Finset ℤ) (hT : ∀ t ∈ T, meshLeft w t ≤ X)
    (y : ℝ) (hy : 0 ≤ y) (f : ℤ → ℝ) (p : ℤ → Prop) [DecidablePred p]
    (hcard : (T.filter p).card ≤ 2)
    (hfull : ∀ t ∈ T, ¬p t → f t ≤ R*w^2*(meshLeft w t/y))
    (hpart : ∀ t ∈ T, p t → f t ≤ C*w*(meshLeft w t/y)) :
    (∑ t ∈ T, f t) ≤ (2*R+2*C)*w*X/y := by
  let U := T.filter (fun t => ¬p t)
  have hf : (∑ t ∈ U, f t) ≤ 2*R*w*X/y := by
    calc
      _ ≤ ∑ t ∈ U, R*w^2*(meshLeft w t/y) := by
        apply sum_le_sum
        intro t ht
        exact hfull t (mem_filter.mp ht).1 (mem_filter.mp ht).2
      _ = R*w^2*((∑ t ∈ U, meshLeft w t)/y) := by rw [←mul_sum,←sum_div]
      _ ≤ R*w^2*((2*X/w)/y) := by
        have hm := sum_meshLeft_le hw hw' hX U (fun t ht => hT t (mem_filter.mp ht).1)
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm hy) (by positivity)
      _ = _ := by rw [div_right_comm]; field_simp
  have hp : (∑ t ∈ T with p t, f t) ≤ 2*C*w*X/y := by
    calc
      _ ≤ ∑ _t ∈ T with p _t, C*w*(X/y) := by
        apply sum_le_sum
        intro t ht
        obtain ⟨ht,h⟩ := mem_filter.mp ht
        exact (hpart t ht h).trans (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (hT t ht) hy) (by positivity))
      _ = ((T.filter p).card:ℝ) * (C*w*(X/y)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ 2 * (C*w*(X/y)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := by ring
  rw [←sum_filter_add_sum_filter_not T p f]
  exact (add_le_add hp hf).trans_eq (by ring)

/-- 内部完整窗口用二阶估计，不完整窗口只在两个端点出现。 -/
theorem mesh_contrast_sum {lo hi : ℤ} (hw : 0 < w) (hw' : w ≤ 1)
    (hX : 0 ≤ X) (hR : 0 ≤ R) (hC : 0 ≤ C) (T : Finset ℤ)
    (hT : ∀ t ∈ T, meshLeft w t ≤ X) (he : BlockEndpoints A d w lo hi)
    (z : ℕ) (W : ℤ → Ideal (𝓞 K) → E)
    (hfull : ∀ t ∈ T, (blockPrimes A d w t).Nonempty →
      (primeWindow K (meshLeft w t / d.absNorm) w).filter (fun P => P.absNorm.Prime) ⊆
        blockPrimes A d w t →
      ‖primeContrast (blockPrimes A d w t) (screenedWindow K z (meshLeft w t) w) d (W t)‖ ≤
        R*w^2*(meshLeft w t/d.absNorm))
    (hpart : ∀ t ∈ T, (blockPrimes A d w t).Nonempty →
      ‖primeContrast (blockPrimes A d w t) (screenedWindow K z (meshLeft w t) w) d (W t)‖ ≤
        C*w*(meshLeft w t/d.absNorm)) :
    (∑ t ∈ T, ‖primeContrast (blockPrimes A d w t)
      (screenedWindow K z (meshLeft w t) w) d (W t)‖) ≤ (2*R+2*C)*w*X/d.absNorm := by
  refine sum_mesh_two_errors hw hw' hX hR hC T hT _ (Nat.cast_nonneg d.absNorm) _
    _ (he.partial_card T) ?_ (fun t ht h => hpart t ht h.1)
  intro t ht hn
  rcases (blockPrimes A d w t).eq_empty_or_nonempty with hz|hh
  · rw [hz,primeContrast_eq,sum_empty,norm_zero]
    have hp := meshLeft_pos hw t
    positivity
  exact hfull t ht hh (by_contra fun h => hn ⟨hh,h⟩)

theorem mesh_contrast_bound (hw : 0 < w) (hw' : w ≤ 1) (hH : 2 ≤ (H:ℝ)^(τ/2))
    (hX : 0 ≤ X) (hR : 0 ≤ R) (hC : 0 ≤ C) (T : Finset ℤ)
    (hT : ∀ t ∈ T, meshLeft w t ≤ X) (ha : PrimeInterval A)
    (hl : ∀ P ∈ A, (H:ℝ)^τ ≤ P.absNorm) (hd : d ≠ 0)
    (z : ℕ) (W : ℤ → Ideal (𝓞 K) → E)
    (hfull : ∀ t ∈ T, ∀ Y : ℝ, (H:ℝ)^(τ/2) ≤ Y → ∀ U : Finset (Ideal (𝓞 K)),
      (primeWindow K Y w).filter (fun P => P.absNorm.Prime) ⊆ U → U ⊆ primeWindow K Y w →
      ‖primeContrast U (screenedWindow K z (Y*d.absNorm) w) d (W t)‖ ≤ R*w^2*Y)
    (hpart : ∀ t ∈ T, ∀ Y : ℝ, (H:ℝ)^(τ/2) ≤ Y → ∀ U ⊆ primeWindow K Y w,
      ‖primeContrast U (screenedWindow K z (Y*d.absNorm) w) d (W t)‖ ≤ C*w*Y) :
    (∑ t ∈ T, ‖primeContrast (blockPrimes A d w t)
      (screenedWindow K z (meshLeft w t) w) d (W t)‖) ≤ (2*R+2*C)*w*X/d.absNorm := by
  obtain ⟨lo,hi,he⟩ := ha.endpoints hw hd
  have hp : (d.absNorm:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hd)
  apply mesh_contrast_sum hw hw' hX hR hC T hT he z W
  · intro t ht hne hf
    have hy := blockPrimes_mesh_lower hw hw' hH hd hne hl
    have hh := hfull t ht _ hy _ hf (inter_subset_right (s₁:=A))
    rwa [div_mul_cancel₀ _ hp] at hh
  · intro t ht hne
    have hy := blockPrimes_mesh_lower hw hw' hH hd hne hl
    have hh := hpart t ht _ hy _ (inter_subset_right (s₁:=A))
    rwa [div_mul_cancel₀ _ hp] at hh

theorem cross_block_conditions {r : Ideal (𝓞 K) → ℕ}
    (hr : ranked (pool K H ⌊(H:ℝ)^τ⌋₊ u) r) (S : Finset (Ideal (𝓞 K)))
    (B : ℝ) (i j : ℕ) (V : Finset (Ideal (𝓞 K))) :
    let A := crossPrimeBlock S (pool K H ⌊(H:ℝ)^τ⌋₊ u) r B i j V
    PrimeInterval A ∧ ∀ P ∈ A, (H:ℝ)^τ ≤ P.absNorm :=
  ⟨crossPrimeBlock_interval hr S B i j V,fun _ hP => (crossPrimeBlock_norm hP).1.le⟩

theorem band_block_conditions {r : Ideal (𝓞 K) → ℕ} (hH : 1 ≤ (H:ℝ)) (hl : τ ≤ l)
    (hr : ranked (primePool K H u) r) (S : Finset (Ideal (𝓞 K))) (i j : ℕ) :
    let A := bandPrimeBlock S H l u r i j
    PrimeInterval A ∧ ∀ P ∈ A, (H:ℝ)^τ ≤ P.absNorm :=
  ⟨bandPrimeBlock_interval hr S l i j,fun _ hP => (Real.rpow_le_rpow_of_exponent_le hH hl).trans
    (mem_filter.mp (mem_filter.mp hP).1).2.le⟩

theorem pool_modulus_coprime (K : Type) [Field K] [NumberField K] (hτ : 0 < τ) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {d : Ideal (𝓞 K)}, d ≠ 0 → (d.absNorm:ℝ) ≤ (Real.log H)^B →
      ∀ {u : ℝ} {V : Finset (Ideal (𝓞 K))}, V ⊆ pool K H ⌊(H:ℝ)^τ⌋₊ u →
        IsCoprime (modulus V) d := by
  filter_upwards [cutoff_log_lower one_pos one_pos B 1,cutoff_le_power one_pos one_pos hτ]
    with H hd hpow
  intro d h₀ hsize u V hV
  rw [one_mul] at hd
  exact MaynardComplexSift.rough_coprime h₀ ((Nat.cast_le.mp (hsize.trans hd)).trans hpow)
    (modulus_coprime hV)

theorem pool_modulus_screened {κ C : ℝ} (K : Type) [Field K] [NumberField K]
    (hτ : 0 < τ) (hκ : 0 < κ) (hC : 0 < C) :
    ∀ᶠ H : ℕ in atTop, ∀ {u : ℝ} {V : Finset (Ideal (𝓞 K))},
      V ⊆ pool K H ⌊(H:ℝ)^τ⌋₊ u →
        (primorial (cutoff κ C H)).Coprime (modulus V).absNorm := by
  filter_upwards [cutoff_le_power hκ hC hτ] with H hz
  exact fun hv => Nat.Coprime.of_dvd_left (primorial_dvd_primorial hz) (modulus_coprime hv)

end MaynardBilinear

namespace MaynardQuantitativeBrun

open NumberField Finset Filter CMGold MaynardTruncated
open scoped Classical

private theorem tight_power {t D : ℝ} (ht : 0 < t) :
    t^(2*D+1) = (t^D)^2*t := by
  rw [Real.rpow_add_one ht.ne',mul_comm (2:ℝ) D,Real.rpow_mul ht.le,Real.rpow_two]

private theorem tight_prime_error {a t x D B : ℝ} (ha : 0 < a) (ht : 1 ≤ t)
    (hx : 0 < x) (hlog : a*t ≤ Real.log x) (hD : 1 < D) (hB : 0 < B) :
    let w := t^(-D)
    B*x/(Real.log x)^(2*D+1) + (x*w)^2/(x*(Real.log x)^2) ≤
      (B/a^(2*D+1)+1/a^2)*w^2*x/t := by
  let w := t^(-D)
  have ht0 := zero_lt_one.trans_le ht
  dsimp only
  rw [add_mul,add_mul,add_div]
  apply add_le_add
  · calc
      _ ≤ B*x/(a*t)^(2*D+1) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow (by positivity) hlog (by linarith))
      _ = _ := by
        rw [Real.mul_rpow ha.le ht0.le,tight_power ht0,Real.rpow_neg ht0.le]
        ring
  · have hl : a^2*t ≤ (Real.log x)^2 := by
      calc
        _ ≤ a^2*t^2 := mul_le_mul_of_nonneg_left (by nlinarith only [ht]) (sq_nonneg _)
        _ = (a*t)^2 := (mul_pow ..).symm
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hlog _
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hl hx.le)).trans_eq
    field_simp

private theorem tight_screened_error (K : Type) [Field K] [NumberField K]
    {z : ℕ} {x t D : ℝ} (ht : 1 ≤ t) (hx : 0 < x) (hD : 1 < D)
    (herr : ∀ y : ℝ, x ≤ y → |((screenedBall K z y).card:ℝ) -
      dedekindZeta_residue K*y*idealProduct K z| ≤ y/t^(2*D+1)) :
    let w := t^(-D)
    |((screenedWindow K z x w).card:ℝ) - dedekindZeta_residue K*idealProduct K z*(x*w)| ≤
      3*w^2*x/t := by
  let w := t^(-D)
  have ht0 := zero_lt_one.trans_le ht
  have hw : 0 < w := Real.rpow_pos_of_pos ht0 _
  have hw' : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)
  have hxy : x ≤ x*(1+w) := le_mul_of_one_le_right hx.le (by linarith)
  have hs : screenedBall K z x ⊆ screenedBall K z (x*(1+w)) := by
    intro J hj
    obtain ⟨hj,hc⟩ := mem_filter.mp hj
    obtain ⟨hn,hb⟩ := mem_idealBall.mp hj
    exact mem_filter.mpr ⟨mem_idealBall.mpr ⟨hn,hb.trans (Nat.floor_mono hxy)⟩,hc⟩
  let ρ := dedekindZeta_residue K
  let P := idealProduct K z
  have he : ((screenedWindow K z x w).card:ℝ)-ρ*P*(x*w) =
      (((screenedBall K z (x*(1+w))).card:ℝ)-ρ*(x*(1+w))*P) -
      (((screenedBall K z x).card:ℝ)-ρ*x*P) := by
    rw [screenedWindow,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
    ring
  change |((screenedWindow K z x w).card:ℝ)-ρ*P*(x*w)| ≤ 3*w^2*x/t
  rw [he]
  apply (abs_sub _ _).trans
  apply (add_le_add (herr _ hxy) (herr _ le_rfl)).trans
  rw [←add_div]
  calc
    _ ≤ 3*x/t^(2*D+1) := div_le_div_of_nonneg_right
      (by nlinarith only [mul_le_mul_of_nonneg_left hw' hx.le]) (by positivity)
    _ = _ := by
      unfold w
      rw [tight_power ht0,Real.rpow_neg ht0.le]
      ring

private theorem tight_ratio {a t d ρ P l c A u : ℝ} (ha : 0 < a) (ht : 1 ≤ t)
    (hd : 1 ≤ d) (hρ : 0 < ρ) (hP : 0 < P) (hc : 0 < c)
    (hA : 0 < A) (hL : a*t ≤ l) (hm : c ≤ P*t)
    (he : |u - 1/(d*ρ*P*l)| ≤ A/(d*P*t^2)) :
    u*d ≤ 1/(ρ*c*a) + A/c := by
  have hd0 := zero_lt_one.trans_le hd
  have ht0 := zero_lt_one.trans_le ht
  have h₁ : 1/(d*ρ*P*l) ≤ 1/(d*ρ*c*a) := by
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    calc
      _ ≤ d*ρ*(P*t)*a := by gcongr
      _ = d*ρ*P*(a*t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)
  have h₂ : A/(d*P*t^2) ≤ A/(d*c) := by
    apply div_le_div_of_nonneg_left hA.le (by positivity)
    rw [mul_assoc d]
    exact mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left
      (by nlinarith only [ht]) hP.le)) hd0.le
  calc
    _ ≤ (1/(d*ρ*c*a)+A/(d*c))*d := mul_le_mul_of_nonneg_right
      (by linarith only [h₁,h₂,(abs_le.mp he).2]) hd0.le
    _ = _ := by field_simp

theorem tight_window_counts (K : Type) [Field K] [NumberField K] (a : ℝ) (ha : 0 < a)
    (D : ℝ) (hD : 1 < D) :
    ∃ κ₀ C₀ L : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ 0 < L ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, (H:ℝ)^a ≤ X → ∀ d : ℝ, 1 ≤ d →
        let z := cutoff κ C H
        let w := (Real.log H)^(-D)
        ∀ S : Finset (Ideal (𝓞 K)), (primeWindow K X w).filter (fun J => J.absNorm.Prime) ⊆ S →
        S ⊆ primeWindow K X w →
        let G := screenedWindow K z (X*d) w
        |(S.card:ℝ) - X*w/Real.log X| ≤ L*w^2*X/Real.log H ∧
        |(G.card:ℝ) - dedekindZeta_residue K*idealProduct K z*(X*d*w)| ≤
          L*w^2*(X*d)/Real.log H ∧ (S.card:ℝ)/(G.card:ℝ)*d ≤ L ∧ 0 < G.card := by
  obtain ⟨B,hB,hp⟩ := prime_between_window_bound K (2*D) (by linarith)
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp hp
  obtain ⟨κ₁,C₁,hκ₁,hC₁,hs⟩ := ideal_ball_log_saving K a ha (2*D+1) (by linarith)
  obtain ⟨κ₂,C₂,A,hκ₂,hC₂,hA,hr⟩ := prime_screened_between K ha hD
  obtain ⟨c,hc,hm⟩ := cutoff_idealProduct_lower K
  let ρ := dedekindZeta_residue K
  let L₁ := B/a^(2*D+1)+1/a^2
  let L₂ := 1/(ρ*c*a) + A/c
  let L := max 3 (max L₁ L₂)
  have h₁ : L₁ ≤ L := (le_max_left ..).trans (le_max_right ..)
  have h₂ : L₂ ≤ L := (le_max_right ..).trans (le_max_right ..)
  have h₃ : 3 ≤ L := le_max_left ..
  have hL : 0 < L := by linarith
  refine ⟨min κ₁ κ₂,max C₁ C₂,L,lt_min hκ₁ hκ₂,hC₁.trans_le (le_max_left ..),hL,
    fun κ C hκ hk hC => ?_⟩
  obtain ⟨hk₁,hk₂⟩ := le_min_iff.mp hk
  obtain ⟨hc₁,hc₂⟩ := max_le_iff.mp hC
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hs κ C hκ hk₁ hc₁,hr κ C hκ hk₂ hc₂,hm κ C hκ (hC₁.trans_le hc₁),
    hl.eventually_ge_atTop 1,ht.eventually_ge_atTop X₀,eventually_gt_atTop (0:ℕ)]
    with H hG hR hM hlog hX hH
  intro X hx d hd z w S hlo hhi G
  have ht1 : 1 ≤ Real.log H := hlog
  have ht0 := zero_lt_one.trans_le ht1
  have hw : 0 < w := Real.rpow_pos_of_pos ht0 _
  have hw' : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
  have hH0 : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  have hpow := Real.rpow_pos_of_pos hH0 a
  have hx0 := hpow.trans_le hx
  have hxlog := Real.log_le_log hpow hx
  rw [Real.log_rpow hH0] at hxlog
  have hd0 := zero_lt_one.trans_le hd
  have hx' := hx.trans (le_mul_of_one_le_right hx0.le hd)
  refine ⟨?_,?_,?_,(hR X hx d hd S hlo hhi).1⟩
  · apply (hX₀ X (le_trans hX hx) w hw.le hw' S hlo hhi).trans
    apply (tight_prime_error ha ht1 hx0 hxlog hD hB).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ (sq_nonneg w)) hx0.le) ht0.le
  · apply (tight_screened_error K (z:=z) ht1 (mul_pos hx0 hd0) hD
      (fun y hy => hG y (hx'.trans hy))).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₃ (sq_nonneg w)) (by positivity)) ht0.le
  · exact (tight_ratio ha ht1 hd (dedekindZeta_residue_pos K) (idealProduct_pos K z) hc hA
      hxlog hM (hR X hx d hd S hlo hhi).2.2).trans h₂

end MaynardQuantitativeBrun

namespace MaynardMixedModes

open NumberField CMGold MaynardClassOrbit MaynardQuantitativeBrun MaynardTruncated
open MaynardComplexSift MaynardPureNorm Filter Finset
open scoped Classical nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {I V : (Ideal (𝓞 K))⁰}
    {f : Ideal (𝓞 K) → 𝓞 K} {d : Ideal (𝓞 K)} {X w : ℝ}

def rawWindow (I : (Ideal (𝓞 K))⁰) (f : Ideal (𝓞 K) → 𝓞 K) (F : Arch K → ℂ)
    (X w : ℝ) : ℂ :=
  ∑ Q ∈ classWindow I X (X*(1+w)), orbitSum F (f Q)

theorem classWindow_mem_iff_mul {I V : (Ideal (𝓞 K))⁰} {P : Ideal (𝓞 K)}
    (hx : 0 ≤ X) (hw : 0 ≤ w) (hP : P ≠ 0)
    (hl : X < P.absNorm) (hr : (P.absNorm:ℝ) ≤ X*(1+w)) :
    P ∈ classWindow (I*V) X (X*(1+w)) ↔ idealClass (P*V.val) = (ClassGroup.mk0 I)⁻¹ := by
  rw [idealClass_mul_iff I V hP,mem_classWindow hx (by positivity)]
  exact ⟨fun h => h.1,fun h => ⟨h,hl,hr⟩⟩

theorem relative_prime_eq (I V : (Ideal (𝓞 K))⁰) (f : Ideal (𝓞 K) → 𝓞 K)
    (d : Ideal (𝓞 K)) (r : ↥I.val) (F : Arch K → ℂ)
    (hx : 0 ≤ X) (hw : 0 ≤ w) :
    (∑ P ∈ primeWindow K X w with P.absNorm.Prime, relativeWeight I f d r F (P*V.val)) =
      ∑ P ∈ classWindow (I*V) X (X*(1+w)) with P.absNorm.Prime,
        relativeResidue I d r F (f (P*V.val)) := by
  let S := (primeWindow K X w).filter (fun P => P.absNorm.Prime)
  have he : S.filter (fun P => idealClass (P*V.val) = (ClassGroup.mk0 I)⁻¹) =
      (classWindow (I*V) X (X*(1+w))).filter (fun P => P.absNorm.Prime) := by
    ext P
    simp only [S,mem_filter,mem_primeWindow K hx hw]
    constructor
    · rintro ⟨⟨⟨hp,hl,hr⟩,hn⟩,hc⟩
      exact ⟨(classWindow_mem_iff_mul hx hw hp.ne_zero hl hr).mpr hc,hn⟩
    rintro ⟨hm,hn⟩
    obtain ⟨_,hl,hr⟩ := (mem_classWindow hx (by positivity : 0 ≤ X*(1+w))).mp hm
    have hp : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (Ideal.irreducible_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr hn))
    exact ⟨⟨⟨hp,hl,hr⟩,hn⟩,(classWindow_mem_iff_mul hx hw hp.ne_zero hl hr).mp hm⟩
  rw [← he,sum_filter (s:=S)]
  rfl

theorem relative_screened_eq (I : (Ideal (𝓞 K))⁰) (f : Ideal (𝓞 K) → 𝓞 K)
    (d : Ideal (𝓞 K)) (r : ↥I.val) (F : Arch K → ℂ) (z : ℕ)
    (hx : 0 ≤ X) (hw : 0 ≤ w) :
    (∑ Q ∈ screenedWindow K z X w, relativeWeight I f d r F Q) =
      ∑ Q ∈ classWindow I X (X*(1+w)), (roughWeight z Q:ℂ)*relativeResidue I d r F (f Q) := by
  have he : (screenedWindow K z X w).filter (fun Q => idealClass Q = (ClassGroup.mk0 I)⁻¹) =
      (classWindow I X (X*(1+w))).filter (fun Q => (primorial z).Coprime Q.absNorm) := by
    ext Q
    simp only [mem_filter,mem_screenedWindow K hx hw,mem_classWindow hx (by positivity : 0 ≤ X*(1+w))]
    constructor
    · rintro ⟨⟨_,hp,hl,hr⟩,hc⟩
      exact ⟨⟨hc,hl,hr⟩,hp⟩
    rintro ⟨⟨hc,hl,hr⟩,hp⟩
    have hn : Q ≠ 0 := fun h => (hx.trans_lt hl).ne' (by simp [h])
    exact ⟨⟨hn,hp,hl,hr⟩,hc⟩
  rw [rough_sum_eq_filter,← he,sum_filter]
  rfl

theorem relative_extra_primes (K : Type) [Field K] [NumberField K]
    (a : ℝ) (ha : 0 < a) (D B : ℝ) (hD : 0 < D) (hB : 0 ≤ B) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, (H:ℝ)^a ≤ X →
      ∀ {d : Ideal (𝓞 K)}, d ≠ 0 → (d.absNorm:ℝ) ≤ (Real.log H)^B →
      ∀ {I V : (Ideal (𝓞 K))⁰} {f : Ideal (𝓞 K) → 𝓞 K}, HasGenerators I f →
      ∀ r : ↥I.val, IsCoprime (quotientIdeal I r) d →
      ∀ F : Arch K → ℂ, ShellWeight F ((Real.log H)^B) → (∀ x, ‖F x‖ ≤ 1) →
      let w : ℝ := (Real.log H)^(-D)
      ∀ S : Finset (Ideal (𝓞 K)),
      (primeWindow K X w).filter (fun P => P.absNorm.Prime) ⊆ S → S ⊆ primeWindow K X w →
      ‖(∑ P ∈ S, relativeWeight I f d r F (P*V.val)) -
        ∑ P ∈ primeWindow K X w with P.absNorm.Prime, relativeWeight I f d r F (P*V.val)‖ ≤
          w^2*X := by
  let n := (Module.finrank ℚ K:ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := (isLittleO_log_rpow_rpow_atTop (2*D+1) (half_pos ha)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [relative_weight_bound K B hB,polylog_range ha,
    ht.eventually_le_const (show 0 < 1/(2*n) by positivity),hlog.eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℕ)] with H hv hp hH hl hh
  intro X hx d hd hnorm I V f hf r hr F hF hb w S h₁ h₂
  have hx0 := zero_lt_one.trans (hp X hx).1
  change 1 ≤ Real.log H at hl
  have hl0 := zero_lt_one.trans_le hl
  obtain ⟨hw,hw'⟩ := narrow_width D hD hl
  let T := S \ (primeWindow K X w).filter (fun P => P.absNorm.Prime)
  let N := ⌊X*(1+w)⌋₊
  have hsub (P : Ideal (𝓞 K)) (hP : P ∈ T) :
      Prime P ∧ (P.absNorm:ℝ) ≤ X*(1+w) ∧ ¬P.absNorm.Prime := by
    obtain ⟨hm,hs⟩ := Finset.mem_sdiff.mp hP
    obtain ⟨hpr,_,hu⟩ := (mem_primeWindow K hx0.le hw.le P).mp (h₂ hm)
    exact ⟨hpr,hu,fun he => hs (mem_filter.mpr ⟨h₂ hm,he⟩)⟩
  have hc : T.card ≤ Module.finrank ℚ K * N.sqrt := by
    apply nonlinear_prime_ideals_card_le K
    intro P hP
    obtain ⟨hpr,hu,hnot⟩ := hsub P hP
    exact ⟨hpr.ne_zero,Ideal.isPrime_of_prime hpr,Nat.le_floor hu,hnot⟩
  have hs : (N.sqrt:ℝ) ≤ 2*Real.sqrt X := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hx0.le]
    have hsq : (N.sqrt:ℝ)^2 ≤ N := by exact_mod_cast (Nat.le_sqrt'.mp (le_refl N.sqrt))
    apply (hsq.trans (Nat.floor_le (by positivity : 0 ≤ X*(1+w)))).trans
    dsimp only [w]
    nlinarith only [hw',hx0]
  have hsmall : 2*n*(Real.log H)^(2*D+1) ≤ Real.sqrt X := by
    change (Real.log H)^(2*D+1)/(H:ℝ)^(a/2) ≤ 1/(2*n) at hH
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at hH
    have he : (H:ℝ)^(a/2) = Real.sqrt ((H:ℝ)^a) := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul (Nat.cast_nonneg _),show a*(1/2)=a/2 by ring]
    exact hH.trans (he.trans_le (Real.sqrt_le_sqrt hx))
  rw [←sum_sdiff_eq_sub h₁]
  have hcount : (T.card:ℝ) ≤ n*(2*Real.sqrt X) :=
    (show (T.card:ℝ) ≤ n*(N.sqrt:ℝ) by unfold n;exact_mod_cast hc).trans
      (mul_le_mul_of_nonneg_left hs hn.le)
  apply (norm_sum_le_of_le T (fun P hP => hv hd hnorm hf r hr F hF hb _
    (mul_ne_zero (hsub P hP).1.ne_zero (nonZeroDivisors.coe_ne_zero V)))).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hcount hl0.le).trans
  rw [show w^2 = ((Real.log H)^(2*D))⁻¹ by
      unfold w;rw [Real.rpow_neg hl0.le,inv_pow,mul_comm (2:ℝ),Real.rpow_mul hl0.le,Real.rpow_two],
    inv_mul_eq_div,le_div_iff₀ (by positivity)]
  rw [Real.rpow_add_one hl0.ne'] at hsmall
  exact (le_of_eq (by ring :
    n*(2*Real.sqrt X)*Real.log H*(Real.log H)^(2*D) =
      2*n*((Real.log H)^(2*D)*Real.log H)*Real.sqrt X)).trans
      ((mul_le_mul_of_nonneg_right hsmall (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hx0.le))

end
end MaynardMixedModes

namespace MaynardMixedModes

open NumberField CMGold MaynardClassOrbit MaynardQuantitativeBrun MaynardTruncated
open MaynardComplexSift MaynardPureNorm Filter Finset
open scoped Classical nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {I V : (Ideal (𝓞 K))⁰}
    {f : Ideal (𝓞 K) → 𝓞 K} {d : Ideal (𝓞 K)} {X Y w : ℝ}

def relativeMean (I : (Ideal (𝓞 K))⁰) (f : Ideal (𝓞 K) → 𝓞 K) (d : Ideal (𝓞 K))
    (F : Arch K → ℂ) (Y w : ℝ) : ℂ :=
  primeFactor d * rawWindow I f F Y w / ((Y*w : ℝ):ℂ)

theorem norm_primeFactor (hd : d ≠ 0) :
    ‖primeFactor d‖ ≤ (dedekindZeta_residue K)⁻¹ := by
  let : Finite (𝓞 K ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  have hρ := dedekindZeta_residue_pos K
  have hu : 1 ≤ (Nat.card (𝓞 K ⧸ d)ˣ:ℝ) := by exact_mod_cast (show
    1 ≤ Nat.card (𝓞 K ⧸ d)ˣ from Nat.card_pos)
  rw [primeFactor,norm_div,Complex.norm_natCast,Complex.norm_of_nonneg (inv_pos.mpr hρ).le]
  exact div_le_self (by positivity) hu

theorem relative_mean_bound (K : Type) [Field K] [NumberField K]
    (a : ℝ) (ha : 0 < a) (D B : ℝ) (hD : 0 < D) (hB : 0 ≤ B) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ H : ℕ in atTop, ∀ Y : ℝ, (H:ℝ)^a ≤ Y →
      ∀ {d : Ideal (𝓞 K)}, d ≠ 0 →
      ∀ {I : (Ideal (𝓞 K))⁰} {f : Ideal (𝓞 K) → 𝓞 K}, HasGenerators I f →
      ∀ F : Arch K → ℂ, ShellWeight F ((Real.log H)^B) → (∀ x, ‖F x‖ ≤ 1) →
      ‖relativeMean I f d F Y ((Real.log H)^(-D))‖ ≤ R*Real.log H := by
  obtain ⟨C,hC,hc⟩ := narrow_card K a ha D hD
  have hρ := dedekindZeta_residue_pos K
  refine ⟨(dedekindZeta_residue K)⁻¹*C,by positivity,?_⟩
  filter_upwards [hc,orbit_natural_bound K B hB,polylog_range ha,eventually_gt_atTop (1:ℕ)]
    with H hcard hb hp hH
  intro Y hy d hd I f hf F hF hFu
  let w : ℝ := (Real.log H)^(-D)
  have hy0 := zero_lt_one.trans (hp Y hy).1
  have hl := Real.log_pos (show 1 < (H:ℝ) by exact_mod_cast hH)
  have hw : 0 < w := by unfold w;positivity
  let S := classWindow I Y (Y*(1+w))
  have hraw : ‖rawWindow I f F Y w‖ ≤ C*w*Y*Real.log H := by
    unfold rawWindow
    have hsum (Q : Ideal (𝓞 K)) (hQ : Q ∈ S) : ‖orbitSum F (f Q)‖ ≤ Real.log H :=
      (hb hd 1 hF hFu (hf.on_ball (Finset.mem_sdiff.mp hQ).1).1).1
    apply (norm_sum_le_of_le S hsum).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcard Y hy I) hl.le
  change ‖relativeMean I f d F Y w‖ ≤ _
  rw [relativeMean,norm_div,norm_mul,Complex.norm_of_nonneg (by positivity : 0 ≤ Y*w),
    div_le_iff₀ (by positivity)]
  exact (mul_le_mul (norm_primeFactor hd) hraw (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem prime_main_identity (I : (Ideal (𝓞 K))⁰) (f : Ideal (𝓞 K) → 𝓞 K) (d : Ideal (𝓞 K))
    (F : Arch K → ℂ) {m : ℝ} (hm : 0 < m) (hx : 1 < X) (hw : 0 < w) :
    ((X*w/Real.log X:ℝ):ℂ) * relativeMean I f d F (X*m) w =
      primeFactor d / (Real.log X:ℂ) * ((m:ℂ)⁻¹ * rawWindow I f F (X*m) w) := by
  have hx' := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne'
  have hw' := Complex.ofReal_ne_zero.mpr hw.ne'
  have hm' := Complex.ofReal_ne_zero.mpr hm.ne'
  have hl' := Complex.ofReal_ne_zero.mpr (Real.log_pos hx).ne'
  rw [relativeMean]
  push_cast
  field_simp

theorem rough_main_identity (I : (Ideal (𝓞 K))⁰) (f : Ideal (𝓞 K) → 𝓞 K) (hd : d ≠ 0)
    (F : Arch K → ℂ) (z : ℕ) (hy : 0 < Y) (hw : 0 < w) :
    ((dedekindZeta_residue K * idealProduct K z * (Y*w):ℝ):ℂ) * relativeMean I f d F Y w =
      (idealProduct K z:ℂ)/(Nat.card (𝓞 K ⧸ d)ˣ:ℂ) * rawWindow I f F Y w := by
  let : Finite (𝓞 K ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  have hu : (Nat.card (𝓞 K ⧸ d)ˣ:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α:=(𝓞 K ⧸ d)ˣ)).ne'
  have hy' := Complex.ofReal_ne_zero.mpr hy.ne'
  have hw' := Complex.ofReal_ne_zero.mpr hw.ne'
  have hρ := Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)
  rw [relativeMean,primeFactor]
  push_cast
  field_simp

theorem raw_narrow_comparison (K : Type) [Field K] [NumberField K]
    (a : ℝ) (ha : 0 < a) (D B : ℝ) (hD : 0 < D) (hB : 0 ≤ B) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, (H:ℝ)^a ≤ X →
      ∀ m : ℝ, 1 ≤ m → ∀ {J I : (Ideal (𝓞 K))⁰} {g f : Ideal (𝓞 K) → 𝓞 K},
      HasGenerators J g → HasGenerators I f →
      ∀ F : Arch K → ℂ, ShellWeight F ((Real.log H)^B) →
      let w : ℝ := (Real.log H)^(-D)
      ‖rawWindow J g F X w - (m:ℂ)⁻¹ * rawWindow I f F (X*m) w‖ ≤ w^2*X := by
  filter_upwards [orbit_window_comparison K a ha (2*D) B (by positivity) hB,polylog_range ha,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1]
    with H h hp hl
  intro X hx m hm J I g f hg hf F hF w
  have hx0 := zero_lt_one.trans (hp X hx).1
  change 1 ≤ Real.log H at hl
  have h0 := zero_lt_one.trans_le hl
  obtain ⟨hw,hw'⟩ := narrow_width D hD hl
  have he := h X (X*(1+w)) hx (le_mul_of_one_le_right hx0.le
    (le_add_of_nonneg_right hw.le)) (by unfold w;nlinarith only [hx0,hw']) m hm hg hf F hF
  rw [mul_right_comm X (1+w) m] at he
  apply he.trans_eq
  unfold w
  rw [Real.rpow_neg h0.le,inv_pow,←Real.rpow_mul_natCast h0.le,Nat.cast_ofNat,mul_comm D 2,div_eq_inv_mul]

end
end MaynardMixedModes

namespace MaynardMixedModes

open NumberField CMGold MaynardClassOrbit MaynardQuantitativeBrun MaynardTruncated
open MaynardComplexSift MaynardPureNorm Filter Finset
open scoped Classical nonZeroDivisors
noncomputable section

theorem relative_prime_common (K : Type) [Field K] [NumberField K]
    (a : ℝ) (ha : 0 < a) (D B : ℝ) (hD : 0 < D) (hB : 0 ≤ B) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, (H:ℝ)^a ≤ X →
      ∀ {d : Ideal (𝓞 K)}, d ≠ 0 → (d.absNorm:ℝ) ≤ (Real.log H)^B →
      ∀ {I V : (Ideal (𝓞 K))⁰}, IsCoprime V.val d →
      ∀ {f : Ideal (𝓞 K) → 𝓞 K}, HasGenerators I f →
      ∀ r : ↥I.val, IsCoprime (quotientIdeal I r) d →
      ∀ F : Arch K → ℂ, ShellWeight F ((Real.log H)^B) → (∀ x, ‖F x‖ ≤ 1) →
      let w : ℝ := (Real.log H)^(-D)
      ∀ S : Finset (Ideal (𝓞 K)),
        (primeWindow K X w).filter (fun P => P.absNorm.Prime) ⊆ S → S ⊆ primeWindow K X w →
        ‖(∑ P ∈ S, relativeWeight I f d r F (P*V.val)) -
          ((X*w/Real.log X:ℝ):ℂ) * relativeMean I f d F (X*V.val.absNorm) w‖ ≤ 3*w^2*X := by
  let ρ := dedekindZeta_residue K
  have ht := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [relative_prime_orbit_narrow K a ha D B hD hB,
    relative_extra_primes K a ha D B hD hB,raw_narrow_comparison K a ha D B hD hB,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop ρ⁻¹,polylog_range ha,
    hl.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)]
    with H hp he hcmp hlog hpoly hH hh
  intro X hx d hd hn I V hV f hf r hr F hF hb w S hlo hhi
  have hx1 := (hpoly X hx).1
  have hx0 := zero_lt_one.trans hx1
  have hX : ρ⁻¹ ≤ Real.log X :=
    hlog.trans (Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) hx)
  let m := (V.val.absNorm:ℝ)
  have hm : 1 ≤ m := Nat.one_le_cast.mpr (Ideal.absNorm_pos_of_nonZeroDivisors V)
  have hm0 := zero_lt_one.trans_le hm
  obtain ⟨hw,hw'⟩ := narrow_width D hD (by exact hH : 1 ≤ Real.log H)
  let A := primeFactor d/(Real.log X:ℂ)
  have hA : ‖A‖ ≤ 1 := by
    unfold A
    rw [norm_div,Complex.norm_of_nonneg (Real.log_pos hx1).le]
    exact (div_le_one (Real.log_pos hx1)).mpr ((norm_primeFactor hd).trans hX)
  let g (P : Ideal (𝓞 K)) := f (P * V.val)
  have hg : HasGenerators (I*V) g := hf.mul V
  have h₁ := he X hx hd hn (V:=V) hf r hr F hF hb S hlo hhi
  rw [relative_prime_eq I V f d r F hx0.le hw.le] at h₁
  have h₂ := hp X hx d hd hn hV hg r hr F hF hb
  have h₃ := hcmp X hx m hm hg hf F hF
  rw [prime_main_identity I f d F hm0 hx1 hw]
  have h₄ : ‖A * rawWindow (I*V) g F X w - A*((m:ℂ)⁻¹ * rawWindow I f F (X*m) w)‖ ≤ w^2*X := by
    rw [←mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hA).trans h₃
  apply (norm_sub_le_norm_sub_add_norm_sub _ (A*rawWindow (I*V) g F X w) _).trans
  have h₅ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)
  exact (add_le_add h₅ h₄).trans_eq (by ring)

theorem relative_rough_common (K : Type) [Field K] [NumberField K]
    (a : ℝ) (ha : 0 < a) (D B : ℝ) (hD : 0 < D) (hB : 0 ≤ B) :
    ∃ κ₀ C₀ : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ᶠ H : ℕ in atTop, ∀ Y : ℝ, (H:ℝ)^a ≤ Y →
      ∀ {d : Ideal (𝓞 K)}, d ≠ 0 → (d.absNorm:ℝ) ≤ (Real.log H)^B →
      ∀ {I : (Ideal (𝓞 K))⁰} {f : Ideal (𝓞 K) → 𝓞 K}, HasGenerators I f →
      ∀ r : ↥I.val, IsCoprime (quotientIdeal I r) d →
      ∀ F : Arch K → ℂ, ShellWeight F ((Real.log H)^B) →
        let z := cutoff κ C H
        let w : ℝ := (Real.log H)^(-D)
        ‖(∑ Q ∈ screenedWindow K z Y w, relativeWeight I f d r F Q) -
          ((dedekindZeta_residue K * idealProduct K z * (Y*w):ℝ):ℂ) * relativeMean I f d F Y w‖ ≤
          w^2*Y := by
  obtain ⟨κ₀,C₀,hκ₀,hC₀,h⟩ := relative_rough_orbit_narrow K a ha D B hD hB
  refine ⟨κ₀,C₀,hκ₀,hC₀,fun κ C hκ hk hC => ?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h κ C hκ hk hC,polylog_range ha,hl.eventually_ge_atTop 1] with H hh hp hH
  intro Y hy d hd hn I f hf r hr F hF z w
  have hy0 := zero_lt_one.trans (hp Y hy).1
  have hw : 0 < w := (narrow_width D hD (by exact hH : 1 ≤ Real.log H)).1
  rw [relative_screened_eq I f d r F z hy0.le hw.le,rough_main_identity I f hd F z hy0 hw]
  have hf' : HasGenerators (I*1) f := by rwa [mul_one]
  have he := hh Y hy hd hn (V:=1) isCoprime_one_left hf' r hr F hF
  simpa only [mul_one,rawWindow] using he

end
end MaynardMixedModes

namespace MaynardMixedModes

open NumberField CMGold MaynardClassOrbit MaynardQuantitativeBrun MaynardTruncated
open MaynardBilinear Filter Finset
open scoped Classical nonZeroDivisors

private theorem replace_count {P M : ℂ} {n v C L R w X ℓ : ℝ}
    (hX : 0 < X) (hL : 0 < L) (hℓ : 0 < ℓ)
    (hP : ‖P - (v:ℂ)*M‖ ≤ C*w^2*X)
    (hM : ‖M‖ ≤ R*ℓ) (he : |n-v| ≤ L*w^2*X/ℓ) :
    ‖P-(n:ℂ)*M‖ ≤ (C+L*R)*w^2*X := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((v:ℂ)*M) _).trans
  rw [←sub_mul,norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  apply (add_le_add hP (mul_le_mul he hM (norm_nonneg _) (by positivity))).trans_eq
  field_simp

private theorem cancel_mean {P Q M : ℂ} {n m d X w A B L : ℝ}
    (hn : 0 ≤ n) (hm : 0 < m) (hX : 0 < X) (hB : 0 < B)
    (hP : ‖P-(n:ℂ)*M‖ ≤ A*w^2*X)
    (hQ : ‖Q-(m:ℂ)*M‖ ≤ B*w^2*(X*d)) (hr : n/m*d ≤ L) :
    ‖P - (n/m) • Q‖ ≤ (A+B*L)*w^2*X := by
  have he : P - (n/m) • Q = (P-(n:ℂ)*M) - (n/m) • (Q-(m:ℂ)*M) := by
    simp only [Complex.real_smul]
    rw [mul_sub,←mul_assoc ((n/m:ℝ):ℂ) (m:ℂ) M,
      ←Complex.ofReal_mul,div_mul_cancel₀ _ hm.ne']
    abel
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_smul_of_nonneg (div_nonneg hn hm.le),add_mul A,add_mul]
  apply add_le_add hP
  apply (mul_le_mul_of_nonneg_left hQ (div_nonneg hn hm.le)).trans
  calc
    _ = B*w^2*X*(n/m*d) := by ring
    _ ≤ B*w^2*X*L := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by ring

/-- 完整内部块中的筛后均值由同一个按类单位轨道主项消去。 -/
theorem relative_prime_contrast (K : Type) [Field K] [NumberField K]
    (a : ℝ) (ha : 0 < a) (D B : ℝ) (hD : 1 < D) (hB : 0 ≤ B) :
    ∃ κ₀ C₀ R : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ 0 < R ∧
      ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, (H:ℝ)^a ≤ X →
      ∀ {d : Ideal (𝓞 K)}, d ≠ 0 → (d.absNorm:ℝ) ≤ (Real.log H)^B →
      ∀ {I V : (Ideal (𝓞 K))⁰}, IsCoprime V.val d →
      ∀ {f : Ideal (𝓞 K) → 𝓞 K}, HasGenerators I f →
      ∀ r : ↥I.val, IsCoprime (quotientIdeal I r) d →
      ∀ F : Arch K → ℂ, ShellWeight F ((Real.log H)^B) → (∀ x, ‖F x‖ ≤ 1) →
      let z := cutoff κ C H
      let w := (Real.log H)^(-D)
      ∀ S : Finset (Ideal (𝓞 K)), (primeWindow K X w).filter (fun P => P.absNorm.Prime) ⊆ S →
      S ⊆ primeWindow K X w →
        ‖primeContrast S (screenedWindow K z (X*V.val.absNorm) w) V.val
          (relativeWeight I f d r F)‖ ≤ R*w^2*X := by
  have hD0 := zero_lt_one.trans hD
  obtain ⟨κ₁,C₁,L,hκ₁,hC₁,hL,hcount⟩ := tight_window_counts K a ha D hD
  obtain ⟨κ₂,C₂,hκ₂,hC₂,hrough⟩ := relative_rough_common K a ha D B hD0 hB
  obtain ⟨R,hR,hmean⟩ := relative_mean_bound K a ha D B hD0 hB
  have hprime := relative_prime_common K a ha D B hD0 hB
  refine ⟨min κ₁ κ₂,max C₁ C₂,(3+L*R)+(1+L*R)*L,lt_min hκ₁ hκ₂,
    hC₁.trans_le (le_max_left ..),by positivity,fun κ C hκ hk hC => ?_⟩
  obtain ⟨hk₁,hk₂⟩ := le_min_iff.mp hk
  obtain ⟨hc₁,hc₂⟩ := max_le_iff.mp hC
  filter_upwards [hcount κ C hκ hk₁ hc₁,hrough κ C hκ hk₂ hc₂,hmean,hprime,
    polylog_range ha,eventually_gt_atTop (1:ℕ)] with H h₁ h₂ h₃ h₄ hpoly hH
  intro X hx d hd hn I V hv f hf r hr F hF hb z w S hlo hhi
  let m := (V.val.absNorm:ℝ)
  have hm : 1 ≤ m := Nat.one_le_cast.mpr (Ideal.absNorm_pos_of_nonZeroDivisors V)
  have hX := zero_lt_one.trans (hpoly X hx).1
  have hY := mul_pos hX (zero_lt_one.trans_le hm)
  have hy := hx.trans (le_mul_of_one_le_right hX.le hm)
  have hl := Real.log_pos (show 1 < (H:ℝ) by exact_mod_cast hH)
  obtain ⟨hSp,hGr,hSG,hGp⟩ := h₁ X hx m hm S hlo hhi
  have hM := h₃ (X*m) hy hd hf F hF hb
  have hP := h₄ X hx hd hn hv hf r hr F hF hb S hlo hhi
  have hQ := h₂ (X*m) hy hd hn hf r hr F hF
  have h₅ := replace_count hX hL hl hP hM hSp
  have h₆ := replace_count (C:=1) hY hL hl (by rw [one_mul];exact hQ) hM hGr
  rw [primeContrast]
  exact cancel_mean (Nat.cast_nonneg _) (Nat.cast_pos.mpr hGp) hX (by positivity) h₅ h₆ hSG

end MaynardMixedModes

namespace MaynardMixedModes

open NumberField Finset Filter CMGold MaynardBilinear MaynardQuantitativeBrun MaynardClassOrbit
open scoped Classical nonZeroDivisors

theorem relative_mesh_contrast (K : Type) [Field K] [NumberField K] (τ : ℝ)
    (hτ : 0 < τ) (D B : ℝ) (hD : 1 < D) (hB : 0 ≤ B) :
    ∃ κ₀ C₀ R : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ 0 < R ∧
      ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ᶠ H : ℕ in atTop,
      let w := (Real.log H)^(-D)
      let z := cutoff κ C H
      ∀ X : ℝ, 0 ≤ X → ∀ T : Finset ℤ, (∀ t ∈ T, meshLeft w t ≤ X) →
      ∀ A : Finset (Ideal (𝓞 K)), PrimeInterval A → (∀ P ∈ A, (H:ℝ)^τ ≤ P.absNorm) →
      ∀ {d : Ideal (𝓞 K)}, d ≠ 0 → (d.absNorm:ℝ) ≤ (Real.log H)^B →
      ∀ {I V : (Ideal (𝓞 K))⁰}, IsCoprime V.val d →
      ∀ {f : Ideal (𝓞 K) → 𝓞 K}, HasGenerators I f → ∀ r : ↥I.val,
      ∀ F : ℤ → Arch K → ℂ, (∀ t ∈ T, ShellWeight (F t) ((Real.log H)^B)) →
      (∀ t ∈ T, ∀ x, ‖F t x‖ ≤ 1) →
        (∑ t ∈ T, ‖primeContrast (blockPrimes A V.val w t)
          (screenedWindow K z (meshLeft w t) w) V.val
          (relativeWeight I f d r (F t))‖) ≤ R*w*X/V.val.absNorm := by
  have ha := half_pos hτ
  obtain ⟨κ₀,C₀,R,hκ₀,hC₀,hR,hfull⟩ := relative_prime_contrast K (τ/2) ha D B hD hB
  obtain ⟨M,hM,hpart⟩ := partial_prime_contrast K (τ/2) ha D hD B hB
  have hlog : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun H : ℕ => (H:ℝ)^(τ/2)) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  refine ⟨κ₀,C₀,2*R+2*M,hκ₀,hC₀,by positivity,fun κ C hκ hκ' hC' => ?_⟩
  filter_upwards [hfull κ C hκ hκ' hC',hpart,nonprimitive_contrast K ha hκ (hC₀.trans_le hC') B,
    hlog.eventually_ge_atTop 1,ht.eventually_ge_atTop 2] with H hu hp hz hl hH
  intro w z X hX T hT A hA hlower d hd hNd I V hc f hf r F hF hF'
  have hw : 0 < w := Real.rpow_pos_of_pos (zero_lt_one.trans_le hl) _
  have hw' : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hl (by linarith only [hD])
  apply mesh_contrast_bound hw hw' hH hX hR.le hM.le T hT hA hlower
    (nonZeroDivisors.coe_ne_zero V) z (fun t => relativeWeight I f d r (F t))
  · intro t ht Y hY S h₁ h₂
    by_cases hr : IsCoprime (quotientIdeal I r) d
    · exact hu Y hY hd hNd hc hf r hr _ (hF t ht) (hF' t ht) S h₁ h₂
    have hy := (Real.rpow_nonneg (Nat.cast_nonneg H) (τ/2)).trans hY
    rw [hz Y hY w hw.le hd hNd hc hf r hr (F t) S h₂,norm_zero]
    positivity
  · intro t ht Y hY S h₂
    by_cases hr : IsCoprime (quotientIdeal I r) d
    · exact hp Y hY hd hNd hf r hr _ (hF t ht) (hF' t ht) V z S h₂
    have hy := (Real.rpow_nonneg (Nat.cast_nonneg H) (τ/2)).trans hY
    rw [hz Y hY w hw.le hd hNd hc hf r hr (F t) S h₂,norm_zero]
    positivity

end MaynardMixedModes
