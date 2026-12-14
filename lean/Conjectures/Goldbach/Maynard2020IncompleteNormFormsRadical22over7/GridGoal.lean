import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.SliceOscillation
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.ModelComparison
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.CenteredEnergy
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.GridEnergy

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.GridGoal (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardBilinear

open Finset NumberField MaynardTruncated MaynardQuantitativeBrun MaynardPreSieve
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n H z Z : ℕ} {a c l u B w τ M : ℝ}
  {S T U : Finset (Ideal (𝓞 K))} {r : Ideal (𝓞 K) → ℕ}

def sliceRepresentation (n H z : ℕ) (a c w τ M : ℝ) (S T U : Finset (Ideal (𝓞 K)))
    (r : Ideal (𝓞 K) → ℕ) (g : Ideal (𝓞 K) → ℝ) : Prop :=
  ∃ (L : Finset (Finset (Ideal (𝓞 K)))) (d l u σ : Finset (Ideal (𝓞 K)) → ℝ)
    (A : Finset (Ideal (𝓞 K)) → Ideal (𝓞 K) → ℝ → Finset (Ideal (𝓞 K))),
    (∑ V ∈ L, 1 / d V) ≤ M ∧
    (∀ V ∈ L, 1 ≤ d V ∧ (H:ℝ)^τ ≤ l V ∧ 0 < u V ∧ |σ V| ≤ 1 ∧
      ∀ (J : Ideal (𝓞 K)) (x : ℝ), 0 < x → Slice (l V) (u V) U J (x/d V) w (A V J x)) ∧
    ∀ J ∈ S, ∀ F ∈ rowSupport K n a c H z J,
      let x := normLeft w F
      meanRow K n H c (normCode w) z (prefixWeight T U r g J) F =
        ∑ V ∈ L, σ V * ((A V J x).card:ℝ)/(screenedWindow K z x w).card

theorem band_representation (ha : 0 < a) (hac : a < c) (hH : 1 ≤ (H:ℝ))
    (hw : 0 < w) (hw' : w ≤ 1) (hS : ∀ J ∈ S, 2 ≤ J.absNorm)
    (hr : ranked (primePool K H u) r) (hl : τ ≤ l)
    (hc : ∀ F ∈ bandColumns K H l u, (primorial z).Coprime F.absNorm) :
    sliceRepresentation n H z a c w τ 1 S (bandColumns K H l u) (primePool K H u) r
      (fun _ => 1) := by
  refine ⟨{∅},fun _ => 1,fun _ => (H:ℝ)^l,fun _ => (H:ℝ)^u,fun _ => 1,
    fun _ J x => bandSlice K H l u r J x w,by simp,?_,?_⟩
  · intro V _
    have h₀ := zero_lt_one.trans_le hH
    refine ⟨le_rfl,Real.rpow_le_rpow_of_exponent_le hH hl,by positivity,by norm_num,?_⟩
    intro J x hx
    rw [div_one]
    exact band_slice hx.le hw.le hr l J
  · intro J hj F hf x
    have hy := (rowSupport_grid ha hac hw hw' (hS J hj) hf).2.1
    have hx : 0 < x := normLeft_pos hw F
    rw [meanRow,fiberMean_eq_window hw hy,
      sum_band_window hx.le hw.le hc r J,sum_singleton,one_mul]
    rfl

theorem crossing_representation (ha : 0 < a) (hac : a < c) (hH : 0 < H)
    (hw : 0 < w) (hw' : w ≤ 1) (hS : ∀ J ∈ S, 2 ≤ J.absNorm)
    (hr : ranked (pool K H ⌊(H:ℝ)^τ⌋₊ u) r)
    (hc : ∀ F ∈ crossed (pool K H ⌊(H:ℝ)^τ⌋₊ u) r B, (primorial z).Coprime F.absNorm)
    (hm : (∑ V ∈ smallSets K H ⌊(H:ℝ)^τ⌋₊ u B, 1/((modulus V).absNorm:ℝ)) ≤ M) :
    let U := pool K H ⌊(H:ℝ)^τ⌋₊ u
    sliceRepresentation n H z a c w τ M S (crossed U r B) U r (parity U) := by
  intro U
  refine ⟨smallSets K H ⌊(H:ℝ)^τ⌋₊ u B,fun V => ((modulus V).absNorm:ℝ),
    fun V => max ((H:ℝ)^τ) (B/(modulus V).absNorm),fun V => cap ((H:ℝ)^u) V,
    fun V => (-1:ℝ)^(V.card+1),fun V J x => firstWindow U r B V J x w,hm,?_,?_⟩
  · intro V hv
    have hsub := mem_powerset.mp (mem_filter.mp hv).1
    have hV := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (modulus_ne_zero hsub))
    refine ⟨by simpa only [Nat.cast_one] using (Nat.cast_le (α:=ℝ)).mpr (show 1 ≤ (modulus V).absNorm from hV),le_max_left ..,lt_cap.mpr ⟨by positivity,?_⟩,by simp,?_⟩
    · intro P hp
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero
        (Ideal.absNorm_eq_zero_iff.not.mpr (prime_of_pool (hsub hp)).ne_zero))
    · intro J x hx
      exact firstWindow_slice hx.le hw.le hr hsub B J
  · intro J hj F hf x
    have hy := (rowSupport_grid ha hac hw hw' (hS J hj) hf).2.1
    have hx : 0 < x := normLeft_pos hw F
    rw [meanRow,fiberMean_eq_window hw hy,sum_crossing_window hr.1 hx.le hw.le hc J,sum_div]

theorem extension_mass (K : Type) [Field K] [NumberField K] (hτ : 0 < τ)
    {v : ℝ} (hv : τ ≤ v) :
    ∃ M : ℝ, 0 < M ∧ ∀ (H : ℕ), 1 < (H:ℝ) → 2 ≤ (H:ℝ)^τ → ∀ u : ℝ,
      (∑ V ∈ smallSets K H ⌊(H:ℝ)^τ⌋₊ u ((H:ℝ)^v), 1/((modulus V).absNorm:ℝ)) ≤ M := by
  obtain ⟨L,hl,h⟩ := reciprocal_mass K
  have h₀ := hτ.trans_le hv
  refine ⟨L*(1+v/τ),by positivity,?_⟩
  intro H hH hlarge u
  let z := ⌊(H:ℝ)^τ⌋₊
  let B := (H:ℝ)^v
  have hi : Set.InjOn modulus (↑(smallSets K H z u B) : Set (Finset (Ideal (𝓞 K)))) :=
    (modulus_injective K H z u).mono (fun _ h => (mem_filter.mp h).1)
  have hh := h H τ v hH hτ hv hlarge (smallModuli K H z u B) (fun D hd => by
    obtain ⟨h₀,hc,hs⟩ := smallModuli_spec hd
    exact ⟨h₀,hs,hc⟩)
  rwa [smallModuli,sum_image hi] at hh

end
end MaynardBilinear

namespace MaynardBilinear

open Finset NumberField Filter CMGold MaynardMaximal MaynardCell MaynardComparison
open MaynardHarman MaynardTruncated MaynardPureNorm
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k θ H Y z : ℕ}
  {a c l u τ ε : ℝ} {F J : Ideal (𝓞 K)} {r : Ideal (𝓞 K) → ℕ}

def columnRange (n k H : ℕ) (ε : ℝ) (T : Finset (Ideal (𝓞 K))) : Prop :=
  ∀ F ∈ T, (H:ℝ)^((k:ℝ)+ε) ≤ F.absNorm ∧ (F.absNorm:ℝ) ≤ (H:ℝ)^((n:ℝ)-2*k-ε)

theorem band_range (K : Type) [Field K] [NumberField K]
    (hH : 1 ≤ (H:ℝ)) (hl : (k:ℝ)+ε ≤ l) (hu : u ≤ (n:ℝ)-2*k-ε) :
    columnRange n k H ε (bandColumns K H l u) := by
  intro F hF
  obtain ⟨h₀,h₁⟩ := mem_filter.mp hF
  exact ⟨(Real.rpow_le_rpow_of_exponent_le hH hl).trans h₁.le,
    ((mem_primePool K H u F).mp h₀).2.2.trans (Real.rpow_le_rpow_of_exponent_le hH hu)⟩

theorem crossing_range_all (hH : 1 ≤ (H:ℝ)) (hε : 0 < ε) (n k z : ℕ)
    (r : Ideal (𝓞 K) → ℕ) :
    columnRange n k H ε (crossed (pool K H z (lowerCut n k ε)) r ((H:ℝ)^((k:ℝ)+2*ε))) := by
  intro F hF
  obtain ⟨_,_,hl,hu⟩ := crossed_in_range hF
  rw [←Real.rpow_add (zero_lt_one.trans_le hH)] at hu
  exact ⟨(Real.rpow_le_rpow_of_exponent_le hH (by linarith : (k:ℝ)+ε ≤ k+2*ε)).trans hl.le,
    hu.trans (Real.rpow_le_rpow_of_exponent_le hH (by unfold lowerCut; linarith))⟩

theorem primePool_prime (P : Ideal (𝓞 K)) (hp : P ∈ primePool K H u) : Prime P := by
  obtain ⟨h₀,hpr,_⟩ := (mem_primePool K H u P).mp hp
  exact Ideal.prime_of_isPrime h₀ hpr

theorem band_rough_both (hdeg : Module.finrank ℚ K = n) (hτ : τ*n ≤ l)
    (hH : 1 ≤ (H:ℝ)) (hr : ranked (primePool K H u) r)
    (hF : F ∈ bandColumns K H l u) (hJ : J ≠ 0)
    (hf : first (primePool K H u) r F ≤ first (primePool K H u) r J) :
    (primorial ⌊(H:ℝ)^τ⌋₊).Coprime J.absNorm := by
  obtain ⟨hfu,hfl⟩ := mem_filter.mp hF
  rw [first_prime _ _ primePool_prime hfu] at hf
  apply rough_coprime_primorial
  intro P hp hd
  have hl : (H:ℝ)^l < P.absNorm := by
    by_contra! hh
    have hlt := hh.trans_lt hfl
    have hP : P ∈ primePool K H u := (mem_primePool K H u P).mpr
      ⟨ne_zero_of_dvd_ne_zero hJ hd,hp,hlt.le.trans ((mem_primePool K H u F).mp hfu).2.2⟩
    exact (hr.2 P hP F hfu (Nat.cast_lt.mp hlt)).not_ge
      (WithTop.coe_le_coe.mp (hf.trans (first_le r hP hd)))
  rw [hdeg]
  have ht : (⌊(H:ℝ)^τ⌋₊:ℝ)^n ≤ (H:ℝ)^l := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity : 0 ≤ (H:ℝ)^τ)) n).trans
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg H)]
    exact Real.rpow_le_rpow_of_exponent_le hH hτ
  exact_mod_cast ht.trans_lt hl

theorem rows_large_eventually (n k : ℕ) (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, (H:ℝ)^((n:ℝ)-2*k-ε) ≤ a*(H:ℝ)^n := by
  have ht := (tendsto_rpow_neg_atTop (show 0 < 2*(k:ℝ)+ε by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_le_const ha,eventually_gt_atTop (0:ℕ)] with H hh hH
  rw [show (n:ℝ)-2*k-ε = -(2*(k:ℝ)+ε)+n by ring,Real.rpow_add (by positivity : 0 < (H:ℝ)),
    Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

theorem actual_rows (K : Type) [Field K] [NumberField K] (hkn : k ≤ n)
    (ha : 0 < a) (hac : a < c) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (τ : ℝ),
      columnRange n k H ε T →
      (∀ J ∈ S, ∀ F ∈ T, first U r F ≤ first U r J → J ≠ 0 →
        (primorial ⌊(H:ℝ)^τ⌋₊).Coprime J.absNorm) →
      let V := relevantRows (window K n a c H) S T U r
      RoughRows H τ (((n-k:ℕ):ℝ)-ε/2) V ∧ (∀ J ∈ V, 2 ≤ J.absNorm) := by
  have ht := (tendsto_rpow_atTop (half_pos hε)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [rows_large_eventually n k ha hε,ht.eventually_ge_atTop c,
    eventually_ge_atTop (1:ℕ)] with H hl hs hH
  intro S T U r τ hT hcop V
  have hlarge (J) (hj : J ∈ V) : 2 ≤ J.absNorm := by
    obtain ⟨_,F,hf,hw,_⟩ := mem_filter.mp hj
    have h := ((mem_window K n ha.le (ha.trans hac).le H _).mp hw).1
    rw [map_mul,Nat.cast_mul] at h
    by_contra! hsmall
    have hle : (J.absNorm:ℝ) ≤ 1 := by exact_mod_cast (by omega : J.absNorm ≤ 1)
    exact h.not_ge ((mul_le_of_le_one_right (Nat.cast_nonneg _) hle).trans ((hT F hf).2.trans hl))
  refine ⟨?_,hlarge⟩
  intro J hj
  obtain ⟨hjs,F,hf,hw,horder⟩ := mem_filter.mp hj
  have h₀ : J ≠ 0 := by
    have := hlarge J hj
    rintro rfl
    simp at this
  exact ⟨h₀,window_row_norm hkn (ha.trans hac) (by exact_mod_cast hH) hs (hT F hf).1 hw,
    hcop J hjs F hf horder h₀⟩

end
end MaynardBilinear

namespace MaynardBilinear

open Finset NumberField Filter MaynardTruncated MaynardQuantitativeBrun MaynardPreSieve
open MaynardMaximal
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k θ H z : ℕ} {a c l u B w τ M R d b D : ℝ}
  {S T U : Finset (Ideal (𝓞 K))} {r : Ideal (𝓞 K) → ℕ} {J F : Ideal (𝓞 K)}

theorem row_covers (ha : 0 < a) (hac : a < c) (hw : 0 < w) (hw' : w ≤ 1)
    (hj : 2 ≤ J.absNorm) (hf : F ∈ rowSupport K n a c H z J) (hd : 1 ≤ d) :
    coversRange (a*(H:ℝ)^n/2/d) (4*c/a) (normLeft w F / d) w J := by
  have hp : 0 < (J.absNorm:ℝ) := Nat.cast_pos.mpr (by omega)
  have hd' := zero_lt_one.trans_le hd
  obtain ⟨hl,_,hu⟩ := rowSupport_grid ha hac hw hw' hj hf
  have he := (le_div_iff₀ hp).mp hu
  constructor
  · rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hd',←div_le_iff₀ hp]
    exact (div_right_comm _ (2:ℝ) _).le.trans hl
  · calc
      _ = (normLeft w F * J.absNorm)*(1+w)/d := by ring
      _ ≤ c*(H:ℝ)^n*2/d := by
        have hx := normLeft_pos hw F
        exact div_le_div_of_nonneg_right
          (mul_le_mul he (by linarith) (by positivity) (by have := ha.trans hac; positivity)) hd'.le
      _ = _ := by field_simp; ring

private theorem scaled_sum {ι : Type*} (V : Finset ι) (f g h q : ι → ℝ) {p : ℝ} (hp : 0 < p)
    (hf : ∀ v ∈ V, |f v| ≤ 1) (hh : ∀ v ∈ V, p * |g v - h v| ≤ q v) :
    p * |(∑ v ∈ V, f v*g v) - ∑ v ∈ V, f v*h v| ≤ ∑ v ∈ V, q v := by
  rw [←sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) hp.le).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro v hv
  rw [←mul_sub,abs_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (hf v hv)) hp.le).trans (hh v hv)

private theorem scale_cost_sum {ι α : Type*} (S : Finset ι) (V : Finset α)
    (f : α → ι → ℝ) (d : α → ℝ) (v : ι → ℝ) {M L t : ℝ}
    (hL : 0 < L) (hd : ∀ y ∈ V, 1 ≤ d y)
    (hm : ∑ y ∈ V, 1/d y ≤ M) (hf : ∀ y ∈ V, ∑ i ∈ S, f y i / v i ≤ L/t^2) :
    ∑ i ∈ S, (∑ y ∈ V, f y i / d y) / v i ≤ L*M/t^2 := by
  simp_rw [sum_div]
  rw [sum_comm]
  calc
    _ ≤ ∑ y ∈ V, (L/t^2)*(1/d y) := by
      apply sum_le_sum
      intro y hy
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hf y hy)
        (one_div_nonneg.mpr (zero_le_one.trans (hd y hy))))
      rw [sum_mul]
      exact le_of_eq (sum_congr rfl fun i _ => by ring)
    _ = (L/t^2)*(∑ y ∈ V, 1/d y) := (mul_sum ..).symm
    _ ≤ L/t^2*M := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 700000 in
theorem represented_variation (K : Type) [Field K] [NumberField K]
    (n : ℕ) (ha : 0 < a) (hac : a < c) (hτ : 0 < τ) (hb : τ ≤ b) (hD : 1 < D) (hM : 0 < M) :
    ∃ κ₀ C₀ A : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ 0 < A ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ᶠ H : ℕ in atTop,
      let z := cutoff κ C H
      let w := (Real.log H)^(-D)
      ∀ (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (g : Ideal (𝓞 K) → ℝ),
      RoughRows H τ b S → (∀ J ∈ S, 2 ≤ J.absNorm) → (∀ P ∈ U, Prime P) →
      sliceRepresentation n H z a c w τ M S T U r g →
      ∃ V : Ideal (𝓞 K) → ℝ, (∀ J ∈ S, 0 ≤ V J) ∧
        (∑ J ∈ S, V J / J.absNorm) ≤ A/(Real.log H)^2 ∧
        (∀ J ∈ S, ∀ F ∈ rowSupport K n a c H z J, ∀ G ∈ rowSupport K n a c H z J,
          idealProduct K z * |meanRow K n H c (normCode w) z (prefixWeight T U r g J) F -
            meanRow K n H c (normCode w) z (prefixWeight T U r g J) G| ≤ V J) := by
  let R := 4*c/a
  have hR : 1 ≤ R := (le_div_iff₀ ha).mpr (by linarith)
  obtain ⟨κ₀,C₀,L,hk,hc,hl,hvariation⟩ := slice_variation K hτ hD hR
  obtain ⟨A,hA,hmass⟩ := cost_mass K hτ hb hR hl
  refine ⟨κ₀,C₀,A*M,hk,hc,by positivity,?_⟩
  intro κ C hκ hκ₀ hC₀
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hvariation κ C hκ hκ₀ hC₀,hmass,hlog.eventually_ge_atTop 1,
    eventually_gt_atTop (1:ℕ)] with H hv hm hh hH
  intro z w S T U r g hs hj hu hrep
  obtain ⟨W,d,l,u,σ,Q,hw,hd,hq⟩ := hrep
  let X := fun V => a*(H:ℝ)^n/2/d V
  let e := fun V => cost (K:=K) H L (X V) R (l V) (u V)
  have hx : 1 < (H:ℝ) := by exact_mod_cast hH
  have ho := Real.log_pos hx
  have hw₀ : 0 < w := by unfold w; positivity
  have hw₁ : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hh (by linarith)
  refine ⟨fun J => ∑ V ∈ W, e V J / d V,?_,?_,?_⟩
  · intro J _
    exact sum_nonneg fun V h => div_nonneg (cost_nonneg hx hl _ _ _ _ J) (zero_le_one.trans (hd V h).1)
  · refine scale_cost_sum S W e d (fun J => (J.absNorm:ℝ)) hA (fun V h => (hd V h).1) hw ?_
    intro V hV
    obtain ⟨h₁,h₂,h₃,_⟩ := hd V hV
    have hpos := zero_lt_one.trans_le h₁
    have hn (J) (hJ : J ∈ S) : J ≠ 1 := by
      rintro rfl
      have := hj _ hJ
      simp at this
    exact hm S hs hn (X V) _ _ (by unfold X; positivity)
      ((Real.rpow_pos_of_pos (zero_lt_one.trans hx) _).trans_le h₂) h₃
  · intro J hJ F hF G hG
    rw [hq J hJ F hF,hq J hJ G hG]
    simp only [mul_div_assoc]
    refine scaled_sum W σ _ _ _ (idealProduct_pos K z) (fun v h => (hd v h).2.2.2.1) ?_
    intro V hV
    obtain ⟨hd',hl',_,_,hq'⟩ := hd V hV
    have hx₁ := normLeft_pos hw₀ F
    have hx₂ := normLeft_pos hw₀ G
    have hp := zero_lt_one.trans_le hd'
    have h := hv (l V) (u V) (X V) (normLeft w F / d V) (normLeft w G / d V)
      (d V) hl' (div_pos hx₁ hp) (div_pos hx₂ hp) hd' J (hs J hJ).1
      (row_covers ha hac hw₀ hw₁ (hj J hJ) hF hd') (row_covers ha hac hw₀ hw₁ (hj J hJ) hG hd')
      U hu _ _ (hq' J _ hx₁) (hq' J _ hx₂)
    rw [div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne'] at h
    exact h

end
end MaynardBilinear

namespace MaynardBilinear

open Finset NumberField Filter CMGold MaynardMaximal MaynardCell MaynardTruncated
open MaynardHarman MaynardStatement MaynardPureNorm MaynardQuantitativeBrun
open MaynardComparison (window)
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k θ M H : ℕ}
  {a c τ ε D W l u : ℝ}

theorem subprimorial {z t : ℕ} (ht : z ≤ t) {d : ℕ} (hc : (primorial t).Coprime d) :
    (primorial z).Coprime d := Nat.Coprime.of_dvd_left (primorial_dvd_primorial ht) hc

theorem small_buffer (hk : 1 ≤ k) (h4 : 3*k < n) (hε : buffer n ε) :
    ε ≤ ((n-k:ℕ):ℝ)-ε/2 ∧ ε*n < (k:ℝ) ∧ ε ≤ (k:ℝ)+2*ε := by
  have hm : (1:ℝ) ≤ ((n-k:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n-k by omega)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have := mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) hε.1.le
  constructor
  · linarith only [hm,this,hε.2]
  constructor <;> linarith only [hε.1,hε.2,hk']

theorem represented_model (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hk : 1 ≤ k) (h4 : 3*k < n) (hθpos : 0 < θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hac : a < c) (hε : buffer n ε) (hτ : 0 < τ) (ht : τ ≤ ε)
    (hD : 1 < D) (hW : 0 < W) :
    ∃ κ₀ C₀ : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ η : ℝ, 0 < η → ∀ᶠ H : ℕ in atTop,
      let z := cutoff κ C H
      let w := (Real.log H)^(-D)
      let Z := ⌊(H:ℝ)^τ⌋₊
      ∀ M : ℕ, ∀ b : Fin (n-k) → Fin M, MaynardCell.inBand (n:=n) (k:=k) θ b a c →
      ∀ (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (g : Ideal (𝓞 K) → ℝ),
      let V := relevantRows (window K n a c H) S T U r
      columnRange n k H ε T → (∀ P ∈ U, Prime P) → (∀ F ∈ T, |g F| ≤ 1) →
      (∀ F ∈ T, (primorial Z).Coprime F.absNorm) →
      (∀ J ∈ S, ∀ F ∈ T, first U r F ≤ first U r J → J ≠ 0 → (primorial Z).Coprime J.absNorm) →
      ((∀ J ∈ V, 2 ≤ J.absNorm) → 0 < w → w ≤ 1 → z ≤ Z →
        sliceRepresentation n H z a c w τ W V T U r g) →
      |modelDifference hn E b H a c V T U r g (normCode w) z| ≤ η * MaynardStatement.scale (n-k) H := by
  have hu := ht.trans (small_buffer hk h4 hε).1
  have he := sub_lt_self (((n-k:ℕ):ℝ)) (half_pos hε.1)
  obtain ⟨κ₁,C₁,A,hκ₁,hC₁,hA,hv⟩ := represented_variation K n ha hac hτ hu hD hW
  obtain ⟨κ₂,C₂,hκ₂,hC₂,hb⟩ := model_comparison hn E (by omega) (by omega) hθpos hθ ha hac
    hτ hu he hD hA
  refine ⟨min κ₁ κ₂,max C₁ C₂,lt_min hκ₁ hκ₂,hC₁.trans_le (le_max_left ..),?_⟩
  intro κ C hκ hk₀ hc₀ η hη
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hc₁ := (le_max_left ..).trans hc₀
  filter_upwards [hv κ C hκ (hk₀.trans (min_le_left ..)) hc₁,
    hb κ C hκ (hk₀.trans (min_le_right ..)) ((le_max_right ..).trans hc₀) η hη,
    actual_rows K (by omega : k ≤ n) ha hac hε.1,
    cutoff_le_power hκ (hC₁.trans_le hc₁) hτ,hlog.eventually_ge_atTop 1]
    with H hV hmodel hrows hz hlog'
  intro z w Z M b hi S T U r g V hT hp hg hc hj hrep
  obtain ⟨hs,hlarge⟩ := hrows _ _ _ _ _ hT hj
  have hlog₁ : 1 ≤ Real.log (H:ℝ) := hlog'
  have hw : 0 < w := Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog₁) _
  have hw' : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlog₁ (by linarith)
  obtain ⟨v,hv₀,hsum,hvariation⟩ := hV V T U r g hs hlarge hp (hrep hlarge hw hw' hz)
  exact hmodel M b hi V T U r g hs hg hc v hv₀ hsum hvariation

theorem band_model (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hk : 1 ≤ k) (h4 : 3*k < n) (hθpos : 0 < θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hac : a < c) (hε : buffer n ε)
    (hl : (k:ℝ)+ε ≤ l) (hu : u ≤ (n:ℝ)-2*k-ε) (hD : 1 < D) :
    ∃ κ₀ C₀ : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ η : ℝ, 0 < η → ∀ᶠ H : ℕ in atTop,
      let w := (Real.log H)^(-D)
      let U := primePool K H u
      let T := bandColumns K H l u
      ∀ M : ℕ, ∀ b : Fin (n-k) → Fin M, MaynardCell.inBand (n:=n) (k:=k) θ b a c →
      ∀ r, ranked U r →
      let V := relevantRows (window K n a c H) (idealBall K ⌊c*(H:ℝ)^n⌋₊) T U r
      |modelDifference hn E b H a c V T U r (fun _ => 1) (normCode w) (cutoff κ C H)| ≤
        η * MaynardStatement.scale (n-k) H := by
  obtain ⟨κ₀,C₀,hk',hc',hh⟩ := represented_model hn E hk h4 hθpos hθ ha hac hε hε.1 le_rfl hD zero_lt_one
  refine ⟨κ₀,C₀,hk',hc',?_⟩
  intro κ C hκ hκ' hC η hη
  filter_upwards [hh κ C hκ hκ' hC η hη,eventually_ge_atTop (1:ℕ)] with H h hH
  intro w U T M b hb r hr V
  have hH' : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hdeg : Module.finrank ℚ K = n :=
    E.toLinearEquiv.finrank_eq.symm.trans (radical_finrank hn θ)
  have ht : ε*n ≤ l := by linarith only [hl,(small_buffer hk h4 hε).2.1,hε.1]
  have hcop (F) (hf : F ∈ T) : (primorial ⌊(H:ℝ)^ε⌋₊).Coprime (Ideal.absNorm F) :=
    band_rough_both hdeg ht hH' hr hf (primePool_prime F (mem_filter.mp hf).1).ne_zero le_rfl
  refine h M b hb _ T U r (fun _ => 1) (band_range K hH' hl hu) primePool_prime
    (fun _ _ => by simp) hcop (fun _ _ _ hf ho hj => band_rough_both hdeg ht hH' hr hf hj ho) ?_
  intro hv hw hw' hz
  exact band_representation ha hac hH' hw hw' hv hr
    (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (fun F hF => subprimorial hz (hcop F hF))

theorem crossing_model (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hk : 1 ≤ k) (h4 : 3*k < n) (hθpos : 0 < θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hac : a < c) (hε : buffer n ε) (hτ : 0 < τ) (ht : τ ≤ ε)
    (hD : 1 < D) :
    ∃ κ₀ C₀ : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ η : ℝ, 0 < η → ∀ᶠ H : ℕ in atTop,
      let w := (Real.log H)^(-D)
      let Z := ⌊(H:ℝ)^τ⌋₊
      let U := pool K H Z (lowerCut n k ε)
      let S := crossingBase K ⌊c*(H:ℝ)^n⌋₊ Z
      ∀ M : ℕ, ∀ b : Fin (n-k) → Fin M, MaynardCell.inBand (n:=n) (k:=k) θ b a c →
      ∀ r, ranked U r →
      let T := crossed U r ((H:ℝ)^((k:ℝ)+2*ε))
      let V := relevantRows (window K n a c H) S T U r
      |modelDifference hn E b H a c V T U r (parity U) (normCode w) (cutoff κ C H)| ≤
        η * MaynardStatement.scale (n-k) H := by
  obtain ⟨W,hW,hw⟩ := extension_mass K hτ (ht.trans (small_buffer hk h4 hε).2.2)
  obtain ⟨κ₀,C₀,hk',hc',hh⟩ := represented_model hn E hk h4 hθpos hθ ha hac hε hτ ht hD hW
  refine ⟨κ₀,C₀,hk',hc',?_⟩
  intro κ C hκ hκ' hC η hη
  have htt := (tendsto_rpow_atTop hτ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hh κ C hκ hκ' hC η hη,htt.eventually_ge_atTop 2,
    eventually_gt_atTop (1:ℕ)] with H h hlarge hH
  intro w Z U S M b hb r hr T V
  have hH' : 1 < (H:ℝ) := by exact_mod_cast hH
  have hcop (F) (hf : F ∈ T) : (primorial Z).Coprime F.absNorm := (crossed_in_range hf).2.1
  refine h M b hb S T U r (parity U) (crossing_range_all hH'.le hε.1 n k Z r)
    (fun _ h => prime_of_pool h) (fun _ _ => by simp [parity]) hcop
    (fun _ hj _ _ _ _ => (mem_filter.mp hj).2) ?_
  intro hv hw₀ hw₁ hz
  exact crossing_representation ha hac (by omega : 0 < H) hw₀ hw₁ hv hr
    (fun F hF => subprimorial hz (hcop F hF)) (hw H hH' hlarge _)

end
end MaynardBilinear

namespace MaynardBilinear

open NumberField Filter Finset CMGold MaynardMaximal MaynardHarman MaynardClassOrbit
open MaynardGridMoment MaynardOrderPartition MaynardTruncated MaynardQuantitativeBrun
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n θ : ℕ}

def gridEstimate (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (k : ℕ) (ε c : ℝ) (U : ℕ → Finset (Ideal (𝓞 K)))
    (T : ℕ → (Ideal (𝓞 K) → ℕ) → Finset (Ideal (𝓞 K)))
    (g : ℕ → Ideal (𝓞 K) → ℝ) : Prop :=
  ∀ C D V R : ℝ, 1 ≤ C → 0 < D → 0 < V → 0 < R →
    ∃ L κ₀ C₀ : ℝ, 1 < L ∧ 0 < κ₀ ∧ 0 < C₀ ∧
      ∀ κ W : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ W →
      ∀ᶠ H : ℕ in atTop,
      let Y := ⌊c*(H:ℝ)^n⌋₊
      let z := cutoff κ W H
      let w := (Real.log H)^(-L)
      ∀ (S : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ), ranked (U H) r →
      ∀ i ∈ range (depth S (T H r)+1), ∀ (χ : ClassGroup (𝓞 K)) (t : ℕ),
        (H:ℝ)^(((k:ℝ)+ε/2)/n) ≤ (H:ℝ)/2^t →
        (H:ℝ)/2^t ≤ (H:ℝ)^(((n:ℝ)-2*k-ε/2)/n) →
        ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (Real.log H)^V →
        ∀ u ∈ emitted hn E (MaynardClassOrbit.representative K χ) H (2^t) C D q, ∀ j ∈ blocks (depth S (T H r)) i,
          |gridWeight hn E (MaynardClassOrbit.representative K χ) H (2^t) C (idealBall K Y)
            (centered S (T H r) (U H) (idealBall K Y) r (g H) (normCode w) z i j) D q u| ≤
            ((H:ℝ)/2^t)^n/(Real.log H)^R

def bandGrid (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (k : ℕ) (ε c l u : ℝ) :=
  gridEstimate hn E k ε c (fun H => primePool K H u)
    (fun H _ => bandColumns K H l u) (fun _ _ => 1)

def crossingGrid (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (k : ℕ) (ε c τ : ℝ) :=
  let U := fun H : ℕ => pool K H ⌊(H:ℝ)^τ⌋₊ (lowerCut n k ε)
  gridEstimate hn E k ε c U
    (fun H r => crossed (U H) r ((H:ℝ)^((k:ℝ)+2*ε))) (fun H => parity (U H))

end
end MaynardBilinear
