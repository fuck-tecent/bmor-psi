import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriData
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MixRange
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriGeomFreq
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriMellinMix
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriKuzScale
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriGeomKernel
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriGeomScale
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileFinish

/- TriSmooth -/
section

/-! Logarithmic derivatives are uniform in both arguments. The Euler-derivative
estimate is from Goldbach-Proofs, PortWangSieveSbbSameBandPairLowerPremise.MixRange
(Apache-2.0). The compact cutoff used here keeps the original profile inside
the spectral test interval. -/

open scoped ContDiff FourierTransform SchwartzMap
open private BB.First.prodExp BB.First.prodExp_contDiff BB.First.prodExp_iteratedDeriv_bound
  from Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MixRange

noncomputable section
namespace Tri

private theorem exp_eight : 400 ≤ Real.exp 8 := by
  calc
    (400 : ℝ) ≤ (1/2 + 1 : ℝ)^16 := by norm_num
    _ ≤ Real.exp (1/2) ^ 16 :=
      pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (1/2)) _
    _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num

theorem mix_support {x μ : ℝ} (hx : 1/100 ≤ |x|) (hx' : |x| ≤ 100) :
    Function.support (fun h : ℝ => Wc (x * Real.exp (-h)) * Wh (μ / (x * Real.exp (-h)))) ⊆
      Set.Icc (-8 : ℝ) 8 := by
  intro h hh
  have hw : Wc (x * Real.exp (-h)) ≠ 0 := left_ne_zero_of_mul hh
  obtain ⟨hl, hu⟩ := Wc_support hw
  have he := Real.exp_pos (-h)
  have hx0 : 0 < x :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hl) he.le
  rw [abs_of_pos hx0] at hx hx'
  constructor
  · have hb := mul_le_mul_of_nonneg_right hx he.le
    exact neg_le.mp (Real.exp_le_exp.mp ((by linarith : Real.exp (-h) ≤ 400).trans exp_eight))
  · rw [Real.exp_neg, ← div_eq_mul_inv] at hl
    have hb := (le_div_iff₀ (Real.exp_pos h)).mp hl
    exact Real.exp_le_exp.mp ((by linarith : Real.exp h ≤ 400).trans exp_eight)

private theorem mix_eq (x μ : ℝ) :
    (fun h : ℝ => Wc (x * Real.exp (-h)) * Wh (μ / (x * Real.exp (-h)))) =
      BB.First.prodExp Wsch (𝓕 Wsch) x (μ / x) := by
  funext h
  rw [BB.First.prodExp, Wsch_fourier, div_mul_eq_div_div, Real.exp_neg, div_inv_eq_mul]
  rfl

theorem mix_deriv (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x μ h : ℝ,
    ‖iteratedDeriv n (fun u : ℝ => Wc (x * Real.exp (-u)) * Wh (μ / (x * Real.exp (-u)))) h‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := BB.First.prodExp_iteratedDeriv_bound n Wsch (𝓕 Wsch)
  refine ⟨C,hC,fun x μ u => ?_⟩
  rw [mix_eq]
  exact h x (μ / x) u

theorem mix_regular : ∃ R : ℝ, 0 ≤ R ∧ ∀ x μ : ℝ, 1/100 ≤ |x| → |x| ≤ 100 →
    BB.Profile.Regular (fun h : ℝ => Wc (x * Real.exp (-h)) * Wh (μ / (x * Real.exp (-h)))) R := by
  choose C hc h using mix_deriv
  have h0 : 0 ≤ ∑ n ∈ Finset.range 7, C n := Finset.sum_nonneg fun n _ => hc n
  refine ⟨_, h0, fun x μ hx hx' => ⟨?_, ?_, h0, ?_⟩⟩
  · rw [mix_eq]
    exact BB.First.prodExp_contDiff _ _ _ _
  · exact (mix_support hx hx').trans (Set.Icc_subset_Icc (by norm_num) (by norm_num))
  · exact fun u n hn => (h n x μ u).trans <| Finset.single_le_sum (fun i _ => hc i)
      (Finset.mem_range.mpr (by omega : n < 7))

end Tri
end

end

/- TriMellin -/
section

/-!
Specialization to the two fixed cutoffs. The normalization cancels the
square root of the level component r as in Goldbach-Proofs,
PortWangSieveSbbSameBandPairLowerPremise.MixBox (Apache-2.0).
-/

open Finset Filter
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
namespace Tri

theorem kloTerm_eq {r : ℕ} (hr : 0 < r) (s L : ℕ) (ε : ℤ) {C : ℝ} (hC : 0 < C)
    (μ : ℕ → ℝ) (m n c : ℕ) :
    kloTerm r s L ε C μ m n c =
      (Real.sqrt r:ℂ) * (Wc (((s*c:ℕ):ℝ)/C) * Wh ((μ m / C) / (((s*c:ℕ):ℝ)/C)) *
        geomTerm r s c ε (fun _ => 1) m (L*n)) := by
  have hsqrt : (Real.sqrt r : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)).ne'
  rw [div_div_div_cancel_right₀ hC.ne', kloTerm, geomTerm]
  split
  · dsimp only
    rw [one_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
      ← mul_div_assoc, ← mul_div_assoc, mul_comm (Real.sqrt r : ℂ), mul_div_mul_right _ _ hsqrt]
  · simp

theorem klo_input (δ : ℝ) (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ H : ℕ in atTop, KloAt H δ R := by
  obtain ⟨R,hR,hreg⟩ := mix_regular
  have hr1 : 0 < R+1 := by positivity
  refine ⟨R+1,hr1,?_⟩
  filter_upwards [mellin_input δ hδ] with H h
  intro r s L hr hs hrs hL hLH hp hc ε he M N C hC hd hu hM hN S T hS hT a Z hZ ha μ Y hY
  have hb := h r s L hr hs hrs hL hLH hp hc ε he M N C hC hd hu hM hN S T hS hT Wc Wh
    (R+1) (fun _ hw => (Wc_support hw).2) hr1.le (fun x t hx hx' =>
      let j := hreg x t hx hx'
      ⟨j.smooth, j.supp, hr1.le, fun u n hn => (j.bound u n hn).trans (by linarith)⟩)
      a Z hZ ha (fun m => μ m / C) Y hY
  simp_rw [kloTerm_eq hr.pos s L ε hC μ]
  simpa only [mul_sum, mul_left_comm (Real.sqrt r:ℂ)] using hb

end Tri

end

/- TriKuz -/
section

/-! Dyadic completion estimate for the coprime case of dispersion. -/

open Finset Filter Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section
namespace Tri

theorem kuz_sum : ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ x : ℕ in atTop, ∀ {D Q U E d r v : ℕ} {J K : ℝ},
    KuzBox x D Q U E d r v J K →
    let H := E*(2*x)
    let C := (v:ℝ)*U
    let s := d*v
    Odd r → Odd s → r.Coprime s → H.Coprime (r*s) →
    ∀ ε : ℤ, |ε| = 1 → ∀ S T : Finset ℕ, freqBox S J → freqBox T K →
    ∀ (a : ℕ → ℕ → ℂ) (Z : ℝ), 0 ≤ Z → (∀ m ∈ S, ∀ n ∈ T, ‖a m n‖ ≤ Z) →
    ∀ (μ : ℕ → ℝ) (Y : ℕ), 4*U ≤ d*Y →
      ‖∑ m ∈ S, ∑ n ∈ T, a m n * ∑ c ∈ Icc 1 Y, kloTerm r s H ε C μ m n c‖ ≤
        R * Z * ((U:ℝ)*(x:ℝ)^(-0.009:ℝ)) := by
  obtain ⟨R,hR,hk⟩ := klo_input 0.001 (by norm_num)
  obtain ⟨X,hX⟩ := eventually_atTop.1 hk
  refine ⟨R,hR.le,?_⟩
  filter_upwards [kuz_scale, eventually_ge_atTop X] with x hscale hbig
  intro D Q U E d r v J K b H C s hr hs hrs hcop ε hε S T hS hT a Z hZ ha μ Y hY
  obtain ⟨hp,hd,hd',hj,hk',hc⟩ := hscale b
  have hv := b.base.hd.trans_le b.vlo
  have hu := b.base.hu
  have hx : 0 < x := lt_of_lt_of_le (by decide : 0 < 2) b.base.hx
  have he := b.ep
  have hH : 0 < H := by unfold H; positivity
  have hxH : x ≤ H := (by omega : x ≤ 2*x).trans (Nat.le_mul_of_pos_left _ he)
  have hC : 0 < C := by unfold C; positivity
  have hY' : 4*C ≤ (s:ℝ)*Y := by
    unfold C s
    push_cast
    have hY₀ : 4 * (U:ℝ) ≤ (d:ℝ)*Y := by exact_mod_cast hY
    linarith only [mul_le_mul_of_nonneg_left hY₀ (Nat.cast_nonneg v)]
  exact (hX H (hbig.trans hxH) r s H hr hs hrs hH le_rfl hp hcop ε hε J K C hC
    hd hd' hj hk' S T hS hT a Z hZ ha μ Y hY').trans (hc hR.le hZ)

end Tri
end

end

/- TriGeom -/
section

/-! The geometric sum with an imposed divisor. We use the two-variable
dyadic summation lemma of Goldbach-Proofs, BB.Profile.dyad_Icc. -/

open Finset Filter
noncomputable section
namespace Tri

open Geom

private theorem pay_signs {x : ℕ} (hx : 0 < x) {R Z V : ℝ} (hz : 0 ≤ Z) (hv : 0 ≤ V)
    (hr : 4*R ≤ (x:ℝ)^(0.002:ℝ)) (g : ℤ → ℤ → ℂ)
    (hg : ∀ σ ∈ signs, ∀ τ ∈ signs, ‖g σ τ‖ ≤
      (x:ℝ)^(0.001:ℝ) * (R * Z * (V * (x:ℝ)^(-0.009:ℝ)))) :
    ‖∑ σ ∈ signs, ∑ τ ∈ signs, g σ τ‖ ≤ Z * V * (x:ℝ)^(-0.006:ℝ) := by
  have hp : 0 < (x:ℝ) := by exact_mod_cast hx
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ ∈ signs, ∑ _τ ∈ signs,
        (x:ℝ)^(0.001:ℝ) * (R * Z * (V * (x:ℝ)^(-0.009:ℝ))) :=
      sum_le_sum fun σ hσ => (norm_sum_le _ _).trans <| sum_le_sum (hg σ hσ)
    _ = Z * V * ((4*R) * (x:ℝ)^(0.001:ℝ) * (x:ℝ)^(-0.009:ℝ)) := by
      norm_num [signs]
      ring
    _ ≤ Z * V * ((x:ℝ)^(0.002:ℝ) * (x:ℝ)^(0.001:ℝ) * (x:ℝ)^(-0.009:ℝ)) := by
      gcongr
    _ = _ := by
      rw [← Real.rpow_add hp, ← Real.rpow_add hp]
      norm_num

theorem geom_sum : ∀ᶠ x : ℕ in atTop, ∀ {D Q U E s s' t j d : ℕ},
    Scale x D Q U → 0 < E → 0 < d → (E:ℝ)*d ≤ F Q U →
    s.Prime → s'.Prime → D ≤ s → s ≤ 2*D → D ≤ s' → s' ≤ 2*D → D ≤ t → t ≤ 2*D →
    Odd (s*s') → Odd t → (s*s').Coprime t → (E*(2*x)).Coprime (s*s'*t) →
    d.Coprime (E*(2*x)) → d.Coprime (s*s'*t) →
    ∀ A : Finset (ℤ × ℤ), (∀ z ∈ A,
      z.1 ∈ Slope.freq ⌊L x * B x D Q U⌋₊ ∧ z.2 ∈ Slope.freq ⌊L x * B x D Q U⌋₊ ∧
      z.1*s' - z.2*s ≠ 0) →
    ∀ a : ℤ → ℤ → ℤ → ℂ,
    (∀ z ∈ A, ∀ m ∈ Slope.freq ⌊L x * F Q U * D / E⌋₊, ‖a z.1 z.2 m‖ ≤ 1) →
    ‖∑ n ∈ (Icc 1 (4*U)).filter (fun n => d ∣ n ∧ (s*s').Coprime n),
      ∑ z ∈ A, ∑ m ∈ Slope.freq ⌊L x * F Q U * D / E⌋₊,
        a z.1 z.2 m * (Wc ((n:ℝ)/U) * Wh ((m:ℝ)*E*Q/((n:ℝ)*t)) *
          geomOne (E*(2*x)) s s' t n j z.1 z.2 m / ((n:ℂ)*t))‖ ≤
      (if s = s' then (D:ℝ) else 1) * U * (x:ℝ)^(-0.006:ℝ) := by
  obtain ⟨R,hR,hk⟩ := kuz_sum
  have hbig : ∀ᶠ x : ℕ in atTop, 4*R ≤ (x:ℝ)^(0.002:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.002)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [hbig, hk, kuz_short, BB.Profile.dyad_Icc 0.001 (by norm_num)] with
    x hbig hk hshort hdya
  intro D Q U E s s' t j d h he hd hed hs hs' hds hsu hds' hsu' hdt htu
    ho hot hst hco hdc hdsst A ha a hw
  have hZ : 0 ≤ cost D s s' := by unfold cost; split <;> positivity
  have ht := h.hd.trans_le hdt
  have hb := small (hshort h)
  have hr : Odd (level s s') := ho.of_dvd_nat (level_dvd s s')
  have hod : Odd d := Nat.coprime_two_right.mp <|
    hdc.of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have hrs : (level s s').Coprime (d*t) := level_coprime.mpr <|
    Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_mul_iff_right.mp hdsst).1.symm, hst⟩
  have hh : (E*(2*x)).Coprime (level s s' * (d*t)) := by
    obtain ⟨hr,ht⟩ := Nat.coprime_mul_iff_right.mp hco
    exact Nat.coprime_mul_iff_right.mpr ⟨hr.of_dvd_right (level_dvd s s'),
      Nat.coprime_mul_iff_right.mpr ⟨hdc.symm, ht⟩⟩
  have heq := kernel_sum hd h.hu ht (show supported s s' ⌊L x * B x D Q U⌋₊ A from ha)
    Q E x j ⌊L x * F Q U * D / E⌋₊ a
  unfold multiples at heq
  rw [heq]
  refine pay_signs (by have := h.hx; omega) hZ (Nat.cast_nonneg U) hbig _ ?_
  intro σ hσ τ hτ
  apply hdya (first_size h he) (second_size h hb hsu hsu') (by positivity)
  intro S hS T _ J K hj hk' hSJ hTK
  have hbox := kuz_box h he hd hed hds hsu hds' hsu' hdt htu hSJ.1 hTK.1 hj hk'
  have heps : |-σ*τ| = 1 := by rw [abs_mul, abs_neg, sign_abs hσ, sign_abs hτ, one_mul]
  refine hk hbox hr (hod.mul hot) hrs hh _ heps S T hSJ hTK _ _ hZ ?_ _ _
    (Nat.le_mul_of_pos_left _ hd)
  intro m hm k _
  exact grouped_norm ht h.hd hs hs' hds hb ha j a _ _ fun z hz =>
    hw z hz _ (signed_mem (hS hm) hσ)

end Tri
end

end
