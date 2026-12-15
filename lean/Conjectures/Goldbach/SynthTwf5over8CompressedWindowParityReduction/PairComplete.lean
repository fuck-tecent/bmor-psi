import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.MZeroZeroPair
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.FirstFull
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.MZero
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.MixBound
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.FirstLarge
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.MomentFinal

/- Adapted under Apache-2.0 from @gfhdhytghd, Goldbach-Proofs
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b2a343c18a578b18e8350e71caf5dbe8dd171e4b/lean/Conjectures/Goldbach/PortWangSieveSbbSameBandPairLowerPremise/PairComplete.lean
Part of the half-interval dispersion proof. The spectral budget, factor ranges,
pair cost and interval are specialized to the compressed window. -/

/- PairScalar -/
section

open Finset Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap ContDiff
noncomputable section

open Filter
namespace BB.WinFirst

/-- Four disjoint ranges of the two Fourier variables, together with the
first zero mode and the error from cutting the x frequency. -/
private theorem combine {P Z U V W T α β : ℂ} {D X R : ℝ}
    (hD : 0 ≤ D) (hX : 0 ≤ X)
    (hα : ‖α‖ ≤ D) (hβ : ‖β‖ ≤ D)
    (hP : ‖P - (Z+(X:ℂ)*(U-star β*V-α*star W-T))‖ ≤ X*R)
    (hZ : ‖Z‖ ≤ X*R) (hU : ‖U‖ ≤ D*R) (hV : ‖V‖ ≤ R)
    (hW : ‖W‖ ≤ R) (hT : ‖T‖ ≤ R) :
    ‖P‖ ≤ (3+3*D) * X * R := by
  have h₁ : ‖star β*V‖ ≤ D*R := by
    rw [norm_mul, norm_star]
    exact mul_le_mul hβ hV (norm_nonneg _) hD
  have h₂ : ‖α*star W‖ ≤ D*R := by
    rw [norm_mul, norm_star]
    exact mul_le_mul hα hW (norm_nonneg _) hD
  have h₃ : ‖U-star β*V-α*star W-T‖ ≤ D*R+D*R+D*R+R := by
    exact (norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans
      (add_le_add ((norm_sub_le ..).trans (add_le_add hU h₁)) h₂)) hT)
  let B := Z+(X:ℂ)*(U-star β*V-α*star W-T)
  have hB : ‖B‖ ≤ X*R + X*(D*R+D*R+D*R+R) := by
    apply (norm_add_le ..).trans
    refine add_le_add hZ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hX]
    exact mul_le_mul_of_nonneg_left h₃ hX
  calc
    ‖P‖ ≤ ‖P - B‖ + ‖B‖ := by simpa only [sub_add_cancel] using norm_add_le (P-B) B
    _ ≤ X*R + (X*R + X*(D*R+D*R+D*R+R)) := add_le_add hP hB
    _ = _ := by ring

private theorem bound_exp {x R : ℝ} (hx : 1 ≤ x) (hr : 0 ≤ R)
    {i m : ℕ} (h : i ≤ m) : x^i * R ≤ x^m * R :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx h) hr

private theorem absorb_exp {H C K γ D x : ℝ}
    (hH : 0 < H) (hC : 0 < C) (hK : 0 < K) (hg : 0 < γ)
    (hx : 0 ≤ x) (h : 3 + 3*D ≤ H^(1/100000:ℝ)) :
    (3+3*D) * (C/K) * (x*(H^(-(3/100000:ℝ))*C*γ)) ≤
      x * H^(-(1/50000:ℝ)) * (C/K) * C * γ := by
  rw [show -(1/50000:ℝ) = 1/100000 + -(3/100000) by norm_num, Real.rpow_add hH]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ C/K))
    (by positivity : 0 ≤ x*(H^(-(3/100000:ℝ))*C*γ))).trans_eq (by ring)

theorem close_pair {H F C K γ : ℕ} {B : ℝ} {P Z U V W T α β : ℂ}
    {v D : ℝ} {n m : ℕ}
    (hp : Price H F C K γ B)
    (hH : 0 < H) (hC : 0 < C) (hK : 0 < K) (hg : 0 < γ)
    (hD : 0 < D) (h : 3+3*D ≤ (H:ℝ)^(1/100000:ℝ))
    (hn : n ≤ m) (hm : 40000000002 ≤ m)
    (hα : ‖α‖ ≤ D) (hβ : ‖β‖ ≤ D)
    (hP : ‖P-(Z+((C:ℂ)/K)*(U-star β*V-α*star W-T))‖ ≤
      (1+|v|)^4 * (H:ℝ)^(-(10:ℝ)))
    (hZ : ‖Z‖ ≤ (1+|v|)^6 * (H:ℝ)^(1/100000:ℝ) * ((C:ℝ)/K) *
      F * ((C:ℝ)*B*γ/K+B^2))
    (hU : ‖U‖ ≤ D*((1+|v|)^n * ((H:ℝ)^(1/4+7/100000:ℝ) * F * K * Real.sqrt B * Real.sqrt γ)))
    (hV : ‖V‖ ≤ (1+|v|)^(40000000002:ℕ) * (H:ℝ)^(1/4+3/100000:ℝ) * Real.sqrt K * F * B)
    (hW : ‖W‖ ≤ (1+|v|)^(40000000002:ℕ) * (H:ℝ)^(1/4+3/100000:ℝ) * Real.sqrt K * F * B)
    (hT : ‖T‖ ≤ (H:ℝ)^(1/10^8:ℝ)*F*K) :
    ‖P‖ ≤ (1+|v|)^m * (H:ℝ)^(-(1/50000:ℝ)) * ((C:ℝ)/K) * C * γ := by
  let R := (H:ℝ)^(-(3/100000:ℝ))*C*γ
  have hr : 0 ≤ R := by unfold R; positivity
  have hx : 1 ≤ 1+|v| := le_add_of_nonneg_right (abs_nonneg _)
  have he {i : ℕ} {t : ℝ} (hi : i ≤ m) (ht : t ≤ R) :
      (1+|v|)^i*t ≤ (1+|v|)^m*R :=
    (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (1+|v|)^i)).trans (bound_exp hx hr hi)
  have hX : 0 ≤ (C:ℝ)/K := by positivity
  refine le_trans ?_ (absorb_exp (by exact_mod_cast hH) (by exact_mod_cast hC)
    (by exact_mod_cast hK) (by exact_mod_cast hg) (by positivity) h)
  refine combine (U:=U) (Z:=Z) (V:=V) (W:=W) (T:=T) hD.le hX hα hβ ?_ ?_ ?_ ?_ ?_ ?_
  · push_cast
    exact hP.trans ((mul_le_mul_of_nonneg_left hp.tail (by positivity)).trans
      ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left
        (bound_exp hx hr (by omega : 4 ≤ m)) hX)))
  · refine hZ.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (he (by omega : 6 ≤ m) hp.zero) hX))
    exact le_of_eq (by ring)
  · exact hU.trans (mul_le_mul_of_nonneg_left (he hn hp.full) hD.le)
  · exact hV.trans (le_trans (le_of_eq (by simp only [mul_assoc])) (he hm hp.mixed))
  · exact hW.trans (le_trans (le_of_eq (by simp only [mul_assoc])) (he hm hp.mixed))
  · exact hT.trans (hp.both.trans (le_mul_of_one_le_left hr (one_le_pow₀ hx)))

end BB.WinFirst
end

end

/- PairComplete -/
section

open Finset Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap ContDiff
noncomputable section

open Filter
namespace BB.WinFirst


theorem good : BB.Move.GoodPay BB.WinRates.Contract := by
  apply WinRates.good_of_large
  obtain ⟨n,hfull⟩ := full_bound
  obtain ⟨D,hD,hc⟩ := hConst_bound
  let E := D + 4^n
  have hbig : ∀ᶠ H:ℕ in atTop, 3+3*E ≤ (H:ℝ)^(1/100000:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100000)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  refine ⟨max n 40000000002, ?_⟩
  filter_upwards [hfull,pair_complete,doubleZero_bound,m_zero (1/100000) (by norm_num),
    mix_bound,hbig,large_of_pair,r6_large] with H hf hp hdd hz hm hb hl hH
  let : R6Large H := hH
  apply hl
  intro M N Q R A K L h hlo hup hB t ht v d d' hd hd'
  have s := scales h hlo hup hB
  have htt : |t| = 1 := by rcases ht with h|h <;> simp [h]
  have hg := Nat.gcd_pos_of_pos_left d' (s.kp.trans_le hd.1)
  have hi : ((N*R:ℕ):ℝ)^2 ≤ 10^9*(L:ℝ)*(N/Q:ℕ)*((Q:ℝ)*R^2/M) := by
    apply s.hi.trans
    gcongr
    norm_num
  have lo : (L:ℝ)*(N/Q:ℕ)*((Q:ℝ)*R^2/M) ≤ 10^9*((N*R:ℕ):ℝ)^2 := by
    apply s.lo.trans
    gcongr <;> norm_num
  have he : 4*(K:ℝ)^2 ≤ (H:ℝ)^(1/2:ℝ) := by
    exact (le_of_eq (by ring : 4*(K:ℝ)^2 = (2*(K:ℝ))^2)).trans s.level
  have hDE : D ≤ E := le_add_of_nonneg_right (by positivity)
  refine close_pair (s.price _ hg) s.pos s.cp s.kp hg (hD.trans_le hDE) hb
    (le_max_left n _) (le_max_right ..) ((hc K v d).trans hDE) ((hc K v d').trans hDE)
    (hp (L:=L) (t:=t) (v:=v) s.fh₂ s.cp s.ch₂ s.kp s.kh₂ s.bp s.bh₂ hd.1 hd.2.1 hd'.1 hd'.2.1)
    (hz s.lp s.lh s.fh₂ s.ch₂ s.kp s.kh₂ ht s.bp s.bh₂ hd.1 hd.2.1 hd'.1 hd'.2.1) ?_
    (hm hlo hup s.fp s.fh₂ s.cp s.ch₂ s.kp s.kh₂ hB s.bh₂ hi lo he htt hd hd')
    (hm hlo hup s.fp s.fh₂ s.cp s.ch₂ s.kp s.kh₂ hB s.bh₂ hi lo he htt hd' hd)
    (hdd s.cp s.ch₂ s.kp s.kh₂ _ v d d')
  exact (hf s htt hd hd' v).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left hD.le) (by positivity))

end BB.WinFirst
end

end
