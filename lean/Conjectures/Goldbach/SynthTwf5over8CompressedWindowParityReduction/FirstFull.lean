import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.FirstLarge
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileScales
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.HFullOpen
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondFinal

/- Adapted under Apache-2.0 from @gfhdhytghd, Goldbach-Proofs
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b2a343c18a578b18e8350e71caf5dbe8dd171e4b/lean/Conjectures/Goldbach/PortWangSieveSbbSameBandPairLowerPremise/FirstFull.lean
Part of the half-interval dispersion proof. The spectral budget, factor ranges,
pair cost and interval are specialized to the compressed window. -/

/- FirstScale -/
section

/-!
The scales of the first completion. The inequalities use the integer
frequency length F and the full factor 10^7 in the physical comparison.
-/

open Goldbach.Dyadic2k.HighModulus
noncomputable section
namespace BB.WinFirst
open BB.WinRates

structure Scales (H L F C K : ℕ) (B : ℝ) : Prop where
  lp : 0 < L
  lh : L ≤ H
  fp : 0 < F
  fh : F ≤ H
  kp : 0 < K
  kh : K ≤ H
  cp : 0 < C
  ch : C ≤ H
  bp : 0 < B
  bk : B ≤ K
  lo : (L:ℝ)*F*B ≤ 10^7*(C:ℝ)^2
  hi : (C:ℝ)^2 ≤ 2*10^8*L*F*B
  eb : 1 ≤ ((H:ℝ)^(1/10^9:ℝ))^100 * B
  mh : (⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊:ℝ) ≤ 2*(H:ℝ)^(1/10^9:ℝ)*K
  level : (2*(K:ℝ))^2 ≤ (H:ℝ)^(1/2:ℝ)
  diag : (H:ℝ)^(0.00014:ℝ)*F*B ≤ K
  dual : (K:ℝ)*Real.sqrt F ≤ (H:ℝ)^(0.24970:ℝ)
  cov : (H:ℝ)^(0.4999:ℝ)*Real.sqrt ((F:ℝ)*B) ≤ C
  clo : (H:ℝ)^(0.4998:ℝ) ≤ C

private theorem balance {H M N Q R A K L : ℕ}
    (h : Fit H M N Q R A K) (hl : H ≤ 2*L) (hf : 0 < N/Q) :
    (H:ℝ)*(N/Q:ℕ)*((Q:ℝ)*R^2/M) ≤ 10^7*((N*R:ℕ):ℝ)^2 ∧
    ((N*R:ℕ):ℝ)^2 ≤ 2*10^8*L*(N/Q:ℕ)*((Q:ℝ)*R^2/M) := by
  have hm : (0:ℝ) < M := by exact_mod_cast h.mp
  have hf₁ : ((N/Q:ℕ):ℝ)*Q ≤ N := by exact_mod_cast Nat.div_mul_le_self N Q
  have hf₂ : (N:ℝ) ≤ 2*(N/Q:ℕ)*Q := by
    have h' := Nat.le_mul_of_pos_left Q hf
    have h'' := Nat.lt_div_mul_add (a:=N) h.qp
    exact_mod_cast (show N ≤ 2*(N/Q)*Q by rw [mul_assoc]; omega)
  have hl₁ : (H:ℝ) ≤ 10^7*M*N := by exact_mod_cast h.ml
  have hl₂ : (M:ℝ)*N ≤ 2*L := by exact_mod_cast h.mu.trans hl
  rw [← mul_div_assoc,div_le_iff₀ hm,← mul_div_assoc,le_div_iff₀ hm]
  push_cast
  constructor
  · calc
      _ = (H:ℝ)*(((N/Q:ℕ):ℝ)*Q)*(R:ℝ)^2 := by ring
      _ ≤ (10^7*(M:ℝ)*N)*N*(R:ℝ)^2 := by gcongr
      _ = _ := by ring
  · calc
      _ = ((M:ℝ)*N)*N*(R:ℝ)^2 := by ring
      _ ≤ (2*(L:ℝ))*(2*(N/Q:ℕ)*Q)*(R:ℝ)^2 := by gcongr
      _ = 4 * L * (N/Q:ℕ) * ((Q:ℝ)*R^2) := by ring
      _ ≤ _ := by gcongr; norm_num

private theorem diag_gain {H M N Q R A K : ℕ} [R6Large H]
    (h : Fit H M N Q R A K) {F : ℕ} {B : ℝ} (hb : 0 < B)
    (hbal : (H:ℝ)*F*B ≤ 10^7*((N*R:ℕ):ℝ)^2) :
    (H:ℝ)^(0.00014:ℝ)*F*B ≤ K := by
  have ht := ((r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 64) le_rfl).power 4).of_le
    (by norm_num : (0:ℝ) ≤ 10^7) (by norm_num)
  have hc := (r6_up (H:=H) h.np).times (r6_up h.rp)
  have hu := (ht.times (hc.power 2)).of_le (show (0:ℝ) ≤ H*F*B by positivity)
    (by simpa only [Nat.cast_mul] using hbal)
  have hq : (H:ℝ)^(1:ℝ) ≤ H := by simp
  have ht' := ((r6_exact H 0.00014).times (hu.over hq)).raise
    (b:=r6Log H K) (by norm_num [r6ι]; linarith only [h.diag])
  have hpos : (0:ℝ) < H := r6_pos
  calc
    _ = (H:ℝ)^((0.00014:ℝ))*((H:ℝ)*F*B/H) := by field_simp
    _ ≤ _ := ht'.le.trans_eq (r6_log_eq h.kp)

private theorem cov_gain {H C F : ℕ} [R6Large H] {B : ℝ} (hb : 0 < B)
    (hf : 0 < F) (hmin : (H:ℝ)^(-(1/10000000:ℝ)) ≤ B)
    (hbal : (H:ℝ)*F*B ≤ 10^7*(C:ℝ)^2) :
    (H:ℝ)^(0.4999:ℝ)*Real.sqrt ((F:ℝ)*B) ≤ C ∧ (H:ℝ)^(0.4998:ℝ) ≤ C := by
  have ht := ((r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 64) le_rfl).power 4).of_le
    (by norm_num : (0:ℝ) ≤ 10^7) (by norm_num)
  have hs : (H:ℝ)^(0.4999:ℝ)*Real.sqrt ((F:ℝ)*B) ≤ C := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 10^7)
    have hu := (ht.times ((r6_exact H 0.4999).power 2)).raise
      (b:=1) (by norm_num [r6ι])
    calc
      _ = (10^7*((H:ℝ)^(0.4999:ℝ))^2) * (F*B) := by ring
      _ ≤ (H:ℝ) * (F*B) := mul_le_mul_of_nonneg_right
        (hu.le.trans_eq (Real.rpow_one _)) (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact hbal
  have hmin' : (H:ℝ)^(-(1/10000000:ℝ)) ≤ (F:ℝ)*B :=
    hmin.trans (le_mul_of_one_le_left hb.le (by exact_mod_cast hf))
  have hrt : (H:ℝ)^(-(0.0001:ℝ)) ≤ Real.sqrt ((F:ℝ)*B) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq,← Real.rpow_add r6_pos]
    exact (r6_mono (by norm_num : -(0.0001:ℝ)+ -0.0001 ≤ -(1/10000000))).trans hmin'
  refine ⟨hs,le_trans ?_ hs⟩
  rw [show (0.4998:ℝ) = 0.4999 + -0.0001 by norm_num,Real.rpow_add r6_pos]
  exact mul_le_mul_of_nonneg_left hrt (by positivity)

theorem scales {H M N Q R A K L : ℕ} [hH : R6Large H]
    (h : Fit H M N Q R A K) (hl : H ≤ 2*L) (hu : L ≤ H)
    (hB : (H:ℝ)^(-(1/10000000:ℝ)) ≤ (Q:ℝ)*R^2/M) :
    Scales H L (N/Q) (N*R) K ((Q:ℝ)*R^2/M) := by
  have hpos : (0:ℝ) < H := r6_pos
  have h₀ : 0 < H := by exact_mod_cast hpos
  have hKN := h.kp
  have hq : Q ≤ N := by
    have hq' := r6_mono (H:=H) (show r6Log H Q ≤ r6Log H N by linarith only [h.qhi])
    rw [r6_log_eq h.qp,r6_log_eq h.np] at hq'
    exact_mod_cast hq'
  have hf := Nat.div_pos hq h.qp
  have hb : 0 < (Q:ℝ)*R^2/M := (Real.rpow_pos_of_pos hpos _).trans_le hB
  obtain ⟨hbal,hhi⟩ := balance h hl hf
  have hdiag := diag_gain h hb hbal
  have hcov := cov_gain hb hf hB hbal
  have hBK : (Q:ℝ)*R^2/M ≤ K := by
    apply le_trans _ hdiag
    exact le_mul_of_one_le_left hb.le (one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hH.large.le (by norm_num)) (by exact_mod_cast hf))
  have hlev : r6Log H K ≤ 0.24970 := by linarith only [h.qhi,h.dual]
  have hku := (r6_up h.kp).raise (H:=H) hlev
  have hfu : R6Up H (N/Q:ℕ) (r6Log H N - r6Log H Q) := by
    refine ((r6_up h.np).over (r6_log_eq h.qp).le).of_le (by positivity) ?_
    rw [le_div_iff₀ (by exact_mod_cast h.qp : 0 < (Q:ℝ))]
    exact_mod_cast Nat.div_mul_le_self N Q
  have ht := (r6_up h.np).times (H:=H) (r6_up h.rp)
  refine ⟨by omega,hu,hf,(Nat.div_le_self _ _).trans
      ((Nat.le_mul_of_pos_left _ h.mp).trans h.mu),h.kp,?_,Nat.mul_pos h.np h.rp,?_,
      hb,hBK,?_,hhi,?_,?_,?_,hdiag,?_,hcov.1,hcov.2⟩
  · exact_mod_cast (hku.raise (b:=1) (by norm_num)).le.trans_eq (Real.rpow_one _)
  · exact_mod_cast (ht.raise (b:=1) (by linarith only [h.total])).le.trans_eq (Real.rpow_one _)
  · exact le_trans (by gcongr) hbal
  · rw [Real.rpow_neg hpos.le,inv_le_iff_one_le_mul₀' (by positivity)] at hB
    rw [← Real.rpow_mul_natCast hpos.le]
    norm_num at hB ⊢
    exact hB
  · have h₁ : 1 ≤ (H:ℝ)^(1/10^9:ℝ) * K :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hH.large.le (by norm_num))
        (by exact_mod_cast h.kp)
    have h₂ := Nat.ceil_lt_add_one (zero_le_one.trans h₁)
    linarith only [h₁,h₂]
  · have htwo := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
    exact (((htwo.times hku).power 2).raise (by norm_num [r6ι])).le
  · exact (((r6_up h.kp).times hfu.root).raise (by linarith only [h.dual])).le

namespace Scales
variable {H L F C K : ℕ} {B : ℝ} (s : Scales H L F C K B)
include s

theorem pos : 0 < H := s.lp.trans_le s.lh

theorem fh₂ : F ≤ H^2 := s.fh.trans (Nat.le_self_pow (by decide) _)

theorem kh₂ : K ≤ H^2 := s.kh.trans (Nat.le_self_pow (by decide) _)

theorem ch₂ : C ≤ H^2 := s.ch.trans (Nat.le_self_pow (by decide) _)

theorem bh₂ : B ≤ (H:ℝ)^2 := s.bk.trans (by exact_mod_cast s.kh₂)

theorem ch₃ : (C:ℝ) ≤ (H:ℝ)^3 := by
  exact_mod_cast s.ch.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)

theorem level_of {r t : ℕ} (h : r*t ≤ (2*K)^2) :
    ((r*t:ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ) := (by exact_mod_cast h : ((r*t:ℕ):ℝ) ≤
      (2*(K:ℝ))^2).trans s.level

end Scales
end BB.WinFirst
end

end

/- FirstPrice -/
section

/-! Uniform estimates for the separate terms in the first completion.
The factor C/K is outside each term except for the absolute tail. -/

open Goldbach.Dyadic2k.HighModulus
noncomputable section
namespace BB.WinFirst

structure Price (H F C K γ : ℕ) (B : ℝ) : Prop where
  zero : (H:ℝ)^(1/100000:ℝ)*F*((C:ℝ)*B*γ/K+B^2) ≤
    (H:ℝ)^(-(3/100000:ℝ))*C*γ
  mixed : (H:ℝ)^(1/4+3/100000:ℝ)*Real.sqrt K*F*B ≤
    (H:ℝ)^(-(3/100000:ℝ))*C*γ
  both : (H:ℝ)^(1/10^8:ℝ)*F*K ≤ (H:ℝ)^(-(3/100000:ℝ))*C*γ
  full : (H:ℝ)^(1/4+7/100000:ℝ)*F*K*Real.sqrt B*Real.sqrt γ ≤
    (H:ℝ)^(-(3/100000:ℝ))*C*γ
  ram : (H:ℝ)^(7/100000:ℝ)*F*(B^2*γ/K+B) ≤
    (H:ℝ)^(-(3/100000:ℝ))*C*γ
  ram_plain : (H:ℝ)^(7/100000:ℝ)*F*B ≤ (H:ℝ)^(-(3/100000:ℝ))*C*γ
  tail : (H:ℝ)^(-(10:ℝ)) ≤ (C:ℝ)/K*((H:ℝ)^(-(3/100000:ℝ))*C*γ)

variable {H L F C K : ℕ} {B : ℝ} [R6Large H]


private theorem small_terms (s : Scales H L F C K B) {γ : ℕ} {D δ : ℝ}
    (hδ : δ ≤ 7/100000)
    (h : D ≤ (C:ℝ)*B*γ/K + 2*((K:ℝ)^2*γ)) :
    (H:ℝ)^δ*F*D ≤ (H:ℝ)^(-(3/100000:ℝ))*C*γ := by
  have hk : (0:ℝ) < K := by exact_mod_cast s.kp
  have hd : (H:ℝ)^(0.00014:ℝ)*F*((C:ℝ)*B*γ/K) ≤ (C:ℝ)*γ := by
    rw [← mul_div_assoc,div_le_iff₀ hk]
    calc
      _ = ((H:ℝ)^(0.00014:ℝ)*F*B) * ((C:ℝ)*γ) := by ring
      _ ≤ (K:ℝ) * ((C:ℝ)*γ) := mul_le_mul_of_nonneg_right s.diag (by positivity)
      _ = _ := by ring
  have hsq : (H:ℝ)^(0.00014:ℝ)*F*((K:ℝ)^2*γ) ≤ (C:ℝ)*γ := by
    have ht := ((r6_exact H 0.00014).times ((r6_exact H 0.24970).power 2)).raise
      (b:=0.4998) (by norm_num)
    calc
      _ = (H:ℝ)^(0.00014:ℝ)*((K:ℝ)*Real.sqrt F)^2*γ := by
        rw [mul_pow,Real.sq_sqrt (by positivity)]
        ring
      _ ≤ (H:ℝ)^(0.00014:ℝ)*((H:ℝ)^(0.24970:ℝ))^2*γ := by
        have := s.dual
        gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (ht.le.trans s.clo) (by positivity)
  have hsum : (H:ℝ)^(0.00014:ℝ)*F*D ≤ 3*((C:ℝ)*γ) := by
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (H:ℝ)^(0.00014:ℝ)*F)).trans ?_
    linarith only [hd,hsq]
  have ht := ((r6_exact H (δ-0.00014)).times
    (r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 3) (by norm_num))).raise
    (b:= -(3/100000:ℝ)) (by unfold r6ι; linarith only [hδ])
  calc
    _ = (H:ℝ)^(δ-0.00014) * ((H:ℝ)^(0.00014:ℝ)*F*D) := by
      rw [← mul_assoc,← mul_assoc,← Real.rpow_add r6_pos,sub_add_cancel]
    _ ≤ (H:ℝ)^(δ-0.00014) * (3*((C:ℝ)*γ)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht.le (by positivity))
        (by positivity)

private theorem root_term (s : Scales H L F C K B) :
    (H:ℝ)^(1/4+7/100000:ℝ)*F*K*Real.sqrt B ≤ (H:ℝ)^(-(3/100000:ℝ))*C := by
  have ht := ((r6_exact H (1/4+7/100000)).times (r6_exact H 0.24970)).raise
    (b:= -(3/100000:ℝ)+0.4999) (by norm_num)
  calc
    _ = (H:ℝ)^(1/4+7/100000:ℝ)*((K:ℝ)*Real.sqrt F)*Real.sqrt ((F:ℝ)*B) := by
      rw [Real.sqrt_mul (by positivity)]
      rw [show ∀ u x y z : ℝ, u*(x*y)*(y*z) = u*y^2*x*z from
        fun _ _ _ _ => by ring,Real.sq_sqrt (by positivity)]
    _ ≤ (H:ℝ)^(1/4+7/100000:ℝ)*(H:ℝ)^(0.24970:ℝ)*Real.sqrt ((F:ℝ)*B) := by
      have := s.dual
      gcongr
    _ ≤ (H:ℝ)^(-(3/100000:ℝ)+0.4999)*Real.sqrt ((F:ℝ)*B) :=
      mul_le_mul_of_nonneg_right ht.le (Real.sqrt_nonneg _)
    _ ≤ _ := by
      rw [Real.rpow_add r6_pos,mul_assoc]
      exact mul_le_mul_of_nonneg_left s.cov (by positivity)

private theorem price_tail (s : Scales H L F C K B) (γ : ℕ) (hg : 0 < γ) :
    (H:ℝ)^(-(10:ℝ)) ≤ (C:ℝ)/K*((H:ℝ)^(-(3/100000:ℝ))*C*γ) := by
  have hK : (0:ℝ) < K := by exact_mod_cast s.kp
  have hC : (1:ℝ) ≤ C := by exact_mod_cast s.cp
  have hG : (1:ℝ) ≤ γ := by exact_mod_cast hg
  have hp : (0:ℝ) < H := r6_pos
  have h₁ : (H:ℝ)^(-(1:ℝ)) ≤ (C:ℝ)/K := by
    rw [Real.rpow_neg hp.le,Real.rpow_one,← one_div]
    exact (one_div_le_one_div_of_le hK (by exact_mod_cast s.kh)).trans
      (div_le_div_of_nonneg_right hC hK.le)
  calc
    _ ≤ (H:ℝ)^(-(1:ℝ)+ -(3/100000)) := r6_mono (by norm_num)
    _ = (H:ℝ)^(-(1:ℝ))*((H:ℝ)^(-(3/100000:ℝ))*1*1) := by
      rw [Real.rpow_add hp,mul_one,mul_one]
    _ ≤ _ := by gcongr

theorem Scales.price (s : Scales H L F C K B) (γ : ℕ) (hg : 0 < γ) :
    Price H F C K γ B := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast s.kp
  have hγ : (1:ℝ) ≤ γ := by exact_mod_cast hg
  have hb := s.bp
  have hbk := s.bk
  have hpow : (K:ℝ) ≤ (K:ℝ)^2 :=
    le_self_pow₀ hk (by decide)
  have hbig : (K:ℝ)^2 ≤ (K:ℝ)^2*γ := le_mul_of_one_le_right (by positivity) hγ
  have hB₂ : B^2 ≤ (K:ℝ)^2 := pow_le_pow_left₀ hb.le hbk _
  have hfirst : (0:ℝ) ≤ C*B*γ/K := by positivity
  have hsecond : (0:ℝ) ≤ (K:ℝ)^2*γ := by positivity
  have hroot := root_term s
  refine ⟨small_terms s (by norm_num) ?_,?_,small_terms s (by norm_num) ?_,?_,
    small_terms s le_rfl ?_,small_terms s le_rfl ?_,price_tail s γ hg⟩
  · linarith only [hB₂,hbig,hsecond]
  · have hrt : Real.sqrt K*B ≤ (K:ℝ)*Real.sqrt B := by
      calc
        _ = Real.sqrt K * Real.sqrt B * Real.sqrt B := by
          rw [mul_assoc,Real.mul_self_sqrt hb.le]
        _ ≤ Real.sqrt K * Real.sqrt K * Real.sqrt B := by gcongr
        _ = _ := by rw [Real.mul_self_sqrt (by positivity)]
    have hh := r6_mono (H:=H)
      (show (1/4+3/100000:ℝ) ≤ 1/4+7/100000 by norm_num)
    calc
      _ = (H:ℝ)^(1/4+3/100000:ℝ)*F*(Real.sqrt K*B) := by ring
      _ ≤ (H:ℝ)^(1/4+7/100000:ℝ)*F*((K:ℝ)*Real.sqrt B) := by gcongr
      _ ≤ _ := by
        rw [← mul_assoc]
        exact hroot.trans (le_mul_of_one_le_right (by positivity) hγ)
  · linarith only [hpow,hbig,hfirst,hsecond]
  · have hrt : Real.sqrt γ ≤ γ :=
      (Real.sqrt_le_left (by positivity)).mpr (le_self_pow₀ hγ (by decide))
    exact mul_le_mul hroot hrt (by positivity) (by positivity)
  · have hu : B^2*γ/K ≤ (K:ℝ)^2*γ := by
      exact (div_le_self (by positivity) hk).trans (mul_le_mul_of_nonneg_right hB₂
        (by positivity))
    linarith only [hu,hbk,hpow,hbig,hfirst]
  · linarith only [hbk,hpow,hbig,hfirst,hsecond]

end BB.WinFirst
end

end

/- ProfilePair -/
section

/-! Arithmetic and scale conditions when two odd squarefree factors are split
at their common divisor. -/
open Finset BB.Second BB.WinFirst
noncomputable section
namespace BB.Profile

variable {H A F C K : ℕ} {B : ℝ}

theorem window_pair_lengths (hH : 100 ≤ H) (h : Scales H A F C K B) :
    8*C ≤ H^3 ∧ ⌈10^10*(C:ℝ)/B⌉₊ ≤ H^10 ∧
      ⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊ ≤ H^10 := by
  have h₀ : 100 ≤ (H:ℝ) := by exact_mod_cast hH
  have h₁ : 1 ≤ (H:ℝ) := by linarith
  have hb := h.bp
  have hk : (K:ℝ) ≤ H := by exact_mod_cast h.kh
  have hc : (C:ℝ) ≤ H := by exact_mod_cast h.ch
  have hE : ((H:ℝ)^(1/10^9:ℝ))^100 ≤ (H:ℝ) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_le h₁
      (show (1/10^9:ℝ) * ↑(100:ℕ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  refine ⟨?_, Nat.ceil_le.mpr ?_, Nat.ceil_le.mpr ?_⟩
  · calc
      8*C ≤ H*H := Nat.mul_le_mul (by omega) h.ch
      _ = H^2 := by ring
      _ ≤ H^3 := Nat.pow_le_pow_right (by omega) (by decide)
  · have hten : (10:ℝ)^10 ≤ (H:ℝ)^5 := by
      calc
        _ = (100:ℝ)^5 := by norm_num
        _ ≤ _ := by gcongr
    rw [Nat.cast_pow]
    calc
      _ ≤ 10^10*(C:ℝ)*((H:ℝ)^(1/10^9:ℝ))^100 := by
        rw [div_le_iff₀ hb,mul_assoc (10^10*(C:ℝ))]
        exact le_mul_of_one_le_right (by positivity) h.eb
      _ ≤ (H:ℝ)^5*H*H := by gcongr
      _ = (H:ℝ)^7 := by ring
      _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)
  · rw [Nat.cast_pow]
    have he : (H:ℝ)^(1/10^9:ℝ) ≤ H :=
      (Real.rpow_le_rpow_of_exponent_le h₁
        (show (1/10^9:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
    calc
      _ ≤ (H:ℝ)*H := by gcongr
      _ = (H:ℝ)^2 := by ring
      _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)

theorem PacketData.window_of_pair {γ a b e u J : ℕ} (hH : 100 ≤ H)
    (h : Scales H A F C K B) (hg : 0 < γ) (hh : Odd (γ*a*b))
    (hc : A.Coprime (γ*a*b)) (hab : a.Coprime b) (hag : a.Coprime γ)
    (hsq : Squarefree a)
    (ha : K ≤ γ*a) (ha' : γ*a ≤ 2*K) (hb : K ≤ γ*b) (hb' : γ*b ≤ 2*K)
    (he : e ∈ Icc 1 (8*C)) (hu : u ∈ Icc 1 (8*C))
    (hcop : (e*u).Coprime (γ*a*b)) (hj : J ∈ a.divisors) :
    PacketData H A F ⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊ γ a b e u J (a/J) (γ*b*J)
      ⌈10^10*(C:ℝ)/B⌉₊ B C K := by
  have hd := (Nat.mem_divisors.mp hj).1
  have hj' := Nat.pos_of_mem_divisors hj
  have hr : a/J*J = a := Nat.div_mul_cancel hd
  have hp : a/J*(γ*b*J) = γ*a*b := by
    calc
      _ = γ*(a/J*J)*b := by ring
      _ = _ := by rw [hr]
  have hodd : Odd (a/J*(γ*b*J)) := hp.symm ▸ hh
  have hdiv : a/J ∣ a := Nat.div_dvd_of_dvd hd
  have hrc : (a/J).Coprime (γ*b*J) :=
    (((hag.mul_right hab).of_dvd_left hdiv).mul_right
      (Nat.coprime_of_squarefree_mul (by rw [hr]; exact hsq)))
  have hrecp : (a/J).Coprime e := by
    rw [←hp] at hcop
    exact (Nat.coprime_mul_iff_left.mp (hcop.coprime_mul_right.symm)).1
  have hl : ((γ*a*b:ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ) := by
    refine le_trans ?_ h.level
    have hbb : b ≤ 2*K := (Nat.le_mul_of_pos_left _ hg).trans hb'
    rw [sq]
    exact_mod_cast Nat.mul_le_mul ha' hbb
  refine ⟨h.lp,h.lh,h.fp,h.fh,?_,?_,(mem_Icc.mp he).1,
    (mem_Icc.mp he).2.trans (window_pair_lengths hH h).1,(mem_Icc.mp hu).1,hj',hg,h.bp,
    h.bk,?_,?_,h.lo,h.hi,(Nat.odd_mul.mp hodd).1,(Nat.odd_mul.mp hodd).2,
    hrc,by rwa [hp],hrecp,by rwa [hp],hr,rfl,?_,?_,?_,?_,h.eb,h.mh,Nat.le_ceil _⟩
  · exact_mod_cast h.kp
  · exact_mod_cast h.kh
  · exact_mod_cast h.cp
  · exact_mod_cast h.ch.trans (Nat.le_self_pow (by decide : 3 ≠ 0) H)
  · exact_mod_cast ha
  · exact_mod_cast ha'
  · exact_mod_cast hb
  · exact_mod_cast hb'

theorem window_pair_scale {H A F C K d d' : ℕ} {B : ℝ} (hH : 100 ≤ H)
    (hSc : Scales H A F C K B)
    (hd : K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ A.Coprime d ∧ Squarefree d)
    (hd' : K ≤ d' ∧ d' ≤ 2*K ∧ Odd d' ∧ A.Coprime d' ∧ Squarefree d') :
    let M := ⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊
    ∃ γ a b Ymax : ℕ, γ = d.gcd d' ∧ γ*a = d ∧ γ*b = d' ∧
      Ymax = ⌈10^10*(C:ℝ)/B⌉₊ ∧
      0 < γ ∧ 0 < a ∧ 0 < b ∧ 0 < A ∧ 0 < F ∧ 0 < B ∧ 0 < (C:ℝ) ∧ 0 < (K:ℝ) ∧
      a.Coprime b ∧ a.Coprime γ ∧ Squarefree a ∧
      A ≤ H ∧ a ≤ H ∧ 8*C ≤ H^10 ∧ Ymax ≤ H^10 ∧ M ≤ H^10 ∧
      8*(C:ℝ) ≤ (↑(8*C:ℕ):ℝ) ∧ 10^10*(C:ℝ)/B ≤ Ymax ∧
      (∀ e ∈ Icc 1 (8*C), ∀ u ∈ Icc 1 (8*C), Nat.Coprime (e*u) (γ*a*b) →
        vPart e u A ≤ F → u ≤ M → ∀ J ∈ a.divisors,
          PacketData H A F M γ a b e u J (a/J) (γ*b*J) Ymax B C K) := by
  let γ := d.gcd d'
  let a := d / γ
  let b := d' / γ
  have hg : 0 < γ := Nat.gcd_pos_of_pos_left d' (hSc.kp.trans_le hd.1)
  have ha : γ*a = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d d')
  have hb : γ*b = d' := Nat.mul_div_cancel' (Nat.gcd_dvd_right d d')
  have had : a ∣ d := ⟨γ,by rw [mul_comm,ha]⟩
  have hbd : b ∣ d' := ⟨γ,by rw [mul_comm,hb]⟩
  have hγa : a.Coprime γ :=
    (Nat.coprime_of_squarefree_mul (show Squarefree (γ*a) from ha.symm ▸ hd.2.2.2.2)).symm
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have hsq : Squarefree a := Squarefree.squarefree_of_dvd had hd.2.2.2.2
  have hodd : Odd (γ*a*b) := by
    rw [ha]
    exact hd.2.2.1.mul (hd'.2.2.1.of_dvd_nat hbd)
  have hcop : A.Coprime (γ*a*b) := by
    rw [ha]
    exact hd.2.2.2.1.mul_right (hd'.2.2.2.1.of_dvd_right hbd)
  have hm : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
  have hL : (2*K)^2 ≤ H := by
    have h := hSc.level.trans ((Real.rpow_le_rpow_of_exponent_le hm
      (show (1/2:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))
    exact_mod_cast h
  have hdp := hSc.kp.trans_le hd.1
  have hdp' := hSc.kp.trans_le hd'.1
  have haH : a ≤ H :=
    (Nat.le_of_dvd hdp had).trans (hd.2.1.trans
      ((Nat.le_self_pow (by decide : 2 ≠ 0) (2*K)).trans hL))
  obtain ⟨hc,hy,hm'⟩ := window_pair_lengths hH hSc
  dsimp only
  refine ⟨γ, a, b, ⌈10^10*(C:ℝ)/B⌉₊,rfl,ha,hb,rfl,hg,Nat.pos_of_dvd_of_pos had hdp,
    Nat.pos_of_dvd_of_pos hbd hdp',hSc.lp,hSc.fp,hSc.bp,?_,?_,hab,hγa,hsq,hSc.lh,haH,
    hc.trans (Nat.pow_le_pow_right (by omega) (by decide)),hy,hm',?_,Nat.le_ceil _,?_⟩
  · exact_mod_cast hSc.cp
  · exact_mod_cast hSc.kp
  · exact_mod_cast (le_refl (8*C))
  · intro e he u hu heu _ _ J hJ
    exact PacketData.window_of_pair hH hSc hg hodd hcop hab hγa hsq
      (by rw [ha]; exact hd.1) (by rw [ha]; exact hd.2.1)
      (by rw [hb]; exact hd'.1) (by rw [hb]; exact hd'.2.1) he hu heu hJ

end BB.Profile
end

end

/- FirstFull -/
section

open Finset Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap ContDiff
noncomputable section

open Filter
namespace BB.WinFirst


private theorem factor_cost {K d d' : ℕ} (hK : 0 < K) (hd : d ≤ 2*K) (hd' : d' ≤ 2*K)
    (v : ℝ) (n : ℕ) :
    (1 + |v * ((d:ℝ)/K)| + |v * ((d':ℝ)/K)|)^n ≤ 4^n * (1+|v|)^n := by
  have hp : (0:ℝ) < K := by exact_mod_cast hK
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [abs_mul,abs_mul v,abs_of_nonneg (show 0 ≤ (d:ℝ)/K by positivity),
    abs_of_nonneg (show 0 ≤ (d':ℝ)/K by positivity)]
  have hh : (d:ℝ)/K ≤ 2 := (div_le_iff₀ hp).mpr (by exact_mod_cast hd)
  have hh' : (d':ℝ)/K ≤ 2 := (div_le_iff₀ hp).mpr (by exact_mod_cast hd')
  linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg v),
    mul_le_mul_of_nonneg_left hh' (abs_nonneg v)]

theorem full_bound :
    ∃ n : ℕ, ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {B : ℝ} {t : ℤ} {d d' : ℕ},
      Scales H L F C K B → |t| = 1 →
      (K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
      (K ≤ d' ∧ d' ≤ 2*K ∧ Odd d' ∧ L.Coprime d' ∧ Squarefree d') →
      ∀ v : ℝ, ‖fullOpen L F C K t v B d d' ⌈(H:ℝ)^(1/10^9:ℝ)*K⌉₊‖ ≤
      4^n*((1+|v|)^n * ((H:ℝ)^(1/4+7/100000:ℝ) * F * K * Real.sqrt B * Real.sqrt (d.gcd d':ℕ))) := by
  obtain ⟨n,hn⟩ := Second.before_profile w (𝓕 g₀) w_support
  refine ⟨n,?_⟩
  filter_upwards [hn, eventually_ge_atTop 100] with H hh hH L F C K B t d d' s ht hd hd' v
  obtain ⟨γ,a,b,Ymax,hg,ha,hb,_,hγ,haP,hbP,hA,hF,hB,hC,hK,
    hab,hag,hsq,hAH,haH,hCH,hYH,hMH,h8,h10,hpacket⟩ := Profile.window_pair_scale hH s hd hd'
  have hY : 10^9 * ((8*C:ℕ):ℝ) / B ≤ Ymax :=
    (div_le_div_of_nonneg_right (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) C]) hB.le).trans h10
  have hz := hh hγ haP hbP hA hF hB hC hK ht hab hag hsq hAH haH hCH hYH hMH h8 h10 hpacket
    (v*((d:ℝ)/K)) (v*((d':ℝ)/K))
  have hx := fullOpen_before L F C K t v hB γ a b ⌈(H:ℝ)^(1/10^9:ℝ)*K⌉₊ Ymax hY
  rw [ha,hb] at hx
  rw [hx,← hg]
  refine hz.trans ?_
  have hcost := factor_cost s.kp hd.2.1 hd'.2.1 v n
  rw [show (0.00007:ℝ)=7/100000 by norm_num]
  apply le_trans _ (le_of_eq (show ((H:ℝ)^(1/4+7/100000:ℝ)*(4^n*(1+|v|)^n)*F*K*Real.sqrt B*Real.sqrt γ) = _ by ring))
  gcongr

end BB.WinFirst
end

end
