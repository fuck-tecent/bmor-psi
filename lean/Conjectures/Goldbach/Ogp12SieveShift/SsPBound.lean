import Conjectures.Goldbach.Ogp12SieveShift.SsPCount
import Conjectures.Goldbach.Ogp12SieveShift.SsPSelberg
import Conjectures.Goldbach.Ogp12SieveShift.SsBasis
import Conjectures.Goldbach.Ogp12SieveShift.SsChi
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianPNT

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
namespace SComp
open Finset Filter GaussianChen Ogp12ErdosTotal_aux
open scoped Classical
noncomputable section

variable {U q X : ℕ} {c : ℤ} {z : ℝ}

def cut (c : ℤ) (z : ℝ) (U : ℕ) :=
  Real.log ((U:ℝ)+1) - ∑ p ∈ U.primesLE, ssGate z c p * Real.log p - ssDenomError

def massQ (X q : ℕ) (c : ℤ) := 4 * gTheta X * ((1-ssH0 q)*ssG c q)

def mainQ (X q U : ℕ) (c : ℤ) (z : ℝ) :=
  massQ X q c * (∏ p ∈ U.primesLE.erase q, (1-ssRisk z c p)) /
    (cut c z U * (∏ p ∈ U.primesLE, (1-1/(p:ℝ))))

lemma massQ_nonneg (hq : q.Prime) : 0 ≤ massQ X q c :=
  mul_nonneg (mul_nonneg (by norm_num) (gTheta_nonneg X))
    (mul_nonneg (sub_nonneg.mpr (ssH0_mem hq).2.le) (ssG_mem c hq).1)

lemma gates (hz : z ≤ (U:ℝ)+1) :
    U.primesLE.filter (fun p : ℕ => (p:ℝ) < z) = ssPr z := by
  ext p
  rw [mem_filter,mem_ssPr]
  constructor
  · intro h
    exact ⟨Nat.prime_of_mem_primesLE h.1,h.2⟩
  · intro h
    have hp : p < U+1 := by exact_mod_cast (h.2.trans_le hz)
    rw [Nat.mem_primesLE]
    exact ⟨by have := Nat.le_of_lt_succ hp; have := h.1; tauto,h.2⟩

lemma gate_prod (c : ℤ) (hz : z ≤ (U:ℝ)+1) :
    (∏ p ∈ U.primesLE, (1-ssGate z c p)) = ssV c z := by
  rw [ssV,← gates hz,prod_filter]
  apply prod_congr rfl
  intro p _
  unfold ssGate
  split <;> simp

lemma gate_sum (c : ℤ) (hz : z ≤ (U:ℝ)+1) :
    (∑ p ∈ U.primesLE, ssGate z c p * Real.log p) =
      ∑ p ∈ ssPr z, ssG c p * Real.log p := by
  rw [← gates hz,sum_filter]
  apply sum_congr rfl
  intro p _
  unfold ssGate
  split <;> simp

lemma risk_remove (hq : q.Prime) (hqz : z ≤ q) :
    (1 - ssH0 q)*(∏ p ∈ U.primesLE.erase q, (1-ssRisk z c p)) ≤
      (∏ p ∈ U.primesLE, (1-ssRisk z c p)) := by
  by_cases h : q ∈ U.primesLE
  · have he : ssRisk z c q = ssH0 q := by
      simp [ssRisk,ssGate,not_lt.mpr hqz]
    rw [← he, mul_prod_erase _ (fun p => 1-ssRisk z c p) h]
  · rw [erase_eq_of_notMem h]
    exact mul_le_of_le_one_left
      (prod_nonneg (fun p hp => sub_nonneg.mpr
        (ssRisk_mem z c (Nat.prime_of_mem_primesLE hp)).2.le))
      (sub_le_self _ (ssH0_mem hq).1.le)

lemma main_compare (hq : q.Prime) (hqz : z ≤ q) (hz : z ≤ (U:ℝ)+1)
    (hcut : 0 < cut c z U) :
    mainQ X q U c z ≤
      4*gTheta X*ssG c q*ssV c z*ssHprod U / cut c z U := by
  have hp : 0 < ∏ p ∈ U.primesLE, (1-1/(p:ℝ)) :=
    prod_pos (fun p hp => sub_pos.mpr (basic_mem (Nat.prime_of_mem_primesLE hp)).2)
  have hnn : 0 ≤ 4*gTheta X*ssG c q :=
    mul_nonneg (mul_nonneg (by norm_num) (gTheta_nonneg X)) (ssG_mem c hq).1
  have hr : (∏ p ∈ U.primesLE, (1-ssRisk z c p)) =
      (∏ p ∈ U.primesLE, (1-ssH0 p)) * ssV c z := by
    rw [← gate_prod c hz,← prod_mul_distrib]
    apply prod_congr rfl
    intro p _
    unfold ssRisk
    ring
  have he := mul_le_mul_of_nonneg_left (risk_remove (U:=U) (c:=c) hq hqz) hnn
  rw [hr] at he
  unfold mainQ massQ ssHprod
  rw [prod_div_distrib]
  field_simp
  linarith only [he]

lemma theta_up : ∀ᶠ X : ℕ in atTop, gTheta X ≤ 1.00001 * X := by
  obtain ⟨C,hC,h⟩ := gTheta_error 1 one_pos
  filter_upwards [eventually_ge_atTop 2,ssLog.eventually (eventually_ge_atTop (100000*C))]
    with X hx hl
  have hl' : 0 < Real.log X := by linarith
  have h' := (le_abs_self _).trans (h X hx)
  rw [Real.rpow_one] at h'
  have hm : C * X / Real.log X ≤ 0.00001 * X := by
    apply (div_le_iff₀ hl').mpr
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg X : (0:ℝ) ≤ X)]
  linarith

lemma hprod_up : ∀ᶠ U : ℕ in atTop, ssHprod U ≤
    1.00001 * (psi 1 * (Real.pi / 4)) := by
  have h : 0 < psi 1 * (Real.pi / 4) := by have := psi_one.1; positivity
  exact ((tendsto_order.mp ssHprod_lim).2 (1.00001 * (psi 1 * (Real.pi / 4)))
    (by linarith)).mono (fun _ h => h.le)

lemma scale_compare {L V G P t B Y D E : ℝ}
    (hl : 0 < L) (hv : 0 ≤ V) (hg : 0 ≤ G) (hp : 0 < P) (hb : 0 ≤ B)
    (ht : 0 ≤ t) (hd : 0 < D) (he : 0 < E)
    (h₁ : t ≤ 1.00001 * Y) (h₂ : 2*P*Y ≤ 1.00001*B*L^2)
    (h₃ : D*L ≤ 2*1.00007*E) (A : ℝ) (h₄ : A ≤ 1.00001 * P) :
    4*t*G*V*A/E ≤ (4*0.9999*L) * (B*V*(G*(1.00030/D))) := by
  have h₅ : t*A ≤ (1.00001*Y)*(1.00001*P) :=
    (mul_le_mul_of_nonneg_left h₄ ht).trans
      (mul_le_mul_of_nonneg_right h₁ (by positivity))
  have h₆ : (4*t*G*V*A)*D ≤ (4*0.9999*L) * (B*V*(G*1.00030)) * E := by
    have h₇ : t*A ≤ 1.00001^3/2*(B*L^2) := by linarith only [h₅,h₂]
    have h₈ : t*A*D ≤ 0.9999*L * (B*1.00030)*E := by
      have h₈₁ := mul_le_mul_of_nonneg_right h₇ hd.le
      have h₈₂ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ B*L by positivity)
      linarith only [h₈₁,h₈₂,show 0 ≤ B*L*E by positivity]
    linarith only [mul_le_mul_of_nonneg_right h₈ (mul_nonneg hg hv)]
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc]
  exact (div_le_div_iff₀ he hd).mpr h₆

end
end SComp
end Conjectures.Goldbach.Ogp12SieveShift_aux

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
namespace SComp
open Finset Filter GaussianChen Ogp12ErdosTotal_aux
open scoped Classical
noncomputable section

variable {U q X : ℕ} {c : ℤ} {t : ℝ}

def width (t : ℝ) := (1/2-t-0.00001)/2

def gap (t : ℝ) := 1/2-2/56-t

lemma t_range (hx : (1:ℝ) < X) (hq : q.Prime)
    (hl : ssW X ≤ q) (hu : (q:ℝ) < ssY X) :
    Real.log q / Real.log X ∈ Set.Icc (0.102:ℝ) 0.289 := by
  have hx' : (0:ℝ) < X := by linarith
  have hq' : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hl' := Real.log_le_log (Real.rpow_pos_of_pos hx' _) hl
  have hu' := Real.log_le_log hq' hu.le
  unfold ssY at hu'
  rw [Real.log_rpow hx'] at hl' hu'
  exact ⟨(le_div_iff₀ (Real.log_pos hx)).mpr hl',(div_le_iff₀ (Real.log_pos hx)).mpr hu'⟩

lemma width_bounds (ht : t ∈ Set.Icc (0.102:ℝ) 0.289) :
    0.1 ≤ width t ∧ width t ≤ 0.30 ∧ 0.17 ≤ gap t := by
  obtain ⟨hl,hu⟩ := ht
  unfold width gap
  constructor
  · linarith
  constructor <;> linarith

lemma size_width (hx : (1:ℝ) < X) (hq : q.Prime)
    (he : t = Real.log q / Real.log X) (hu : (U:ℝ) ≤ (X:ℝ)^(width t)) :
    (q:ℝ)*U^2 ≤ (X:ℝ)^(0.49999:ℝ) := by
  have hx' : (0:ℝ) < X := by linarith
  have ht : (q:ℝ) = (X:ℝ)^t := by
    rw [he,Real.rpow_def_of_pos hx',mul_comm,div_mul_cancel₀ _ (Real.log_pos hx).ne']
    exact (Real.exp_log (by exact_mod_cast hq.pos : (0:ℝ) < q)).symm
  calc
    _ ≤ (q:ℝ) * ((X:ℝ)^(width t))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) (by positivity)
    _ = _ := by
      rw [ht,sq,← Real.rpow_add hx',← Real.rpow_add hx']
      congr 1
      unfold width
      ring

lemma error_width (hx : (1:ℝ) < X) (hq : q.Prime) (hl : 1 ≤ Real.log X)
    (hu : (q:ℝ)*U^2 ≤ (X:ℝ)^(0.49999:ℝ)) :
    (X:ℝ)^((1:ℝ)/2+2*0.000001)*U^2 ≤
      (4*0.9999*Real.log X)*((X:ℝ)^(0.999995:ℝ)/q) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq.pos
  rw [← mul_div_assoc,le_div_iff₀ hq']
  calc
    _ = (X:ℝ)^((1:ℝ)/2+2*0.000001) * ((q:ℝ)*U^2) := by ring
    _ ≤ (X:ℝ)^((1:ℝ)/2+2*0.000001) * (X:ℝ)^(0.49999:ℝ) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ (X:ℝ)^(0.999995:ℝ) := by
      rw [← Real.rpow_add (by linarith : (0:ℝ) < X)]
      exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)

lemma cut_width (hc : c ≠ 0) :
    ∀ᶠ X : ℕ in atTop, ∀ t ∈ Set.Icc (0.102:ℝ) 0.289, ∀ U : ℕ,
      (X:ℝ)^(width t) < (U:ℝ)+1 →
      ssZ X ≤ (U:ℝ)+1 ∧ 0 < cut c (ssZ X) U ∧
        gap t * Real.log X ≤ 2*1.00007*cut c (ssZ X) U := by
  obtain ⟨C,_,hb⟩ := ssG_log_bound hc
  filter_upwards [eventually_ge_atTop 2,ssLog.eventually
    (eventually_ge_atTop (2000000*(C+ssDenomError)))] with X hx hl
  intro t ht U hu
  obtain ⟨ht',_,hg⟩ := width_bounds ht
  have hx1 : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hx' : (0:ℝ) < X := by linarith
  have hxL := Real.log_pos hx1
  have hzu : ssZ X ≤ (U:ℝ)+1 :=
    (Real.rpow_le_rpow_of_exponent_le hx1.le (show 1/56 ≤ width t by linarith)).trans hu.le
  have hs := hb (ssZ X) (Real.one_le_rpow hx1.le (by norm_num : (0:ℝ) ≤ 1/56))
    (ssPr (ssZ X)) (fun p hp => ⟨(mem_ssPr.mp hp).1,(mem_ssPr.mp hp).2.le⟩)
  unfold ssZ at hs
  rw [Real.log_rpow hx'] at hs
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hx' _) hu.le
  rw [Real.log_rpow hx'] at hlog
  have hg' := mul_le_mul_of_nonneg_right hg hxL.le
  refine ⟨hzu,?_⟩
  unfold cut
  rw [gate_sum c hzu]
  unfold ssZ
  unfold width at hlog
  unfold gap at hg' ⊢
  constructor <;> linarith only [hl,hs,hlog,hg',hxL]

end
end SComp
end Conjectures.Goldbach.Ogp12SieveShift_aux
