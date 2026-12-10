import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared10
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared4
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared6
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared9
import Mathlib

section

namespace B33RecordKernel
open Finset Filter MeasureTheory B33RecordWave B33FourierSupport
open scoped Topology
noncomputable section

def kernel (S : Set ℝ) (h : ℤ) : ℂ :=
  ∫ t in (0:ℝ)..1,S.indicator (fun x => E ((h:ℝ)*x)) t

def mask (S : Set ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  S.indicator (fun x => E (-(n:ℝ)*x)) t

def pairForm (S : Set ℝ) (n : ℕ) (R T : Finset Record) : ℂ :=
  ∑ r∈R,∑ s∈T,(weight r:ℂ)*(weight s:ℂ)*kernel S ((r.1:ℤ)+s.1-n)

theorem mask_norm (S : Set ℝ) (n : ℕ) (t : ℝ) : ‖mask S n t‖ ≤ 1 := by
  classical
  by_cases ht : t∈S <;> simp [mask,ht,E_norm]

theorem mask_integrable (S : Set ℝ) (hS : MeasurableSet S) (n : ℕ) :
    IntervalIntegrable (mask S n) volume 0 1 := by
  unfold mask
  have hf : IntervalIntegrable (fun x : ℝ => E (-(n:ℝ)*x)) volume 0 1 :=
    (E_cont.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  exact ⟨hf.1.indicator hS,hf.2.indicator hS⟩

theorem term_identity (S : Set ℝ) (n : ℕ) (r s : Record) :
    (weight r:ℂ)*(weight s:ℂ)*kernel S ((r.1:ℤ)+s.1-n) =
      ∫ t in (0:ℝ)..1,mask S n t*
        ((weight r:ℂ)*E ((r.1:ℝ)*t))*((weight s:ℂ)*E ((s.1:ℝ)*t)) := by
  classical
  unfold kernel
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  by_cases ht : t∈S
  · simp only [Set.indicator_of_mem ht,mask]
    have he : E ((((r.1:ℤ)+s.1-n:ℤ):ℝ)*t) =
        E (-(n:ℝ)*t)*E ((r.1:ℝ)*t)*E ((s.1:ℝ)*t) := by
      rw [← E_add,← E_add]
      congr 1
      push_cast
      ring
    rw [he]
    ring
  · simp [mask,ht]

theorem pairForm_eq_integral (S : Set ℝ) (hS : MeasurableSet S) (n : ℕ)
    (R T : Finset Record) :
    pairForm S n R T = ∫ t in (0:ℝ)..1,mask S n t*recordWave R t*recordWave T t := by
  have hint (r s : Record) : IntervalIntegrable (fun t => mask S n t*
      ((weight r:ℂ)*E ((r.1:ℝ)*t))*((weight s:ℂ)*E ((s.1:ℝ)*t))) volume 0 1 := by
    apply IntervalIntegrable.mul_continuousOn
    · apply IntervalIntegrable.mul_continuousOn (mask_integrable S hS n)
      exact (continuous_const.mul (E_cont.comp (continuous_const.mul continuous_id))).continuousOn
    · exact (continuous_const.mul (E_cont.comp (continuous_const.mul continuous_id))).continuousOn
  unfold pairForm
  simp_rw [term_identity]
  calc
    _ = ∑ r∈R,∫ t in (0:ℝ)..1,∑ s∈T,mask S n t*
          ((weight r:ℂ)*E ((r.1:ℝ)*t))*((weight s:ℂ)*E ((s.1:ℝ)*t)) := by
      apply sum_congr rfl
      intro r hr
      rw [intervalIntegral.integral_finsetSum]
      intro s hs
      exact hint r s
    _ = ∫ t in (0:ℝ)..1,∑ r∈R,∑ s∈T,mask S n t*
          ((weight r:ℂ)*E ((r.1:ℝ)*t))*((weight s:ℂ)*E ((s.1:ℝ)*t)) := by
      rw [intervalIntegral.integral_finsetSum]
      intro r hr
      simpa only [Finset.sum_fn] using IntervalIntegrable.sum T (fun s hs => hint r s)
    _ = _ := by
      congr 1
      funext t
      unfold recordWave
      calc
        _ = mask S n t*(∑ r∈R,∑ s∈T,
            ((weight r:ℂ)*E ((r.1:ℝ)*t))*((weight s:ℂ)*E ((s.1:ℝ)*t))) := by
          simp only [mul_sum,mul_assoc]
        _ = _ := by rw [← sum_mul_sum]; ring

theorem short_records_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,∀ b lo hi U lo' hi' U' A' B' : ℕ,b ≤ B33ShortBranch.B n →
      ∀ S : Set ℝ,MeasurableSet S →
      ‖pairForm S n (capped n lo hi U (B33ShortBranch.A n) b)
        (capped n lo' hi' U' A' B')‖ ≤ ε*n := by
  filter_upwards [B33ShortBranch.short_branch_small ε hε,eventually_ge_atTop 1] with n hn hn1
  intro b lo hi U lo' hi' U' A' B' hb S hS
  rw [pairForm_eq_integral S hS n,
    show recordWave (capped n lo hi U (B33ShortBranch.A n) b) =
      wave (Icc 1 (B33ShortBranch.A n*b))
        (fun m => (B33ArithmeticSupport.coeff m lo hi U (B33ShortBranch.A n) b:ℂ)) by
      funext t
      exact support_restriction n lo hi U (B33ShortBranch.A n) b
        (B33ShortBranch.support_size hn1 hb).2 t,
    show recordWave (capped n lo' hi' U' A' B') =
      wave (Icc 1 n) (fun m => (B33ArithmeticSupport.coeff m lo' hi' U' A' B':ℂ)) by
      funext t
      rw [capped_eq_coeff,range_eq_Icc]]
  exact hn b lo hi U lo' hi' U' A' B' hb (mask S n) (mask_norm S n)

end
end B33RecordKernel

end

section

namespace B33WideIntegral
open Finset Complex Real Set Filter MeasureTheory HalfW T33
open B33RecordKernel B33FrozenData B33CappedSetup B33CappedMix B33CappedMixEnergy
open scoped Topology
noncomputable section

def Wi (n : ℕ) (G : ℝ → ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1,mask (W n) n t*G t

theorem W_eq_wide (n : ℕ) : W n=wideW (pB2 n) (pr n) := by
  ext t
  have hrad (q : ℕ) : (H n:ℝ)/((q:ℝ)*(n:ℝ))=pr n/q := by
    change ((256*pB2 n*(Nat.log 2 (n+2))^2:ℕ):ℝ)/((q:ℝ)*(n:ℝ))=
      (((256*pB2 n*(Nat.log 2 (n+2))^2:ℕ):ℝ)/n)/q
    rw [div_div,mul_comm (q:ℝ)]
  simp only [W,wideW,Set.mem_setOf_eq,hrad]
  rfl

theorem Wi_eq_indicator (n : ℕ) (G : ℝ → ℂ) :
    Wi n G=∫ t in (0:ℝ)..1,(W n).indicator (fun t => G t*ee (-(n:ℝ)*t)) t := by
  classical
  unfold Wi
  congr 1
  funext t
  by_cases ht : t∈W n
  · simp only [mask,Set.indicator_of_mem ht]
    change ee (-(n:ℝ)*t)*G t=G t*ee (-(n:ℝ)*t)
    ring
  · simp [mask,ht]

theorem Wi_integrable (n : ℕ) (G : ℝ → ℂ) (hG : Continuous G) :
    IntervalIntegrable (fun t => mask (W n) n t*G t) volume 0 1 :=
  (mask_integrable (W n) (W_measurable n) n).mul_continuousOn hG.continuousOn

theorem Wi_add (n : ℕ) (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G) :
    Wi n (fun t => F t+G t)=Wi n F+Wi n G := by
  unfold Wi
  simp_rw [mul_add]
  exact intervalIntegral.integral_add (Wi_integrable n F hF) (Wi_integrable n G hG)

theorem Wi_sub (n : ℕ) (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G) :
    Wi n (fun t => F t-G t)=Wi n F-Wi n G := by
  unfold Wi
  simp_rw [mul_sub]
  exact intervalIntegral.integral_sub (Wi_integrable n F hF) (Wi_integrable n G hG)

theorem Wi_const (n : ℕ) (c : ℂ) (F : ℝ → ℂ) :
    Wi n (fun t => c*F t)=c*Wi n F := by
  unfold Wi
  calc
    _ = ∫ t in (0:ℝ)..1,c*(mask (W n) n t*F t) := by congr 1; funext t; ring
    _ = _ := intervalIntegral.integral_const_mul c _

def U (n ca cb : ℕ) (z : Fin 3 → ℂ) (t : ℝ) : ℂ :=
  z 0*ST (pU n) (pB2 n) (pB3 n) n t+z 1*V n ca t+z 2*V n cb t

theorem U_cont (n ca cb : ℕ) (z : Fin 3 → ℂ) : Continuous (U n ca cb z) := by
  have he : U n ca cb z=fun t => 3*mixWave n ca cb z t := by
    funext t
    unfold U mixWave
    ring
  rw [he]
  exact continuous_const.mul (mixWave_cont n ca cb z)

theorem Wi_U_sq (n ca cb : ℕ) (z : Fin 3 → ℂ) :
    Wi n (fun t => U n ca cb z t^2)=9*Wi n (fun t => mixWave n ca cb z t^2) := by
  have he : (fun t => U n ca cb z t^2)=fun t => (9:ℂ)*mixWave n ca cb z t^2 := by
    funext t
    unfold U mixWave
    ring
  rw [he,Wi_const]

theorem unscaled_wide_small (hGRH : GRHyp) (hRH : RiemannHypothesis)
    (ca cb : ℕ → ℕ) (z : Fin 3 → ℂ) (hz : ∀ i,‖z i‖ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ,∀ n : ℕ,N ≤ n → ‖Wi n (fun t => U n (ca n) (cb n) z t^2)‖ ≤ ε*n := by
  obtain ⟨N,hN⟩ := mix_wide_small hGRH hRH ca cb z hz (ε/9) (by positivity)
  refine ⟨N,?_⟩
  intro n hn
  have hh : ‖Wi n (fun t => mixWave n (ca n) (cb n) z t^2)‖ ≤ ε/9*n := by
    rw [Wi_eq_indicator,W_eq_wide]
    exact hN n hn
  rw [Wi_U_sq,norm_mul,show ‖(9:ℂ)‖=(9:ℝ) by norm_num]
  nlinarith

def zBig : Fin 3 → ℂ := ![0,0,1]
def zMix : Fin 3 → ℂ := ![1,1,-1]
def zHigh : Fin 3 → ℂ := ![1,0,-1]
def zSmall : Fin 3 → ℂ := ![0,1,0]

theorem zBig_unit : ∀ i,‖zBig i‖ ≤ 1 := by intro i; fin_cases i <;> norm_num [zBig]
theorem zMix_unit : ∀ i,‖zMix i‖ ≤ 1 := by intro i; fin_cases i <;> norm_num [zMix]
theorem zHigh_unit : ∀ i,‖zHigh i‖ ≤ 1 := by intro i; fin_cases i <;> norm_num [zHigh]
theorem zSmall_unit : ∀ i,‖zSmall i‖ ≤ 1 := by intro i; fin_cases i <;> norm_num [zSmall]

def phi (n : ℕ) (t : ℝ) : ℂ :=
  V n (big n) t^2+2*V n (small n) t*ST (pU n) (pB2 n) (pB3 n) n t-
    2*V n (small n) t*V n (big n) t

theorem phi_polarization (n : ℕ) (t : ℝ) : phi n t=
    U n (small n) (big n) zBig t^2+U n (small n) (big n) zMix t^2-
      U n (small n) (big n) zHigh t^2-U n (small n) (big n) zSmall t^2 := by
  unfold phi U zBig zMix zHigh zSmall
  norm_num
  ring

theorem Wi_phi_split (n : ℕ) : Wi n (phi n)=
    Wi n (fun t => U n (small n) (big n) zBig t^2)+
    Wi n (fun t => U n (small n) (big n) zMix t^2)-
    Wi n (fun t => U n (small n) (big n) zHigh t^2)-
    Wi n (fun t => U n (small n) (big n) zSmall t^2) := by
  have hB : Continuous (fun t : ℝ => U n (small n) (big n) zBig t^2) :=
    (U_cont n (small n) (big n) zBig).pow 2
  have hM : Continuous (fun t : ℝ => U n (small n) (big n) zMix t^2) :=
    (U_cont n (small n) (big n) zMix).pow 2
  have hH : Continuous (fun t : ℝ => U n (small n) (big n) zHigh t^2) :=
    (U_cont n (small n) (big n) zHigh).pow 2
  have hA : Continuous (fun t : ℝ => U n (small n) (big n) zSmall t^2) :=
    (U_cont n (small n) (big n) zSmall).pow 2
  have hBM : Continuous (fun t : ℝ => U n (small n) (big n) zBig t^2+
      U n (small n) (big n) zMix t^2) := hB.add hM
  have hBMH : Continuous (fun t : ℝ => U n (small n) (big n) zBig t^2+
      U n (small n) (big n) zMix t^2-U n (small n) (big n) zHigh t^2) := hBM.sub hH
  rw [show phi n=(fun t => U n (small n) (big n) zBig t^2+
      U n (small n) (big n) zMix t^2-U n (small n) (big n) zHigh t^2-
      U n (small n) (big n) zSmall t^2) from funext (phi_polarization n)]
  rw [Wi_sub n _ _ hBMH hA,Wi_sub n _ _ hBM hH,
    Wi_add n _ _ hB hM]

theorem phi_wide_small (hGRH : GRHyp) (hRH : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ,∀ n : ℕ,N ≤ n → ‖Wi n (phi n)‖ ≤ ε*n := by
  obtain ⟨NB,hB⟩ := unscaled_wide_small hGRH hRH small big zBig zBig_unit (ε/4) (by positivity)
  obtain ⟨NM,hM⟩ := unscaled_wide_small hGRH hRH small big zMix zMix_unit (ε/4) (by positivity)
  obtain ⟨NH,hH⟩ := unscaled_wide_small hGRH hRH small big zHigh zHigh_unit (ε/4) (by positivity)
  obtain ⟨NA,hA⟩ := unscaled_wide_small hGRH hRH small big zSmall zSmall_unit (ε/4) (by positivity)
  refine ⟨max (max NB NM) (max NH NA),?_⟩
  intro n hn
  have hb := hB n (by omega)
  have hm := hM n (by omega)
  have hh := hH n (by omega)
  have ha := hA n (by omega)
  rw [Wi_phi_split]
  calc
    _ ≤ ‖Wi n (fun t => U n (small n) (big n) zBig t^2)+
        Wi n (fun t => U n (small n) (big n) zMix t^2)-
        Wi n (fun t => U n (small n) (big n) zHigh t^2)‖+
        ‖Wi n (fun t => U n (small n) (big n) zSmall t^2)‖ := norm_sub_le _ _
    _ ≤ (‖Wi n (fun t => U n (small n) (big n) zBig t^2)+
        Wi n (fun t => U n (small n) (big n) zMix t^2)‖+
        ‖Wi n (fun t => U n (small n) (big n) zHigh t^2)‖)+
        ‖Wi n (fun t => U n (small n) (big n) zSmall t^2)‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ (‖Wi n (fun t => U n (small n) (big n) zBig t^2)‖+
        ‖Wi n (fun t => U n (small n) (big n) zMix t^2)‖+
        ‖Wi n (fun t => U n (small n) (big n) zHigh t^2)‖)+
        ‖Wi n (fun t => U n (small n) (big n) zSmall t^2)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (ε/4*n)+(ε/4*n)+(ε/4*n)+(ε/4*n) := by gcongr
    _ = ε*n := by ring

end
end B33WideIntegral

end

section

namespace B33MarkerPartition
open Finset
noncomputable section

def form {α : Type*} (S T : Finset α) (F : α → α → ℂ) : ℂ :=
  ∑ r ∈ S,∑ t ∈ T,F r t

def selectedSum {α : Type*} (S : Finset α) (label : α → ℕ) (a b : ℕ)
    (F : α → α → ℂ) : ℂ :=
  ∑ r ∈ S,∑ t ∈ S,if min (label r) (label t) ≤ a ∨ max (label r) (label t) ≤ b
    then F r t else 0

theorem region_identity (i j a b : ℕ) (hab : a ≤ b) (z : ℂ) :
    (if min i j ≤ a ∨ max i j ≤ b then z else 0) =
      (if i ≤ b ∧ j ≤ b then z else 0)+
      (if i ≤ a ∧ b < j then z else 0)+
      (if b < i ∧ j ≤ a then z else 0) := by
  by_cases h0 : i ≤ b ∧ j ≤ b
  · have hs : min i j ≤ a ∨ max i j ≤ b := by omega
    have h1 : ¬(i ≤ a ∧ b < j) := by omega
    have h2 : ¬(b < i ∧ j ≤ a) := by omega
    rw [if_pos hs,if_pos h0,if_neg h1,if_neg h2]
    ring
  by_cases h1 : i ≤ a ∧ b < j
  · have hs : min i j ≤ a ∨ max i j ≤ b := by omega
    have h2 : ¬(b < i ∧ j ≤ a) := by omega
    rw [if_pos hs,if_neg h0,if_pos h1,if_neg h2]
    ring
  by_cases h2 : b < i ∧ j ≤ a
  · have hs : min i j ≤ a ∨ max i j ≤ b := by omega
    rw [if_pos hs,if_neg h0,if_neg h1,if_pos h2]
    ring
  · have hs : ¬(min i j ≤ a ∨ max i j ≤ b) := by omega
    rw [if_neg hs,if_neg h0,if_neg h1,if_neg h2]
    ring

theorem form_filter {α : Type*} (S : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (F : α → α → ℂ) :
    form (S.filter p) (S.filter q) F =
      ∑ r ∈ S,∑ t ∈ S,if p r ∧ q t then F r t else 0 := by
  simp only [form,sum_filter]
  apply sum_congr rfl
  intro r hr
  by_cases hp : p r <;> simp [hp]

theorem form_symm {α : Type*} (S T : Finset α) (F : α → α → ℂ)
    (hF : ∀ r t,F r t=F t r) : form S T F = form T S F := by
  unfold form
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  apply sum_congr rfl
  intro r hr
  exact hF r t

theorem decomposition {α : Type*} (S : Finset α) (label : α → ℕ) (a b : ℕ)
    (hab : a ≤ b) (F : α → α → ℂ) (hF : ∀ r t,F r t=F t r) :
    selectedSum S label a b F =
      form (S.filter (fun r => label r ≤ b)) (S.filter (fun r => label r ≤ b)) F+
      2*form (S.filter (fun r => label r ≤ a)) (S.filter (fun r => b < label r)) F := by
  classical
  have he : selectedSum S label a b F =
      form (S.filter (fun r => label r ≤ b)) (S.filter (fun r => label r ≤ b)) F+
      form (S.filter (fun r => label r ≤ a)) (S.filter (fun r => b < label r)) F+
      form (S.filter (fun r => b < label r)) (S.filter (fun r => label r ≤ a)) F := by
    simp only [selectedSum,form_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro r hr
    apply sum_congr rfl
    intro t ht
    exact region_identity (label r) (label t) a b hab (F r t)
  rw [he,form_symm (S.filter (fun r => b < label r))
    (S.filter (fun r => label r ≤ a)) F hF]
  ring

theorem wave_identity {α : Type*} (S : Finset α) (label : α → ℕ) (a b : ℕ)
    (hab : a ≤ b) (v : α → ℂ) :
    selectedSum S label a b (fun r t => v r*v t) =
      (∑ r ∈ S.filter (fun r => label r ≤ b),v r)^2+
      2*(∑ r ∈ S.filter (fun r => label r ≤ a),v r)*
        (∑ r ∈ S.filter (fun r => b < label r),v r) := by
  rw [decomposition S label a b hab _ (fun r t => mul_comm _ _)]
  simp only [form,← sum_mul_sum]
  ring

end
end B33MarkerPartition

end

section

namespace B33SelectedForms
open Finset Filter B33RecordWave B33RecordKernel B33FrozenData
open scoped Topology
noncomputable section

def f (S : Set ℝ) (n : ℕ) (R T : Finset Record) : ℂ := pairForm S n R T

def F (S : Set ℝ) (n : ℕ) : ℂ := ∑ r∈frozenRecords n,∑ s∈frozenRecords n,
  if min (r.1 / r.2.1) (s.1 / s.2.1) ≤ small n ∨
      max (r.1 / r.2.1) (s.1 / s.2.1) ≤ big n then
    (weight r:ℂ)*(weight s:ℂ)*kernel S ((r.1:ℤ)+s.1-n) else 0

def longF (S : Set ℝ) (n : ℕ) : ℂ := f S n (long n (big n)) (long n (big n))+
  2*f S n (long n (small n)) (high n (big n))

theorem term_symm (S : Set ℝ) (n : ℕ) (r s : Record) :
    (weight r:ℂ)*(weight s:ℂ)*kernel S ((r.1:ℤ)+s.1-n)=
    (weight s:ℂ)*(weight r:ℂ)*kernel S ((s.1:ℤ)+r.1-n) := by
  rw [show (r.1:ℤ)+s.1-n=(s.1:ℤ)+r.1-n by ring]
  ring

theorem f_symm (S : Set ℝ) (n : ℕ) (R T : Finset Record) : f S n R T=f S n T R := by
  unfold f pairForm
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  apply sum_congr rfl
  intro r hr
  exact term_symm S n r s

theorem f_partition_left (S : Set ℝ) (n : ℕ) (R T : Finset Record) (p : Record → Prop)
    [DecidablePred p] :
    f S n R T=f S n (R.filter p) T+f S n (R.filter (fun r => ¬p r)) T := by
  unfold f pairForm
  exact (sum_filter_add_sum_filter_not R p _).symm

theorem f_partition_right (S : Set ℝ) (n : ℕ) (R T : Finset Record) (p : Record → Prop)
    [DecidablePred p] :
    f S n R T=f S n R (T.filter p)+f S n R (T.filter (fun r => ¬p r)) := by
  rw [f_symm S n R T,f_partition_left S n T R p,
    f_symm S n (T.filter p) R,f_symm S n (T.filter (fun r => ¬p r)) R]

theorem short_long_left (S : Set ℝ) (n b : ℕ) (T : Finset Record) :
    f S n (prefixSet n b) T=f S n (short n b) T+f S n (long n b) T := by
  simpa only [short,long,not_le] using
    f_partition_left S n (prefixSet n b) T (fun r => r.2.1 ≤ B33ShortBranch.A n)

theorem short_long_right (S : Set ℝ) (n b : ℕ) (R : Finset Record) :
    f S n R (prefixSet n b)=f S n R (short n b)+f S n R (long n b) := by
  simpa only [short,long,not_le] using
    f_partition_right S n R (prefixSet n b) (fun r => r.2.1 ≤ B33ShortBranch.A n)

theorem full_parts_right (S : Set ℝ) (n b : ℕ) (R : Finset Record) :
    f S n R (frozenRecords n)=f S n R (prefixSet n b)+f S n R (high n b) := by
  simpa only [prefixSet,high,not_le] using
    f_partition_right S n R (frozenRecords n) (fun r => r.1 / r.2.1 ≤ b)

theorem F_decomposition (S : Set ℝ) {n : ℕ} (hn : 1 ≤ n) :
    F S n=f S n (prefixSet n (big n)) (prefixSet n (big n))+
      2*f S n (prefixSet n (small n)) (high n (big n)) := by
  have h := B33MarkerPartition.decomposition (frozenRecords n) (fun r => r.1 / r.2.1)
    (small n) (big n) (small_le_big hn)
    (fun r s => (weight r:ℂ)*(weight s:ℂ)*kernel S ((r.1:ℤ)+s.1-n))
    (term_symm S n)
  simpa only [F,f,pairForm,B33MarkerPartition.selectedSum,B33MarkerPartition.form,
    prefixSet,high] using h

theorem error_formula (S : Set ℝ) {n : ℕ} (hn : 1 ≤ n) :
    F S n-longF S n=
      2*f S n (short n (big n)) (prefixSet n (big n))-
      f S n (short n (big n)) (short n (big n))+
      2*f S n (short n (small n)) (frozenRecords n)-
      2*f S n (short n (small n)) (prefixSet n (big n)) := by
  rw [F_decomposition S hn,longF,
    short_long_left S n (big n) (prefixSet n (big n)),
    short_long_right S n (big n) (long n (big n)),
    f_symm S n (long n (big n)) (short n (big n)),
    short_long_left S n (small n) (high n (big n)),
    full_parts_right S n (big n) (short n (small n)),
    short_long_right S n (big n) (short n (big n))]
  ring

theorem error_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,∀ S : Set ℝ,MeasurableSet S → ‖F S n-longF S n‖ ≤ ε*n := by
  filter_upwards [short_records_small (ε/7) (by positivity),eventually_ge_atTop 1] with n hn hn1
  intro S hS
  have hb : big n ≤ B33ShortBranch.B n := le_rfl
  have ha : small n ≤ B33ShortBranch.B n := small_le_big hn1
  have hW := hS
  have hbp : ‖f S n (short n (big n)) (prefixSet n (big n))‖ ≤ ε/7*n := by
    unfold f
    rw [short_eq_capped,prefixSet_eq_capped]
    exact hn (big n) (B2 n) (B3 n) (U n) (B2 n) (B3 n) (U n) n (big n) hb S hW
  have hbs : ‖f S n (short n (big n)) (short n (big n))‖ ≤ ε/7*n := by
    unfold f
    simp only [short_eq_capped]
    exact hn (big n) (B2 n) (B3 n) (U n) (B2 n) (B3 n) (U n)
      (B33ShortBranch.A n) (big n) hb S hW
  have haf : ‖f S n (short n (small n)) (frozenRecords n)‖ ≤ ε/7*n := by
    unfold f
    rw [short_eq_capped,full_eq_capped]
    exact hn (small n) (B2 n) (B3 n) (U n) (B2 n) (B3 n) (U n) n n ha S hW
  have hap : ‖f S n (short n (small n)) (prefixSet n (big n))‖ ≤ ε/7*n := by
    unfold f
    rw [short_eq_capped,prefixSet_eq_capped]
    exact hn (small n) (B2 n) (B3 n) (U n) (B2 n) (B3 n) (U n) n (big n) ha S hW
  rw [error_formula S hn1]
  calc
    _ ≤ ‖2*f S n (short n (big n)) (prefixSet n (big n))-
        f S n (short n (big n)) (short n (big n))+
        2*f S n (short n (small n)) (frozenRecords n)‖+
        ‖2*f S n (short n (small n)) (prefixSet n (big n))‖ := norm_sub_le _ _
    _ ≤ (‖2*f S n (short n (big n)) (prefixSet n (big n))-
        f S n (short n (big n)) (short n (big n))‖+
        ‖2*f S n (short n (small n)) (frozenRecords n)‖)+
        ‖2*f S n (short n (small n)) (prefixSet n (big n))‖ := by
      gcongr
      exact norm_add_le _ _
    _ ≤ (‖2*f S n (short n (big n)) (prefixSet n (big n))‖+
        ‖f S n (short n (big n)) (short n (big n))‖+
        ‖2*f S n (short n (small n)) (frozenRecords n)‖)+
        ‖2*f S n (short n (small n)) (prefixSet n (big n))‖ := by
      gcongr
      exact norm_sub_le _ _
    _ = 2*‖f S n (short n (big n)) (prefixSet n (big n))‖+
        ‖f S n (short n (big n)) (short n (big n))‖+
        2*‖f S n (short n (small n)) (frozenRecords n)‖+
        2*‖f S n (short n (small n)) (prefixSet n (big n))‖ := by simp only [norm_mul]; norm_num
    _ ≤ 2*(ε/7*n)+(ε/7*n)+2*(ε/7*n)+2*(ε/7*n) := by gcongr
    _ = ε*n := by ring

end
end B33SelectedForms

end

section

namespace B33PhiForms
open Finset Complex Real Set Filter MeasureTheory ArithmeticFunction HalfW T33
open B33FrozenData B33RecordWave B33RecordKernel B33SelectedForms B33CappedSetup B33CappedTypeI
open scoped Topology
noncomputable section

def PhiForm (S : Set ℝ) (n : ℕ) : ℂ :=
  f S n (long n (big n)) (long n (big n))+
  2*f S n (long n (small n)) (frozenRecords n)-
  2*f S n (long n (small n)) (long n (big n))

theorem phi_long_relation (S : Set ℝ) (n : ℕ) :
    PhiForm S n=longF S n+2*f S n (long n (small n)) (short n (big n)) := by
  unfold PhiForm longF
  rw [full_parts_right S n (big n) (long n (small n)),
    short_long_right S n (big n) (long n (small n))]
  ring

theorem cross_identity (S : Set ℝ) (n : ℕ) :
    f S n (long n (small n)) (short n (big n))=
      f S n (short n (big n)) (prefixSet n (small n))-
      f S n (short n (big n)) (short n (small n)) := by
  have hh := short_long_left S n (small n) (short n (big n))
  rw [f_symm S n (prefixSet n (small n)) (short n (big n)),
    f_symm S n (short n (small n)) (short n (big n))] at hh
  linear_combination -hh

theorem error_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,∀ S : Set ℝ,MeasurableSet S → ‖F S n-PhiForm S n‖ ≤ ε*n := by
  filter_upwards [B33SelectedForms.error_small (ε/2) (by positivity),
    short_records_small (ε/8) (by positivity),eventually_ge_atTop 1] with n hsel hn hn1
  intro S hS
  have hs := hsel S hS
  have hbp : ‖f S n (short n (big n)) (prefixSet n (small n))‖ ≤ ε/8*n := by
    unfold f
    rw [short_eq_capped,prefixSet_eq_capped]
    exact hn (big n) (B2 n) (B3 n) (B33FrozenData.U n)
      (B2 n) (B3 n) (B33FrozenData.U n) n (small n) le_rfl S hS
  have hbs : ‖f S n (short n (big n)) (short n (small n))‖ ≤ ε/8*n := by
    unfold f
    simp only [short_eq_capped]
    exact hn (big n) (B2 n) (B3 n) (B33FrozenData.U n)
      (B2 n) (B3 n) (B33FrozenData.U n) (B33ShortBranch.A n) (small n) le_rfl S hS
  have hc : ‖f S n (long n (small n)) (short n (big n))‖ ≤ ε/8*n+ε/8*n := by
    rw [cross_identity]
    exact (norm_sub_le _ _).trans (add_le_add hbp hbs)
  have heq : F S n-PhiForm S n=(F S n-longF S n)-
      2*f S n (long n (small n)) (short n (big n)) := by rw [phi_long_relation]; ring
  rw [heq]
  calc
    _ ≤ ‖F S n-longF S n‖+‖2*f S n (long n (small n)) (short n (big n))‖ := norm_sub_le _ _
    _ = ‖F S n-longF S n‖+2*‖f S n (long n (small n)) (short n (big n))‖ := by simp only [norm_mul]; norm_num
    _ ≤ ε/2*n+2*(ε/8*n+ε/8*n) := by gcongr
    _ = ε*n := by ring

theorem full_capped_hi (n : ℕ) :
    frozenRecords n=capped n (B2 n) (B3 n) (B33FrozenData.U n) (B3 n) n := by
  ext r
  simp only [capped,frozenRecords,mem_filter]
  constructor
  · intro hr
    have hr' := hr
    obtain ⟨hm,hs⟩ := mem_sigma.mp hr'
    obtain ⟨ha,hd⟩ := mem_sigma.mp hs
    have hhi : r.2.1 ≤ B3 n := (mem_filter.mp ha).2.2.1
    exact ⟨hr,hhi,(record_bounds hr).2.2⟩
  · exact fun h => h.1

theorem full_wave_eq_ST {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    recordWave (frozenRecords n) t=ST (pU n) (pB2 n) (pB3 n) n t := by
  have hL : 0 < B2 n := Nat.floor_pos.mpr
    (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
  rw [full_capped_hi,B33CappedReindex.capped_wave_eq_X n (B2 n) (B3 n) (B33FrozenData.U n) n t hL,
    min_eq_right (Nat.div_le_self _ _)]
  exact (tyI_ST_eq (pU n) (pB2 n) (pB3 n) n hL t).symm

theorem recordWave_cont (R : Finset Record) : Continuous (recordWave R) := by
  unfold recordWave
  exact continuous_finsetSum _ fun r hr => continuous_const.mul
    (B33FourierSupport.E_cont.comp (continuous_const.mul continuous_id))

end
end B33PhiForms

end

section

namespace B33FrozenWide
open Finset Complex Real Set Filter MeasureTheory HalfW T33
open B33FrozenData B33RecordWave B33RecordKernel B33SelectedForms B33CappedSetup
open B33CappedModel B33PhiForms B33WideIntegral
open scoped Topology
noncomputable section

theorem form_eq_Wi (n : ℕ) (R T : Finset Record) :
    f (W n) n R T=Wi n (fun t => recordWave R t*recordWave T t) := by
  unfold f
  rw [pairForm_eq_integral (W n) (W_measurable n) n]
  unfold Wi
  congr 1
  funext t
  ring

theorem PhiForm_eq_Wi {n : ℕ} (hn : 1 ≤ n) : PhiForm (W n) n=Wi n (phi n) := by
  unfold PhiForm
  simp_rw [form_eq_Wi,long_wave_eq_V hn,full_wave_eq_ST hn]
  have ha : Continuous (V n (small n)) := X_cont n (pU n) (pA0 n) (pB3 n) (Kcap n (small n))
  have hb : Continuous (V n (big n)) := X_cont n (pU n) (pA0 n) (pB3 n) (Kcap n (big n))
  have hf : Continuous (ST (pU n) (pB2 n) (pB3 n) n) := ST_cont _ _ _ n
  have h0 : Continuous (fun t : ℝ => V n (big n) t^2) := hb.pow 2
  have h1 : Continuous (fun t : ℝ => (2:ℂ)*(V n (small n) t*ST (pU n) (pB2 n) (pB3 n) n t)) :=
    continuous_const.mul (ha.mul hf)
  have h2 : Continuous (fun t : ℝ => (2:ℂ)*(V n (small n) t*V n (big n) t)) :=
    continuous_const.mul (ha.mul hb)
  have h01 : Continuous (fun t : ℝ => V n (big n) t^2+
      (2:ℂ)*(V n (small n) t*ST (pU n) (pB2 n) (pB3 n) n t)) := h0.add h1
  have he : phi n=(fun t => V n (big n) t^2+
      (2:ℂ)*(V n (small n) t*ST (pU n) (pB2 n) (pB3 n) n t)-
      (2:ℂ)*(V n (small n) t*V n (big n) t)) := by
    funext t
    unfold phi
    ring
  rw [he,Wi_sub n _ _ h01 h2,Wi_add n _ _ h0 h1]
  simp only [Wi_const,pow_two]

theorem selected_wide_small (hGRH : GRHyp) (hRH : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ,∀ n : ℕ,N ≤ n → ‖B33SelectedForms.F (W n) n‖ ≤ ε*n := by
  obtain ⟨NP,hP⟩ := phi_wide_small hGRH hRH (ε/2) (by positivity)
  obtain ⟨NE,hE⟩ := eventually_atTop.mp (B33PhiForms.error_small (ε/2) (by positivity))
  refine ⟨max NP (max NE 1),?_⟩
  intro n hn
  have hn1 : 1 ≤ n := by omega
  have he := hE n (by omega) (W n) (W_measurable n)
  have hp : ‖PhiForm (W n) n‖ ≤ ε/2*n := by
    rw [PhiForm_eq_Wi hn1]
    exact hP n (by omega)
  have hid : B33SelectedForms.F (W n) n=
      (B33SelectedForms.F (W n) n-PhiForm (W n) n)+PhiForm (W n) n := by ring
  rw [hid]
  calc
    _ ≤ ‖B33SelectedForms.F (W n) n-PhiForm (W n) n‖+‖PhiForm (W n) n‖ := norm_add_le _ _
    _ ≤ ε/2*n+ε/2*n := add_le_add he hp
    _ = ε*n := by ring

theorem selected_wide_small_site (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ,∀ n : ℕ,N ≤ n → ‖B33SelectedForms.F (W n) n‖ ≤ ε*n :=
  selected_wide_small LFunction_eq_zero_re riemannHypothesis ε hε

end
end B33FrozenWide

end

section

namespace B33ShortRemoval
open Finset Filter B33RecordWave B33RecordKernel B33FrozenData
open scoped Topology
noncomputable section

def f (n : ℕ) (R T : Finset Record) : ℂ := pairForm (W n)ᶜ n R T

def F (n : ℕ) : ℂ := ∑ r∈frozenRecords n,∑ s∈frozenRecords n,
  if min (r.1 / r.2.1) (s.1 / s.2.1) ≤ small n ∨
      max (r.1 / r.2.1) (s.1 / s.2.1) ≤ big n then
    (weight r:ℂ)*(weight s:ℂ)*kernel (W n)ᶜ ((r.1:ℤ)+s.1-n) else 0

def longF (n : ℕ) : ℂ := f n (long n (big n)) (long n (big n))+
  2*f n (long n (small n)) (high n (big n))

theorem term_symm (n : ℕ) (r s : Record) :
    (weight r:ℂ)*(weight s:ℂ)*kernel (W n)ᶜ ((r.1:ℤ)+s.1-n)=
    (weight s:ℂ)*(weight r:ℂ)*kernel (W n)ᶜ ((s.1:ℤ)+r.1-n) := by
  rw [show (r.1:ℤ)+s.1-n=(s.1:ℤ)+r.1-n by ring]
  ring

theorem f_symm (n : ℕ) (R T : Finset Record) : f n R T=f n T R := by
  unfold f pairForm
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  apply sum_congr rfl
  intro r hr
  exact term_symm n r s

theorem f_partition_left (n : ℕ) (R T : Finset Record) (p : Record → Prop)
    [DecidablePred p] :
    f n R T=f n (R.filter p) T+f n (R.filter (fun r => ¬p r)) T := by
  unfold f pairForm
  exact (sum_filter_add_sum_filter_not R p _).symm

theorem f_partition_right (n : ℕ) (R T : Finset Record) (p : Record → Prop)
    [DecidablePred p] :
    f n R T=f n R (T.filter p)+f n R (T.filter (fun r => ¬p r)) := by
  rw [f_symm n R T,f_partition_left n T R p,
    f_symm n (T.filter p) R,f_symm n (T.filter (fun r => ¬p r)) R]

theorem short_long_left (n b : ℕ) (T : Finset Record) :
    f n (prefixSet n b) T=f n (short n b) T+f n (long n b) T := by
  simpa only [short,long,not_le] using
    f_partition_left n (prefixSet n b) T (fun r => r.2.1 ≤ B33ShortBranch.A n)

theorem short_long_right (n b : ℕ) (R : Finset Record) :
    f n R (prefixSet n b)=f n R (short n b)+f n R (long n b) := by
  simpa only [short,long,not_le] using
    f_partition_right n R (prefixSet n b) (fun r => r.2.1 ≤ B33ShortBranch.A n)

theorem full_parts_right (n b : ℕ) (R : Finset Record) :
    f n R (frozenRecords n)=f n R (prefixSet n b)+f n R (high n b) := by
  simpa only [prefixSet,high,not_le] using
    f_partition_right n R (frozenRecords n) (fun r => r.1 / r.2.1 ≤ b)

theorem F_decomposition {n : ℕ} (hn : 1 ≤ n) :
    F n=f n (prefixSet n (big n)) (prefixSet n (big n))+
      2*f n (prefixSet n (small n)) (high n (big n)) := by
  have h := B33MarkerPartition.decomposition (frozenRecords n) (fun r => r.1 / r.2.1)
    (small n) (big n) (small_le_big hn)
    (fun r s => (weight r:ℂ)*(weight s:ℂ)*kernel (W n)ᶜ ((r.1:ℤ)+s.1-n))
    (term_symm n)
  simpa only [F,f,pairForm,B33MarkerPartition.selectedSum,B33MarkerPartition.form,
    prefixSet,high] using h

theorem error_formula {n : ℕ} (hn : 1 ≤ n) :
    F n-longF n=
      2*f n (short n (big n)) (prefixSet n (big n))-
      f n (short n (big n)) (short n (big n))+
      2*f n (short n (small n)) (frozenRecords n)-
      2*f n (short n (small n)) (prefixSet n (big n)) := by
  rw [F_decomposition hn,longF,
    short_long_left n (big n) (prefixSet n (big n)),
    short_long_right n (big n) (long n (big n)),
    f_symm n (long n (big n)) (short n (big n)),
    short_long_left n (small n) (high n (big n)),
    full_parts_right n (big n) (short n (small n)),
    short_long_right n (big n) (short n (big n))]
  ring

theorem error_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,‖F n-longF n‖ ≤ ε*n := by
  filter_upwards [short_records_small (ε/7) (by positivity),eventually_ge_atTop 1] with n hn hn1
  have hb : big n ≤ B33ShortBranch.B n := le_rfl
  have ha : small n ≤ B33ShortBranch.B n := small_le_big hn1
  have hW := (W_measurable n).compl
  have hbp : ‖f n (short n (big n)) (prefixSet n (big n))‖ ≤ ε/7*n := by
    unfold f
    rw [short_eq_capped,prefixSet_eq_capped]
    exact hn (big n) (B2 n) (B3 n) (U n) (B2 n) (B3 n) (U n) n (big n) hb (W n)ᶜ hW
  have hbs : ‖f n (short n (big n)) (short n (big n))‖ ≤ ε/7*n := by
    unfold f
    simp only [short_eq_capped]
    exact hn (big n) (B2 n) (B3 n) (U n) (B2 n) (B3 n) (U n)
      (B33ShortBranch.A n) (big n) hb (W n)ᶜ hW
  have haf : ‖f n (short n (small n)) (frozenRecords n)‖ ≤ ε/7*n := by
    unfold f
    rw [short_eq_capped,full_eq_capped]
    exact hn (small n) (B2 n) (B3 n) (U n) (B2 n) (B3 n) (U n) n n ha (W n)ᶜ hW
  have hap : ‖f n (short n (small n)) (prefixSet n (big n))‖ ≤ ε/7*n := by
    unfold f
    rw [short_eq_capped,prefixSet_eq_capped]
    exact hn (small n) (B2 n) (B3 n) (U n) (B2 n) (B3 n) (U n) n (big n) ha (W n)ᶜ hW
  rw [error_formula hn1]
  calc
    _ ≤ ‖2*f n (short n (big n)) (prefixSet n (big n))-
        f n (short n (big n)) (short n (big n))+
        2*f n (short n (small n)) (frozenRecords n)‖+
        ‖2*f n (short n (small n)) (prefixSet n (big n))‖ := norm_sub_le _ _
    _ ≤ (‖2*f n (short n (big n)) (prefixSet n (big n))-
        f n (short n (big n)) (short n (big n))‖+
        ‖2*f n (short n (small n)) (frozenRecords n)‖)+
        ‖2*f n (short n (small n)) (prefixSet n (big n))‖ := by
      gcongr
      exact norm_add_le _ _
    _ ≤ (‖2*f n (short n (big n)) (prefixSet n (big n))‖+
        ‖f n (short n (big n)) (short n (big n))‖+
        ‖2*f n (short n (small n)) (frozenRecords n)‖)+
        ‖2*f n (short n (small n)) (prefixSet n (big n))‖ := by
      gcongr
      exact norm_sub_le _ _
    _ = 2*‖f n (short n (big n)) (prefixSet n (big n))‖+
        ‖f n (short n (big n)) (short n (big n))‖+
        2*‖f n (short n (small n)) (frozenRecords n)‖+
        2*‖f n (short n (small n)) (prefixSet n (big n))‖ := by simp only [norm_mul]; norm_num
    _ ≤ 2*(ε/7*n)+(ε/7*n)+2*(ε/7*n)+2*(ε/7*n) := by gcongr
    _ = ε*n := by ring

end
end B33ShortRemoval

end

section

namespace B33TargetBridge
open Filter B33ShortRemoval
open scoped Topology
noncomputable section

def FrozenTarget : Prop :=
by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let B₃ := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let Λ := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let A := fun (n lo hi : ℕ) => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n
    let I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let weight := fun (r : Σ _ : ℕ, Σ _ : ℕ, ℕ) => -μ r.2.2 * Λ (r.1 / r.2.1)
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => min (r.1 / r.2.1) (t.1 / t.2.1) ≤ ⌊(n : ℝ) ^ (7 / 16 : ℝ)⌋₊ ∨
      max (r.1 / r.2.1) (t.1 / t.2.1) ≤ ⌊(n : ℝ) ^ (59 / 128 : ℝ)⌋₊
    let F := fun n : ℕ =>
      ∑ r ∈ A n (B₂ n) (B₃ n), ∑ t ∈ A n (B₂ n) (B₃ n),
        if selected n r t then
          (weight r : ℂ) * (weight t : ℂ) * I n ((r.1 : ℤ) + t.1 - n)
        else 0
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      -(e * (n : ℝ)) ≤ (F n).re

def lowerSmall (G : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ,0 < ε → ∃ N : ℕ,∀ n : ℕ,N ≤ n → Even n → -(ε*(n:ℝ)) ≤ (G n).re

theorem frozen_definitional : FrozenTarget=lowerSmall F := by rfl

theorem lowerSmall_transfer (G H : ℕ → ℂ)
    (herr : ∀ ε : ℝ,0 < ε → ∀ᶠ n : ℕ in atTop,‖G n-H n‖ ≤ ε*n) :
    lowerSmall G ↔ lowerSmall H := by
  constructor
  · intro h ε hε
    obtain ⟨NG,hG⟩ := h (ε/2) (by positivity)
    obtain ⟨NE,hE⟩ := eventually_atTop.mp (herr (ε/2) (by positivity))
    refine ⟨max NG NE,?_⟩
    intro n hn heven
    have hg := hG n ((le_max_left _ _).trans hn) heven
    have he := hE n ((le_max_right _ _).trans hn)
    have hr := (Complex.abs_re_le_norm (G n-H n)).trans he
    rw [Complex.sub_re] at hr
    have hab := abs_le.mp hr
    linarith
  · intro h ε hε
    obtain ⟨NH,hH⟩ := h (ε/2) (by positivity)
    obtain ⟨NE,hE⟩ := eventually_atTop.mp (herr (ε/2) (by positivity))
    refine ⟨max NH NE,?_⟩
    intro n hn heven
    have hh := hH n ((le_max_left _ _).trans hn) heven
    have he := hE n ((le_max_right _ _).trans hn)
    have hr := (Complex.abs_re_le_norm (G n-H n)).trans he
    rw [Complex.sub_re] at hr
    have hab := abs_le.mp hr
    linarith

theorem frozen_iff_long : FrozenTarget ↔ lowerSmall longF := by
  rw [frozen_definitional]
  exact lowerSmall_transfer F longF error_small

end
end B33TargetBridge

end

section

namespace B33CircleResidual
open Finset Complex Real Set Filter MeasureTheory
open B33FrozenData B33RecordWave B33RecordKernel B33TargetBridge
open scoped Topology Classical
noncomputable section

def circle (n : ℕ) : ℂ := B33SelectedForms.F Set.univ n

theorem kernel_compl (S : Set ℝ) (hS : MeasurableSet S) (h : ℤ) :
    kernel Sᶜ h=kernel Set.univ h-kernel S h := by
  have hf : IntervalIntegrable (fun t : ℝ => B33FourierSupport.E ((h:ℝ)*t)) volume 0 1 :=
    (B33FourierSupport.E_cont.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hi : IntervalIntegrable (fun t : ℝ =>
      S.indicator (fun x => B33FourierSupport.E ((h:ℝ)*x)) t) volume 0 1 :=
    ⟨hf.1.indicator hS,hf.2.indicator hS⟩
  have he : (fun t : ℝ => Sᶜ.indicator (fun x => B33FourierSupport.E ((h:ℝ)*x)) t)=
      (fun t => B33FourierSupport.E ((h:ℝ)*t)-
        S.indicator (fun x => B33FourierSupport.E ((h:ℝ)*x)) t) := by
    funext t
    by_cases ht : t∈S <;> simp [ht]
  unfold kernel
  simp only [Set.indicator_univ]
  rw [he,intervalIntegral.integral_sub hf hi]

theorem F_compl (n : ℕ) (S : Set ℝ) (hS : MeasurableSet S) :
    B33SelectedForms.F Sᶜ n=B33SelectedForms.F Set.univ n-B33SelectedForms.F S n := by
  unfold B33SelectedForms.F
  simp_rw [kernel_compl S hS]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro r hr
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro s hs
  by_cases hsel : min (r.1 / r.2.1) (s.1 / s.2.1) ≤ small n ∨
      max (r.1 / r.2.1) (s.1 / s.2.1) ≤ big n
  · simp only [hsel,ite_true,mul_sub]
  · simp only [hsel,ite_false,sub_self]

theorem frozen_iff_circle : FrozenTarget ↔ lowerSmall circle := by
  rw [frozen_definitional]
  apply lowerSmall_transfer B33ShortRemoval.F circle
  intro ε hε
  obtain ⟨N,hN⟩ := B33FrozenWide.selected_wide_small_site ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  have he : B33ShortRemoval.F n=circle n-B33SelectedForms.F (W n) n := by
    change B33SelectedForms.F (W n)ᶜ n=B33SelectedForms.F Set.univ n-B33SelectedForms.F (W n) n
    exact F_compl n (W n) (W_measurable n)
  rw [he,show (circle n-B33SelectedForms.F (W n) n)-circle n=
      -B33SelectedForms.F (W n) n by ring,norm_neg]
  exact hN n hn

theorem kernel_univ_orth (h : ℤ) : kernel Set.univ h=if h=0 then 1 else 0 := by
  unfold kernel
  simp only [Set.indicator_univ]
  exact B33FourierSupport.E_orth h

def chosen (n : ℕ) (r s : Record) : Prop :=
  min (r.1 / r.2.1) (s.1 / s.2.1) ≤ small n ∨
    max (r.1 / r.2.1) (s.1 / s.2.1) ≤ big n

theorem circle_lattice (n : ℕ) : circle n=
    ∑ r∈frozenRecords n,∑ s∈frozenRecords n,
      if chosen n r s then
        if r.1+s.1=n then (weight r:ℂ)*(weight s:ℂ) else 0
      else 0 := by
  unfold circle B33SelectedForms.F
  simp_rw [kernel_univ_orth]
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro s hs
  have hshift : ((r.1:ℤ)+s.1-n=0) ↔ r.1+s.1=n := by omega
  simp only [chosen,hshift,mul_ite,mul_one,mul_zero]
  by_cases hsel : min (r.1 / r.2.1) (s.1 / s.2.1) ≤ small n ∨
      max (r.1 / r.2.1) (s.1 / s.2.1) ≤ big n
  · simp only [hsel,ite_true]
  · simp only [hsel,ite_false]

end
end B33CircleResidual

end

section

namespace B33FrozenMarkerRows

open Finset ArithmeticFunction B33FrozenData B33RecordWave B33TrueShift
open scoped Classical
noncomputable section

def recordsAt (n : ℕ) (S : Finset ℕ) : Finset Record :=
  (frozenRecords n).filter (fun r => r.1/r.2.1 ∈ S)

theorem prefix_eq_recordsAt (n c : ℕ) : prefixSet n c = recordsAt n (Ioc (U n) c) := by
  ext r
  simp only [prefixSet,recordsAt,mem_filter,mem_Ioc]
  constructor
  · rintro ⟨hr,hc⟩
    obtain ⟨_,hr'⟩ := mem_sigma.mp hr
    exact ⟨hr,(mem_filter.mp (mem_sigma.mp hr').1).2.2.2,hc⟩
  · exact fun h => ⟨h.1,h.2.2⟩

theorem high_eq_recordsAt (n c : ℕ) : high n c = recordsAt n (Ioc c n) := by
  ext r
  simp only [high,recordsAt,mem_filter,mem_Ioc]
  exact ⟨fun ⟨hr,h⟩ => ⟨hr,h,(record_bounds hr).2.2⟩,fun ⟨hr,h,_⟩ => ⟨hr,h⟩⟩

private def markerRecords (n : ℕ) (S : Finset ℕ) : Finset Record :=
  (S.filter (fun p => U n < p)).sigma fun p =>
    ((Ioc (B2 n) (B3 n)).filter (fun a => p*a ≤ n)).sigma fun a =>
      a.divisors.filter (fun d => d ≤ U n)

private def toRecord (p : Record) : Record := ⟨p.1*p.2.1,p.2⟩

private def toMarker (r : Record) : Record := ⟨r.1/r.2.1,r.2⟩

private theorem from_record {n : ℕ} {S : Finset ℕ} {r : Record} (hr : r ∈ recordsAt n S) :
    toMarker r ∈ markerRecords n S ∧ toRecord (toMarker r)=r := by
  obtain ⟨hr,hs⟩ := mem_filter.mp hr
  obtain ⟨hm,ha'⟩ := mem_sigma.mp hr
  obtain ⟨ha,hd⟩ := mem_sigma.mp ha'
  obtain ⟨haD,hal,hah,hp⟩ := mem_filter.mp ha
  have hmul : r.1/r.2.1*r.2.1=r.1 := Nat.div_mul_cancel (Nat.mem_divisors.mp haD).1
  exact ⟨mem_sigma.mpr ⟨mem_filter.mpr ⟨hs,hp⟩,mem_sigma.mpr
    ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hal,hah⟩,by dsimp only [toMarker]; rw [hmul]; exact (Nat.lt_succ_iff.mp (mem_range.mp hm))⟩,hd⟩⟩,
    by rcases r with ⟨m,a,d⟩; dsimp only [toMarker,toRecord] at hmul ⊢; rw [hmul]⟩

private theorem from_marker {n : ℕ} {S : Finset ℕ} {p : Record} (hp : p ∈ markerRecords n S) :
    toRecord p ∈ recordsAt n S ∧ toMarker (toRecord p)=p := by
  obtain ⟨hp,hp'⟩ := mem_sigma.mp hp
  obtain ⟨hs,hpU⟩ := mem_filter.mp hp
  obtain ⟨ha,hd⟩ := mem_sigma.mp hp'
  obtain ⟨haB,hmh⟩ := mem_filter.mp ha
  obtain ⟨hal,hah⟩ := mem_Ioc.mp haB
  have ha₀ : 0 < p.2.1 := by omega
  have hp₀ : 0 < p.1 := by omega
  have hq : p.1*p.2.1/p.2.1=p.1 := Nat.mul_div_cancel _ ha₀
  refine ⟨mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hmh),mem_sigma.mpr
    ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,(Nat.mul_pos hp₀ ha₀).ne'⟩,
      hal,hah,?_⟩,hd⟩⟩,?_⟩,?_⟩
  · dsimp only [toRecord]; rw [hq]; exact hpU
  · dsimp only [toRecord]; rwa [hq]
  · rcases p with ⟨p,a,d⟩
    dsimp only [toRecord,toMarker] at hq ⊢
    rw [hq]

theorem sum_recordsAt {M : Type*} [AddCommMonoid M] (n : ℕ) (S : Finset ℕ)
    (f : Record → M) :
    (∑ r ∈ recordsAt n S,f r) =
      ∑ p ∈ S.filter (fun p => U n < p),∑ a ∈ (Ioc (B2 n) (B3 n)).filter (fun a => p*a ≤ n),
        ∑ d ∈ a.divisors.filter (fun d => d ≤ U n),f ⟨p*a,a,d⟩ := by
  have he : (∑ r ∈ recordsAt n S,f r) = ∑ p ∈ markerRecords n S,f (toRecord p) := by
    apply sum_bij (fun r _ => toMarker r)
    · intro r hr
      exact (from_record hr).1
    · intro r hr t ht h
      exact (from_record hr).2.symm.trans ((congrArg toRecord h).trans (from_record ht).2)
    · intro p hp
      exact ⟨toRecord p,(from_marker hp).1,(from_marker hp).2⟩
    · intro r hr
      rw [(from_record hr).2]
  rw [he,markerRecords,sum_sigma]
  apply sum_congr rfl
  intro p _
  rw [sum_sigma]
  rfl

end
end B33FrozenMarkerRows

end

section

namespace B33FrozenRowForm

open Finset ArithmeticFunction B33FrozenMarkerRows B33FrozenData B33RecordWave B33TrueShift
open scoped Classical
noncomputable section

private theorem trunc_eq_divisors (u a : ℕ) (ha : 0 < a) :
    (∑ d ∈ a.divisors.filter (fun d => d ≤ u), (moebius d:ℝ))=trunc u (a:ℤ) := by
  unfold trunc
  rw [←sum_filter]
  congr 1
  ext d
  simp only [mem_filter,Nat.mem_divisors,mem_Ioc]
  constructor
  · rintro ⟨⟨hd,_⟩,hu⟩
    have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd ha
    exact ⟨⟨hdp,hu⟩,by exact_mod_cast hd⟩
  · rintro ⟨⟨_,hu⟩,hd⟩
    exact ⟨⟨by exact_mod_cast hd,ha.ne'⟩,hu⟩

abbrev factors (n p : ℕ) : Finset ℕ :=
  (Ioc (B2 n) (B3 n)).filter (fun a => p*a ≤ n)

abbrev eligible (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun p => U n < p)

private theorem sum_weighted_records (n : ℕ) (S : Finset ℕ) (F : ℕ → ℂ) :
    (∑ r ∈ recordsAt n S,(weight r:ℂ)*F r.1) =
      ∑ p ∈ eligible n S,∑ a ∈ factors n p,
        -(vonMangoldt p:ℂ)*(trunc (U n) (a:ℤ):ℂ)*F (p*a) := by
  rw [sum_recordsAt]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro a ha
  have ha₀ : 0 < a := by have := (mem_Ioc.mp (mem_filter.mp ha).1).1; omega
  have hh (d : ℕ) : (weight ⟨p*a,a,d⟩:ℂ)*F (p*a) =
      ((moebius d:ℝ):ℂ)*(-(vonMangoldt p:ℂ)*F (p*a)) := by
    simp only [weight,Nat.mul_div_cancel _ ha₀]
    push_cast
    ring
  simp_rw [hh,←sum_mul,←Complex.ofReal_sum,trunc_eq_divisors (U n) a ha₀]
  ring

theorem row_factors (n p q : ℕ) :
    (∑ a ∈ factors n p,∑ b ∈ factors n q,
      if p*a+q*b=n then trunc (U n) (a:ℤ)*trunc (U n) (b:ℤ) else 0) =
      B33BoxRows.row n (B2 n) (B3 n) (U n) p q := by
  rw [row_points n (B2 n) (B3 n) (U n) (p,q)]
  let X := ((factors n p).product (factors n q)).filter (fun x => p*x.1+q*x.2=n)
  let Y := points n (B2 n) (B3 n) (p,q)
  let f (x : ℕ × ℕ) := ((x.1:ℤ),(x.2:ℤ))
  have he : (∑ a ∈ factors n p,∑ b ∈ factors n q,
      if p*a+q*b=n then trunc (U n) (a:ℤ)*trunc (U n) (b:ℤ) else 0)=
        ∑ x ∈ X,point (U n) (f x) := by
    calc
      _ = ∑ x ∈ (factors n p).product (factors n q),
          if p*x.1+q*x.2=n then point (U n) (f x) else 0 :=
        (sum_product _ _ (fun x : ℕ × ℕ =>
          if p*x.1+q*x.2=n then point (U n) (f x) else 0)).symm
      _ = _ := (sum_filter (fun x : ℕ × ℕ => p*x.1+q*x.2=n) (fun x => point (U n) (f x))).symm
  rw [he]
  change (∑ x ∈ X,point (U n) (f x))=∑ y ∈ Y,point (U n) y
  apply sum_bij (fun x _ => f x)
  · intro x hx
    obtain ⟨hx',hline⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hx'
    obtain ⟨hal,hah⟩ := mem_Ioc.mp (mem_filter.mp ha).1
    obtain ⟨hbl,hbh⟩ := mem_Ioc.mp (mem_filter.mp hb).1
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Ioc.mpr ⟨by dsimp only [f]; exact_mod_cast hal,by dsimp only [f]; exact_mod_cast hah⟩,
        mem_Ioc.mpr ⟨by dsimp only [f]; exact_mod_cast hbl,by dsimp only [f]; exact_mod_cast hbh⟩⟩,
      by dsimp only [f]; exact_mod_cast hline,by simp⟩
  · intro x hx y hy h
    apply Prod.ext
    · have he := congrArg (fun z : ℤ × ℤ => z.1) h
      dsimp only [f] at he
      exact_mod_cast he
    · have he := congrArg (fun z : ℤ × ℤ => z.2) h
      dsimp only [f] at he
      exact_mod_cast he
  · intro y hy
    obtain ⟨hyBox,hline,_⟩ := mem_filter.mp hy
    obtain ⟨ha,hb⟩ := mem_product.mp hyBox
    obtain ⟨hal,hah⟩ := mem_Ioc.mp ha
    obtain ⟨hbl,hbh⟩ := mem_Ioc.mp hb
    have ha₀ : 0 ≤ y.1 := (Int.natCast_nonneg (B2 n)).trans hal.le
    have hb₀ : 0 ≤ y.2 := (Int.natCast_nonneg (B2 n)).trans hbl.le
    have hae := Int.toNat_of_nonneg ha₀
    have hbe := Int.toNat_of_nonneg hb₀
    have hline' : p*y.1.toNat+q*y.2.toNat=n := by
      exact_mod_cast (show (p:ℤ)*(y.1.toNat:ℤ)+q*(y.2.toNat:ℤ)=n by rwa [hae,hbe])
    have ha' : B2 n < y.1.toNat ∧ y.1.toNat ≤ B3 n := by
      exact_mod_cast (show (B2 n:ℤ)<(y.1.toNat:ℤ) ∧ (y.1.toNat:ℤ)≤B3 n by simpa only [hae] using ⟨hal,hah⟩)
    have hb' : B2 n < y.2.toNat ∧ y.2.toNat ≤ B3 n := by
      exact_mod_cast (show (B2 n:ℤ)<(y.2.toNat:ℤ) ∧ (y.2.toNat:ℤ)≤B3 n by simpa only [hbe] using ⟨hbl,hbh⟩)
    refine ⟨(y.1.toNat,y.2.toNat),mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,hline'⟩,Prod.ext hae hbe⟩
    · exact mem_filter.mpr ⟨mem_Ioc.mpr ha',by change p*y.1.toNat ≤ n; omega⟩
    · exact mem_filter.mpr ⟨mem_Ioc.mpr hb',by change q*y.2.toNat ≤ n; omega⟩
  · intro x hx
    rfl

set_option maxHeartbeats 1000000 in
theorem recordForm_rows (n : ℕ) (S T : Finset ℕ) :
    B33SelectedForms.f Set.univ n (recordsAt n S) (recordsAt n T) =
      ((∑ p ∈ eligible n S,∑ q ∈ eligible n T,vonMangoldt q*vonMangoldt p*
        B33BoxRows.row n (B2 n) (B3 n) (U n) p q:ℝ):ℂ) := by
  let K (m t : ℕ) := if m+t=n then (1:ℂ) else 0
  let w (p a : ℕ) := -(vonMangoldt p:ℂ)*(trunc (U n) (a:ℤ):ℂ)
  have hF : B33SelectedForms.f Set.univ n (recordsAt n S) (recordsAt n T) =
      ∑ r ∈ recordsAt n S,(weight r:ℂ)*∑ s ∈ recordsAt n T,(weight s:ℂ)*K r.1 s.1 := by
    unfold B33SelectedForms.f B33RecordKernel.pairForm
    simp_rw [mul_sum,B33CircleResidual.kernel_univ_orth]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    have h : ((r.1:ℤ)+s.1-n=0) ↔ r.1+s.1=n := by omega
    by_cases he : r.1+s.1=n
    · simp [K,he,h.mpr he]
    · have h' : ¬ ((r.1:ℤ)+s.1-n=0) := fun hz => he (h.mp hz)
      simp [K,he,h']
  rw [hF,sum_weighted_records n S (fun m => ∑ s ∈ recordsAt n T,(weight s:ℂ)*K m s.1)]
  simp_rw [sum_weighted_records n T (K _),mul_sum]
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro p _
  change (∑ a ∈ factors n p,∑ q ∈ eligible n T,∑ b ∈ factors n q,w p a*(w q b*K (p*a) (q*b))) = _
  rw [sum_comm,Complex.ofReal_sum]
  apply sum_congr rfl
  intro q _
  rw [←row_factors n p q]
  push_cast
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases h : p*a+q*b=n
  · simp [w,K,h]; ring
  · simp [w,K,h]

end
end B33FrozenRowForm

end

section

namespace B33ExceptionalMarkerBudget

open Finset ArithmeticFunction Real B33ShiftEnergy B33TrueShift B33RHKernelMain
open scoped Classical
noncomputable section

private theorem trunc_integral (u : ℕ) (a : ℤ) :
    ∃ z : ℤ, trunc u a=(z:ℝ) := by
  refine ⟨∑ d ∈ Ioc 0 u,if (d:ℤ) ∣ a then (moebius d:ℤ) else 0,?_⟩
  unfold trunc
  rw [Int.cast_sum]
  exact sum_congr rfl (fun d _ => by split_ifs <;> simp)

private theorem point_abs_le_sq (u : ℕ) (x : ℤ × ℤ) : |point u x| ≤ (point u x)^2 := by
  obtain ⟨a,ha⟩ := trunc_integral u x.1
  obtain ⟨b,hb⟩ := trunc_integral u x.2
  let z := a*b
  have he : point u x = (z:ℝ) := by simp [point,ha,hb,z]
  rw [he]
  by_cases hz : z=0
  · simp [hz]
  · have h₁ : (1:ℤ) ≤ |z| := by
      rcases lt_or_gt_of_ne hz with h|h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    have h₂ : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast h₁
    rw [←sq_abs]
    simpa only [one_mul,pow_two] using
      mul_le_mul_of_nonneg_right h₂ (abs_nonneg (z:ℝ))

private theorem abs_row_le (n lo hi u p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    |B33BoxRows.row n lo hi u p q| ≤
      ∑ m ∈ (Ioo 0 n).filter (fun m => rowsAt n m (p,q)),cost n m := by
  rw [row_points n lo hi u (p,q)]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun x _ => point_abs_le_sq u x)).trans
    (row_energy n lo hi u p q hp hq))

private theorem weight_on_divisors {n m : ℕ} (hm : m ∈ Ioo 0 n) (T : Finset ℕ) :
    ∑ q ∈ T.filter (fun q => q ∣ n-m),vonMangoldt q ≤ L n := by
  have ht : 0 < n-m := by have := (mem_Ioo.mp hm).2; omega
  have hs : T.filter (fun q => q ∣ n-m) ⊆ (n-m).divisors := fun q hq =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2,ht.ne'⟩
  calc
    _ ≤ ∑ q ∈ (n-m).divisors,vonMangoldt q :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => vonMangoldt_nonneg)
    _ ≤ _ := by
      rw [vonMangoldt_sum]
      have h := Real.log_le_log (show (0:ℝ) < ((n-m:ℕ):ℝ) by exact_mod_cast ht)
        (show ((n-m:ℕ):ℝ) ≤ n by exact_mod_cast Nat.sub_le n m)
      unfold L
      linarith

private theorem tau_bound {n m : ℕ} {D δ : ℝ} (hm₀ : 0 < m) (hm : m ≤ n)
    (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hτ : ∀ t : ℕ,0 < t → tau t ≤ D*(t:ℝ)^δ) :
    tau m ≤ D*(n:ℝ)^δ := by
  exact (hτ m hm₀).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) hδ) hD)

set_option maxHeartbeats 800000 in
theorem fixed_marker_abs {n lo hi u p : ℕ} (hp : 0 < p) (T : Finset ℕ)
    (hT : ∀ q ∈ T,0 < q) {D δ : ℝ} (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hτ : ∀ t : ℕ,0 < t → tau t ≤ D*(t:ℝ)^δ) :
    (∑ q ∈ T,vonMangoldt q*|B33BoxRows.row n lo hi u p q|) ≤
      (L n)*((n/p:ℕ):ℝ)*(D^4*(n:ℝ)^(4*δ)) := by
  let I := Ioo 0 n
  let A := I.filter (fun m => p ∣ m)
  let C := D^4*(n:ℝ)^(4*δ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hcost (m : ℕ) (hm : m ∈ I) : cost n m ≤ C := by
    obtain ⟨hm₀,hm₁⟩ := Finset.mem_Ioo.mp hm
    have hm' : 0 < n-m := by omega
    have h := tau_bound hm₀ hm₁.le hD hδ hτ
    have hh := tau_bound hm' (Nat.sub_le _ _) hD hδ hτ
    have h₀ (t : ℕ) : 0 ≤ tau t := by unfold tau; positivity
    unfold cost
    calc
      _ ≤ (D*(n:ℝ)^δ)^2*(D*(n:ℝ)^δ)^2 := by gcongr <;> apply h₀
      _ = (D*(n:ℝ)^δ)^4 := by ring
      _ = C := by
        dsimp only [C]
        rw [mul_pow,←Real.rpow_mul_natCast (by positivity)]
        congr 2
        push_cast
        ring
  have hcard : (A.card:ℝ) ≤ ((n/p:ℕ):ℝ) := by
    have hsub : A ⊆ (Ioc 0 n).filter (fun m => p ∣ m) := by
      intro m hm
      obtain ⟨hm,hd⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioo.mp hm).1,(mem_Ioo.mp hm).2.le⟩,hd⟩
    exact_mod_cast (card_le_card hsub).trans_eq (by rw [Nat.Ioc_filter_dvd_card_eq_div])
  calc
    _ ≤ ∑ q ∈ T,vonMangoldt q*∑ m ∈ I.filter (fun m => rowsAt n m (p,q)),cost n m := by
      apply sum_le_sum
      intro q hq
      exact mul_le_mul_of_nonneg_left (abs_row_le n lo hi u p q hp (hT q hq)) vonMangoldt_nonneg
    _ = ∑ m ∈ A,(∑ q ∈ T.filter (fun q => q ∣ n-m),vonMangoldt q)*cost n m := by
      dsimp only [A]
      simp only [sum_filter,mul_sum,mul_ite,mul_zero]
      rw [sum_comm]
      apply sum_congr rfl
      intro m _
      by_cases hd : p ∣ m
      · simp [rowsAt,hd,Finset.sum_mul,ite_mul,zero_mul]
      · simp [rowsAt,hd]
    _ ≤ ∑ _m ∈ A,(L n)*C := by
      apply sum_le_sum
      intro m hm
      have hm' := (mem_filter.mp hm).1
      exact mul_le_mul (weight_on_divisors hm' T) (hcost m hm') (by unfold cost; positivity) hL
    _ = (A.card:ℝ)*(L n*C) := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)

theorem marker_abs_budget (n lo hi u : ℕ) (S T : Finset ℕ)
    (hS : ∀ p ∈ S,0 < p ∧ p ≤ n) (hT : ∀ q ∈ T,0 < q)
    {D δ : ℝ} (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hτ : ∀ t : ℕ,0 < t → tau t ≤ D*(t:ℝ)^δ) :
    (∑ p ∈ S,∑ q ∈ T,vonMangoldt q*vonMangoldt p*|B33BoxRows.row n lo hi u p q|) ≤
      ((L n)^2*(n:ℝ)*(D^4*(n:ℝ)^(4*δ)))*(∑ p ∈ S,(1:ℝ)/p) := by
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  let C := D^4*(n:ℝ)^(4*δ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have he : (∑ p ∈ S,∑ q ∈ T,vonMangoldt q*vonMangoldt p*|B33BoxRows.row n lo hi u p q|) =
      ∑ p ∈ S,vonMangoldt p*(∑ q ∈ T,vonMangoldt q*|B33BoxRows.row n lo hi u p q|) := by
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    exact sum_congr rfl (fun q _ => by ring)
  rw [he,mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hp₀,hpn⟩ := hS p hp
  have hpR : (0:ℝ) < p := by exact_mod_cast hp₀
  have hpnR : (p:ℝ) ≤ n := by exact_mod_cast hpn
  have hv : vonMangoldt p ≤ L n :=
    (vonMangoldt_le_log.trans (Real.log_le_log hpR hpnR)).trans (by unfold L; linarith)
  have hb := fixed_marker_abs (n := n) (lo := lo) (hi := hi) (u := u) hp₀ T hT hD hδ hτ
  have hz : 0 ≤ ∑ q ∈ T,vonMangoldt q*|B33BoxRows.row n lo hi u p q| :=
    sum_nonneg (fun _ _ => mul_nonneg vonMangoldt_nonneg (abs_nonneg _))
  change vonMangoldt p*(∑ q ∈ T,vonMangoldt q*|B33BoxRows.row n lo hi u p q|) ≤ _
  calc
    _ ≤ (L n)*(L n*((n/p:ℕ):ℝ)*C) := mul_le_mul hv hb hz hL
    _ ≤ (L n)*(L n*((n:ℝ)/p)*C) := by
      gcongr
      exact Nat.cast_div_le
    _ = _ := by dsimp only [C]; ring

end
end B33ExceptionalMarkerBudget

end

section

namespace B33ExceptionalReciprocals

open Finset ArithmeticFunction Real B33RHKernelMain
open scoped Classical
noncomputable section

private theorem above_cutoff {n p : ℕ} (hp : U n < p) : (n:ℝ)^(1/16:ℝ) < (p:ℝ) := by
  have hh : (n:ℝ)^(1/16:ℝ) < ((U n:ℕ):ℝ)+1 := Nat.lt_floor_add_one _
  exact hh.trans_le (by exact_mod_cast Nat.succ_le_of_lt hp)

theorem divisor_marker_recip {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (hS : ∀ p ∈ S, U n < p ∧ p ∣ n) {D δ : ℝ}
    (hτ : (n.divisors.card:ℝ) ≤ D*(n:ℝ)^δ) :
    (∑ p ∈ S,(1:ℝ)/p) ≤ D*(n:ℝ)^(δ-1/16:ℝ) := by
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  let X := (n:ℝ)^(1/16:ℝ)
  have hX : 0 < X := by dsimp [X]; positivity
  have hs : S ⊆ n.divisors := fun p hp => Nat.mem_divisors.mpr ⟨(hS p hp).2,hn.ne'⟩
  have hcard : (S.card:ℝ) ≤ (n.divisors.card:ℝ) := by exact_mod_cast card_le_card hs
  calc
    _ ≤ ∑ _p ∈ S,(1:ℝ)/X := sum_le_sum (fun p hp =>
      div_le_div_of_nonneg_left (by norm_num) hX (above_cutoff (hS p hp).1).le)
    _ = (S.card:ℝ)*(1/X) := by simp
    _ ≤ (D*(n:ℝ)^δ)*(1/X) := mul_le_mul_of_nonneg_right (hcard.trans hτ) (by positivity)
    _ = _ := by
      rw [one_div,mul_assoc]
      dsimp only [X]
      rw [←Real.rpow_neg hx.le,←Real.rpow_add hx,sub_eq_add_neg]

private theorem prime_power_recip_le {n r k : ℕ} (hn : 0 < n) (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hp : U n < r^k) :
    (1:ℝ)/(r^k:ℕ) ≤ (n:ℝ)^(-1/64:ℝ)*(r:ℝ)^(-3/2:ℝ) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hrR : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hr₀ : (0:ℝ) ≤ r := by positivity
  have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk
  let z := ((r^k:ℕ):ℝ)
  have hz : 0 < z := by dsimp only [z]; positivity
  have hpow : (n:ℝ)^(1/64:ℝ) ≤ z^(1/4:ℝ) := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (n:ℝ)^(1/16:ℝ))
      (above_cutoff hp).le (by norm_num : (0:ℝ) ≤ 1/4)
    rwa [←Real.rpow_mul hnR.le,show (1/16:ℝ)*(1/4)=1/64 by norm_num] at h
  have ha : z^(-1/4:ℝ) ≤ (n:ℝ)^(-1/64:ℝ) := by
    rw [show (-1/4:ℝ)=-(1/4:ℝ) by ring,show (-1/64:ℝ)=-(1/64:ℝ) by ring,
      Real.rpow_neg hz.le,Real.rpow_neg hnR.le]
    exact inv_anti₀ (by positivity) hpow
  have hb : z^(-3/4:ℝ) ≤ (r:ℝ)^(-3/2:ℝ) := by
    dsimp only [z]
    rw [Nat.cast_pow,←Real.rpow_natCast_mul hr₀]
    exact Real.rpow_le_rpow_of_exponent_le hrR (by linarith)
  change 1/z ≤ _
  calc
    _ = z^(-1/4:ℝ)*z^(-3/4:ℝ) := by
      rw [←Real.rpow_add hz,show (-1/4:ℝ)+(-3/4:ℝ)=(-1:ℝ) by norm_num,Real.rpow_neg_one,one_div]
    _ ≤ _ := mul_le_mul ha hb (by positivity) (by positivity)

set_option maxHeartbeats 900000 in
theorem prime_power_marker_recip :
    ∃ C : ℝ,0 < C ∧ ∀ {n : ℕ},2 ≤ n → ∀ S : Finset ℕ,
      (∀ p ∈ S,U n < p ∧ p ≤ n ∧ vonMangoldt p ≠ 0 ∧ ¬p.Prime) →
      (∑ p ∈ S,(1:ℝ)/p) ≤ C*(L n)*(n:ℝ)^(-1/64:ℝ) := by
  let f := fun r : ℕ => (r:ℝ)^(-3/2:ℝ)
  let Z := ∑' r : ℕ,f r
  have hsum : Summable f := Real.summable_nat_rpow.mpr (by norm_num)
  have hZ : 0 ≤ Z := tsum_nonneg (fun _ => by dsimp [f]; positivity)
  refine ⟨4*(1+Z),by linarith,?_⟩
  intro n hn S hS
  have hn₀ : 0 < n := by omega
  let R := Ioc 0 n
  let K := Ioc 0 (Nat.log 2 n)
  let W := (R.product K).filter (fun j => 2 ≤ j.1 ∧ 2 ≤ j.2 ∧ U n < j.1^j.2)
  let powFn (j : ℕ × ℕ) := j.1^j.2
  have hwitness (p : ℕ) (hp : p ∈ S) : ∃ j ∈ W,p=powFn j := by
    obtain ⟨hU,hpn,hΛ,hPrime⟩ := hS p hp
    obtain ⟨r,k,hr,hk,he⟩ := (isPrimePow_nat_iff p).1 (vonMangoldt_ne_zero_iff.1 hΛ)
    have hk₂ : 2 ≤ k := by
      by_contra! h
      have h1 : k=1 := by omega
      have hEq : r=p := by simpa only [h1,pow_one] using he
      exact hPrime (hEq ▸ hr)
    have hrn : r ≤ n := by
      apply (show r ≤ r^k by
        simpa only [pow_one] using Nat.pow_le_pow_right hr.pos (show 1 ≤ k by omega)).trans
      rw [he]
      exact hpn
    have hkn : k ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide)
      ((Nat.pow_le_pow_left hr.two_le k).trans (by rwa [he]))
    exact ⟨(r,k),mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hr.pos,hrn⟩,
      mem_Ioc.mpr ⟨hk,hkn⟩⟩,hr.two_le,hk₂,by rwa [he]⟩,he.symm⟩
  classical
  let g (p : ℕ) := if hp : p ∈ S then (hwitness p hp).choose else (0,0)
  have hg (p : ℕ) (hp : p ∈ S) : g p ∈ W ∧ p=powFn (g p) := by
    dsimp only [g]
    rw [dite_eq_left hp]
    exact (hwitness p hp).choose_spec
  have hinj : Set.InjOn g ↑S := by
    intro p hp q hq h
    exact (hg p hp).2.trans ((congrArg powFn h).trans (hg q hq).2.symm)
  have hsub : S.image g ⊆ W := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (hg p hp).1
  let A := (n:ℝ)^(-1/64:ℝ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hZ' : ∑ r ∈ R,f r ≤ Z := hsum.sum_le_tsum R (fun r _ => by dsimp [f]; positivity)
  have hL : (Nat.log 2 n:ℝ) ≤ 4*L n := by
    have h₁ : (Nat.log 2 n:ℝ) ≤ Nat.log 2 (n+2) := by
      exact_mod_cast Nat.log_mono_right (by omega : n ≤ n+2)
    have h := h₁.trans (B33CappedScales.log_two_bound hn)
    unfold L
    linarith
  calc
    _ = ∑ j ∈ S.image g,(1:ℝ)/powFn j := by
      rw [sum_image hinj]
      exact sum_congr rfl (fun p hp => by rw [←(hg p hp).2])
    _ ≤ ∑ j ∈ W,(1:ℝ)/powFn j :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ j ∈ W,A*f j.1 := by
      apply sum_le_sum
      intro j hj
      obtain ⟨_,hr,hk,hU⟩ := mem_filter.mp hj
      exact prime_power_recip_le hn₀ hr hk hU
    _ ≤ ∑ j ∈ R.product K,A*f j.1 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by dsimp [f]; positivity)
    _ = (Nat.log 2 n:ℝ)*(A*∑ r ∈ R,f r) := by
      calc
        _ = ∑ r ∈ R,∑ _k ∈ K,A*f r := Finset.sum_product R K (fun j : ℕ × ℕ => A*f j.1)
        _ = _ := by
          have hc : K.card=Nat.log 2 n := by simp [K,Nat.card_Ioc]
          simp only [sum_const,nsmul_eq_mul,hc]
          rw [←mul_sum,←mul_sum]
    _ ≤ (4*L n)*(A*Z) := mul_le_mul hL (mul_le_mul_of_nonneg_left hZ' hA) (by
      have hF : 0 ≤ ∑ r ∈ R,f r := sum_nonneg (fun _ _ => by dsimp [f]; positivity)
      positivity) (by unfold L; positivity)
    _ ≤ _ := by
      have h : 0 ≤ L n*A := by unfold L; positivity
      dsimp only [A] at h ⊢
      nlinarith only [h]

theorem exceptional_recip {n : ℕ} (hn : 2 ≤ n) (E : Finset ℕ) {D C : ℝ}
    (hD : 1 ≤ D) (hτ : (n.divisors.card:ℝ) ≤ D*(n:ℝ)^(1/1024:ℝ))
    (hE : ∀ p ∈ E,U n < p ∧ p ≤ n ∧ vonMangoldt p ≠ 0 ∧ (¬p.Prime ∨ p ∣ n))
    (hpow : ∀ S : Finset ℕ,
      (∀ p ∈ S,U n < p ∧ p ≤ n ∧ vonMangoldt p ≠ 0 ∧ ¬p.Prime) →
      (∑ p ∈ S,(1:ℝ)/p) ≤ C*(L n)*(n:ℝ)^(-1/64:ℝ)) :
    (∑ p ∈ E,(1:ℝ)/p) ≤ (D+C)*(L n)*(n:ℝ)^(-1/64:ℝ) := by
  let R := E.filter (fun p => p ∣ n)
  let P := E.filter (fun p => ¬p.Prime)
  have hn₀ : 0 < n := by omega
  have hLn : 1 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hsub : E ⊆ R ∪ P := by
    intro p hp
    rcases (hE p hp).2.2.2 with h|h
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
  have hR := divisor_marker_recip hn₀ R (D := D) (δ := (1/1024:ℝ)) (fun p hp =>
    ⟨(hE p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩) hτ
  have hP := hpow P (fun p hp => by
    obtain ⟨hU,hn',hΛ,_⟩ := hE p (mem_filter.mp hp).1
    exact ⟨hU,hn',hΛ,(mem_filter.mp hp).2⟩)
  have hr : (n:ℝ)^(1/1024-1/16:ℝ) ≤ (n:ℝ)^(-1/64:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
  calc
    _ ≤ ∑ p ∈ R∪P,(1:ℝ)/p := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (∑ p ∈ R,(1:ℝ)/p)+(∑ p ∈ P,(1:ℝ)/p) := by
      have he : R∪P=(R\P)∪P := sdiff_union_self_eq_union.symm
      rw [he,sum_union sdiff_disjoint]
      exact add_le_add (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)) le_rfl
    _ ≤ D*(n:ℝ)^(-1/64:ℝ)+C*(L n)*(n:ℝ)^(-1/64:ℝ) := add_le_add (hR.trans (mul_le_mul_of_nonneg_left hr (by linarith))) hP
    _ ≤ _ := by
      have hh : D*(n:ℝ)^(-1/64:ℝ) ≤ (L n)*(D*(n:ℝ)^(-1/64:ℝ)) :=
        le_mul_of_one_le_left (by positivity) hLn
      nlinarith only [hh]

end
end B33ExceptionalReciprocals

end

section

namespace B33FrozenBalanced

open Finset Filter ArithmeticFunction Real B33BalancedDyadicAssembly B33FrozenRowForm
open B33BalancedFirstMoment B33ExceptionalMarkerBudget B33ExceptionalReciprocals
open B33FrozenData B33ShiftEnergy B33TrueShift
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def allMarkers (n : ℕ) : Finset ℕ := Ioc (U n) (big n)

def supported (n : ℕ) : Finset ℕ := (allMarkers n).filter (fun p => vonMangoldt p ≠ 0)

def exceptional (n : ℕ) : Finset ℕ := supported n \ goodPrimes n

def balance (n : ℕ) : ℂ := B33SelectedForms.f Set.univ n (prefixSet n (big n)) (prefixSet n (big n))

private theorem supported_mem {n p : ℕ} (hp : p ∈ supported n) :
    U n < p ∧ p ≤ big n ∧ vonMangoldt p ≠ 0 := by
  obtain ⟨h,hΛ⟩ := mem_filter.mp hp
  exact ⟨(mem_Ioc.mp h).1,(mem_Ioc.mp h).2,hΛ⟩

private theorem good_in_supported (n : ℕ) : goodPrimes n ⊆ supported n := by
  intro p hp
  obtain ⟨h,hprime,_⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨h,vonMangoldt_ne_zero_iff.mpr hprime.isPrimePow⟩

private theorem sum_union_bound {α : Type*} [DecidableEq α] (S T : Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ S ∪ T,f x ≤ (∑ x ∈ S,f x)+(∑ x ∈ T,f x) := by
  have h : S ∪ T = (S\T) ∪ T := sdiff_union_self_eq_union.symm
  rw [h,sum_union sdiff_disjoint]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun a _ _ => hf a)) le_rfl

private theorem row_same_zero {n p : ℕ} (h : ¬p ∣ n) :
    B33BoxRows.row n (B2 n) (B3 n) (B33RHKernelMain.U n) p p=0 := by
  rw [row_points n (B2 n) (B3 n) (B33RHKernelMain.U n) (p,p)]
  apply sum_eq_zero
  intro x hx
  exfalso
  have hl := (mem_filter.mp hx).2.1
  have hp : (p:ℤ) ∣ (n:ℤ) := ⟨x.1+x.2,by push_cast at hl; linear_combination -hl⟩
  exact h (by exact_mod_cast hp)

theorem balance_eq_supported (n : ℕ) :
    balance n = ((∑ j ∈ (supported n).product (supported n),term n j:ℝ):ℂ) := by
  unfold balance
  rw [B33FrozenMarkerRows.prefix_eq_recordsAt,recordForm_rows]
  have hel : eligible n (allMarkers n)=allMarkers n := by
    apply filter_eq_self.mpr
    intro p hp
    exact (mem_Ioc.mp hp).1
  change ((∑ p ∈ eligible n (allMarkers n),∑ q ∈ eligible n (allMarkers n),term n (p,q):ℝ):ℂ)=_
  rw [hel]
  congr 1
  calc
    _ = ∑ j ∈ (allMarkers n).product (allMarkers n),term n j := (sum_product _ _ _).symm
    _ = _ := by
      symm
      apply sum_subset
      · intro j hj
        obtain ⟨hp,hq⟩ := mem_product.mp hj
        exact mem_product.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hq).1⟩
      · intro j hj hnot
        obtain ⟨hp,hq⟩ := mem_product.mp hj
        by_cases h : vonMangoldt j.1=0
        · simp [term,h]
        by_cases h' : vonMangoldt j.2=0
        · simp [term,h']
        exact (hnot (mem_product.mpr ⟨mem_filter.mpr ⟨hp,h⟩,mem_filter.mpr ⟨hq,h'⟩⟩)).elim

set_option maxHeartbeats 900000 in
theorem balance_error {n : ℕ} (hn : 1 ≤ n) {D δ : ℝ} (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hτ : ∀ t : ℕ,0 < t → tau t ≤ D*(t:ℝ)^δ) :
    ‖balance n-((∑ j ∈ goodPairs n,term n j:ℝ):ℂ)‖ ≤
      2*(((L n)^2*(n:ℝ)*(D^4*(n:ℝ)^(4*δ)))*(∑ p ∈ exceptional n,(1:ℝ)/p)) := by
  let T := supported n
  let E := exceptional n
  let G := goodPairs n
  let W := T.product T
  let A := E.product T
  let B := T.product E
  let F := A ∪ B
  let C := ((L n)^2*(n:ℝ)*(D^4*(n:ℝ)^(4*δ)))*(∑ p ∈ E,(1:ℝ)/p)
  have hG : G ⊆ W := by
    intro j hj
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hj).1
    exact mem_product.mpr ⟨good_in_supported n hp,good_in_supported n hq⟩
  have hzero (j : ℕ × ℕ) (hj : j ∈ W\G) (hf : j ∉ F) : term n j=0 := by
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_sdiff.mp hj).1
    have hp' : j.1 ∈ goodPrimes n := by
      by_contra hh
      exact hf (mem_union_left _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨hp,hh⟩,hq⟩))
    have hq' : j.2 ∈ goodPrimes n := by
      by_contra hh
      exact hf (mem_union_right _ (mem_product.mpr ⟨hp,mem_sdiff.mpr ⟨hq,hh⟩⟩))
    have hpP := (mem_filter.mp hp').2.1
    have hqP := (mem_filter.mp hq').2.1
    have he : j.1=j.2 := by
      by_contra hn'
      exact (mem_sdiff.mp hj).2 (mem_filter.mpr
        ⟨mem_product.mpr ⟨hp',hq'⟩,(Nat.coprime_primes hpP hqP).2 hn'⟩)
    have hnot : ¬j.1 ∣ n := hpP.coprime_iff_not_dvd.1 (mem_filter.mp hp').2.2
    unfold term
    rw [←he,row_same_zero hnot,mul_zero]
  have hE (p : ℕ) (hp : p ∈ E) : 0 < p ∧ p ≤ n := by
    have h := supported_mem (mem_sdiff.mp hp).1
    exact ⟨by omega,h.2.1.trans (big_le n hn)⟩
  have hT (q : ℕ) (hq : q ∈ T) : 0 < q := by have := (supported_mem hq).1; omega
  have ha : ∑ j ∈ A,|term n j| ≤ C := by
    calc
      _ = ∑ p ∈ E,∑ q ∈ T,|term n (p,q)| := Finset.sum_product E T (fun j => |term n j|)
      _ ≤ _ := by
        simp only [term,abs_mul,abs_of_nonneg (vonMangoldt_nonneg (n := _))]
        exact marker_abs_budget n (B2 n) (B3 n) (U n) E T hE hT hD hδ hτ
  have hs : (∑ j ∈ B,|term n j|) = ∑ j ∈ A,|term n j| := by
    apply sum_bij (fun j _ => j.swap)
    · intro j hj
      exact mem_product.mpr ⟨(mem_product.mp hj).2,(mem_product.mp hj).1⟩
    · intro j hj k hk h
      simpa using congrArg Prod.swap h
    · intro j hj
      exact ⟨j.swap,mem_product.mpr ⟨(mem_product.mp hj).2,(mem_product.mp hj).1⟩,Prod.swap_swap _⟩
    · intro j _
      rw [term_symm]
  have hF : ∑ j ∈ F,|term n j| ≤ 2*C := by
    calc
      _ ≤ (∑ j ∈ A,|term n j|)+(∑ j ∈ B,|term n j|) := sum_union_bound _ _ _ (fun _ => abs_nonneg _)
      _ ≤ _ := by rw [hs]; linarith only [ha]
  rw [balance_eq_supported,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  change |(∑ j ∈ W,term n j) - ∑ j ∈ G,term n j| ≤ 2*C
  rw [←sum_sdiff_eq_sub hG]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ = ∑ j ∈ (W\G) ∩ F,|term n j| := by
      symm
      apply sum_subset inter_subset_left
      intro j hj hnot
      rw [hzero j hj (fun hF => hnot (mem_inter.mpr ⟨hj,hF⟩)),abs_zero]
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => abs_nonneg _)).trans hF

private theorem exceptional_recip {n : ℕ} (hn : 2 ≤ n) {D C : ℝ}
    (hD : 1 ≤ D) (hτ : tau n ≤ D*(n:ℝ)^(1/1024:ℝ))
    (hpow : ∀ S : Finset ℕ,
      (∀ p ∈ S,U n < p ∧ p ≤ n ∧ vonMangoldt p ≠ 0 ∧ ¬p.Prime) →
      (∑ p ∈ S,(1:ℝ)/p) ≤ C*(L n)*(n:ℝ)^(-1/64:ℝ)) :
    (∑ p ∈ exceptional n,(1:ℝ)/p) ≤ (D+C)*(L n)*(n:ℝ)^(-1/64:ℝ) := by
  apply B33ExceptionalReciprocals.exceptional_recip hn _ hD hτ _ hpow
  intro p hp
  obtain ⟨hsp,hgood⟩ := mem_sdiff.mp hp
  obtain ⟨hU,hbig,hΛ⟩ := supported_mem hsp
  refine ⟨hU,hbig.trans (big_le n (by omega)),hΛ,?_⟩
  by_cases h : p.Prime
  · right
    by_contra hn'
    exact hgood (mem_filter.mpr ⟨(mem_filter.mp hsp).1,h,h.coprime_iff_not_dvd.2 hn'⟩)
  · exact Or.inl h

set_option maxHeartbeats 1500000 in
theorem balance_log_rates (hRH : RiemannHypothesis) (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ‖balance n‖ ≤ C*(n:ℝ)/(L n)^a := by
  obtain ⟨C,hC,hpow⟩ := prime_power_marker_recip
  obtain ⟨D,hD,hτ'⟩ := B33ScaleLoss.divisor_root_constant 1024 (by decide)
  have hτ : ∀ t : ℕ,0 < t → tau t ≤ D*(t:ℝ)^(1/1024:ℝ) := by
    simpa only [tau,Nat.cast_ofNat] using hτ'
  let K := (32*(6+4*(2*3^16:ℝ)))
  let A := 2*D^4*(D+C)
  have hD₀ : 0 ≤ D := by linarith
  have hD₁ : 0 < D := by linarith
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨K+A,by dsimp only [K]; positivity,?_⟩
  have hl := B33LogPower.eventually_log_le_rpow (a+3)
    (by norm_num : (0:ℝ) < 3/256) (by norm_num : (0:ℝ) < 1)
  filter_upwards [goodPairs_log_rates hRH a,hl,eventually_ge_atTop (2:ℕ)] with n hgood hlog hn
  have hn₀ : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn₀
  have hLn : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hrec := exceptional_recip hn hD (hτ n hn₀) (hpow hn)
  have he := balance_error (n := n) (by omega) hD₀ (by norm_num : (0:ℝ) ≤ 1/1024) hτ
  let Y := (((∑ j ∈ goodPairs n,term n j:ℝ):ℂ))
  have hb : ‖balance n-Y‖ ≤ A*(n:ℝ)/(L n)^a := by
    apply he.trans
    calc
      _ ≤ 2*(((L n)^2*(n:ℝ)*(D^4*(n:ℝ)^(4*(1/1024):ℝ)))*
          ((D+C)*(L n)*(n:ℝ)^(-1/64:ℝ))) := by gcongr
      _ = A*(n:ℝ)^(253/256:ℝ)*(L n)^3 := by
        dsimp only [A]
        calc
          _ = (2*D^4*(D+C))*
              (((n:ℝ)^((1:ℝ)) * ((n:ℝ)^(4*(1/1024):ℝ)*(n:ℝ)^(-1/64:ℝ)))*(L n)^3) := by
            rw [Real.rpow_one]; ring
          _ = _ := by
            rw [←Real.rpow_add hnR,←Real.rpow_add hnR,show (1:ℝ)+(4*(1/1024)+(-1/64))=253/256 by norm_num]
            ring
      _ ≤ _ := by
        apply (le_div_iff₀ (pow_pos hLn _)).2
        have hp : (L n)^(3+a) ≤ (n:ℝ)^(3/256:ℝ) := by simpa only [Nat.add_comm,one_mul] using hlog
        calc
          _ = (A*(n:ℝ)^(253/256:ℝ))*(L n)^(3+a) := by rw [pow_add]; ring
          _ ≤ (A*(n:ℝ)^(253/256:ℝ))*(n:ℝ)^(3/256:ℝ) :=
            mul_le_mul_of_nonneg_left hp (by positivity)
          _ = _ := by rw [mul_assoc,←Real.rpow_add hnR,show (253/256:ℝ)+3/256=1 by norm_num,Real.rpow_one]
  have hg : ‖Y‖ ≤ K*(n:ℝ)/(L n)^a := by
    dsimp only [Y]
    rwa [Complex.norm_real,Real.norm_eq_abs]
  have ht : ‖balance n‖ ≤ ‖balance n-Y‖+‖Y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (balance n-Y) Y
  exact ht.trans ((add_le_add hb hg).trans_eq (by ring))

end
end B33FrozenBalanced

end

section

namespace B33FrozenMixedReduction

open Finset Filter Real ArithmeticFunction B33FrozenData B33FrozenBalanced B33TargetBridge
open B33RHKernelMain (L)
noncomputable section

def mixed (n : ℕ) : ℂ :=
  2*B33SelectedForms.f Set.univ n (high n (big n)) (prefixSet n (small n))

theorem mixed_rows (n : ℕ) :
    mixed n = (2:ℂ)*((∑ p ∈ (Ioc (big n) n).filter (fun p => U n < p),
      ∑ q ∈ Ioc (U n) (small n),vonMangoldt q*vonMangoldt p*
        B33BoxRows.row n (B2 n) (B3 n) (U n) p q:ℝ):ℂ) := by
  rw [mixed,B33FrozenMarkerRows.high_eq_recordsAt,B33FrozenMarkerRows.prefix_eq_recordsAt,
    B33FrozenRowForm.recordForm_rows]
  have he : B33FrozenRowForm.eligible n (Ioc (U n) (small n))=Ioc (U n) (small n) :=
    filter_eq_self.mpr (fun q hq => (mem_Ioc.mp hq).1)
  rw [he]

theorem circle_balance_mixed {n : ℕ} (hn : 1 ≤ n) :
    B33CircleResidual.circle n = balance n+mixed n := by
  unfold B33CircleResidual.circle balance mixed
  rw [B33SelectedForms.F_decomposition Set.univ hn,
    B33SelectedForms.f_symm Set.univ n (high n (big n)) (prefixSet n (small n))]

theorem balance_small (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ‖balance n‖ ≤ ε*(n:ℝ) := by
  obtain ⟨C,hC,hb⟩ := balance_log_rates hRH 1
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop (C/ε)
  filter_upwards [hb,hlog] with n hn hl
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hc : C/ε ≤ L n := by
    change C/ε ≤ Real.log (n:ℝ) at hl
    unfold L
    linarith
  have hC' := (div_le_iff₀ hε).1 hc
  rw [pow_one] at hn
  apply hn.trans
  apply (div_le_iff₀ hL).2
  calc
    _ ≤ (L n*ε)*(n:ℝ) := mul_le_mul_of_nonneg_right hC' (by positivity)
    _ = _ := by ring

theorem frozen_iff_mixed (hRH : RiemannHypothesis) : FrozenTarget ↔ lowerSmall mixed := by
  apply B33CircleResidual.frozen_iff_circle.trans
  apply lowerSmall_transfer
  intro ε hε
  filter_upwards [balance_small hRH hε,eventually_ge_atTop (1:ℕ)] with n hn hn₁
  rw [circle_balance_mixed hn₁,add_sub_cancel_right]
  exact hn

end
end B33FrozenMixedReduction

end
