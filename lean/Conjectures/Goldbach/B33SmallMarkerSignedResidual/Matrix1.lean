import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared13
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared19
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared26
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared27
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared3
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared5
import Mathlib

section

namespace B33HighPrimeLongCoefficient

open Finset ArithmeticFunction B33MovingBoundaryMass B33RHKernelMain
open scoped Classical
noncomputable section

def shortDifference (U g r₀ v : ℕ) : ℝ :=
  B33TrueShift.trunc U ((g*v:ℕ):ℤ)-B33TrueShift.trunc (U/r₀) ((g*v:ℕ):ℤ)

def coefficient (P V : Finset ℕ) (U g r₀ m : ℕ) : ℂ :=
  ∑ p ∈ m.divisors,if p ∈ P ∧ m/p ∈ V then
    (vonMangoldt p:ℂ)*(shortDifference U g r₀ (m/p):ℂ) else 0

theorem coefficient_fiber {m : ℕ} (hm : 0 < m) (P V : Finset ℕ) (U g r₀ : ℕ) :
    coefficient P V U g r₀ m=
      ∑ a ∈ (P.product V).filter (fun a => a.1*a.2=m),
        (vonMangoldt a.1:ℂ)*(shortDifference U g r₀ a.2:ℂ) := by
  unfold coefficient
  rw [←sum_filter]
  apply sum_bij (fun p _ => (p,m/p))
  · intro p hp
    obtain ⟨hd,hpP,hvV⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hpP,hvV⟩,
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)⟩
  · intro p hp q hq he
    exact congrArg Prod.fst he
  · intro a ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    obtain ⟨hp,hv⟩ := mem_product.mp ha
    have hd : a.1 ∣ m := ⟨a.2,he.symm⟩
    have hp₀ : 0 < a.1 := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at he; omega)
    have hv' : m/a.1=a.2 := by rw [←he,Nat.mul_div_cancel_left _ hp₀]
    refine ⟨a.1,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩,hp,by simpa only [hv'] using hv⟩,?_⟩
    exact Prod.ext rfl hv'
  · intro p hp
    rfl

theorem group_source (P V : Finset ℕ) (U g r₀ : ℕ) (F : ℕ → ℂ)
    (hP : ∀ p ∈ P,0 < p) (hV : ∀ v ∈ V,0 < v) :
    (∑ p ∈ P,∑ v ∈ V,(vonMangoldt p:ℂ)*(shortDifference U g r₀ v:ℂ)*F (p*v))=
      ∑ m ∈ (P.product V).image (fun a => a.1*a.2),coefficient P V U g r₀ m*F m := by
  let S := P.product V
  let f := fun a : ℕ × ℕ => a.1*a.2
  have hmap (a : ℕ × ℕ) (ha : a ∈ S) : f a ∈ S.image f := mem_image_of_mem f ha
  rw [(sum_product P V (fun a : ℕ × ℕ =>
    (vonMangoldt a.1:ℂ)*(shortDifference U g r₀ a.2:ℂ)*F (a.1*a.2))).symm]
  change (∑ a ∈ S,(vonMangoldt a.1:ℂ)*(shortDifference U g r₀ a.2:ℂ)*F (f a)) = _
  rw [←sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro m hm
  have hm₀ : 0 < m := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
    obtain ⟨hp,hv⟩ := mem_product.mp ha
    exact Nat.mul_pos (hP _ hp) (hV _ hv)
  rw [coefficient_fiber hm₀ P V U g r₀,sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [(mem_filter.mp ha).2]

theorem shortDifference_bound {g v : ℕ} (hg : 0 < g) (hv : 0 < v) (U r₀ : ℕ) :
    |shortDifference U g r₀ v| ≤ 2*tau g*tau v := by
  have hh : |shortDifference U g r₀ v| ≤
      |B33TrueShift.trunc U ((g*v:ℕ):ℤ)|+|B33TrueShift.trunc (U/r₀) ((g*v:ℕ):ℤ)| := by
    simpa only [shortDifference,sub_eq_add_neg,abs_neg] using
      abs_add_le (B33TrueShift.trunc U ((g*v:ℕ):ℤ)) (-B33TrueShift.trunc (U/r₀) ((g*v:ℕ):ℤ))
  exact hh.trans ((add_le_add
    (B33PrincipalBoundary.scaled_trunc_abs (U := U) hg hv)
    (B33PrincipalBoundary.scaled_trunc_abs (U := U/r₀) hg hv)).trans_eq (by ring))

theorem tau_of_dvd {v m : ℕ} (hvm : v ∣ m) (hm : 0 < m) : tau v ≤ tau m := by
  unfold tau
  exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hm.ne' hvm)

theorem coefficient_bound {N g m : ℕ} (hg : 0 < g) (hm : 0 < m)
    (P V : Finset ℕ) (hP : P ⊆ Icc 1 N) (U r₀ : ℕ) :
    ‖coefficient P V U g r₀ m‖ ≤ 2*tau g*L N*(tau m)^2 := by
  have hτ : 0 ≤ tau g := by unfold tau; positivity
  have hτm : 0 ≤ tau m := by unfold tau; positivity
  have hL : 0 ≤ L N := by unfold L; linarith [Real.log_natCast_nonneg N]
  unfold coefficient
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _p ∈ m.divisors,2*tau g*L N*tau m := by
      apply sum_le_sum
      intro p hp
      by_cases h : p ∈ P ∧ m/p ∈ V
      · rw [ite_eq_left h,norm_mul]
        have hp₀ := Nat.pos_of_mem_divisors hp
        have hd := Nat.dvd_of_mem_divisors hp
        have hv : 0 < m/p := Nat.div_pos (Nat.le_of_dvd hm hd) hp₀
        have hvm : m/p ∣ m := Nat.div_dvd_of_dvd hd
        have hs := (shortDifference_bound hg hv U r₀).trans
          (mul_le_mul_of_nonneg_left (tau_of_dvd hvm hm) (by positivity))
        have hΛ := B33ActualSourceLoss.mangoldt_norm_le_log hp₀ (mem_Icc.mp (hP h.1)).2
        have hsC : ‖(shortDifference U g r₀ (m/p):ℂ)‖ ≤ 2*tau g*tau m := by
          rw [Complex.norm_real,Real.norm_eq_abs]
          exact hs
        calc
          _ ≤ L N*(2*tau g*tau m) := mul_le_mul hΛ hsC (norm_nonneg _) hL
          _ = _ := by ring
      · rw [ite_eq_right h,norm_zero]
        positivity
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; unfold tau; push_cast; ring

theorem coefficient_energy {N g T : ℕ} (hg : 0 < g)
    (P V A : Finset ℕ) (hP : P ⊆ Icc 1 N) (hA : A ⊆ Ioc 0 T) (U r₀ : ℕ) :
    ∑ m ∈ A,‖coefficient P V U g r₀ m‖^2 ≤
      4*(tau g)^2*(L N)^2*(T:ℝ)*(harmonic T:ℝ)^15 := by
  have hτ : 0 ≤ tau g := by unfold tau; positivity
  have hL : 0 ≤ L N := by unfold L; linarith [Real.log_natCast_nonneg N]
  calc
    _ ≤ ∑ m ∈ A,(4*(tau g)^2*(L N)^2)*(tau m)^4 := by
      apply sum_le_sum
      intro m hm
      exact (pow_le_pow_left₀ (norm_nonneg _)
        (coefficient_bound hg (mem_Ioc.mp (hA hm)).1 P V hP U r₀) 2).trans_eq (by ring)
    _ = (4*(tau g)^2*(L N)^2)*∑ m ∈ A,(tau m)^4 := (mul_sum _ _ _).symm
    _ ≤ (4*(tau g)^2*(L N)^2)*∑ m ∈ Ioc 0 T,(tau m)^4 :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hA (by intros; positivity)) (by positivity)
    _ ≤ (4*(tau g)^2*(L N)^2)*((T:ℝ)*(harmonic T:ℝ)^15) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact B33DivisorMoment.sum_divisor_fourth_power_le T
    _ = _ := by ring

end
end B33HighPrimeLongCoefficient

end

section

namespace B33IntervalFourierWeights

open Finset ZMod
open B13InnerLowNearAndEndpointSavingProof.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
noncomputable section

variable {M : ℕ} [NeZero M]

def coefficient (A : ℤ) (L : ℕ) (h : ZMod M) : ℂ :=
  (M:ℂ)⁻¹*intervalFourier M A L h

def majorant (h : ZMod M) : ℝ :=
  if h=0 then 1 else (h.val:ℝ)⁻¹+((M-h.val:ℕ):ℝ)⁻¹

theorem majorant_pos (h : ZMod M) : 0 < majorant h := by
  unfold majorant
  split_ifs with hh
  · norm_num
  · have hv : 0 < h.val := Nat.pos_of_ne_zero (fun hv => hh ((ZMod.val_eq_zero h).mp hv))
    exact add_pos_of_pos_of_nonneg (inv_pos.mpr (by exact_mod_cast hv)) (by positivity)

theorem coefficient_bound (A : ℤ) (L : ℕ) (hL : L ≤ M) (h : ZMod M) :
    ‖coefficient A L h‖ ≤ majorant h := by
  have hM : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
  rw [coefficient,norm_mul,norm_inv,Complex.norm_natCast]
  by_cases hh : h=0
  · rw [majorant,if_pos hh]
    exact (mul_le_mul_of_nonneg_left (intervalFourier_norm_le_length A L h) (by positivity)).trans
      (by simpa only [inv_mul_cancel₀ hM.ne'] using
        mul_le_mul_of_nonneg_left (by exact_mod_cast hL : (L:ℝ) ≤ M) (inv_nonneg.mpr hM.le))
  · have hv : 0 < h.val := Nat.pos_of_ne_zero (fun hv => hh ((ZMod.val_eq_zero h).mp hv))
    have hb := intervalFourier_norm_le_reciprocals A L h.val hv (ZMod.val_lt h)
    rw [ZMod.natCast_zmod_val] at hb
    rw [majorant,if_neg hh]
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by field_simp)

private theorem sum_zmod_eq_range (f : ZMod M → ℝ) :
    ∑ h : ZMod M,f h=∑ k ∈ range M,f (k:ZMod M) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  rw [←Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl (fun i _ => congrArg f (ZMod.natCast_zmod_val i).symm)

theorem majorant_mass : (∑ h : ZMod M,majorant h) ≤ 3+2*Real.log M := by
  have hM : 0 < M := NeZero.pos M
  rw [sum_zmod_eq_range,sum_range_eq_add_Ico _ hM]
  have hk (k : ℕ) (hk : k ∈ Ico 1 M) :
      majorant (k:ZMod M)=(k:ℝ)⁻¹+((M-k:ℕ):ℝ)⁻¹ := by
    have hv : (k:ZMod M).val=k := ZMod.val_natCast_of_lt (mem_Ico.mp hk).2
    have hn : (k:ZMod M) ≠ 0 := fun hz => by
      have hzv := congrArg ZMod.val hz
      rw [hv,ZMod.val_zero] at hzv
      have hk₀ : 0 < k := (Nat.zero_lt_one).trans_le (mem_Ico.mp hk).1
      omega
    simp only [majorant,if_neg hn,hv]
  have hs : (∑ k ∈ Ico 1 M,majorant (k:ZMod M)) ≤ 2*(harmonic M:ℝ) := by
    rw [show (∑ k ∈ Ico 1 M,majorant (k:ZMod M))=
      ∑ k ∈ Ico 1 M,((k:ℝ)⁻¹+((M-k:ℕ):ℝ)⁻¹) from sum_congr rfl hk]
    rw [sum_add_distrib,sum_Ico_reflect (fun n : ℕ => (n:ℝ)⁻¹) 1 (m:=M) (n:=M) (by omega)]
    simp only [Nat.add_sub_cancel_left,Nat.add_sub_cancel_right]
    rw [show (∑ k ∈ Ico 1 M,(k:ℝ)⁻¹)+(∑ k ∈ Ico 1 M,(k:ℝ)⁻¹)=
      2*(∑ k ∈ Ico 1 M,(k:ℝ)⁻¹) by ring]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    simp only [Rat.cast_inv,Rat.cast_natCast]
    exact sum_le_sum_of_subset_of_nonneg
      (fun k hk => mem_Icc.mpr ⟨(mem_Ico.mp hk).1,(mem_Ico.mp hk).2.le⟩) (fun _ _ _ => by positivity)
  have hH : (harmonic M:ℝ) ≤ 1+Real.log M :=
    by exact_mod_cast harmonic_le_one_add_log M
  have hz : majorant (0:ZMod M)=1 := by simp only [majorant,ite_true]
  simp only [Nat.cast_zero]
  rw [hz]
  linarith only [hs,hH]

def normalized (A : ℤ) (L : ℕ) (h : ZMod M) : ℂ := coefficient A L h/(majorant h:ℂ)

theorem normalized_bound (A : ℤ) (L : ℕ) (hL : L ≤ M) (h : ZMod M) :
    ‖normalized A L h‖ ≤ 1 := by
  rw [normalized,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (majorant_pos h)]
  exact (div_le_one (majorant_pos h)).mpr (coefficient_bound A L hL h)

theorem coefficient_exact (A : ℤ) (L : ℕ) (h : ZMod M) :
    coefficient A L h=(majorant h:ℂ)*normalized A L h := by
  unfold normalized
  have hh : (majorant h:ℂ) ≠ 0 := by exact_mod_cast (majorant_pos h).ne'
  field_simp

end
end B33IntervalFourierWeights

end

section

namespace B33IntervalFourierGate

open Finset ZMod B33IntervalFourierWeights
open B13InnerLowNearAndEndpointSavingProof.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
noncomputable section

variable {M : ℕ} [NeZero M]

def gate (A : ℤ) (L : ℕ) (x : ZMod M) : ℂ :=
  ∑ j ∈ range L,if x=(A:ZMod M)+(j:ZMod M) then 1 else 0

private theorem dft_gate (A : ℤ) (L : ℕ) (h : ZMod M) :
    ZMod.dft (gate A L) h=intervalFourier M A L (-h) := by
  simp only [ZMod.dft_apply,smul_eq_mul,gate,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [sum_ite_eq',mem_univ,ite_true,neg_mul]
  congr 1
  ring

theorem gate_fourier (A : ℤ) (L : ℕ) (x : ZMod M) :
    gate A L x=∑ h : ZMod M,coefficient A L h*stdAddChar (-h*x) := by
  have hInv := congrFun (ZMod.dft.symm_apply_apply (gate A L)) x
  have hE : (∑ h : ZMod M,stdAddChar (h*x)*intervalFourier M A L (-h))=
      ∑ h : ZMod M,stdAddChar (-h*x)*intervalFourier M A L h :=
    Fintype.sum_equiv (Equiv.neg _) _ _ (fun h => by simp only [Equiv.neg_apply,neg_neg])
  calc
    _ = (M:ℂ)⁻¹*∑ h : ZMod M,stdAddChar (h*x)*intervalFourier M A L (-h) := by
      simpa only [ZMod.invDFT_apply,smul_eq_mul,dft_gate] using hInv.symm
    _ = _ := by
      rw [hE,mul_sum]
      apply sum_congr rfl
      intro h _
      unfold coefficient
      ring

theorem gate_normalized (A : ℤ) (L : ℕ) (x : ZMod M) :
    gate A L x=∑ h : ZMod M,(majorant h:ℂ)*normalized A L h*stdAddChar (-h*x) := by
  rw [gate_fourier]
  apply sum_congr rfl
  intro h _
  rw [coefficient_exact]

theorem gate_nat_interval (A L p : ℕ) (hL : A+L ≤ M) (hp : p < M) :
    gate (A:ℤ) L (p:ZMod M)=if p ∈ Ico A (A+L) then 1 else 0 := by
  have hc (j : ℕ) (hj : j ∈ range L) :
      (p:ZMod M)=((A:ℤ):ZMod M)+(j:ZMod M) ↔ p=A+j := by
    have hjM : A+j < M := (Nat.add_lt_add_left (mem_range.mp hj) A).trans_le hL
    rw [Int.cast_natCast,←Nat.cast_add]
    constructor
    · intro he
      have hv := congrArg ZMod.val he
      simpa only [ZMod.val_natCast_of_lt hp,ZMod.val_natCast_of_lt hjM] using hv
    · intro he
      rw [he]
  unfold gate
  rw [show (∑ j ∈ range L,if (p:ZMod M)=((A:ℤ):ZMod M)+(j:ZMod M) then (1:ℂ) else 0)=
      ∑ j ∈ range L,if p=A+j then (1:ℂ) else 0 from
    sum_congr rfl (fun j hj => by simp only [hc j hj])]
  by_cases hAp : A ≤ p
  · have he (j : ℕ) : p=A+j ↔ j=p-A := by omega
    simp only [he]
    simp only [sum_ite_eq',mem_range,mem_Ico]
    have hh : p-A < L ↔ p < A+L := by omega
    simp only [hh,hAp,true_and]
  · have he (j : ℕ) : p ≠ A+j := by omega
    simp only [he,ite_false,sum_const_zero,mem_Ico,hAp,false_and]

theorem separate_window {ι : Type*} (Q : Finset ι) (P : Finset ℕ)
    (A : ι → ℤ) (L : ι → ℕ) (lam : ι → ℂ) (alpha : ℕ → ℂ) (F : ι → ℕ → ℂ) :
    (∑ q ∈ Q,lam q*∑ p ∈ P,alpha p*gate (A q) (L q) (p:ZMod M)*F q p)=
      ∑ h : ZMod M,(majorant h:ℂ)*
        (∑ q ∈ Q,(lam q*normalized (A q) (L q) h)*
          ∑ p ∈ P,(alpha p*stdAddChar (-h*(p:ZMod M)))*F q p) := by
  simp_rw [gate_normalized]
  simp only [mul_sum,sum_mul]
  conv_lhs => enter [2,q]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro p _
  ring

theorem alpha_phase_norm (alpha : ℕ → ℂ) (h : ZMod M) (p : ℕ) :
    ‖alpha p*stdAddChar (-h*(p:ZMod M))‖=‖alpha p‖ := by
  rw [norm_mul,stdAddChar_norm,mul_one]

theorem outer_coefficient_bound {ι : Type*} (A : ι → ℤ) (L : ι → ℕ) (lam : ι → ℂ)
    (hL : ∀ q,L q ≤ M) (hlam : ∀ q,‖lam q‖ ≤ 1) (q : ι) (h : ZMod M) :
    ‖lam q*normalized (A q) (L q) h‖ ≤ 1 := by
  rw [norm_mul]
  simpa only [one_mul] using mul_le_mul (hlam q) (normalized_bound (A q) (L q) (hL q) h)
    (norm_nonneg _) zero_le_one

end
end B33IntervalFourierGate

end

section

namespace B33WeightedLongCoefficient

open Finset ArithmeticFunction B33MovingBoundaryMass B33RHKernelMain
open B33HighPrimeLongCoefficient (shortDifference shortDifference_bound tau_of_dvd)
open B13InnerLowNearAndEndpointSavingProof.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry (stdAddChar_norm)
open scoped Classical
noncomputable section

def coefficient (P V : Finset ℕ) (U g r₀ m : ℕ) (w : ℕ → ℕ → ℂ) : ℂ :=
  ∑ p ∈ m.divisors,if p ∈ P ∧ m/p ∈ V then
    (vonMangoldt p:ℂ)*(shortDifference U g r₀ (m/p):ℂ)*w p (m/p) else 0

theorem coefficient_fiber {m : ℕ} (hm : 0 < m) (P V : Finset ℕ) (U g r₀ : ℕ) (w : ℕ → ℕ → ℂ) :
    coefficient P V U g r₀ m w=
      ∑ a ∈ (P.product V).filter (fun a => a.1*a.2=m),
        (vonMangoldt a.1:ℂ)*(shortDifference U g r₀ a.2:ℂ)*w a.1 a.2 := by
  unfold coefficient
  rw [←sum_filter]
  apply sum_bij (fun p _ => (p,m/p))
  · intro p hp
    obtain ⟨hd,hpP,hvV⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hpP,hvV⟩,
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)⟩
  · intro p hp q hq he
    exact congrArg Prod.fst he
  · intro a ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    obtain ⟨hp,hv⟩ := mem_product.mp ha
    have hd : a.1 ∣ m := ⟨a.2,he.symm⟩
    have hp₀ : 0 < a.1 := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at he; omega)
    have hv' : m/a.1=a.2 := by rw [←he,Nat.mul_div_cancel_left _ hp₀]
    refine ⟨a.1,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩,hp,by simpa only [hv'] using hv⟩,?_⟩
    exact Prod.ext rfl hv'
  · intro p hp
    rfl

theorem group_source (P V : Finset ℕ) (U g r₀ : ℕ) (w : ℕ → ℕ → ℂ) (F : ℕ → ℂ)
    (hP : ∀ p ∈ P,0 < p) (hV : ∀ v ∈ V,0 < v) :
    (∑ p ∈ P,∑ v ∈ V,(vonMangoldt p:ℂ)*(shortDifference U g r₀ v:ℂ)*w p v*F (p*v))=
      ∑ m ∈ (P.product V).image (fun a => a.1*a.2),coefficient P V U g r₀ m w*F m := by
  let S := P.product V
  let f := fun a : ℕ × ℕ => a.1*a.2
  have hmap (a : ℕ × ℕ) (ha : a ∈ S) : f a ∈ S.image f := mem_image_of_mem f ha
  rw [(sum_product P V (fun a : ℕ × ℕ =>
    (vonMangoldt a.1:ℂ)*(shortDifference U g r₀ a.2:ℂ)*w a.1 a.2*F (a.1*a.2))).symm]
  change (∑ a ∈ S,(vonMangoldt a.1:ℂ)*(shortDifference U g r₀ a.2:ℂ)*w a.1 a.2*F (f a)) = _
  rw [←sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro m hm
  have hm₀ : 0 < m := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
    obtain ⟨hp,hv⟩ := mem_product.mp ha
    exact Nat.mul_pos (hP _ hp) (hV _ hv)
  rw [coefficient_fiber hm₀ P V U g r₀ w,sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [(mem_filter.mp ha).2]

theorem coefficient_bound {N g m : ℕ} (hg : 0 < g) (hm : 0 < m)
    (P V : Finset ℕ) (hP : P ⊆ Icc 1 N) (U r₀ : ℕ) (w : ℕ → ℕ → ℂ)
    (hw : ∀ p v,‖w p v‖ ≤ 1) :
    ‖coefficient P V U g r₀ m w‖ ≤ 2*tau g*L N*(tau m)^2 := by
  have hτ : 0 ≤ tau g := by unfold tau; positivity
  have hτm : 0 ≤ tau m := by unfold tau; positivity
  have hL : 0 ≤ L N := by unfold L; linarith [Real.log_natCast_nonneg N]
  unfold coefficient
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _p ∈ m.divisors,2*tau g*L N*tau m := by
      apply sum_le_sum
      intro p hp
      by_cases h : p ∈ P ∧ m/p ∈ V
      · rw [ite_eq_left h,norm_mul,norm_mul]
        have hp₀ := Nat.pos_of_mem_divisors hp
        have hd := Nat.dvd_of_mem_divisors hp
        have hv : 0 < m/p := Nat.div_pos (Nat.le_of_dvd hm hd) hp₀
        have hvm : m/p ∣ m := Nat.div_dvd_of_dvd hd
        have hs := (shortDifference_bound hg hv U r₀).trans
          (mul_le_mul_of_nonneg_left (tau_of_dvd hvm hm) (by positivity))
        have hΛ := B33ActualSourceLoss.mangoldt_norm_le_log hp₀ (mem_Icc.mp (hP h.1)).2
        have hsC : ‖(shortDifference U g r₀ (m/p):ℂ)‖ ≤ 2*tau g*tau m := by
          rw [Complex.norm_real,Real.norm_eq_abs]
          exact hs
        exact (mul_le_mul (mul_le_mul hΛ hsC (norm_nonneg _) hL) (hw p (m/p))
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      · rw [ite_eq_right h,norm_zero]
        positivity
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; unfold tau; push_cast; ring

theorem coefficient_energy {N g T : ℕ} (hg : 0 < g)
    (P V A : Finset ℕ) (hP : P ⊆ Icc 1 N) (hA : A ⊆ Ioc 0 T) (U r₀ : ℕ)
    (w : ℕ → ℕ → ℂ) (hw : ∀ p v,‖w p v‖ ≤ 1) :
    ∑ m ∈ A,‖coefficient P V U g r₀ m w‖^2 ≤
      4*(tau g)^2*(L N)^2*(T:ℝ)*(harmonic T:ℝ)^15 := by
  have hτ : 0 ≤ tau g := by unfold tau; positivity
  have hL : 0 ≤ L N := by unfold L; linarith [Real.log_natCast_nonneg N]
  calc
    _ ≤ ∑ m ∈ A,(4*(tau g)^2*(L N)^2)*(tau m)^4 := by
      apply sum_le_sum
      intro m hm
      exact (pow_le_pow_left₀ (norm_nonneg _)
        (coefficient_bound hg (mem_Ioc.mp (hA hm)).1 P V hP U r₀ w hw) 2).trans_eq (by ring)
    _ = (4*(tau g)^2*(L N)^2)*∑ m ∈ A,(tau m)^4 := (mul_sum _ _ _).symm
    _ ≤ (4*(tau g)^2*(L N)^2)*∑ m ∈ Ioc 0 T,(tau m)^4 :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hA (by intros; positivity)) (by positivity)
    _ ≤ (4*(tau g)^2*(L N)^2)*((T:ℝ)*(harmonic T:ℝ)^15) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact B33DivisorMoment.sum_divisor_fourth_power_le T
    _ = _ := by ring

theorem ramare_weight_le_one (I : Finset ℕ) (b : ℕ) : B33GlobalRamare.weight I b ≤ 1 := by
  unfold B33GlobalRamare.weight
  simpa only [one_div_one] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (le_add_of_nonneg_right (Nat.cast_nonneg (B33GlobalRamare.dividing I b).card))

def ramarePhase {M : ℕ} [NeZero M] (I bad : Finset ℕ) (g : ℕ) (h : ZMod M) (p v : ℕ) : ℂ :=
  if B33RankinGeometrySource.divisorBad bad (g*v) then 0 else
    (B33GlobalRamare.weight I (g*v):ℂ)*ZMod.stdAddChar (-h*(p:ZMod M))

theorem ramarePhase_bound {M : ℕ} [NeZero M] (I bad : Finset ℕ) (g : ℕ)
    (h : ZMod M) (p v : ℕ) : ‖ramarePhase I bad g h p v‖ ≤ 1 := by
  unfold ramarePhase
  split_ifs
  · norm_num
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (B33GlobalRamare.weight_nonneg I (g*v)),stdAddChar_norm,mul_one]
    exact ramare_weight_le_one I (g*v)

end
end B33WeightedLongCoefficient

end

section

namespace B33ActualMPBlock

open Finset ArithmeticFunction B33FrozenData B33CenteredMixed B33MixedConductorForm
open B33HighPrimeDispersion B33WeightedKernelSource B33WeightedLongCoefficient
open B33HighPrimeLongCoefficient (shortDifference)
open scoped Classical
noncomputable section

def physicalBlock (n g r₀ : ℕ) (S : Finset (ℕ×ℕ)) (I P V : Finset ℕ)
    (lam : (ℕ×ℕ) → ℂ) (w : ℕ → ℕ → ℂ) : ℂ :=
  ∑ z ∈ S,lam z*∑ r ∈ I,∑ p ∈ P,∑ v ∈ V,
    (vonMangoldt p:ℂ)*(shortDifference (U n) g r₀ v:ℂ)*w p v*
      B33CenteredRectangleKernel.error (modulus n z.2 z.1) (residue n z.1) p ((r*v:ℕ):ℤ)

def labelRow (n g : ℕ) (S : Finset (ℕ×ℕ)) (I : Finset ℕ)
    (lam : (ℕ×ℕ) → ℂ) (m : ℕ) : ℂ :=
  ∑ z ∈ S,lam z*∑ r ∈ I,
    (hit ((n/g:ℕ):ℤ) (modulus n z.2 z.1) m r-mean (modulus n z.2 z.1) m r)

theorem actual_kernel (n g : ℕ) (z : ℕ×ℕ) (p r v : ℕ) (hn : 1 ≤ n)
    (hz : z.2 ∈ smallPrimes n ∧ z.1 ∈ Ioc 0 (U n) ∧ common n z.1=g)
    (hp : p ∈ largePrimes n) :
    B33CenteredRectangleKernel.error (modulus n z.2 z.1) (residue n z.1) p ((r*v:ℕ):ℤ)=
      hit ((n/g:ℕ):ℤ) (modulus n z.2 z.1) (p*v) r-mean (modulus n z.2 z.1) (p*v) r := by
  rw [original_product_kernel n z.2 z.1 p r v hn hz.1 hz.2.1 hp]
  simp only [residue,hz.2.2]

theorem physical_grouping (n g r₀ : ℕ) (S : Finset (ℕ×ℕ)) (I P V : Finset ℕ)
    (lam : (ℕ×ℕ) → ℂ) (w : ℕ → ℕ → ℂ) (hn : 1 ≤ n)
    (hS : ∀ z ∈ S,z.2 ∈ smallPrimes n ∧ z.1 ∈ Ioc 0 (U n) ∧ common n z.1=g)
    (hP : P ⊆ largePrimes n) (hV : ∀ v ∈ V,0 < v) :
    physicalBlock n g r₀ S I P V lam w=
      ∑ m ∈ (P.product V).image (fun a => a.1*a.2),
        coefficient P V (U n) g r₀ m w*labelRow n g S I lam m := by
  unfold physicalBlock
  have hstep (z : ℕ×ℕ) (hz : z ∈ S) (r : ℕ) :
      (∑ p ∈ P,∑ v ∈ V,
        (vonMangoldt p:ℂ)*(shortDifference (U n) g r₀ v:ℂ)*w p v*
          B33CenteredRectangleKernel.error (modulus n z.2 z.1) (residue n z.1) p ((r*v:ℕ):ℤ))=
      ∑ m ∈ (P.product V).image (fun a => a.1*a.2),
        coefficient P V (U n) g r₀ m w*
          (hit ((n/g:ℕ):ℤ) (modulus n z.2 z.1) m r-mean (modulus n z.2 z.1) m r) := by
    calc
      _ = ∑ p ∈ P,∑ v ∈ V,
          (vonMangoldt p:ℂ)*(shortDifference (U n) g r₀ v:ℂ)*w p v*
            (hit ((n/g:ℕ):ℤ) (modulus n z.2 z.1) (p*v) r-
              mean (modulus n z.2 z.1) (p*v) r) := by
        apply sum_congr rfl
        intro p hp
        apply sum_congr rfl
        intro v hv
        rw [actual_kernel n g z p r v hn (hS z hz) (hP hp)]
      _ = _ := group_source P V (U n) g r₀ w
        (fun m => hit ((n/g:ℕ):ℤ) (modulus n z.2 z.1) m r-mean (modulus n z.2 z.1) m r)
        (fun p hp => (B33FrozenGridReduction.large_specs (hP hp)).1.pos) hV
  have htop := sum_congr rfl (fun (z : ℕ×ℕ) (hz : z ∈ S) =>
    congrArg (fun a : ℂ => lam z*a)
      (sum_congr rfl (fun (r : ℕ) (_hr : r ∈ I) => hstep z hz r)))
  rw [htop]
  simp only [mul_sum]
  conv_lhs => enter [2,z]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  unfold labelRow
  simp only [mul_sum]
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro r hr
  ring

end
end B33ActualMPBlock

end

section

namespace B33ActualMPModuli

open Finset ArithmeticFunction B33FrozenData B33CenteredMixed B33MixedConductorForm
open B33FrozenGridReduction
open B33ActualMPBlock B33HighPrimeDispersion
open scoped Classical
noncomputable section

def labels (n g : ℕ) : Finset (ℕ×ℕ) :=
  ((Ioc 0 (U n)).product (smallPrimes n)).filter (fun z =>
    common n z.1=g ∧ moebius z.1≠0 ∧ B33LowConductorSum.cutoff n<z.2*z.1)

def index (n : ℕ) (z : ℕ×ℕ) : ℕ := modulus n z.2 z.1

def moduli (n : ℕ) (S : Finset (ℕ×ℕ)) : Finset ℕ := S.image (index n)

def coefficient (n : ℕ) (S : Finset (ℕ×ℕ)) (f : (ℕ×ℕ) → ℂ) (c : ℕ) : ℂ :=
  ∑ z ∈ S.filter (fun z => index n z=c),f z

theorem index_injective (n g : ℕ) (S : Finset (ℕ×ℕ)) (hS : S ⊆ labels n g) :
    Set.InjOn (index n) (S: Set (ℕ×ℕ)) := by
  intro z hz w hw heq
  have hzs := mem_filter.mp (hS hz)
  have hws := mem_filter.mp (hS hw)
  have hzP := mem_product.mp hzs.1
  have hwP := mem_product.mp hws.1
  have h := B33MixedModulusIndex.modulus_injective
    (small_specs hzP.2).1 (small_specs hwP.2).1 (small_specs hzP.2).2.1
    (mem_Ioc.mp hwP.1).2 (mem_Ioc.mp hwP.1).1
    (hzs.2.1.trans hws.2.1.symm) heq
  exact Prod.ext h.2 h.1

theorem fibre_single (n g : ℕ) (S : Finset (ℕ×ℕ)) (hS : S ⊆ labels n g)
    (z : ℕ×ℕ) (hz : z ∈ S) : S.filter (fun w => index n w=index n z)={z} := by
  ext w
  simp only [mem_filter,mem_singleton]
  constructor
  · intro hw
    exact index_injective n g S hS hw.1 hz hw.2
  · intro hw
    subst w
    exact ⟨hz,rfl⟩

theorem coefficient_at_label (n g : ℕ) (S : Finset (ℕ×ℕ)) (hS : S ⊆ labels n g)
    (f : (ℕ×ℕ) → ℂ) (z : ℕ×ℕ) (hz : z ∈ S) : coefficient n S f (index n z)=f z := by
  simp only [coefficient,fibre_single n g S hS z hz,sum_singleton]

theorem coefficient_zero (n : ℕ) (S : Finset (ℕ×ℕ)) (f : (ℕ×ℕ) → ℂ) (c : ℕ)
    (hc : c ∉ moduli n S) : coefficient n S f c=0 := by
  have he : S.filter (fun z => index n z=c)=∅ := filter_eq_empty_iff.mpr (by
    intro z hz hzEq
    exact hc (mem_image.mpr ⟨z,hz,hzEq⟩))
  simp only [coefficient,he,sum_empty]

theorem coefficient_norm (n g : ℕ) (S : Finset (ℕ×ℕ)) (hS : S ⊆ labels n g)
    (f : (ℕ×ℕ) → ℂ) (hf : ∀ z ∈ S,‖f z‖ ≤ 1) (c : ℕ) : ‖coefficient n S f c‖ ≤ 1 := by
  by_cases hc : c ∈ moduli n S
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    rw [coefficient_at_label n g S hS f z hz]
    exact hf z hz
  · rw [coefficient_zero n S f c hc,norm_zero]
    norm_num

theorem active_support (n g : ℕ) (S : Finset (ℕ×ℕ)) (hS : S ⊆ labels n g)
    (f : (ℕ×ℕ) → ℂ) (c : ℕ) (hc : coefficient n S f c≠0) :
    Squarefree c ∧ (n/g).Coprime c := by
  have hm : c ∈ moduli n S := by
    by_contra hm
    exact hc (coefficient_zero n S f c hm)
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
  have hs := mem_filter.mp (hS hz)
  have hzP := mem_product.mp hs.1
  refine ⟨B33MixedModulusIndex.modulus_squarefree (small_specs hzP.2).1
    (small_specs hzP.2).2.1 (mem_Ioc.mp hzP.1).2 (mem_Ioc.mp hzP.1).1
    (moebius_ne_zero_iff_squarefree.mp hs.2.2.1),?_⟩
  have hu := residue_coprime (small_specs hzP.2).2.2.2 (mem_Ioc.mp hzP.1).1
  simpa only [index,residue,hs.2.1] using hu

theorem row_image (n g : ℕ) (S : Finset (ℕ×ℕ)) (hS : S ⊆ labels n g)
    (I : Finset ℕ) (f : (ℕ×ℕ) → ℂ) (m : ℕ) :
    labelRow n g S I f m=sourceRow (moduli n S) I (coefficient n S f) (fun _ => 1) ((n/g:ℕ):ℤ) m := by
  unfold labelRow sourceRow moduli
  rw [sum_image (index_injective n g S hS)]
  apply sum_congr rfl
  intro z hz
  rw [coefficient_at_label n g S hS f z hz]
  simp only [index,one_mul]

theorem row_full_interval (n g C : ℕ) (S : Finset (ℕ×ℕ)) (hS : S ⊆ labels n g)
    (hC : moduli n S ⊆ Ioc C (2*C)) (I : Finset ℕ) (f : (ℕ×ℕ) → ℂ) (m : ℕ) :
    labelRow n g S I f m=sourceRow (Ioc C (2*C)) I (coefficient n S f) (fun _ => 1) ((n/g:ℕ):ℤ) m := by
  rw [row_image n g S hS I f m]
  unfold sourceRow
  exact sum_subset hC (fun c hc hnot => by rw [coefficient_zero n S f c hnot,zero_mul])

theorem sum_by_conductor (n g : ℕ) (S : Finset (ℕ×ℕ)) (hS : S ⊆ labels n g)
    (hindex : ∀ z ∈ S,1 < index n z ∧ index n z ≤ n) (F : (ℕ×ℕ) → ℂ) :
    (∑ z ∈ S,F z)=∑ i ∈ B33OriginalDyadicSource.indices n,
      ∑ z ∈ S.filter (fun z => index n z ∈ Ioc (2^i) (2*(2^i))),F z := by
  have hmap (z : ℕ×ℕ) (hz : z ∈ S) :
      (index n z-1).log2 ∈ B33OriginalDyadicSource.indices n :=
    B33OriginalDyadicSource.index_mem (mem_Ioc.mpr
      ⟨by have hh := (hindex z hz).1; omega,(Nat.sub_le _ _).trans (hindex z hz).2⟩)
  rw [←sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro i hi
  apply sum_congr _ (fun _ _ => rfl)
  ext z
  by_cases hz : z ∈ S
  · have hc := (hindex z hz).1
    have hpos : 0 < index n z-1 := by omega
    have he := B33OriginalDyadicSource.log2_eq_iff_box hpos (i:=i)
    simp only [B33OriginalDyadicSource.box,mem_Ico] at he
    simp only [mem_filter,hz,true_and,mem_Ioc]
    rw [he]
    omega
  · simp only [mem_filter,hz,false_and]

end
end B33ActualMPModuli

end

section

namespace B33ActualModulusGeometry

open Finset B33FrozenData B33FrozenGridReduction B33MixedConductorForm
open B33ActualMPModuli
open scoped Classical
noncomputable section

theorem label_specs (n g : ℕ) (z : ℕ×ℕ) (hz : z ∈ labels n g) :
    z.2 ∈ B33CenteredMixed.smallPrimes n ∧ z.1 ∈ Ioc 0 (U n) ∧ common n z.1=g := by
  have hs := mem_filter.mp hz
  have hp := mem_product.mp hs.1
  exact ⟨hp.2,hp.1,hs.2.1⟩

theorem label_index_gt_one (n g : ℕ) (z : ℕ×ℕ) (hz : z ∈ labels n g) :
    1 < index n z := by
  have hs := label_specs n g z hz
  have he := (mem_Ioc.mp hs.2.1).1
  have hg : 0 < common n z.1 := Nat.gcd_pos_of_pos_right n he
  have ht : 0 < z.1/common n z.1 := Nat.div_pos
    (Nat.le_of_dvd he (Nat.gcd_dvd_right n z.1)) hg
  have hq : 2 ≤ z.2 := (small_specs hs.1).1.two_le
  have hmul : z.2 ≤ index n z := by
    change z.2 ≤ z.2*(z.1/common n z.1)
    simpa only [mul_one] using Nat.mul_le_mul_left z.2 (show 1 ≤ z.1/common n z.1 by omega)
  omega

theorem label_scaled_upper (n g : ℕ) (hn : 0 < n) (z : ℕ×ℕ) (hz : z ∈ labels n g) :
    (index n z:ℝ)*g ≤ Real.sqrt (n:ℝ) := by
  have hs := label_specs n g z hz
  have hu := modulus_scaled_upper hn (small_specs hs.1).2.2.1 (mem_Ioc.mp hs.2.1).2
  simpa only [index,hs.2.2,Real.sqrt_eq_rpow] using hu

theorem label_index_upper (n g : ℕ) (hn : 1 ≤ n) (z : ℕ×ℕ) (hz : z ∈ labels n g) :
    index n z ≤ n := by
  have hs := label_specs n g z hz
  have hg : 0 < g := hs.2.2 ▸ Nat.gcd_pos_of_pos_right n (mem_Ioc.mp hs.2.1).1
  have hgr : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hbound := label_scaled_upper n g (by omega) z hz
  have hroot : Real.sqrt (n:ℝ) ≤ n := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num)
  have hindex : (index n z:ℝ) ≤ (index n z:ℝ)*g := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hgr (Nat.cast_nonneg (index n z))
  exact_mod_cast hindex.trans (hbound.trans hroot)

theorem conductor_scaled_upper (n g C : ℕ) (hn : 0 < n) (S : Finset (ℕ×ℕ))
    (hS : S ⊆ labels n g) (z : ℕ×ℕ) (hz : z ∈ S)
    (hC : index n z ∈ Ioc C (2*C)) :
    (C:ℝ)*g ≤ Real.sqrt (n:ℝ) := by
  have hleft : (C:ℝ) ≤ index n z := by exact_mod_cast (mem_Ioc.mp hC).1.le
  exact (mul_le_mul_of_nonneg_right hleft (Nat.cast_nonneg g)).trans
    (label_scaled_upper n g hn z (hS hz))

end
end B33ActualModulusGeometry

end

section

namespace B33OriginalPrimeInterval

open Finset B33MovingBoundaryGrid B33IntervalFourierGate B33IntervalFourierWeights
open scoped Classical
noncomputable section

def window (n q A H k M : ℕ) : Finset ℕ :=
  (range M).filter (fun p => includesCell n q p A H k)

theorem includesCell_convex (n q A H k p₀ p₁ p : ℕ) (h₀ : p₀ ≤ p) (h₁ : p ≤ p₁)
    (hp₀ : includesCell n q p₀ A H k) (hp₁ : includesCell n q p₁ A H k) :
    includesCell n q p A H k := by
  refine ⟨hp₀.1.trans_le ?_,le_trans ?_ hp₁.2⟩
  · exact_mod_cast Nat.mul_le_mul_right (left A H k) h₀
  · exact_mod_cast Nat.mul_le_mul_right (right A H k) h₁

theorem window_interval (n q A H k M : ℕ) : ∃ lo L : ℕ,lo+L ≤ M ∧
    window n q A H k M=Ico lo (lo+L) := by
  let S := window n q A H k M
  by_cases hS : S.Nonempty
  · let lo := S.min' hS
    let hi := S.max' hS+1
    have hlo : lo ∈ S := S.min'_mem hS
    have hhi : S.max' hS ∈ S := S.max'_mem hS
    have hlohi : lo ≤ hi := (S.min'_le_max' hS).trans (Nat.le_succ _)
    have hhiM : hi ≤ M := Nat.succ_le_of_lt (mem_range.mp (mem_filter.mp hhi).1)
    have heq : lo+(hi-lo)=hi := Nat.add_sub_of_le hlohi
    refine ⟨lo,hi-lo,by rwa [heq],?_⟩
    rw [heq]
    ext p
    constructor
    · intro hp
      exact mem_Ico.mpr ⟨S.min'_le p hp,Nat.lt_succ_of_le (S.le_max' p hp)⟩
    · intro hp
      obtain ⟨hlp,hphi⟩ := mem_Ico.mp hp
      apply mem_filter.mpr
      exact ⟨mem_range.mpr (hphi.trans_le hhiM),includesCell_convex n q A H k lo (S.max' hS) p
        hlp (Nat.le_of_lt_succ hphi) (mem_filter.mp hlo).2 (mem_filter.mp hhi).2⟩
  · refine ⟨0,0,Nat.zero_le _,?_⟩
    have he : S=∅ := not_nonempty_iff_eq_empty.mp hS
    simpa only [zero_add,Ico_self] using he

theorem window_fourier (n q A H k M : ℕ) [NeZero M] :
    ∃ lo L : ℕ,lo+L ≤ M ∧ ∀ p,p < M →
      (if includesCell n q p A H k then (1:ℂ) else 0)=
        ∑ h : ZMod M,(majorant h:ℂ)*normalized (lo:ℤ) L h*
          ZMod.stdAddChar (-h*(p:ZMod M)) := by
  obtain ⟨lo,L,hbound,hwin⟩ := window_interval n q A H k M
  refine ⟨lo,L,hbound,?_⟩
  intro p hp
  have hmem : includesCell n q p A H k ↔ p ∈ Ico lo (lo+L) := by
    rw [←hwin]
    simp only [window,mem_filter,mem_range,hp,true_and]
  rw [hmem]
  have hg := (gate_nat_interval lo L p hbound hp).symm.trans
    (gate_normalized (lo:ℤ) L (p:ZMod M))
  by_cases hm : p ∈ Ico lo (lo+L) <;> simpa only [hm,ite_true,ite_false] using hg

end
end B33OriginalPrimeInterval

end

section

namespace B33ActualWindowBlock

open Finset ArithmeticFunction B33FrozenData B33FrozenGridReduction B33MovingBoundaryGrid
open B33IntervalFourierWeights B33IntervalFourierGate B33WeightedLongCoefficient
open B33HighPrimeLongCoefficient (shortDifference)
open scoped Classical
noncomputable section

local instance period_neZero (n : ℕ) : NeZero (n+1) := ⟨by omega⟩

def windowData (n q j k : ℕ) : ℕ×ℕ :=
  let h := B33OriginalPrimeInterval.window_interval n q (2^j) (mesh n) k (n+1)
  (Classical.choose h,Classical.choose (Classical.choose_spec h))

theorem windowData_spec (n q j k : ℕ) :
    (windowData n q j k).1+(windowData n q j k).2 ≤ n+1 ∧
      B33OriginalPrimeInterval.window n q (2^j) (mesh n) k (n+1)=
        Ico (windowData n q j k).1 ((windowData n q j k).1+(windowData n q j k).2) := by
  exact Classical.choose_spec (Classical.choose_spec
    (B33OriginalPrimeInterval.window_interval n q (2^j) (mesh n) k (n+1)))

theorem window_fourier (n q j k p : ℕ) (hp : p ≤ n) :
    (if includesCell n q p (2^j) (mesh n) k then (1:ℂ) else 0)=
      ∑ h : ZMod (n+1),(majorant h:ℂ)*
        normalized ((windowData n q j k).1:ℤ) (windowData n q j k).2 h*
          ZMod.stdAddChar (-h*(p:ZMod (n+1))) := by
  have hs := windowData_spec n q j k
  have hp' : p < n+1 := by omega
  have hm : includesCell n q p (2^j) (mesh n) k ↔
      p ∈ Ico (windowData n q j k).1 ((windowData n q j k).1+(windowData n q j k).2) := by
    rw [←hs.2]
    simp only [B33OriginalPrimeInterval.window,mem_filter,mem_range,hp',true_and]
  have hI : (if includesCell n q p (2^j) (mesh n) k then (1:ℂ) else 0)=
      (if p ∈ Ico (windowData n q j k).1 ((windowData n q j k).1+(windowData n q j k).2)
        then (1:ℂ) else 0) := by
    by_cases hi : includesCell n q p (2^j) (mesh n) k
    · rw [if_pos hi,if_pos (hm.mp hi)]
    · rw [if_neg hi,if_neg (fun h => hi (hm.mpr h))]
  exact hI.trans ((gate_nat_interval (windowData n q j k).1 (windowData n q j k).2 p hs.1 hp').symm.trans
    (gate_normalized ((windowData n q j k).1:ℤ) (windowData n q j k).2 (p:ZMod (n+1))))

def phaseWeight (n : ℕ) (h : ZMod (n+1)) (w : ℕ → ℕ → ℂ) (p v : ℕ) : ℂ :=
  w p v*ZMod.stdAddChar (-h*(p:ZMod (n+1)))

theorem phaseWeight_norm (n : ℕ) (h : ZMod (n+1)) (w : ℕ → ℕ → ℂ) (p v : ℕ) :
    ‖phaseWeight n h w p v‖=‖w p v‖ := by
  unfold phaseWeight
  exact alpha_phase_norm (fun p => w p v) h p

def labelWeight (n j k : ℕ) (lam : (ℕ×ℕ) → ℂ) (h : ZMod (n+1)) (z : ℕ×ℕ) : ℂ :=
  lam z*normalized ((windowData n z.2 j k).1:ℤ) (windowData n z.2 j k).2 h

theorem labelWeight_bound (n j k : ℕ) (S : Finset (ℕ×ℕ)) (lam : (ℕ×ℕ) → ℂ)
    (hl : ∀ z ∈ S,‖lam z‖ ≤ 1) (h : ZMod (n+1)) (z : ℕ×ℕ) (hz : z ∈ S) :
    ‖labelWeight n j k lam h z‖ ≤ 1 := by
  have hs := (windowData_spec n z.2 j k).1
  have hlen : (windowData n z.2 j k).2 ≤ n+1 := by omega
  unfold labelWeight
  rw [norm_mul]
  exact (mul_le_mul (hl z hz) (normalized_bound _ _ hlen h) (norm_nonneg _) zero_le_one).trans_eq (by ring)

def windowedBlock (n g r₀ j k : ℕ) (S : Finset (ℕ×ℕ)) (I P V : Finset ℕ)
    (lam : (ℕ×ℕ) → ℂ) (w : ℕ → ℕ → ℂ) : ℂ :=
  ∑ z ∈ S,lam z*∑ r ∈ I,∑ p ∈ P,∑ v ∈ V,
    if includesCell n z.2 p (2^j) (mesh n) k then
      (vonMangoldt p:ℂ)*(shortDifference (U n) g r₀ v:ℂ)*w p v*
        B33CenteredRectangleKernel.error (B33MixedConductorForm.modulus n z.2 z.1)
          (B33MixedConductorForm.residue n z.1) p ((r*v:ℕ):ℤ)
    else 0

private theorem point_fourier (n q j k p : ℕ) (hp : p ≤ n) (B : ℂ) :
    (if includesCell n q p (2^j) (mesh n) k then B else 0)=
      ∑ h : ZMod (n+1),(majorant h:ℂ)*
        normalized ((windowData n q j k).1:ℤ) (windowData n q j k).2 h*
          ZMod.stdAddChar (-h*(p:ZMod (n+1)))*B := by
  calc
    _ = (if includesCell n q p (2^j) (mesh n) k then (1:ℂ) else 0)*B := by
      split_ifs <;> simp only [one_mul,zero_mul]
    _ = _ := by rw [window_fourier n q j k p hp,sum_mul]

theorem separated (n g r₀ j k : ℕ) (S : Finset (ℕ×ℕ)) (I P V : Finset ℕ)
    (lam : (ℕ×ℕ) → ℂ) (w : ℕ → ℕ → ℂ) (hP : ∀ p ∈ P,p ≤ n) :
    windowedBlock n g r₀ j k S I P V lam w=
      ∑ h : ZMod (n+1),(majorant h:ℂ)*
        B33ActualMPBlock.physicalBlock n g r₀ S I P V (labelWeight n j k lam h) (phaseWeight n h w) := by
  unfold windowedBlock
  have ht := sum_congr rfl (fun (z : ℕ×ℕ) (hz : z ∈ S) => congrArg (fun a : ℂ => lam z*a)
    (sum_congr rfl (fun (r : ℕ) (hr : r ∈ I) => sum_congr rfl (fun (p : ℕ) (hp : p ∈ P) =>
      sum_congr rfl (fun (v : ℕ) (hv : v ∈ V) => point_fourier n z.2 j k p (hP p hp)
        ((vonMangoldt p:ℂ)*(shortDifference (U n) g r₀ v:ℂ)*w p v*
          B33CenteredRectangleKernel.error (B33MixedConductorForm.modulus n z.2 z.1)
            (B33MixedConductorForm.residue n z.1) p ((r*v:ℕ):ℤ)))))))
  rw [ht]
  unfold B33ActualMPBlock.physicalBlock labelWeight phaseWeight
  simp only [mul_sum]
  conv_lhs => enter [2,z,2,r,2,p]; rw [sum_comm]
  conv_lhs => enter [2,z,2,r]; rw [sum_comm]
  conv_lhs => enter [2,z]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro h hh
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro v hv
  ring

end
end B33ActualWindowBlock

end

section

namespace B33C1Variation

open Finset Set
noncomputable section

theorem discrete_variation (f f' : ℝ → ℂ) (A : ℤ) (P : ℕ)
    {R V : ℝ} (hR : 0 < R) (hV : 0 ≤ V)
    (hf : ∀ x ∈ Set.Icc (A : ℝ) ((A : ℝ) + P), HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Set.Icc (A : ℝ) ((A : ℝ) + P), ‖f' x‖ ≤ V / R) :
    (∑ j ∈ Finset.range (P - 1),
      ‖f ((A : ℝ) + ((j + 1 : ℕ) : ℝ)) - f ((A : ℝ) + (j : ℝ))‖) ≤
      ((P : ℝ) / R) * V := by
  have hstep (j : ℕ) (hj : j ∈ Finset.range (P - 1)) :
      ‖f ((A : ℝ) + ((j + 1 : ℕ) : ℝ)) - f ((A : ℝ) + (j : ℝ))‖ ≤ V / R := by
    have hjP : j + 1 ≤ P := by have := Finset.mem_range.mp hj; omega
    have hjR : (j : ℝ) + 1 ≤ P := by exact_mod_cast hjP
    have hx : (A : ℝ) + j ∈ Set.Icc (A : ℝ) ((A : ℝ) + P) := by
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
    have hy : (A : ℝ) + ((j + 1 : ℕ) : ℝ) ∈ Set.Icc (A : ℝ) ((A : ℝ) + P) := by
      push_cast
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (hf x hx).differentiableAt)
      (fun x hx => by rw [(hf x hx).deriv]; exact hbound x hx)
      (convex_Icc (A : ℝ) ((A : ℝ) + P)) hx hy
    have he : ‖((A : ℝ) + ((j + 1 : ℕ) : ℝ)) - ((A : ℝ) + (j : ℝ))‖ = 1 := by
      push_cast
      rw [show ((A : ℝ) + ((j : ℝ) + 1)) - ((A : ℝ) + (j : ℝ)) = 1 by ring]
      norm_num
    simpa only [he, mul_one] using hh
  calc
    _ ≤ ∑ _j ∈ Finset.range (P - 1), V / R := Finset.sum_le_sum hstep
    _ = ((P - 1 : ℕ) : ℝ) * (V / R) := by simp
    _ ≤ (P : ℝ) * (V / R) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.sub_le P 1) (div_nonneg hV hR.le)
    _ = _ := by ring

theorem endpoint_variation (f f' : ℝ → ℂ) (A : ℤ) (P : ℕ)
    {R V B : ℝ} (hR : 0 < R) (hV : 0 ≤ V)
    (hf : ∀ x ∈ Set.Icc (A : ℝ) ((A : ℝ) + P), HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Set.Icc (A : ℝ) ((A : ℝ) + P), ‖f' x‖ ≤ V / R)
    (hend : ‖f ((A : ℝ) + ((P - 1 : ℕ) : ℝ))‖ ≤ B) :
    ‖f ((A : ℝ) + ((P - 1 : ℕ) : ℝ))‖ +
      (∑ j ∈ Finset.range (P - 1),
        ‖f ((A : ℝ) + ((j + 1 : ℕ) : ℝ)) - f ((A : ℝ) + (j : ℝ))‖) ≤
      B + ((P : ℝ) / R) * V := add_le_add hend (discrete_variation f f' A P hR hV hf hbound)

theorem weighted_prefix (f f' : ℝ → ℂ) (z : ℕ → ℂ) (A : ℤ) (P : ℕ)
    {R V B K : ℝ} (hR : 0 < R) (hV : 0 ≤ V) (hK : 0 ≤ K)
    (hf : ∀ x ∈ Set.Icc (A : ℝ) ((A : ℝ) + P), HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Set.Icc (A : ℝ) ((A : ℝ) + P), ‖f' x‖ ≤ V / R)
    (hend : ‖f ((A : ℝ) + ((P - 1 : ℕ) : ℝ))‖ ≤ B)
    (hz : ∀ j ≤ P, ‖∑ k ∈ Finset.range j, z k‖ ≤ K) :
    ‖∑ j ∈ Finset.range P, f ((A : ℝ) + (j : ℝ)) * z j‖ ≤
      K * (B + ((P : ℝ) / R) * V) := by
  exact (B33MovingWindow.weighted_prefix z (fun j => f ((A : ℝ) + (j : ℝ))) P K hz).trans
    (mul_le_mul_of_nonneg_left (endpoint_variation f f' A P hR hV hf hbound hend) hK)

end
end B33C1Variation

end

section

namespace B33CenteredParseval
open Finset B33UnbalancedCharacters
open scoped Classical
noncomputable section

def unitsSet (c : ℕ) [NeZero c] : Finset (ZMod c) := univ.filter IsUnit
def center {c : ℕ} [NeZero c] (x : ZMod c → ℂ) (a : ZMod c) : ℂ :=
  x a - (∑ b ∈ unitsSet c, x b)/(c.totient : ℂ)

lemma unitsSet_isUnit {c : ℕ} [NeZero c] {a : ZMod c} (ha : a ∈ unitsSet c) :
    IsUnit a := (mem_filter.mp ha).2

lemma unit_char_sum {c : ℕ} [NeZero c] (χ : DirichletCharacter ℂ c) :
    ∑ a ∈ unitsSet c, χ a = ∑ a : ZMod c, χ a := by
  apply sum_subset (filter_subset _ _)
  intro a _ ha
  exact χ.map_nonunit (by simpa only [unitsSet, mem_filter, mem_univ, true_and] using ha)

lemma unitsSet_card_complex (c : ℕ) [NeZero c] :
    ((unitsSet c).card : ℂ) = (c.totient : ℂ) := by
  calc
    _ = ∑ a ∈ unitsSet c, (1 : DirichletCharacter ℂ c) a := by
      have hs : (∑ a ∈ unitsSet c, (1 : DirichletCharacter ℂ c) a) =
          ∑ _a ∈ unitsSet c, (1 : ℂ) := by
        apply sum_congr rfl
        intro a ha
        exact MulChar.one_apply (unitsSet_isUnit ha)
      rw [hs]
      simp
    _ = ∑ a : ZMod c, (1 : DirichletCharacter ℂ c) a := unit_char_sum _
    _ = _ := by rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]

lemma wave_center {c : ℕ} [NeZero c] (x : ZMod c → ℂ) (χ : DirichletCharacter ℂ c) :
    wave (unitsSet c) (center x) χ = wave (unitsSet c) x χ -
      ((∑ a ∈ unitsSet c, x a)/(c.totient : ℂ))*(∑ a ∈ unitsSet c, χ a) := by
  unfold wave center
  simp only [sub_mul, sum_sub_distrib, mul_sum]

lemma wave_center_nonprincipal {c : ℕ} [NeZero c] (x : ZMod c → ℂ)
    (χ : DirichletCharacter ℂ c) (hχ : χ ≠ 1) :
    wave (unitsSet c) (center x) χ = wave (unitsSet c) x χ := by
  rw [wave_center, unit_char_sum, MulChar.sum_eq_zero_of_ne_one hχ, mul_zero, sub_zero]

lemma wave_center_principal {c : ℕ} [NeZero c] (x : ZMod c → ℂ) :
    wave (unitsSet c) (center x) 1 = 0 := by
  have hφ : (c.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos c)).ne'
  have hsum : (∑ a ∈ unitsSet c, (1 : DirichletCharacter ℂ c) a) = (c.totient : ℂ) := by
    rw [unit_char_sum, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  have hw : wave (unitsSet c) x 1 = ∑ a ∈ unitsSet c, x a := by
    unfold wave
    apply sum_congr rfl
    intro a ha
    rw [MulChar.one_apply (unitsSet_isUnit ha), mul_one]
  rw [wave_center, hsum, hw, div_mul_cancel₀ _ hφ, sub_self]

theorem centered_energy {c : ℕ} [NeZero c] (x : ZMod c → ℂ) :
    (∑ a ∈ unitsSet c, ‖center x a‖^2) =
      (1/(c.totient : ℝ))*(∑ χ ∈ (univ : Finset (DirichletCharacter ℂ c)).erase 1,
        ‖wave (unitsSet c) x χ‖^2) := by
  have hφ : (c.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos c)).ne'
  have he := energy (unitsSet c) (center x) (fun _ ha => unitsSet_isUnit ha)
  have hs : (∑ χ : DirichletCharacter ℂ c, ‖wave (unitsSet c) (center x) χ‖^2) =
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ c)).erase 1, ‖wave (unitsSet c) x χ‖^2 := by
    rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ c)), wave_center_principal]
    simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
    apply sum_congr rfl
    intro χ hχ
    rw [wave_center_nonprincipal x χ (mem_erase.mp hχ).1]
  rw [hs] at he
  rw [he]
  field_simp

theorem centered_energy_le {c : ℕ} [NeZero c] (x : ZMod c → ℂ) (E : ℝ)
    (hE : 0 ≤ E) (hχ : ∀ χ : DirichletCharacter ℂ c, χ ≠ 1 →
      ‖wave (unitsSet c) x χ‖ ≤ E) : ∑ a ∈ unitsSet c, ‖center x a‖^2 ≤ E^2 := by
  have hφ : (0 : ℝ) < c.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos c)
  have hcard : ((univ : Finset (DirichletCharacter ℂ c)).erase 1).card ≤ c.totient := by
    calc
      _ ≤ Fintype.card (DirichletCharacter ℂ c) := card_le_card (erase_subset _ _)
      _ = c.totient := by
        rw [← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ c
  have hs : (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ c)).erase 1,
      ‖wave (unitsSet c) x χ‖^2) ≤ (c.totient : ℝ)*E^2 := by
    calc
      _ ≤ ∑ _χ ∈ (univ : Finset (DirichletCharacter ℂ c)).erase 1, E^2 := by
        apply sum_le_sum
        intro χ hmem
        exact pow_le_pow_left₀ (norm_nonneg _) (hχ χ (mem_erase.mp hmem).1) 2
      _ = (((univ : Finset (DirichletCharacter ℂ c)).erase 1).card : ℝ)*E^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg E)
  rw [centered_energy]
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1/(c.totient : ℝ))).trans_eq
  field_simp

end
end B33CenteredParseval

end

section

namespace B33DispersionReciprocity

theorem numerator_dvd {q r c x y u v z k : ℤ}
    (hBc : IsCoprime (q*r) (x*c)) (hyc : IsCoprime y (x*c))
    (hu : q*r ∣ u*(x*c)-1) (hv : c ∣ v*(y*(q*r))-1)
    (hz : x*c ∣ z*(y*r)-1) (hk : x-y=q*k) :
    (q*r)*(x*c) ∣ u*(x*c)+v*x*(q*r)-1-(q*r)*z*k := by
  let n := u*(x*c)+v*x*(q*r)-1-(q*r)*z*k
  have ha : q*r ∣ n := by
    obtain ⟨t,ht⟩ := hu
    refine ⟨t+v*x-z*k,?_⟩
    dsimp [n]
    linear_combination ht
  have hb : x*c ∣ y*n := by
    obtain ⟨s,hs⟩ := hv
    obtain ⟨t,ht⟩ := hz
    refine ⟨y*u+s-q*k*t,?_⟩
    dsimp [n]
    linear_combination x*hs-q*k*ht+hk
  exact hBc.mul_dvd ha (hyc.symm.dvd_of_dvd_mul_left hb)

theorem reciprocity {q r c x y u v z k : ℤ}
    (hq : q ≠ 0) (hr : r ≠ 0) (hc : c ≠ 0) (hx : x ≠ 0)
    (hBc : IsCoprime (q*r) (x*c)) (hyc : IsCoprime y (x*c))
    (hu : q*r ∣ u*(x*c)-1) (hv : c ∣ v*(y*(q*r))-1)
    (hz : x*c ∣ z*(y*r)-1) (hk : x-y=q*k) (a h : ℤ) :
    ∃ j : ℤ, (a:ℚ)*h*((u:ℚ)/(q*r)+(v:ℚ)/c) =
      (a:ℚ)*h / ((q:ℚ)*r*x*c) + (a:ℚ)*h*z*k / ((x:ℚ)*c) + j := by
  obtain ⟨j,hj⟩ := numerator_dvd hBc hyc hu hv hz hk
  refine ⟨a*h*j,?_⟩
  have hq' : (q:ℚ) ≠ 0 := by exact_mod_cast hq
  have hr' : (r:ℚ) ≠ 0 := by exact_mod_cast hr
  have hc' : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  have hx' : (x:ℚ) ≠ 0 := by exact_mod_cast hx
  have hj' : (u:ℚ)*(x*c)+v*x*(q*r)-1-(q*r)*z*k = (q*r)*(x*c)*j := by
    exact_mod_cast hj
  push_cast
  field_simp
  linear_combination ((a:ℚ)*h)*hj'

theorem residual_bound {a h q r c x A H B : ℝ}
    (ha : |a| ≤ A) (hh : |h| ≤ H) (hA : 0 ≤ A)
    (hB : 0 < B) (hb : B ≤ q*r*x*c) :
    |a*h/(q*r*x*c)| ≤ A*H/B := by
  rw [abs_div,abs_mul,abs_of_pos (hB.trans_le hb)]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul ha hh (abs_nonneg _) hA) (hB.trans_le hb).le).trans
    (div_le_div_of_nonneg_left (mul_nonneg hA ((abs_nonneg h).trans hh)) hB hb)

end B33DispersionReciprocity

end

section

namespace B33TripleDivisorMass
open Finset
open scoped Classical
noncomputable section

def H (W : ℕ) : ℝ := ∑ a ∈ Icc 1 W, 1/(a : ℝ)
def tripleBox (W : ℕ) : Finset (ℕ×ℕ×ℕ) := Icc 1 W ×ˢ (Icc 1 W ×ˢ Icc 1 W)
def prod3 (t : ℕ×ℕ×ℕ) : ℕ := t.1*t.2.1*t.2.2
def smallTriples (W : ℕ) : Finset (ℕ×ℕ×ℕ) := (tripleBox W).filter (fun t => prod3 t ≤ W)

lemma H_nonneg (W : ℕ) : 0 ≤ H W := sum_nonneg (fun _ _ => by positivity)

lemma smallTriples_card (W : ℕ) : (smallTriples W).card =
    ∑ a ∈ Icc 1 W, ∑ b ∈ Icc 1 W, W/(a*b) := by
  have hset (a : ℕ) (ha : a ∈ Icc 1 W) (b : ℕ) (hb : b ∈ Icc 1 W) :
      (Icc 1 W).filter (fun c => a*b*c ≤ W) = Icc 1 (W/(a*b)) := by
    have ha1 := (mem_Icc.mp ha).1
    have hb1 := (mem_Icc.mp hb).1
    have hab : 0 < a*b := mul_pos (by omega) (by omega)
    ext c
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hc, _⟩, hprod⟩
      exact ⟨hc, (Nat.le_div_iff_mul_le hab).2 (by nlinarith [hprod])⟩
    · rintro ⟨hc, hdiv⟩
      have hprod : a*b*c ≤ W := by
        have h := (Nat.le_div_iff_mul_le hab).1 hdiv
        nlinarith
      have hcW : c ≤ W := (Nat.le_mul_of_pos_left c hab).trans hprod
      exact ⟨⟨hc, hcW⟩, hprod⟩
  unfold smallTriples tripleBox
  rw [card_eq_sum_ones, sum_filter]
  simp only [sum_product]
  dsimp +instances only [prod3]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  rw [← sum_filter, ← card_eq_sum_ones, hset a ha b hb]
  simp

theorem smallTriples_card_le (W : ℕ) :
    ((smallTriples W).card : ℝ) ≤ (W : ℝ)*(H W)^2 := by
  rw [smallTriples_card]
  push_cast
  calc
    _ ≤ ∑ a ∈ Icc 1 W, ∑ b ∈ Icc 1 W, (W : ℝ)/((a : ℝ)*(b : ℝ)) := by
      apply sum_le_sum
      intro a _
      apply sum_le_sum
      intro b _
      exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := W) (n := a*b))
    _ = _ := by
      unfold H
      rw [pow_two]
      simp only [sum_mul, mul_sum]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      ring

theorem triple_reciprocal_mass (W : ℕ) :
    (∑ t ∈ smallTriples W, 1/(prod3 t : ℝ)) ≤ (H W)^3 := by
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun t _ _ => by positivity : ∀ t ∈ tripleBox W, t ∉ smallTriples W → 0 ≤ 1/(prod3 t : ℝ))).trans_eq
  unfold tripleBox prod3 H
  simp only [sum_product]
  rw [pow_succ, pow_two]
  simp only [sum_mul, mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  push_cast
  simp only [one_div, mul_inv_rev]
  ring

theorem unit_linear_prefix_bound (k q a : ℕ) (hq : 0 < q) (ha : a.Coprime q)
    (Z : ℝ) (hZ : 0 ≤ Z) (hk : 0 < k) :
    (B33LatticeCount.linearCount k q a 0 ⌊Z/(k : ℝ)⌋ : ℝ) ≤ Z/((q : ℝ)*k)+1 := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hhi : (0 : ℝ) ≤ (⌊Z/(k : ℝ)⌋ : ℤ) := by
    exact_mod_cast Int.floor_nonneg.mpr (div_nonneg hZ hkr.le)
  have hh := B33LatticeCount.linearCount_bound k q a 0 ⌊Z/(k : ℝ)⌋ hq
  simp only [Int.cast_zero, sub_zero, max_eq_left hhi] at hh
  by_cases hcompat : k.gcd q ∣ a
  · have hgcd : k.gcd q=1 := Nat.dvd_one.mp (by
      simpa only [ha.gcd_eq_one] using Nat.dvd_gcd hcompat (Nat.gcd_dvd_right k q))
    rw [if_pos hcompat, hgcd, Nat.cast_one, mul_one] at hh
    have hcount := (abs_le.mp hh).2
    have hfloor := div_le_div_of_nonneg_right (Int.floor_le (Z/(k : ℝ))) hqr.le
    rw [div_div] at hfloor
    have he : Z/((k : ℝ)*q)=Z/((q : ℝ)*k) := by rw [mul_comm]
    rw [he] at hfloor
    linarith
  · rw [if_neg hcompat, sub_zero] at hh
    have hcount := (abs_le.mp hh).2
    have hn : 0 ≤ Z/((q : ℝ)*k) := div_nonneg hZ (mul_pos hqr hkr).le
    linarith

theorem sum_unit_prefix_le (q a W : ℕ) (hq : 0 < q) (ha : a.Coprime q)
    (Z : ℝ) (hZ : 0 ≤ Z) :
    (∑ t ∈ smallTriples W,
      (B33LatticeCount.linearCount (prod3 t) q a 0 ⌊Z/(prod3 t : ℝ)⌋ : ℝ)) ≤
      (Z/(q : ℝ))*(H W)^3+(W : ℝ)*(H W)^2 := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hterm (t : ℕ×ℕ×ℕ) (ht : t ∈ smallTriples W) : 0 < prod3 t := by
    have htB := (mem_filter.mp ht).1
    obtain ⟨ha, hbc⟩ := mem_product.mp htB
    obtain ⟨hb, hc⟩ := mem_product.mp hbc
    have ha1 := (mem_Icc.mp ha).1
    have hb1 := (mem_Icc.mp hb).1
    have hc1 := (mem_Icc.mp hc).1
    unfold prod3
    exact mul_pos (mul_pos (by omega) (by omega)) (by omega)
  calc
    _ ≤ ∑ t ∈ smallTriples W, (Z/((q : ℝ)*prod3 t)+1) :=
      sum_le_sum (fun t ht => unit_linear_prefix_bound (prod3 t) q a hq ha Z hZ (hterm t ht))
    _ = (Z/(q : ℝ))*(∑ t ∈ smallTriples W, 1/(prod3 t : ℝ))+
        ((smallTriples W).card : ℝ) := by
      rw [sum_add_distrib, mul_sum]
      congr 1
      · apply sum_congr rfl
        intro t _
        ring
      · simp
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (triple_reciprocal_mass W) (div_nonneg hZ hqr.le))
      (smallTriples_card_le W)

end
end B33TripleDivisorMass

end

section

namespace B33DivisorQuadruples
open Finset
open scoped Classical
noncomputable section

abbrev Quad := ℕ×ℕ×ℕ×ℕ
def product (t : Quad) : ℕ := t.1*t.2.1*t.2.2.1*t.2.2.2
def ofPair (n : ℕ) (de : ℕ×ℕ) : Quad :=
  (de.1.gcd de.2, de.1/(de.1.gcd de.2), de.2/(de.1.gcd de.2), n/(de.1.lcm de.2))
def quadBox (n : ℕ) : Finset Quad := Icc 1 n ×ˢ (Icc 1 n ×ˢ (Icc 1 n ×ˢ Icc 1 n))
def factorQuads (n : ℕ) : Finset Quad := (quadBox n).filter (fun t => product t=n)

theorem pair_recover_left (n : ℕ) (de : ℕ×ℕ) :
    (ofPair n de).1*(ofPair n de).2.1=de.1 := by
  exact Nat.mul_div_cancel' (Nat.gcd_dvd_left de.1 de.2)

theorem pair_recover_right (n : ℕ) (de : ℕ×ℕ) :
    (ofPair n de).1*(ofPair n de).2.2.1=de.2 := by
  exact Nat.mul_div_cancel' (Nat.gcd_dvd_right de.1 de.2)

theorem ofPair_injective (n : ℕ) : Function.Injective (ofPair n) := by
  intro de de' h
  apply Prod.ext
  · have hh := congrArg (fun t : Quad => t.1*t.2.1) h
    simpa only [pair_recover_left] using hh
  · have hh := congrArg (fun t : Quad => t.1*t.2.2.1) h
    simpa only [pair_recover_right] using hh

theorem product_ofPair {n : ℕ} (hn : 0 < n) (de : ℕ×ℕ)
    (hd : de.1 ∣ n) (he : de.2 ∣ n) : product (ofPair n de)=n := by
  have hd0 : 0 < de.1 := Nat.pos_of_dvd_of_pos hd hn
  have he0 : 0 < de.2 := Nat.pos_of_dvd_of_pos he hn
  have hg : 0 < de.1.gcd de.2 := Nat.gcd_pos_of_pos_left de.2 hd0
  have hback : de.1.gcd de.2*(de.1/(de.1.gcd de.2))*(de.2/(de.1.gcd de.2))=
      de.1.lcm de.2 := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      _ = (de.1.gcd de.2*(de.1/(de.1.gcd de.2)))*
          (de.1.gcd de.2*(de.2/(de.1.gcd de.2))) := by ring
      _ = de.1*de.2 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
        Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
      _ = _ := (Nat.gcd_mul_lcm de.1 de.2).symm
  unfold product ofPair
  rw [hback]
  exact Nat.mul_div_cancel' (Nat.lcm_dvd hd he)

theorem mem_factorQuads {n : ℕ} (hn : 0 < n) (t : Quad) (hp : product t=n) :
    t ∈ factorQuads n := by
  have hmem (x : ℕ) (hx : x ∣ product t) : x ∈ Icc 1 n := by
    have hxn : x ∣ n := hp ▸ hx
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hxn hn, Nat.le_of_dvd hn hxn⟩
  have h1 : t.1 ∣ product t := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right t.1 t.2.1) t.2.2.1) t.2.2.2
  have h2 : t.2.1 ∣ product t := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_left t.2.1 t.1) t.2.2.1) t.2.2.2
  have h3 : t.2.2.1 ∣ product t :=
    dvd_mul_of_dvd_left (dvd_mul_left t.2.2.1 (t.1*t.2.1)) t.2.2.2
  have h4 : t.2.2.2 ∣ product t := dvd_mul_left t.2.2.2 (t.1*t.2.1*t.2.2.1)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hmem _ h1,
    mem_product.mpr ⟨hmem _ h2, mem_product.mpr ⟨hmem _ h3, hmem _ h4⟩⟩⟩, hp⟩

theorem divisor_square_le_four_factors {n : ℕ} (hn : 0 < n) :
    n.divisors.card^2 ≤ (factorQuads n).card := by
  rw [pow_two, ← card_product]
  apply card_le_card_of_injOn (ofPair n)
  · intro de hde
    obtain ⟨hd, he⟩ := mem_product.mp hde
    exact mem_factorQuads hn _ (product_ofPair hn de
      (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors he))
  · intro de _ de' _ h
    exact ofPair_injective n h

theorem last_max_power (a b c d Z : ℕ)
    (ha : a ≤ d) (hb : b ≤ d) (hc : c ≤ d) (hZ : a*b*c*d ≤ Z) :
    (a*b*c)^4 ≤ Z^3 := by
  have hsmall : a*b*c ≤ d^3 := by
    calc
      _ ≤ d*d*d := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
      _ = _ := by ring
  calc
    _ = (a*b*c)^3*(a*b*c) := by ring
    _ ≤ (a*b*c)^3*d^3 := Nat.mul_le_mul_left _ hsmall
    _ = (a*b*c*d)^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hZ 3

end
end B33DivisorQuadruples

end

section

namespace B33FourFactorAP
open Finset B33DivisorQuadruples B33TripleDivisorMass
open scoped Classical
noncomputable section

def apQuads (Z q a : ℕ) : Finset Quad :=
  (quadBox Z).filter (fun t => product t ≤ Z ∧ (product t : ℤ) ≡ a [ZMOD (q : ℤ)])

def lastMax (t : Quad) : Prop := t.1 ≤ t.2.2.2 ∧ t.2.1 ≤ t.2.2.2 ∧ t.2.2.1 ≤ t.2.2.2
def firstMax (t : Quad) : Prop := t.2.1 ≤ t.1 ∧ t.2.2.1 ≤ t.1 ∧ t.2.2.2 ≤ t.1
def secondMax (t : Quad) : Prop := t.1 ≤ t.2.1 ∧ t.2.2.1 ≤ t.2.1 ∧ t.2.2.2 ≤ t.2.1
def thirdMax (t : Quad) : Prop := t.1 ≤ t.2.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.2 ≤ t.2.2.1

def moveFirst (t : Quad) : Quad := (t.2.1,t.2.2.1,t.2.2.2,t.1)
def moveSecond (t : Quad) : Quad := (t.1,t.2.2.1,t.2.2.2,t.2.1)
def moveThird (t : Quad) : Quad := (t.1,t.2.1,t.2.2.2,t.2.2.1)

lemma move_mem {Z q a : ℕ} (t : Quad) (ht : t ∈ apQuads Z q a) :
    moveFirst t ∈ apQuads Z q a ∧ moveSecond t ∈ apQuads Z q a ∧
      moveThird t ∈ apQuads Z q a := by
  rcases t with ⟨b,c,d,e⟩
  have hprod1 : product (moveFirst (b,c,d,e)) = product (b,c,d,e) := by
    dsimp [product,moveFirst]; ring
  have hprod2 : product (moveSecond (b,c,d,e)) = product (b,c,d,e) := by
    dsimp [product,moveSecond]; ring
  have hprod3 : product (moveThird (b,c,d,e)) = product (b,c,d,e) := by
    dsimp [product,moveThird]; ring
  simp only [apQuads,mem_filter,quadBox,mem_product] at ht ⊢
  simp only [moveFirst,moveSecond,moveThird,Prod.fst,Prod.snd,hprod1,hprod2,hprod3]
  dsimp only [product] at ht ⊢
  rcases ht with ⟨⟨hb,hc,hd,he⟩,hle,hap⟩
  constructor
  · refine ⟨⟨hc,hd,he,hb⟩,?_,?_⟩
    · nlinarith [hle]
    · convert hap using 1 <;> push_cast <;> ring
  constructor
  · refine ⟨⟨hb,hd,he,hc⟩,?_,?_⟩
    · nlinarith [hle]
    · convert hap using 1 <;> push_cast <;> ring
  · refine ⟨⟨hb,hc,he,hd⟩,?_,?_⟩
    · nlinarith [hle]
    · convert hap using 1 <;> push_cast <;> ring

theorem four_max_cover (Z q a : ℕ) :
    (apQuads Z q a).card ≤ 4 * ((apQuads Z q a).filter lastMax).card := by
  let F := apQuads Z q a
  let A := F.filter firstMax
  let B := F.filter secondMax
  let C := F.filter thirdMax
  let D := F.filter lastMax
  have cover : F ⊆ A ∪ B ∪ C ∪ D := by
    intro t ht
    have hm : firstMax t ∨ secondMax t ∨ thirdMax t ∨ lastMax t := by
      dsimp [firstMax,secondMax,thirdMax,lastMax]
      omega
    simp only [A,B,C,D,mem_union,mem_filter]
    tauto
  have hA : A.card ≤ D.card := by
    apply card_le_card_of_injOn moveFirst
    · intro t ht
      obtain ⟨ht,hm⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨(move_mem t ht).1,by simpa [lastMax,firstMax,moveFirst] using hm⟩
    · intro t _ u _ h
      rcases t with ⟨b,c,d,e⟩
      rcases u with ⟨b',c',d',e'⟩
      simpa only [moveFirst,Prod.mk.injEq,and_assoc,and_left_comm,and_comm] using h
  have hB : B.card ≤ D.card := by
    apply card_le_card_of_injOn moveSecond
    · intro t ht
      obtain ⟨ht,hm⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨(move_mem t ht).2.1,by simpa [lastMax,secondMax,moveSecond] using hm⟩
    · intro t _ u _ h
      rcases t with ⟨b,c,d,e⟩
      rcases u with ⟨b',c',d',e'⟩
      simpa only [moveSecond,Prod.mk.injEq,and_assoc,and_left_comm,and_comm] using h
  have hC : C.card ≤ D.card := by
    apply card_le_card_of_injOn moveThird
    · intro t ht
      obtain ⟨ht,hm⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨(move_mem t ht).2.2,by simpa [lastMax,thirdMax,moveThird] using hm⟩
    · intro t _ u _ h
      rcases t with ⟨b,c,d,e⟩
      rcases u with ⟨b',c',d',e'⟩
      simpa only [moveThird,Prod.mk.injEq,and_assoc,and_left_comm,and_comm] using h
  have hc := (card_le_card cover).trans (card_union_le (A ∪ B ∪ C) D)
  have hc' := card_union_le (A ∪ B) C
  have hc'' := card_union_le A B
  change F.card ≤ 4*D.card
  omega

lemma last_triple_small {Z q a W : ℕ} (hW : Z^3 < (W+1)^4)
    (t : Quad) (ht : t ∈ (apQuads Z q a).filter lastMax) :
    (t.1,t.2.1,t.2.2.1) ∈ smallTriples W := by
  obtain ⟨ht,hm⟩ := mem_filter.mp ht
  obtain ⟨hbox,hZ,_⟩ := mem_filter.mp ht
  obtain ⟨ha,hb,hc,hd⟩ := by simpa only [quadBox,mem_product] using hbox
  have hpow := last_max_power t.1 t.2.1 t.2.2.1 t.2.2.2 Z hm.1 hm.2.1 hm.2.2 hZ
  have htW : t.1*t.2.1*t.2.2.1 ≤ W := by
    by_contra hn
    have hp := Nat.pow_le_pow_left (show W+1 ≤ t.1*t.2.1*t.2.2.1 by omega) 4
    omega
  have ha1 := (mem_Icc.mp ha).1
  have hb1 := (mem_Icc.mp hb).1
  have hc1 := (mem_Icc.mp hc).1
  have hab : 0 < t.1*t.2.1 := mul_pos (by omega) (by omega)
  have habc : t.1*t.2.1 ≤ t.1*t.2.1*t.2.2.1 :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hpa : t.1 ≤ t.1*t.2.1*t.2.2.1 :=
    (Nat.le_mul_of_pos_right _ (show 0 < t.2.1 by omega)).trans habc
  have hpb : t.2.1 ≤ t.1*t.2.1*t.2.2.1 :=
    (Nat.le_mul_of_pos_left _ (show 0 < t.1 by omega)).trans habc
  have hpc : t.2.2.1 ≤ t.1*t.2.1*t.2.2.1 := Nat.le_mul_of_pos_left _ hab
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha1,hpa.trans htW⟩,
    mem_product.mpr ⟨mem_Icc.mpr ⟨hb1,hpb.trans htW⟩,
      mem_Icc.mpr ⟨hc1,hpc.trans htW⟩⟩⟩,htW⟩

theorem last_max_count (Z q a W : ℕ) (hW : Z^3 < (W+1)^4) :
    (((apQuads Z q a).filter lastMax).card : ℝ) ≤
      ∑ t ∈ smallTriples W,
        (B33LatticeCount.linearCount (prod3 t) q a 0 ⌊(Z : ℝ)/(prod3 t : ℝ)⌋ : ℝ) := by
  let target := (smallTriples W).sigma (fun t =>
    (Ioc (0 : ℤ) ⌊(Z : ℝ)/(prod3 t : ℝ)⌋).filter
      (fun x => (prod3 t : ℤ)*x ≡ a [ZMOD (q : ℤ)]))
  let f : Quad → (Σ _ : ℕ×ℕ×ℕ, ℤ) := fun t => ⟨(t.1,t.2.1,t.2.2.1),t.2.2.2⟩
  have hcard : ((apQuads Z q a).filter lastMax).card ≤ target.card := by
    apply card_le_card_of_injOn f
    · intro t ht
      have htri := last_triple_small hW t ht
      obtain ⟨htF,_⟩ := mem_filter.mp ht
      obtain ⟨hbox,hZ,hap⟩ := mem_filter.mp htF
      obtain ⟨ha,hb,hc,hd⟩ := by simpa only [quadBox,mem_product] using hbox
      have ha1 := (mem_Icc.mp ha).1
      have hb1 := (mem_Icc.mp hb).1
      have hc1 := (mem_Icc.mp hc).1
      have hd1 := (mem_Icc.mp hd).1
      have hk : 0 < prod3 (t.1,t.2.1,t.2.2.1) := by dsimp [prod3]; positivity
      have hkr : (0 : ℝ) < prod3 (t.1,t.2.1,t.2.2.1) := by exact_mod_cast hk
      have hreal : (t.2.2.2 : ℝ) ≤ (Z : ℝ)/(prod3 (t.1,t.2.1,t.2.2.1) : ℝ) := by
        apply (le_div_iff₀ hkr).mpr
        exact_mod_cast (show t.2.2.2*prod3 (t.1,t.2.1,t.2.2.1) ≤ Z by
          dsimp [product] at hZ; dsimp [prod3]; nlinarith)
      have hfloor : (t.2.2.2 : ℤ) ≤ ⌊(Z : ℝ)/(prod3 (t.1,t.2.1,t.2.2.1) : ℝ)⌋ :=
        Int.le_floor.mpr (by exact_mod_cast hreal)
      dsimp only [f]
      refine mem_sigma.mpr ⟨htri,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by
        change (0 : ℤ) < (t.2.2.2 : ℤ)
        exact_mod_cast (show 0 < t.2.2.2 by omega),hfloor⟩,?_⟩⟩
      simpa [prod3,product,Nat.cast_mul] using hap
    · intro t _ u _ h
      have htri := congrArg (fun z : (Σ _ : ℕ×ℕ×ℕ, ℤ) => z.1) h
      have hlast := congrArg (fun z : (Σ _ : ℕ×ℕ×ℕ, ℤ) => z.2) h
      dsimp [f] at htri hlast
      have hd : t.2.2.2 = u.2.2.2 := by exact_mod_cast hlast
      rcases t with ⟨b,c,d,e⟩
      rcases u with ⟨b',c',d',e'⟩
      simp only [Prod.mk.injEq] at htri ⊢
      tauto
  have he : (target.card : ℝ) =
      ∑ t ∈ smallTriples W,
        (B33LatticeCount.linearCount (prod3 t) q a 0 ⌊(Z : ℝ)/(prod3 t : ℝ)⌋ : ℝ) := by
    simp only [target,card_sigma,B33LatticeCount.linearCount,Nat.cast_sum]
  exact (Nat.cast_le.mpr hcard).trans_eq he

theorem ap_quad_count_le (Z q a W : ℕ) (hq : 0 < q) (ha : a.Coprime q)
    (hW : Z^3 < (W+1)^4) :
    ((apQuads Z q a).card : ℝ) ≤
      4*((Z : ℝ)/(q : ℝ)*(H W)^3+(W : ℝ)*(H W)^2) := by
  calc
    _ ≤ 4 * (((apQuads Z q a).filter lastMax).card : ℝ) := by
      exact_mod_cast four_max_cover Z q a
    _ ≤ 4 * (∑ t ∈ smallTriples W,
        (B33LatticeCount.linearCount (prod3 t) q a 0 ⌊(Z : ℝ)/(prod3 t : ℝ)⌋ : ℝ)) :=
      mul_le_mul_of_nonneg_left (last_max_count Z q a W hW) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_unit_prefix_le q a W hq ha Z (by positivity)) (by norm_num)

theorem divisor_square_ap_le_quad (Z q a : ℕ) :
    (∑ n ∈ (Icc 1 Z).filter (fun (n : ℕ) => (n : ℤ) ≡ a [ZMOD (q : ℤ)]),
      n.divisors.card^2) ≤ (apQuads Z q a).card := by
  let ns : Finset ℕ := (Icc 1 Z).filter (fun (n : ℕ) => (n : ℤ) ≡ a [ZMOD (q : ℤ)])
  let source := ns.sigma (fun n => n.divisors ×ˢ n.divisors)
  have he : source.card = ∑ n ∈ ns, n.divisors.card^2 := by
    simp only [source,card_sigma,card_product,pow_two]
  rw [← he]
  apply card_le_card_of_injOn (fun x : (Σ _ : ℕ, ℕ×ℕ) => ofPair x.1 x.2)
  · intro x hx
    obtain ⟨hn,hde⟩ := mem_sigma.mp hx
    obtain ⟨hnZ,hap⟩ := mem_filter.mp hn
    have hn0 : 0 < x.1 := (mem_Icc.mp hnZ).1
    obtain ⟨hd,he⟩ := mem_product.mp hde
    have hp := product_ofPair hn0 x.2 (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors he)
    have hbox := (mem_filter.mp (mem_factorQuads hn0 _ hp)).1
    have hsub : quadBox x.1 ⊆ quadBox Z := by
      apply product_subset_product
      · exact Icc_subset_Icc_right (mem_Icc.mp hnZ).2
      · apply product_subset_product
        · exact Icc_subset_Icc_right (mem_Icc.mp hnZ).2
        · exact product_subset_product (Icc_subset_Icc_right (mem_Icc.mp hnZ).2)
            (Icc_subset_Icc_right (mem_Icc.mp hnZ).2)
    exact mem_filter.mpr ⟨hsub hbox,hp ▸ (mem_Icc.mp hnZ).2,by simpa only [hp] using hap⟩
  · rintro ⟨n,de⟩ hx ⟨m,fg⟩ hy h
    change ofPair n de = ofPair m fg at h
    have hn := (mem_sigma.mp hx).1
    have hm := (mem_sigma.mp hy).1
    have hde := mem_product.mp (mem_sigma.mp hx).2
    have hfg := mem_product.mp (mem_sigma.mp hy).2
    have hpn := product_ofPair (show 0 < n from (mem_Icc.mp (mem_filter.mp hn).1).1) de
      (Nat.dvd_of_mem_divisors hde.1) (Nat.dvd_of_mem_divisors hde.2)
    have hpm := product_ofPair (show 0 < m from (mem_Icc.mp (mem_filter.mp hm).1).1) fg
      (Nat.dvd_of_mem_divisors hfg.1) (Nat.dvd_of_mem_divisors hfg.2)
    have hnm : n = m := by rw [← hpn,← hpm,h]
    subst m
    exact congrArg (Sigma.mk n) (ofPair_injective n h)

theorem divisor_square_ap_bound (Z q a W : ℕ) (hq : 0 < q) (ha : a.Coprime q)
    (hW : Z^3 < (W+1)^4) :
    (∑ n ∈ (Icc 1 Z).filter (fun (n : ℕ) => (n : ℤ) ≡ a [ZMOD (q : ℤ)]),
      (n.divisors.card : ℝ)^2) ≤
      4*((Z : ℝ)/(q : ℝ)*(H W)^3+(W : ℝ)*(H W)^2) := by
  have hc : (∑ n ∈ (Icc 1 Z).filter (fun (n : ℕ) => (n : ℤ) ≡ a [ZMOD (q : ℤ)]),
      (n.divisors.card : ℝ)^2) ≤ ((apQuads Z q a).card : ℝ) := by
    exact_mod_cast divisor_square_ap_le_quad Z q a
  exact hc.trans (ap_quad_count_le Z q a W hq ha hW)

end
end B33FourFactorAP

end

section

namespace B33DivisorAPScale
open Finset B33TripleDivisorMass B33FourFactorAP
open scoped Classical
noncomputable section

def quarterCut (Z : ℕ) : ℕ := ⌊(Z : ℝ)^(3/4 : ℝ)⌋₊

theorem quarterCut_power (Z : ℕ) : Z^3 < (quarterCut Z+1)^4 := by
  have hp : ((Z : ℝ)^(3/4 : ℝ))^4 = (Z : ℝ)^3 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg Z)]
    norm_num
  have hlt : (Z : ℝ)^(3/4 : ℝ) < (quarterCut Z : ℝ)+1 := Nat.lt_floor_add_one _
  have hpow : (Z : ℝ)^3 < ((quarterCut Z : ℝ)+1)^4 := by
    rw [← hp]
    gcongr
  exact_mod_cast hpow

theorem quarterCut_le (Z : ℕ) : (quarterCut Z : ℝ) ≤ (Z : ℝ)^(3/4 : ℝ) :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg Z) _)

theorem divisor_square_ap_bound (Z q a : ℕ) (hq : 0 < q) (ha : a.Coprime q) :
    (∑ n ∈ (Icc 1 Z).filter (fun (n : ℕ) => (n : ℤ) ≡ a [ZMOD (q : ℤ)]),
      (n.divisors.card : ℝ)^2) ≤
      4*((Z : ℝ)/(q : ℝ)*(H (quarterCut Z))^3+
        (Z : ℝ)^(3/4 : ℝ)*(H (quarterCut Z))^2) := by
  apply (B33FourFactorAP.divisor_square_ap_bound Z q a (quarterCut Z) hq ha
    (quarterCut_power Z)).trans
  gcongr
  exact quarterCut_le Z

end
end B33DivisorAPScale

end

section

namespace B33DivisorAPLog
open Finset B33TripleDivisorMass B33DivisorAPScale
open scoped Classical
noncomputable section

theorem H_eq_harmonic (T : ℕ) : H T = (harmonic T : ℝ) := by
  simp only [H,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]

theorem H_le_log (T : ℕ) : H T ≤ 1+Real.log T := by
  rw [H_eq_harmonic]
  exact harmonic_le_one_add_log T

theorem H_mono {S T : ℕ} (h : S ≤ T) : H S ≤ H T :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h) (fun _ _ _ => by positivity)

theorem quarterCut_le_self (Z : ℕ) (hZ : 1 ≤ Z) : quarterCut Z ≤ Z := by
  have hZr : (1 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hpow : (Z : ℝ)^(3/4 : ℝ) ≤ Z := by
    simpa using Real.rpow_le_rpow_of_exponent_le hZr (by norm_num : (3/4 : ℝ) ≤ 1)
  exact_mod_cast (quarterCut_le Z).trans hpow

theorem divisor_square_ap_log (Z q a : ℕ) (hZ : 1 ≤ Z) (hq : 0 < q)
    (ha : a.Coprime q) :
    (∑ n ∈ (Icc 1 Z).filter (fun (n : ℕ) => (n : ℤ) ≡ a [ZMOD (q : ℤ)]),
      (n.divisors.card : ℝ)^2) ≤
      4*((Z : ℝ)/(q : ℝ)+(Z : ℝ)^(3/4 : ℝ))*(1+Real.log Z)^3 := by
  have hH := (H_mono (quarterCut_le_self Z hZ)).trans (H_le_log Z)
  have hL : 1 ≤ 1+Real.log (Z : ℝ) := by linarith [Real.log_natCast_nonneg Z]
  have hH2 : (H (quarterCut Z))^2 ≤ (1+Real.log (Z : ℝ))^3 := by
    calc
      _ ≤ (1+Real.log (Z : ℝ))^2 := pow_le_pow_left₀ (H_nonneg _) hH 2
      _ ≤ _ := by
        nlinarith [mul_nonneg (sq_nonneg (1+Real.log (Z : ℝ))) (sub_nonneg.mpr hL)]
  calc
    _ ≤ 4*((Z : ℝ)/(q : ℝ)*(H (quarterCut Z))^3+
      (Z : ℝ)^(3/4 : ℝ)*(H (quarterCut Z))^2) :=
        B33DivisorAPScale.divisor_square_ap_bound Z q a hq ha
    _ ≤ 4*((Z : ℝ)/(q : ℝ)*(1+Real.log Z)^3+
      (Z : ℝ)^(3/4 : ℝ)*(1+Real.log Z)^3) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (H_nonneg _) hH 3) (by positivity))
          (mul_le_mul_of_nonneg_left hH2 (by positivity))
    _ = _ := by ring

end
end B33DivisorAPLog

end

section

namespace B33HighPrimeColors

open Finset
open scoped Classical
noncomputable section

def validColors (U B : Finset ℕ) (r : ℕ) : Finset (Finset ℕ) :=
  U.powerset.filter (fun C => B ⊆ C ∧ r ∉ C)

theorem validColors_image {U B : Finset ℕ} {r : ℕ}
    (hB : B ⊆ U) (hr : r ∈ U) (hrB : r ∉ B) :
    validColors U B r=((U \ insert r B).powerset).image (fun F => B ∪ F) := by
  ext C
  constructor
  · intro hC
    obtain ⟨hCU,hBC,hrC⟩ := mem_filter.mp hC
    have hCU' := mem_powerset.mp hCU
    refine mem_image.mpr ⟨C \ B,mem_powerset.mpr ?_,?_⟩
    · intro p hp
      obtain ⟨hpC,hpB⟩ := mem_sdiff.mp hp
      exact mem_sdiff.mpr ⟨hCU' hpC,by
        simp only [mem_insert]
        exact not_or.mpr ⟨fun hpr => hrC (hpr ▸ hpC),hpB⟩⟩
    · ext p
      simp only [mem_union,mem_sdiff]
      constructor
      · rintro (hp|⟨hp,_⟩)
        · exact hBC hp
        · exact hp
      · intro hp
        by_cases hpB : p ∈ B
        · exact Or.inl hpB
        · exact Or.inr ⟨hp,hpB⟩
  · intro hC
    obtain ⟨F,hF,rfl⟩ := mem_image.mp hC
    have hF' := mem_powerset.mp hF
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_,?_⟩
    · intro p hp
      rcases mem_union.mp hp with hp|hp
      · exact hB hp
      · exact (mem_sdiff.mp (hF' hp)).1
    · exact subset_union_left
    · intro hm
      rcases mem_union.mp hm with hm|hm
      · exact hrB hm
      · exact (mem_sdiff.mp (hF' hm)).2 (mem_insert_self _ _)

theorem validColors_card {U B : Finset ℕ} {r : ℕ}
    (hB : B ⊆ U) (hr : r ∈ U) (hrB : r ∉ B) :
    (validColors U B r).card=2^(U.card-(B.card+1)) := by
  rw [validColors_image hB hr hrB]
  have hinj : Set.InjOn (fun F : Finset ℕ => B ∪ F)
      ((U \ insert r B).powerset : Set (Finset ℕ)) := by
    intro F hF G hG he
    change B ∪ F=B ∪ G at he
    have hF' := mem_powerset.mp hF
    have hG' := mem_powerset.mp hG
    ext p
    constructor
    · intro hp
      have hnot : p ∉ B := fun hpB =>
        (mem_sdiff.mp (hF' hp)).2 (mem_insert_of_mem hpB)
      exact (mem_union.mp (he ▸ (mem_union.mpr (Or.inr hp)))).resolve_left hnot
    · intro hp
      have hnot : p ∉ B := fun hpB =>
        (mem_sdiff.mp (hG' hp)).2 (mem_insert_of_mem hpB)
      exact (mem_union.mp (he.symm ▸ (mem_union.mpr (Or.inr hp)))).resolve_left hnot
  rw [card_image_of_injOn hinj,card_powerset,card_sdiff_of_subset
    (insert_subset hr hB),card_insert_of_notMem hrB]

theorem weighted_color_count {U B : Finset ℕ} {r : ℕ}
    (hB : B ⊆ U) (hr : r ∈ U) (hrB : r ∉ B) :
    2^(B.card+1)*(validColors U B r).card=2^U.card := by
  rw [validColors_card hB hr hrB,←pow_add]
  have hc : B.card+1 ≤ U.card := by
    rw [←card_insert_of_notMem hrB]
    exact card_le_card (insert_subset hr hB)
  congr 1
  omega

theorem medium_prime_color_count {U F : Finset ℕ} {n r : ℕ}
    (hF : F ⊆ U) (hn : n ∈ U) (hr : r ∈ U)
    (hnF : n ∉ F) (hrF : r ∉ F) (hnr : r ≠ n) :
    2^(2+F.card)*(validColors U (insert n F) r).card=2^U.card := by
  have h := weighted_color_count (insert_subset hn hF) hr (by
    simp only [mem_insert]
    exact not_or.mpr ⟨hnr,hrF⟩)
  rw [card_insert_of_notMem hnF] at h
  convert h using 1 <;> congr 2 <;> omega

end
end B33HighPrimeColors

end

section

namespace B33HighPrimeCrossColors

open Finset B33HighPrimeColors
open scoped Classical
noncomputable section

def overlapFactor (F : Finset ℕ) (n : ℕ) : ℝ := if n ∈ F then 1/2 else 1

theorem overlapFactor_pos (F : Finset ℕ) (n : ℕ) : 0 < overlapFactor F n := by
  unfold overlapFactor
  split_ifs <;> norm_num

theorem overlapFactor_le_one (F : Finset ℕ) (n : ℕ) : overlapFactor F n ≤ 1 := by
  unfold overlapFactor
  split_ifs <;> norm_num

theorem exact_cross_color_count {U F : Finset ℕ} {n r : ℕ}
    (hF : F ⊆ U) (hn : n ∈ U) (hr : r ∈ U)
    (hrF : r ∉ F) (hnr : r ≠ n) :
    (4*(2^F.card:ℕ):ℝ)*overlapFactor F n*
      ((validColors U (insert n F) r).card:ℝ)=(2^U.card:ℕ) := by
  by_cases hnF : n ∈ F
  · rw [overlapFactor,ite_eq_left hnF,insert_eq_of_mem hnF]
    have h := weighted_color_count hF hr hrF
    have hR := congrArg (fun z : ℕ => (z:ℝ)) h
    simp only [pow_add,pow_one,Nat.cast_mul,Nat.cast_ofNat] at hR
    convert hR using 1 <;> ring
  · rw [overlapFactor,ite_eq_right hnF,mul_one]
    have h := medium_prime_color_count hF hn hr hnF hrF hnr
    have hR := congrArg (fun z : ℕ => (z:ℝ)) h
    simp only [pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hR
    norm_num only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at *
    convert hR using 1 <;> ring

end
end B33HighPrimeCrossColors

end
