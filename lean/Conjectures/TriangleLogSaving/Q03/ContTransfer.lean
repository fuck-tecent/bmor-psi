import Conjectures.TriangleLogSaving.Q03.DyadicBlock
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
namespace StepVariance
open CutAvg MeasureTheory
open scoped Interval
noncomputable section

def dif (v x : ℝ) : ℝ := (psi (x+v)-psi x-v)^2

theorem psi_nonneg (x : ℝ) : 0≤psi x := by
  unfold psi
  exact Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)

theorem psi_mono : Monotone psi := by
  intro a b hab
  unfold psi
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hab))
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

theorem dif_integrable (v a b : ℝ) :
    IntegrableOn (dif v) (Set.Icc a b) := by
  let C := psi (max b (b+v))
  let B := (2*C+|v|)^2
  have h0 : 0≤C := psi_nonneg _
  have hm : Measurable (dif v) := by
    unfold dif
    have hp := psi_mono.measurable
    exact (((hp.comp (measurable_id.add_const v)).sub hp).sub_const v).pow_const 2
  have hb : IntegrableOn (fun _ : ℝ => B) (Set.Icc a b) volume := continuous_const.integrableOn_Icc
  apply hb.mono' hm.aestronglyMeasurable
  apply (ae_restrict_iff' measurableSet_Icc).2
  filter_upwards [] with x hx
  have h₁ : psi (x+v)≤C := psi_mono ((show x+v≤b+v by linarith only [hx.2]).trans (le_max_right _ _))
  have h₂ : psi x≤C := psi_mono (hx.2.trans (le_max_left _ _))
  have hA : |psi (x+v)-psi x-v|≤2*C+|v| := by
    calc
      _ ≤ |psi (x+v)-psi x|+|v| := abs_sub _ _
      _ ≤ _ := by
        have h := abs_sub (psi (x+v)) (psi x)
        rw [abs_of_nonneg (psi_nonneg _),abs_of_nonneg (psi_nonneg _)] at h
        linarith only [h,h₁,h₂]
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),dif,←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hA 2

theorem E_nat (n : ℕ) : E n=psi (n:ℝ)-(n:ℝ) := by
  unfold E psi z
  simp only [Nat.floor_natCast,Finset.sum_sub_distrib,Finset.sum_const,Nat.card_Icc,
    Nat.add_sub_cancel,nsmul_eq_mul,mul_one]

theorem cell_eq' (j h : ℕ) {x : ℝ} (hx : x∈Set.Ico (j:ℝ) ((j+1:ℕ):ℝ)) :
    dif h x=(E (j+h)-E j)^2 := by
  have hx0 : 0≤x := (Nat.cast_nonneg j).trans hx.1
  have hf : ⌊x⌋₊=j := (Nat.floor_eq_iff hx0).mpr ⟨hx.1,by simpa only [Nat.cast_add,Nat.cast_one] using hx.2⟩
  have hg := Nat.floor_add_natCast hx0 h
  rw [hf] at hg
  unfold dif
  have hA : psi (x+(h:ℝ))=psi ((j+h:ℕ):ℝ) := by unfold psi; rw [hg,Nat.floor_natCast]
  have hB : psi x=psi (j:ℝ) := by unfold psi; rw [hf,Nat.floor_natCast]
  rw [hA,hB,E_nat,E_nat,Nat.cast_add]
  ring

theorem cell_integral (j h : ℕ) :
    (∫ x in (j:ℝ)..((j+1:ℕ):ℝ), dif h x)=(E (j+h)-E j)^2 := by
  have hj : (j:ℝ)≤((j+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ j
  rw [intervalIntegral.integral_of_le hj,←integral_Ico_eq_integral_Ioc]
  rw [setIntegral_congr_fun measurableSet_Ico (fun x hx => cell_eq' j h hx),setIntegral_const,
    measureReal_def,Real.volume_Ico,Nat.cast_add,Nat.cast_one]
  simp

theorem bandE_integral (M h : ℕ) :
    bandE M h=∫ x in Set.Icc (M:ℝ) (2*(M:ℝ)), dif h x := by
  have hM : M≤2*M := by omega
  have he := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a:=fun k : ℕ => (k:ℝ)) (f:=dif h) hM
    (fun k _ => (intervalIntegrable_iff_integrableOn_Icc_of_le
      (show (k:ℝ)≤((k+1:ℕ):ℝ) by exact_mod_cast Nat.le_succ k)).mpr (dif_integrable _ _ _))
  simp_rw [cell_integral] at he
  rw [intervalIntegral.integral_of_le (by exact_mod_cast hM),Nat.cast_mul,Nat.cast_ofNat,
    ←integral_Icc_eq_integral_Ioc] at he
  exact he

theorem dif_split (x u v : ℝ) :
    dif v x≤2*(dif u x+dif (u-v) (x+v)) := by
  unfold dif
  rw [show x+v+(u-v)=x+u by ring]
  nlinarith only [sq_nonneg ((psi (x+u)-psi x-u)+
    (psi (x+u)-psi (x+v)-(u-v)))]

theorem translate_dif (s t d v : ℝ) (hst : s≤t) :
    (∫ x in Set.Icc s t, dif v (x+d)) = ∫ x in Set.Icc (s+d) (t+d), dif v x := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_of_le (show s+d≤t+d by linarith),←integral_Icc_eq_integral_Ioc]

theorem translate_dif_integrable (s t d v : ℝ) :
    IntegrableOn (fun x => dif v (x+d)) (Set.Icc s t) := by
  by_cases h : s≤t
  · have hst : s+d≤t+d := by linarith
    have hi := ((intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr (dif_integrable v _ _)).comp_add_right d
    rw [add_sub_cancel_right, add_sub_cancel_right] at hi
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le h).mp hi
  · rw [Set.Icc_eq_empty h]
    exact integrableOn_empty

theorem Jvar_nonneg (X v : ℝ) : 0≤Jvar X v := by
  unfold Jvar
  exact div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (sq_nonneg _)

theorem Jvar_identity (X v : ℝ) (hv : 0<v) :
    (∫ x in Set.Icc X (2*X), dif v x)=v^2*Jvar X v := by
  unfold Jvar dif
  field_simp

theorem band_le_difs (M h : ℕ) (hh : h≤M) (u : ℝ) :
    (bandE M h:ℝ) ≤ 2*((∫ x in Set.Icc (M:ℝ) (2*(M:ℝ)), dif u x)+
      (∫ x in Set.Icc (M:ℝ) (2*(M:ℝ)), dif (u-h) x)+
      (∫ x in Set.Icc (2*(M:ℝ)) (2*(2*(M:ℝ))), dif (u-h) x)) := by
  let a := (M:ℝ)
  let b := 2*a
  have hMa : 0≤a := Nat.cast_nonneg _
  have hMa' : a≤b := by dsimp [b];linarith
  have hh' : (h:ℝ)≤a := by dsimp only [a]; exact_mod_cast hh
  have h₁ : IntegrableOn (dif u) (Set.Icc a b) := dif_integrable _ _ _
  have h₂ : IntegrableOn (fun x => dif (u-h) (x+h)) (Set.Icc a b) :=
    translate_dif_integrable _ _ _ _
  have h₃ : IntegrableOn (fun x => 2*(dif u x+dif (u-h) (x+h))) (Set.Icc a b) :=
    (h₁.add h₂).const_mul 2
  have hI := setIntegral_mono_on (dif_integrable (h:ℝ) a b) h₃ measurableSet_Icc
    (fun x _ => dif_split x u (h:ℝ))
  change (∫ x in Set.Icc a b, dif (h:ℝ) x) ≤
    ∫ x in Set.Icc a b, 2*(dif u x+dif (u-h) (x+h)) at hI
  rw [integral_const_mul,integral_add h₁ h₂,translate_dif _ _ _ _ hMa'] at hI
  have hSub : Set.Icc (a+h) (b+h) ⊆ Set.Icc a (2*b) := by
    apply Set.Icc_subset_Icc
    · linarith [Nat.cast_nonneg (α:=ℝ) h]
    · dsimp [b];linarith only [hMa,hh']
  have hInt := setIntegral_mono_set (dif_integrable (u-h) a (2*b))
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hSub)
  have hCombine :
      (∫ x in Set.Icc a (2*b), dif (u-h) x) =
      (∫ x in Set.Icc a b, dif (u-h) x)+(∫ x in Set.Icc b (2*b), dif (u-h) x) := by
    have hbb : b≤2*b := by dsimp [b];linarith
    simp only [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hMa',
      ←intervalIntegral.integral_of_le hbb,←intervalIntegral.integral_of_le (hMa'.trans hbb)]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hMa').mpr (dif_integrable _ _ _))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hbb).mpr (dif_integrable _ _ _))).symm
  rw [hCombine] at hInt
  rw [bandE_integral]
  change (∫ x in Set.Icc a b, dif (h:ℝ) x) ≤ _
  exact hI.trans (by dsimp only [a,b] at *;linarith only [hInt])

end
end StepVariance

namespace StepVariance
open MeasureTheory
open scoped Interval
noncomputable section

theorem band_pointwise (M h : ℕ) (hh : h≤M) (hh₀ : 1≤h) {u : ℝ}
    (hu : u∈Set.Icc (2*(h:ℝ)) (3*(h:ℝ))) :
    bandE M h/(h:ℝ)^2 ≤ 18*(Jvar M u+Jvar M (u-h)+Jvar (2*(M:ℝ)) (u-h)) := by
  have hh' : (0:ℝ)<h := by exact_mod_cast hh₀
  have hu₁ := hu.1
  have hu₂ := hu.2
  have hu₀ : 0<u := by linarith
  have huv : 0<u-(h:ℝ) := by linarith
  have hBand := band_le_difs M h hh u
  rw [Jvar_identity _ _ hu₀,Jvar_identity _ _ huv,Jvar_identity _ _ huv] at hBand
  have hP : u^2≤9*(h:ℝ)^2 := by
    have hA := pow_le_pow_left₀ hu₀.le hu₂ 2
    nlinarith only [hA]
  have hQ : (u-(h:ℝ))^2≤9*(h:ℝ)^2 := by
    have hA := pow_le_pow_left₀ huv.le (show u-(h:ℝ)≤3*(h:ℝ) by linarith) 2
    nlinarith only [hA]
  have h₁ := mul_le_mul_of_nonneg_right hP (Jvar_nonneg M u)
  have h₂ := mul_le_mul_of_nonneg_right hQ (Jvar_nonneg M (u-h))
  have h₃ := mul_le_mul_of_nonneg_right hQ (Jvar_nonneg (2*(M:ℝ)) (u-h))
  apply (div_le_iff₀ (by positivity : 0<(h:ℝ)^2)).mpr
  nlinarith only [hBand,h₁,h₂,h₃]

theorem J_shift_integrable {X h : ℝ} (hh : 0≤h)
    (hi : IntegrableOn (Jvar X) (Set.Icc h (2*h))) :
    IntegrableOn (fun u => Jvar X (u-h)) (Set.Icc (2*h) (3*h)) := by
  have h₁ : h≤2*h := by linarith
  have h₂ : 2*h≤3*h := by linarith
  have hInt := ((intervalIntegrable_iff_integrableOn_Icc_of_le h₁).mpr hi).comp_sub_right h
  rw [show h+h=2*h by ring,show 2*h+h=3*h by ring] at hInt
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le h₂).mp hInt

theorem J_shift_integral {h : ℝ} (hh : 0≤h) (X : ℝ) :
    (∫ u in Set.Icc (2*h) (3*h), Jvar X (u-h)) =
      ∫ u in Set.Icc h (2*h), Jvar X u := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (show 2*h≤3*h by linarith),
    intervalIntegral.integral_comp_sub_right,show 2*h-h=h by ring,show 3*h-h=2*h by ring,
    intervalIntegral.integral_of_le (show h≤2*h by linarith),←integral_Icc_eq_integral_Ioc]

theorem band_octaves {M h : ℕ} (hh : h≤M) (hh₀ : 1≤h) (hs : small M h)
    (hM : IntegrableOn (Jvar M) (Set.Icc 1 (horizon M)))
    (hM₂ : IntegrableOn (Jvar (2*(M:ℝ))) (Set.Icc 1 (horizon (2*(M:ℝ))))) :
    bandE M h/(h:ℝ) ≤ 18*((∫ u in Set.Icc (2*(h:ℝ)) (3*(h:ℝ)), Jvar M u)+
      (∫ u in Set.Icc (h:ℝ) (2*(h:ℝ)), Jvar M u)+
      (∫ u in Set.Icc (h:ℝ) (2*(h:ℝ)), Jvar (2*(M:ℝ)) u)) := by
  let I := Set.Icc (2*(h:ℝ)) (3*(h:ℝ))
  let f := Jvar M
  let g := fun u : ℝ => Jvar M (u-h)
  let k := fun u : ℝ => Jvar (2*(M:ℝ)) (u-h)
  have hh' : (1:ℝ)≤h := by exact_mod_cast hh₀
  have hhpos : (0:ℝ)<h := by linarith
  have ha : 3*(h:ℝ)≤horizon M := hs.1
  have hb : 3*(h:ℝ)≤horizon (2*(M:ℝ)) := hs.2
  have hf : IntegrableOn f I := hM.mono_set (Set.Icc_subset_Icc (by linarith) ha)
  have hg : IntegrableOn g I := J_shift_integrable hhpos.le
    (hM.mono_set (Set.Icc_subset_Icc hh' (by linarith)))
  have hk : IntegrableOn k I := J_shift_integrable hhpos.le
    (hM₂.mono_set (Set.Icc_subset_Icc hh' (by linarith)))
  have hi : IntegrableOn (fun _ : ℝ => bandE M h/(h:ℝ)^2) I volume :=
    continuous_const.integrableOn_Icc
  have hj : IntegrableOn (fun u => 18*(f u+g u+k u)) I := ((hf.add hg).add hk).const_mul 18
  have he := setIntegral_mono_on hi hj measurableSet_Icc (fun u hu => band_pointwise M h hh hh₀ hu)
  have hI : (volume : Measure ℝ).real I = h := by
    rw [measureReal_def]
    change (volume (Set.Icc (2*(h:ℝ)) (3*(h:ℝ)))).toReal=h
    rw [Real.volume_Icc,show 3*(h:ℝ)-2*(h:ℝ)=h by ring,ENNReal.toReal_ofReal hhpos.le]
  change (∫ _ in I, bandE M h/(h:ℝ)^2) ≤ ∫ u in I, 18*(f u+g u+k u) at he
  rw [setIntegral_const,hI,smul_eq_mul,integral_const_mul] at he
  have hSUM : (∫ u in I, f u+g u+k u) =
      (∫ u in I, f u)+(∫ u in I, g u)+(∫ u in I, k u) := by
    have hfg : IntegrableOn (fun u => f u+g u) I := hf.add hg
    rw [integral_add (μ:=volume.restrict I) hfg hk,integral_add (μ:=volume.restrict I) hf hg]
  rw [hSUM,show (h:ℝ)*(bandE M h/(h:ℝ)^2)=bandE M h/(h:ℝ) by field_simp] at he
  change _ ≤ 18*((∫ u in I, f u)+(∫ u in Set.Icc (h:ℝ) (2*(h:ℝ)), Jvar M u)+
    (∫ u in Set.Icc (h:ℝ) (2*(h:ℝ)), Jvar (2*(M:ℝ)) u))
  dsimp only [f,g,k,I] at he ⊢
  rw [J_shift_integral hhpos.le,J_shift_integral hhpos.le] at he
  exact he

end
end StepVariance

namespace StepVariance
open CutAvg MeasureTheory
open scoped Interval
noncomputable section

theorem octave_integral_sum (I : Finset ℕ) {a b : ℝ} (ha : 0≤a) (hb : b≤2*a)
    (g : ℝ→ℝ) (hg : ∀ u, 0≤g u) (H : Set ℝ) (hI : IntegrableOn g H)
    (hS : ∀ i∈I, Set.Icc (a*2^i) (b*2^i) ⊆ H) :
    (∑ i∈I, ∫ u in Set.Icc (a*2^i) (b*2^i), g u) ≤ ∫ u in H, g u := by
  let s := fun i : ℕ => Set.Ioc (a*2^i) (b*2^i)
  have h₀ (i j : ℕ) (h : i<j) : b*2^i≤a*2^j := by
    have hP : (2:ℝ)^(i+1) ≤ (2:ℝ)^j :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt h)
    rw [pow_succ] at hP
    calc
      _ ≤ (2*a)*2^i := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = a*(2^i*2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP ha
  have hs : ∀ i∈I, MeasurableSet (s i) := fun _ _ => measurableSet_Ioc
  have hD : Set.Pairwise (I : Set ℕ) (fun i j => Disjoint (s i) (s j)) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h|h
    · apply Set.disjoint_left.mpr
      intro u hu hv
      exact (not_lt_of_ge (hu.2.trans (h₀ i j h))) hv.1
    · apply Disjoint.symm
      apply Set.disjoint_left.mpr
      intro u hu hv
      exact (not_lt_of_ge (hu.2.trans (h₀ j i h))) hv.1
  have hi : ∀ i∈I, IntegrableOn g (s i) :=
    fun i hi => hI.mono_set (Set.Ioc_subset_Icc_self.trans (hS i hi))
  have hz : (⋃ i∈I, s i) ⊆ H := by
    intro u hu
    obtain ⟨i,hi,hu⟩ := Set.mem_iUnion₂.mp hu
    exact hS i hi (Set.Ioc_subset_Icc_self hu)
  simp_rw [integral_Icc_eq_integral_Ioc]
  change (∑ i∈I, ∫ u in s i, g u)≤_
  rw [←integral_biUnion_finset I hs hD hi]
  exact setIntegral_mono_set hI (Filter.Eventually.of_forall hg) (Filter.Eventually.of_forall hz)

theorem small_good (hi : Input) : SmallGood := by
  obtain ⟨C,hC,hC'⟩ := hi
  refine ⟨180*C,by positivity,?_⟩
  intro M hM I hI
  let a := (M:ℝ)
  let J := Jvar a
  let J₂ := Jvar (2*a)
  have ha : 10≤a := by dsimp only [a]; exact_mod_cast hM
  have ha' : 10≤2*a := by linarith
  have h₂ : 2≤a := by linarith
  have hap : 0<a := by linarith
  have haLog := Real.log_nonneg (by linarith : 1≤a)
  obtain ⟨hJA,hJB⟩ := hC' a ha
  obtain ⟨hJ₂A,hJ₂B⟩ := hC' (2*a) ha'
  let U (i : ℕ) := ∫ u in Set.Icc (2*2^i) (3*2^i), J u
  let V (i : ℕ) := ∫ u in Set.Icc (2^i) (2*2^i), J u
  let W (i : ℕ) := ∫ u in Set.Icc (2^i) (2*2^i), J₂ u
  have hPow (i : ℕ) : (1:ℝ)≤2^i := one_le_pow₀ (by norm_num)
  have hH (i : ℕ) (hi' : i∈I) :
      (3:ℝ)*2^i≤horizon a ∧ (3:ℝ)*2^i≤horizon (2*a) := by
    have h := (hI i hi').2
    unfold small at h
    simpa only [Nat.cast_pow,Nat.cast_ofNat,a] using h
  have hU : (∑ i∈I, U i)≤∫ u in Set.Icc 1 (horizon a), J u :=
    octave_integral_sum I (by norm_num : (0:ℝ)≤2) (by norm_num : (3:ℝ)≤2*2)
      J (Jvar_nonneg a) _ hJA
      (fun i hi => Set.Icc_subset_Icc (by linarith only [hPow i]) (hH i hi).1)
  have hV : (∑ i∈I, V i)≤∫ u in Set.Icc 1 (horizon a), J u := by
    have h := octave_integral_sum I (by norm_num : (0:ℝ)≤1) (by norm_num : (2:ℝ)≤2*1)
      J (Jvar_nonneg a) _ hJA (fun i hi => Set.Icc_subset_Icc
        (by rw [one_mul]; exact hPow i) (by linarith only [hPow i,(hH i hi).1]))
    simpa only [one_mul,V] using h
  have hW : (∑ i∈I, W i)≤∫ u in Set.Icc 1 (horizon (2*a)), J₂ u := by
    have h := octave_integral_sum I (by norm_num : (0:ℝ)≤1) (by norm_num : (2:ℝ)≤2*1)
      J₂ (Jvar_nonneg (2*a)) _ hJ₂A (fun i hi => Set.Icc_subset_Icc
        (by rw [one_mul]; exact hPow i) (by linarith only [hPow i,(hH i hi).2]))
    simpa only [one_mul,W] using h
  have hL₂ : Real.log (2*a)≤2*Real.log a := by
    rw [Real.log_mul (by norm_num) hap.ne']
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) h₂]
  have hSq := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1≤2*a)) hL₂ 2
  have hN : C*(2*a)*(Real.log (2*a))^2 ≤ 8*C*a*(Real.log a)^2 := by
    have h := mul_le_mul_of_nonneg_left hSq (show 0≤C*(2*a) by positivity)
    nlinarith only [h]
  calc
    _ ≤ ∑ i∈I, 18*(U i+V i+W i) := by
      apply Finset.sum_le_sum
      intro i hi'
      have h := band_octaves (hI i hi').1 (one_le_pow₀ (by norm_num)) (hI i hi').2 hJA hJ₂A
      simpa only [a,J,J₂,U,V,W,Nat.cast_pow,Nat.cast_ofNat] using h
    _ = 18*((∑ i∈I, U i)+(∑ i∈I, V i)+(∑ i∈I, W i)) := by
      rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib]
    _ ≤ _ := by
      have hu := hU.trans hJB
      have hv := hV.trans hJB
      have hw := hW.trans (hJ₂B.trans hN)
      change _ ≤ (180*C)*a*(Real.log a)^2
      nlinarith only [hu,hv,hw]

end
end StepVariance
