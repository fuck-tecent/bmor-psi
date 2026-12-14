import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part028
import Mathlib.Data.Nat.Factorial.Basic

section
namespace RootTwoDot.HinzSieveFactorialMass

variable {α : Type*}


noncomputable def elementaryMass (w : α→ℝ) : List α→ℕ→ℝ
  | [], 0 => 1
  | [], _+1 => 0
  | _::_, 0 => 1
  | a::L, k+1 => elementaryMass w L (k+1) + w a*elementaryMass w L k

private theorem linear_term_le_pow_add {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (k : ℕ) :
    b^(k+1)+(k+1:ℕ)*a*b^k≤(a+b)^(k+1) := by
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    push_cast at ih ⊢
    have h : 0≤((k:ℝ)+1)*a^2*b^k := by positivity
    calc
      _ ≤ (b^(k+1)+((k:ℝ)+1)*a*b^k)*(a+b) := by
        simp only [pow_succ]
        nlinarith only [h]
      _ ≤ (a+b)^(k+1)*(a+b) :=
        mul_le_mul_of_nonneg_right ih (add_nonneg ha hb)
      _ = _ := by simp only [pow_succ]



theorem factorial_elementary_le_pow_sum (w : α→ℝ) (L : List α) (hw : ∀ p∈L,0≤w p) (k : ℕ) :
    (k.factorial:ℝ)*elementaryMass w L k≤(L.map w).sum^k := by
  induction L generalizing k with
  | nil => cases k <;> simp [elementaryMass]
  | cons p L ih =>
    have ha : 0≤w p := hw p (by simp)
    have hw' : ∀ q∈L,0≤w q := fun q hq=>hw q (by simp [hq])
    let b := (L.map w).sum
    have hb : 0≤b := List.sum_nonneg fun a ha' => by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha'
      exact hw' q hq
    cases k with
    | zero => simp [elementaryMass]
    | succ k =>
      have h₀ : (k.factorial:ℝ)*elementaryMass w L k≤b^k := ih hw' k
      have h₁ : ((k+1).factorial:ℝ)*elementaryMass w L (k+1)≤b^(k+1) := ih hw' (k+1)
      have h₂ : ((k+1):ℕ)*(w p)*((k.factorial:ℝ)*elementaryMass w L k)≤
          ((k+1):ℕ)*(w p)*b^k :=
        mul_le_mul_of_nonneg_left h₀ (by positivity)
      change ((k+1).factorial:ℝ)*(elementaryMass w L (k+1)+w p*elementaryMass w L k)
        ≤ (w p+b)^(k+1)
      have he : ((k+1).factorial:ℝ)*(elementaryMass w L (k+1)+w p*elementaryMass w L k) =
        ((k+1).factorial:ℝ)*elementaryMass w L (k+1)
          + ((k+1):ℕ)*(w p)*((k.factorial:ℝ)*elementaryMass w L k) := by
        simp only [Nat.factorial_succ,Nat.cast_mul]
        ring
      rw [he]
      exact (add_le_add h₁ h₂).trans (linear_term_le_pow_add ha hb k)

open HinzRosserPruning HinzRosserFirstBreach HinzRosserPositiveLoss HinzRosserMainRecurrence

variable {M : Type*} [Monoid M]

noncomputable def lossAtLength (w : M→ℝ) (stop : M→M→Bool) (even : Bool) (d : M) :
    List M→ℕ→ℝ
  | [], _ => 0
  | _::_, 0 => 0
  | p::L, k+1 => lossAtLength w stop even d L (k+1) +
    if even || !(stop (d*p) p) then w p*lossAtLength w stop (!even) (d*p) L k
    else if k=0 then w p*exactMass w L else 0

omit [Monoid M] in
theorem exactMass_mem_unit {w : M→ℝ} {L : List M} (hw : ∀ p∈L,0≤w p ∧ w p≤1) :
    0≤exactMass w L ∧ exactMass w L≤1 := by
  induction L with
  | nil => simp [exactMass]
  | cons p L ih =>
    obtain ⟨h0,h1⟩ := ih (fun q hq=>hw q (by simp [hq]))
    obtain ⟨hp0,hp1⟩ := hw p (by simp)
    have he : exactMass w (p::L)=(1-w p)*exactMass w L := by simp [exactMass]
    rw [he]
    exact ⟨mul_nonneg (sub_nonneg.mpr hp1) h0,
      (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp1)).trans (by linarith)⟩

omit [Monoid M] in
theorem elementaryMass_nonneg (w : M→ℝ) (L : List M) (hw : ∀ p∈L,0≤w p) (k : ℕ) :
    0≤elementaryMass w L k := by
  induction L generalizing k with
  | nil => cases k <;> simp [elementaryMass]
  | cons p L ih =>
    have hw' : ∀ q∈L,0≤w q := fun q hq=>hw q (by simp [hq])
    cases k with
    | zero => simp [elementaryMass]
    | succ k =>
      exact add_nonneg (ih hw' (k+1)) (mul_nonneg (hw p (by simp)) (ih hw' k))

theorem lossAtLength_le_elementary (w : M→ℝ) (stop : M→M→Bool) (even : Bool) (d : M) (L : List M)
    (hw : ∀ p∈L,0≤w p ∧ w p≤1) (k : ℕ) :
    lossAtLength w stop even d L k≤elementaryMass w L k := by
  induction L generalizing even d k with
  | nil => cases k <;> simp [lossAtLength,elementaryMass]
  | cons p L ih =>
    have hw' : ∀ q∈L,0≤w q ∧ w q≤1 := fun q hq=>hw q (by simp [hq])
    have hp₀ := (hw p (by simp)).1
    cases k with
    | zero => simp [lossAtLength,elementaryMass]
    | succ k =>
      simp only [lossAtLength,elementaryMass]
      apply add_le_add (ih even d hw' (k+1))
      split
      · exact mul_le_mul_of_nonneg_left (ih (!even) (d*p) hw' k) hp₀
      · split
        · rename_i he
          subst k
          have h := (exactMass_mem_unit hw').2
          refine (mul_le_mul_of_nonneg_left h hp₀).trans_eq ?_
          cases L <;> simp [elementaryMass]
        · exact mul_nonneg hp₀ (elementaryMass_nonneg w L (fun q hq=>(hw' q hq).1) k)

theorem factorial_lossAtLength_le (w : M→ℝ) (stop : M→M→Bool) (even : Bool) (d : M) (L : List M)
    (hw : ∀ p∈L,0≤w p ∧ w p≤1) (k : ℕ) :
    (k.factorial:ℝ)*lossAtLength w stop even d L k≤(L.map w).sum^k :=
  (mul_le_mul_of_nonneg_left (lossAtLength_le_elementary w stop even d L hw k)
    (Nat.cast_nonneg _)).trans (factorial_elementary_le_pow_sum w L (fun p hp=>(hw p hp).1) k)

end RootTwoDot.HinzSieveFactorialMass

end

section
namespace RootTwoDot.HinzRosserLevelRecursion
open HinzRosserPruning HinzRosserFirstBreach HinzSieveFactorialMass
variable {M : Type*} [Monoid M]



theorem stop_scale (size : M→*ℝ) (D : ℝ) {a : M} (ha : 0<size a) (q p : M) :
    normStop size D (a*(q*p)) p=normStop size (D/size a) (q*p) p := by
  unfold normStop
  congr 1
  apply propext
  rw [div_lt_iff₀ ha,map_mul]
  ring_nf

theorem breaches_scale (size : M→*ℝ) (D : ℝ) {a : M} (ha : 0<size a)
    (even : Bool) (q : M) (L : List M) :
    firstBreaches (normStop size D) even (a*q) L =
      firstBreaches (normStop size (D/size a)) even q L := by
  induction L generalizing even q with
  | nil => simp [firstBreaches]
  | cons p L ih =>
    simp only [firstBreaches,mul_assoc,stop_scale size D ha]
    rw [ih even q,ih (!even) (q*p)]

theorem lossAtLength_scale (w : M→ℝ) (size : M→*ℝ) (D : ℝ) {a : M} (ha : 0<size a)
    (even : Bool) (q : M) (L : List M) (k : ℕ) :
    lossAtLength w (normStop size D) even (a*q) L k =
      lossAtLength w (normStop size (D/size a)) even q L k := by
  induction L generalizing even q k with
  | nil => simp [lossAtLength]
  | cons p L ih =>
    cases k with
    | zero => simp [lossAtLength]
    | succ k =>
      simp only [lossAtLength,mul_assoc,stop_scale size D ha]
      rw [ih even q (k+1),ih (!even) (q*p) k]



theorem lower_loss_peel (w : M→ℝ) (size : M→*ℝ) (D : ℝ) {p : M} (hp : 0<size p)
    (L : List M) (k : ℕ) :
    lossAtLength w (normStop size D) true 1 (p::L) (k+1) =
      lossAtLength w (normStop size D) true 1 L (k+1) +
        w p*lossAtLength w (normStop size (D/size p)) false 1 L k := by
  simp only [lossAtLength,Bool.true_or,ite_true,Bool.not_true,one_mul]
  have h := lossAtLength_scale w size D hp false 1 L k
  rw [mul_one] at h
  rw [h]

end RootTwoDot.HinzRosserLevelRecursion

end

section
namespace RootTwoDot.HinzRosserFixedLength
open HinzRosserPruning HinzRosserFirstBreach HinzRosserPositiveLoss HinzRosserBreachSupport
open HinzRosserMainRecurrence HinzSieveFactorialMass
variable {M : Type*} [Monoid M]

private theorem scale_sum {α : Type*} (c : ℝ) (f : α→ℝ) (L : List α) :
    (L.map (fun t => c*f t)).sum = c*(L.map f).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp [ih,mul_add]

theorem lossAtLength_eq_filter (w : M→ℝ) (stop : M→M→Bool) (even : Bool) (d : M)
    (L : List M) (k : ℕ) :
    lossAtLength w stop even d L k =
      (((firstBreaches stop even d L).filter (fun s => decide (s.1.length=k))).map (positiveLoss w)).sum := by
  induction L generalizing even d k with
  | nil => simp [lossAtLength,firstBreaches]
  | cons p L ih =>
    cases k with
    | zero =>
      have hnil : ((firstBreaches stop even d (p::L)).filter (fun s => decide (s.1.length=0)))=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro s hs
        have hne := breach_nonempty_of_mem (P:=s.1) (T:=s.2) (by simpa using hs)
        exact fun h=>hne (List.length_eq_zero_iff.mp (of_decide_eq_true h))
      rw [hnil]
      simp [lossAtLength]
    | succ k =>
      simp only [lossAtLength,firstBreaches,List.filter_append,List.map_append,List.sum_append,←ih]
      congr 1
      cases even || !(stop (d*p) p)
      · by_cases hk : k=0
        · subst k; simp [positiveLoss]
        · simp [hk]
      · simp only [ite_true,List.filter_map,Function.comp_def,List.length_cons,Nat.add_right_cancel_iff]
        rw [ih (!even) (d*p) k,List.map_map]
        simp only [Function.comp_def,positiveLoss,List.map_cons,List.prod_cons]
        simp_rw [mul_assoc]
        rw [scale_sum]; rfl

theorem actual_breach_length_factorial_bound (w : M→ℝ) (stop : M→M→Bool) (even : Bool) (d : M)
    (L : List M) (hw : ∀ p∈L,0≤w p ∧ w p≤1) (k : ℕ) :
    (k.factorial:ℝ)*(((firstBreaches stop even d L).filter (fun s => decide (s.1.length=k))).map
      (positiveLoss w)).sum ≤ (L.map w).sum^k := by
  rw [←lossAtLength_eq_filter]
  exact factorial_lossAtLength_le w stop even d L hw k

end RootTwoDot.HinzRosserFixedLength

end
