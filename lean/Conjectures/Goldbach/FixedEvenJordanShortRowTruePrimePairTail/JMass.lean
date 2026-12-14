import Conjectures.Goldbach.FixedEvenJordanShortRowTruePrimePairTail.JData
import Conjectures.Goldbach.FixedEvenJordanShortRowTruePrimePairTail.JShared
open Real Finset RootPrime
open scoped Classical
noncomputable section
namespace JT
variable {T S : Finset ℕ} {y : ℝ} {h : ℕ → ℝ}

def pool (y : ℝ) := P (exp y)
def prob (T : Finset ℕ) (h : ℕ → ℝ) (S : Finset ℕ) :=
  (∏ l ∈ S, h l) * ∏ l ∈ T \ S, (1 - h l)
def main (T : Finset ℕ) (h : ℕ → ℝ) := ∏ l ∈ T, (1-h l)
def odds (h : ℕ → ℝ) (S : Finset ℕ) := ∏ l ∈ S, h l / (1-h l)
def fam (T : Finset ℕ) (y : ℝ) := T.powerset.filter fun S => (D S:ℝ) ≤ exp (12*y)
def good (T : Finset ℕ) (h : ℕ → ℝ) := ∀ p ∈ T, 0<h p ∧ h p<1 ∧ h p≤3/p

lemma unit (T : Finset ℕ) (h : ℕ → ℝ) : (∑ S ∈ T.powerset, prob T h S)=1 := by
  rw [show (1:ℝ)=∏ l ∈ T, (h l+(1-h l)) by simp,prod_add]
  rfl

lemma prob_nn (ha : ∀ p ∈ T, 0≤h p ∧ h p≤1) (hs : S ⊆ T) : 0≤prob T h S :=
  mul_nonneg (prod_nonneg fun _p hp => (ha _ (hs hp)).1)
    (prod_nonneg fun _p hp => sub_nonneg.mpr (ha _ (mem_sdiff.mp hp).1).2)

lemma good.nn (ha : good T h) : ∀ p ∈ T, 0≤h p ∧ h p≤1 :=
  fun _p hp => ⟨(ha _ hp).1.le,(ha _ hp).2.1.le⟩

lemma marked (T : Finset ℕ) (h : ℕ → ℝ) (p : ℕ) (hp : p∈T) :
    (∑ S ∈ T.powerset, prob T h S * (if p ∈ S then 1 else 0))=h p := by
  have hh := JShared.weightedMul T {p} h (fun _ b => if b then 1 else 0) (singleton_subset_iff.mpr hp)
  simpa [prob] using hh

lemma harmonic (hy : 0<y) (ht : T ⊆ pool y) :
    (∑ p ∈ T, log p/(p:ℝ)) ≤ 2*y := by
  have he : 1 ≤ exp y := Real.one_le_exp_iff.mpr hy.le
  apply (sum_le_sum_of_subset_of_nonneg (ht.trans (filter_subset _ _)) (fun p _ _ =>
    div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _))).trans
  apply (JordanPeel.harmonic (Nat.floor_pos.mpr he)).trans
  have hv := log_le_log (Nat.cast_pos.mpr (Nat.floor_pos.mpr he))
    (Nat.floor_le (exp_pos y).le)
  rw [Real.log_exp] at hv
  linarith

lemma mean_log (hy : 0<y) (ht : T ⊆ pool y) (ha : good T h) :
    (∑ S ∈ T.powerset, prob T h S * log (D S)) ≤ 6*y := by
  have hv := (valid _).mono ht
  have e (S : Finset ℕ) (hs : S ∈ T.powerset) :
      log (D S) = ∑ p ∈ T, (if p∈S then (1:ℝ) else 0)*log p := by
    have hu := mem_powerset.mp hs
    rw [D,Nat.cast_prod,Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (hv _ (hu hp)).1.ne_zero)]
    simp only [ite_mul,one_mul,zero_mul,←sum_filter]
    rw [filter_mem_eq_inter,inter_eq_right.mpr hu]
  apply le_trans _ (show (3:ℝ)*(∑ p ∈ T, log p/(p:ℝ)) ≤ 6*y from by linarith [harmonic hy ht])
  rw [sum_congr (s₁:=T.powerset) (s₂:=T.powerset) rfl (fun S hs => congrArg (prob T h S * ·) (e S hs))]
  simp_rw [mul_sum,←mul_assoc]
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  rw [←sum_mul,marked _ _ _ hp]
  apply (mul_le_mul_of_nonneg_right (ha _ hp).2.2 (log_natCast_nonneg p)).trans_eq
  ring

lemma den_lower (hy : 0<y) (ht : T ⊆ pool y) (ha : good T h) :
    (1:ℝ)/2 ≤ main T h * ∑ S ∈ fam T y, odds h S := by
  have hv := (valid _).mono ht
  have e (S : Finset ℕ) (hs : S ∈ fam T y) :
      main T h * odds h S = prob T h S := by
    have hS := mem_powerset.mp (mem_filter.mp hs).1
    rw [main,odds,prob,←prod_sdiff hS,mul_assoc,←prod_mul_distrib,mul_comm]
    congr 1
    exact prod_congr rfl fun p hp => mul_div_cancel₀ _ (sub_pos.mpr (ha _ (hS hp)).2.1).ne'
  rw [mul_sum,sum_congr rfl e]
  have hu := unit T h
  rw [←sum_filter_add_sum_filter_not T.powerset (fun S => (D S:ℝ) ≤ exp (12*y))] at hu
  let B := T.powerset.filter (fun S => ¬(D S:ℝ) ≤ exp (12*y))
  have hb : (∑ S ∈ B, prob T h S)*(12*y) ≤ 6*y := by
    rw [sum_mul]
    apply le_trans _ (mean_log hy ht ha)
    apply le_trans (b:= ∑ S ∈ B, prob T h S * log (D S))
    · refine sum_le_sum fun S hs => ?_
      obtain ⟨hs,hu⟩ := mem_filter.mp hs
      have h1 := log_le_log (exp_pos _) (le_of_not_ge hu)
      rw [log_exp] at h1
      exact mul_le_mul_of_nonneg_left h1 (prob_nn ha.nn (mem_powerset.mp hs))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun S hs _ =>
      mul_nonneg (prob_nn ha.nn (mem_powerset.mp hs)) (log_natCast_nonneg _))
  have hl : (∑ S ∈ B, prob T h S) ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0<12*y)
    linarith only [hb]
  change (∑ S ∈ fam T y, prob T h S)+(∑ S ∈ B, prob T h S)=1 at hu
  linarith only [hu,hl]

end JT
