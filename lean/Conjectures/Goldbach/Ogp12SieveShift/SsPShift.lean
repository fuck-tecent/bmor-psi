import Conjectures.Goldbach.Ogp12SieveShift.SsPBase

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
namespace SComp
open Finset
noncomputable section

variable {p : ℕ} {S : Finset ℕ} {H K : ℕ → ℝ}

lemma odds_congr (h : ∀ l ∈ S, H l = K l) (T : ℕ) : odds H S T = odds K S T := by
  apply sum_congr rfl
  intro J hJ
  split
  · apply prod_congr rfl
    intro l hl
    rw [h l (mem_powerset.mp hJ hl)]
  · rfl

lemma mass_congr (h : ∀ l ∈ S, H l = K l) (T : ℕ) : mass H S T = mass K S T := by
  unfold mass
  rw [odds_congr h]
  exact congrArg (_ * ·) (prod_congr rfl (fun l hl => by rw [h l hl]))

lemma mass_mono (h : ∀ l ∈ S, H l ∈ Set.Ico (0:ℝ) 1)
    {T U : ℕ} (htu : T ≤ U) : mass H S T ≤ mass H S U := by
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun p hp => sub_nonneg.mpr (h p hp).2.le))
  apply sum_le_sum
  intro J hJ
  by_cases hj : (∏ l ∈ J, l) ≤ T
  · simp [hj,hj.trans htu]
  · rw [ite_eq_right hj]
    split
    · apply prod_nonneg
      intro l hl
      obtain ⟨h₁,h₂⟩ := h l (mem_powerset.mp hJ hl)
      exact div_nonneg h₁ (sub_nonneg.mpr h₂.le)
    · exact le_rfl

lemma mass_insert (hp : p.Prime) (hps : p ∉ S) (h : H p < 1) (T : ℕ) :
    mass H (insert p S) T = (1-H p)*mass H S T + H p*mass H S (T/p) := by
  unfold mass
  rw [odds_insert H hp hps,prod_insert hps]
  have hh : 1-H p ≠ 0 := (sub_pos.mpr h).ne'
  field_simp

lemma scalar_step {x y c A B C : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c)
    (hy : y ≤ x + (1-x)*c) (hba : B ≤ A) (hcb : C ≤ B) :
    (1-c)*((1-x)*A+x*B) + c*((1-x)*B+x*C) ≤ (1-y)*A+y*B := by
  have h₁ := mul_nonneg (mul_nonneg hc hx) (sub_nonneg.mpr hcb)
  have h₂ := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hba)
  linarith only [h₁,h₂]

lemma mass_step (hp : p.Prime) (hps : p ∈ S)
    (h : ∀ l ∈ S, H l ∈ Set.Ico (0:ℝ) 1)
    (k : K p < 1) (he : ∀ l ∈ S, l ≠ p → K l = H l)
    {c : ℝ} (hc : 0 ≤ c) (hy : K p ≤ H p + (1-H p)*c) (T : ℕ) :
    (1-c)*mass H S T + c*mass H S (T/p) ≤ mass K S T := by
  have h' : ∀ l ∈ S.erase p, H l ∈ Set.Ico (0:ℝ) 1 :=
    fun l hl => h l (mem_erase.mp hl).2
  have hcng : ∀ l ∈ S.erase p, K l = H l :=
    fun l hl => he l (mem_erase.mp hl).2 (mem_erase.mp hl).1
  rw [← insert_erase hps, mass_insert hp (notMem_erase _ _) (h p hps).2,
    mass_insert hp (notMem_erase _ _) (h p hps).2,
    mass_insert hp (notMem_erase _ _) k, mass_congr hcng, mass_congr hcng]
  exact scalar_step (h p hps).1 hc hy (mass_mono h' (Nat.div_le_self _ _))
    (mass_mono h' (Nat.div_le_self _ _))

def mixed (H : ℕ → ℝ) (R : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ R then H p else basic p

lemma log_div (hp : p.Prime) (T : ℕ) :
    Real.log ((T:ℝ)+1) - Real.log p ≤ Real.log (((T/p:ℕ):ℝ)+1) := by
  have h : (T:ℝ)+1 ≤ (p:ℝ) * (((T/p:ℕ):ℝ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ T hp.pos : T + 1 ≤ p * (T / p + 1))
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h' := Real.log_le_log (by positivity : 0 < (T:ℝ)+1) h
  rw [Real.log_mul hp'.ne' (by positivity)] at h'
  linarith

lemma blend {A B V X Y E c w : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hv : 0 ≤ V) (h₁ : (X-E)*V ≤ A) (h₂ : (Y-E)*V ≤ B) (h₃ : X-w ≤ Y) :
    (X-(c*w+E))*V ≤ (1-c)*A+c*B := by
  calc
    _ = (1-c)*((X-E)*V)+c*((X-w-E)*V) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hc.2))
      (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (sub_le_sub h₃ (le_refl E)) hv).trans h₂) hc.1)

lemma std_prod (hs : ∀ p ∈ S, Nat.Prime p) : 0 ≤ ∏ p ∈ S, (1-basic p) :=
  prod_nonneg (fun _ hp => sub_nonneg.mpr (basic_mem (hs _ hp)).2.le)

lemma mixed_bound {U : ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (hu : ∀ p : ℕ, p.Prime → p ≤ U → p ∈ S)
    (hh : ∀ p ∈ S, H p ∈ Set.Ico (0:ℝ) 1)
    (C : ℕ → ℝ) (hc : ∀ p ∈ S, C p ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ p ∈ S, H p ≤ basic p + (1-basic p)*C p)
    (R : Finset ℕ) (hr : R ⊆ S) {T : ℕ} (ht : T ≤ U) :
    (Real.log ((T:ℝ)+1) - ∑ p ∈ R, C p*Real.log p) *
      (∏ p ∈ S, (1-basic p)) ≤ mass (mixed H R) S T := by
  induction R using Finset.induction_on generalizing T with
  | empty =>
    simp only [sum_empty, sub_zero]
    have em : mixed H ∅ = basic := by funext p; simp [mixed]
    rw [em]
    exact mul_le_mul_of_nonneg_right
      (std_lower hs (fun p hp hpt => hu p hp (hpt.trans ht))) (std_prod hs)
  | @insert p R hpr ih =>
    have hp := hr (mem_insert_self _ _)
    have hrs : R ⊆ S := fun l hl => hr (mem_insert_of_mem hl)
    have hm : ∀ q ∈ S, mixed H R q ∈ Set.Ico (0:ℝ) 1 := by
      intro q hq
      unfold mixed
      split
      · exact hh q hq
      · exact basic_mem (hs _ hq)
    have hkp : mixed H (insert p R) p = H p := by simp [mixed]
    have he' : ∀ l ∈ S, l ≠ p → mixed H (insert p R) l = mixed H R l := by
      intro l _ hl
      simp [mixed,hl]
    rw [sum_insert hpr]
    refine le_trans (blend (hc p hp) (std_prod hs) (ih hrs ht)
      (ih hrs ((Nat.div_le_self T p).trans ht)) (log_div (hs _ hp) T)) ?_
    apply mass_step (hs _ hp) hp hm (by rw [hkp]; exact (hh p hp).2) he' (hc p hp).1
    simpa [mixed,hpr] using he p hp

end
end SComp
end Conjectures.Goldbach.Ogp12SieveShift_aux
