import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.CoarseDpSoundness_P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OrdinaryBudget_P03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PackedCoarse.GapSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PackedCoarse.CntSound

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.CoarseHeadSoundness (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators

structure FinDivSieve (N : ℕ) where
  supp : Finset ℕ
  wt   : ℕ → ℝ
  hodd : ∀ d ∈ supp, Odd d
  hcop : ∀ d ∈ supp, Nat.Coprime N d
  hpos : ∀ d ∈ supp, 0 < d

namespace FinDivSieve

variable {N : ℕ}

noncomputable def eval (S : FinDivSieve N) (m : ℕ) : ℝ :=
  ∑ d ∈ S.supp, S.wt d * (if d ∣ m then (1 : ℝ) else 0)

noncomputable def main (S : FinDivSieve N) : ℝ :=
  ∑ d ∈ S.supp, S.wt d * totientInv d

noncomputable def l1 (S : FinDivSieve N) : ℝ :=
  ∑ d ∈ S.supp, |S.wt d|

def maxLog (S : FinDivSieve N) (L : ℝ) : Prop :=
  ∀ d ∈ S.supp, Real.log (d : ℝ) ≤ L

def primesIn (S : FinDivSieve N) (P : Finset ℕ) : Prop :=
  ∀ d ∈ S.supp, ∀ p : ℕ, p.Prime → p ∣ d → p ∈ P

def sqfreeSupp (S : FinDivSieve N) : Prop :=
  ∀ d ∈ S.supp, Squarefree d

def wtAbsLeOne (S : FinDivSieve N) : Prop :=
  ∀ d ∈ S.supp, |S.wt d| ≤ 1

theorem l1_nonneg (S : FinDivSieve N) : 0 ≤ S.l1 :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem maxLog_mono {S : FinDivSieve N} {L₁ L₂ : ℝ} (h : S.maxLog L₁) (hle : L₁ ≤ L₂) :
    S.maxLog L₂ := fun d hd => (h d hd).trans hle

theorem primesIn_mono {S : FinDivSieve N} {P₁ P₂ : Finset ℕ} (h : S.primesIn P₁) (hsub : P₁ ⊆ P₂) :
    S.primesIn P₂ := fun d hd p hp hpd => hsub (h d hd p hp hpd)

def one (N : ℕ) : FinDivSieve N where
  supp := {1}
  wt := fun _ => 1
  hodd := fun d hd => by rw [Finset.mem_singleton.mp hd]; exact odd_one
  hcop := fun d hd => by rw [Finset.mem_singleton.mp hd]; exact Nat.coprime_one_right N
  hpos := fun d hd => by rw [Finset.mem_singleton.mp hd]; exact Nat.one_pos

@[simp] theorem eval_one (m : ℕ) : (one N).eval m = 1 := by unfold eval one; rw [Finset.sum_singleton]; simp

@[simp] theorem main_one : (one N).main = 1 := by simp [main, one, totientInv_one]

@[simp] theorem l1_one : (one N).l1 = 1 := by simp [l1, one]

theorem maxLog_one : (one N).maxLog 0 := fun d hd => by simp [one] at hd; subst hd; simp

theorem primesIn_one : (one N).primesIn ∅ := fun d hd p hp hpd => by
  simp [one] at hd; subst hd; exact False.elim (hp.not_dvd_one hpd)

def zero (N : ℕ) : FinDivSieve N where
  supp := ∅
  wt := fun _ => 0
  hodd := fun _ h => False.elim (Finset.notMem_empty _ h)
  hcop := fun _ h => False.elim (Finset.notMem_empty _ h)
  hpos := fun _ h => False.elim (Finset.notMem_empty _ h)

@[simp] theorem eval_zero (m : ℕ) : (zero N).eval m = 0 := by simp [eval, zero]

@[simp] theorem main_zero : (zero N).main = 0 := by simp [main, zero]

@[simp] theorem l1_zero : (zero N).l1 = 0 := by simp [l1, zero]

theorem maxLog_zero (L : ℝ) : (zero N).maxLog L := fun _ h => False.elim (Finset.notMem_empty _ h)

theorem primesIn_zero (P : Finset ℕ) : (zero N).primesIn P := fun _ h => False.elim (Finset.notMem_empty _ h)

noncomputable def scale (c : ℝ) (S : FinDivSieve N) : FinDivSieve N where
  supp := S.supp
  wt := fun d => c * S.wt d
  hodd := S.hodd
  hcop := S.hcop
  hpos := S.hpos

theorem eval_scale (c : ℝ) (S : FinDivSieve N) (m : ℕ) : (S.scale c).eval m = c * S.eval m := by
  simp [eval, scale, Finset.mul_sum]

theorem main_scale (c : ℝ) (S : FinDivSieve N) : (S.scale c).main = c * S.main := by
  simp [main, scale, Finset.mul_sum, mul_assoc]

theorem l1_scale (c : ℝ) (S : FinDivSieve N) : (S.scale c).l1 = |c| * S.l1 := by
  simp [l1, scale, abs_mul, Finset.mul_sum]

theorem maxLog_scale (c : ℝ) {S : FinDivSieve N} {L : ℝ} (h : S.maxLog L) : (S.scale c).maxLog L := h

theorem primesIn_scale (c : ℝ) {S : FinDivSieve N} {P : Finset ℕ} (h : S.primesIn P) : (S.scale c).primesIn P := h

noncomputable def add (S₁ S₂ : FinDivSieve N) : FinDivSieve N where
  supp := S₁.supp ∪ S₂.supp
  wt := fun d => (if d ∈ S₁.supp then S₁.wt d else 0) + (if d ∈ S₂.supp then S₂.wt d else 0)
  hodd := fun d hd => by rcases Finset.mem_union.mp hd with h | h; exact S₁.hodd d h; exact S₂.hodd d h
  hcop := fun d hd => by rcases Finset.mem_union.mp hd with h | h; exact S₁.hcop d h; exact S₂.hcop d h
  hpos := fun d hd => by rcases Finset.mem_union.mp hd with h | h; exact S₁.hpos d h; exact S₂.hpos d h

theorem eval_add (S₁ S₂ : FinDivSieve N) (m : ℕ) : (S₁.add S₂).eval m = S₁.eval m + S₂.eval m := by
  unfold eval add; dsimp only
  simp_rw [add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_subset Finset.subset_union_left (fun d _ h => by simp [h])]
    exact Finset.sum_congr rfl fun d hd => by simp [hd]
  · rw [← Finset.sum_subset Finset.subset_union_right (fun d _ h => by simp [h])]
    exact Finset.sum_congr rfl fun d hd => by simp [hd]

theorem main_add (S₁ S₂ : FinDivSieve N) : (S₁.add S₂).main = S₁.main + S₂.main := by
  unfold main add; dsimp only
  simp_rw [add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_subset Finset.subset_union_left (fun d _ h => by simp [h])]
    exact Finset.sum_congr rfl fun d hd => by simp [hd]
  · rw [← Finset.sum_subset Finset.subset_union_right (fun d _ h => by simp [h])]
    exact Finset.sum_congr rfl fun d hd => by simp [hd]

noncomputable def mainNotDvd (S : FinDivSieve N) (q : ℕ) : ℝ :=
  ∑ d ∈ S.supp, S.wt d * (if q ∣ d then 0 else totientInv d)

theorem mainNotDvd_add (S₁ S₂ : FinDivSieve N) (q : ℕ) :
    (S₁.add S₂).mainNotDvd q = S₁.mainNotDvd q + S₂.mainNotDvd q := by
  unfold mainNotDvd add; dsimp only
  simp_rw [add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_subset Finset.subset_union_left (fun d _ h => by simp [h])]
    exact Finset.sum_congr rfl fun d hd => by simp [hd]
  · rw [← Finset.sum_subset Finset.subset_union_right (fun d _ h => by simp [h])]
    exact Finset.sum_congr rfl fun d hd => by simp [hd]

theorem mainNotDvd_eq_main_of_not_mem {S : FinDivSieve N} {P : Finset ℕ} {q : ℕ}
    (hP : S.primesIn P) (hq : q.Prime) (hqP : q ∉ P) :
    S.mainNotDvd q = S.main := by
  unfold mainNotDvd main
  refine Finset.sum_congr rfl fun d hd => ?_
  have hnd : ¬ q ∣ d := fun hqd => hqP (hP d hd q hq hqd)
  simp [hnd]

theorem l1_add_le (S₁ S₂ : FinDivSieve N) : (S₁.add S₂).l1 ≤ S₁.l1 + S₂.l1 := by
  unfold l1 add; dsimp only
  refine (Finset.sum_le_sum fun d _ => abs_add_le _ _).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_subset Finset.subset_union_left (fun d _ h => by simp [h])]
    exact le_of_eq (Finset.sum_congr rfl fun d hd => by simp [hd])
  · rw [← Finset.sum_subset Finset.subset_union_right (fun d _ h => by simp [h])]
    exact le_of_eq (Finset.sum_congr rfl fun d hd => by simp [hd])

theorem maxLog_add {S₁ S₂ : FinDivSieve N} {L₁ L₂ : ℝ} (h₁ : S₁.maxLog L₁) (h₂ : S₂.maxLog L₂) :
    (S₁.add S₂).maxLog (max L₁ L₂) := fun d hd => by
  rcases Finset.mem_union.mp hd with h | h
  · exact (h₁ d h).trans (le_max_left _ _)
  · exact (h₂ d h).trans (le_max_right _ _)

theorem primesIn_add {S₁ S₂ : FinDivSieve N} {P₁ P₂ : Finset ℕ}
    (h₁ : S₁.primesIn P₁) (h₂ : S₂.primesIn P₂) : (S₁.add S₂).primesIn (P₁ ∪ P₂) := fun d hd p hp hpd => by
  rcases Finset.mem_union.mp hd with h | h
  · exact Finset.mem_union_left _ (h₁ d h p hp hpd)
  · exact Finset.mem_union_right _ (h₂ d h p hp hpd)

noncomputable def sub (S₁ S₂ : FinDivSieve N) : FinDivSieve N :=
  S₁.add (S₂.scale (-1))

theorem eval_sub (S₁ S₂ : FinDivSieve N) (m : ℕ) : (S₁.sub S₂).eval m = S₁.eval m - S₂.eval m := by
  rw [sub, eval_add, eval_scale]; ring

theorem main_sub (S₁ S₂ : FinDivSieve N) : (S₁.sub S₂).main = S₁.main - S₂.main := by
  rw [sub, main_add, main_scale]; ring

theorem l1_sub_le (S₁ S₂ : FinDivSieve N) : (S₁.sub S₂).l1 ≤ S₁.l1 + S₂.l1 := by
  have h := l1_add_le S₁ (S₂.scale (-1))
  rw [l1_scale, abs_neg, abs_one, one_mul] at h; exact h

theorem maxLog_sub {S₁ S₂ : FinDivSieve N} {L₁ L₂ : ℝ} (h₁ : S₁.maxLog L₁) (h₂ : S₂.maxLog L₂) :
    (S₁.sub S₂).maxLog (max L₁ L₂) := maxLog_add h₁ (maxLog_scale _ h₂)

theorem primesIn_sub {S₁ S₂ : FinDivSieve N} {P₁ P₂ : Finset ℕ}
    (h₁ : S₁.primesIn P₁) (h₂ : S₂.primesIn P₂) : (S₁.sub S₂).primesIn (P₁ ∪ P₂) :=
  primesIn_add h₁ (primesIn_scale _ h₂)

noncomputable def mulDisjoint (S₁ S₂ : FinDivSieve N) : FinDivSieve N where
  supp := (S₁.supp ×ˢ S₂.supp).image (fun x => x.1 * x.2)
  wt := fun d => ∑ x ∈ (S₁.supp ×ˢ S₂.supp).filter (fun x => x.1 * x.2 = d), S₁.wt x.1 * S₂.wt x.2
  hodd := fun d hd => by
    rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
    rcases Finset.mem_product.mp hx with ⟨h1, h2⟩
    exact (S₁.hodd x.1 h1).mul (S₂.hodd x.2 h2)
  hcop := fun d hd => by
    rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
    rcases Finset.mem_product.mp hx with ⟨h1, h2⟩
    exact (S₁.hcop x.1 h1).mul_right (S₂.hcop x.2 h2)
  hpos := fun d hd => by
    rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
    rcases Finset.mem_product.mp hx with ⟨h1, h2⟩
    exact Nat.mul_pos (S₁.hpos x.1 h1) (S₂.hpos x.2 h2)

private lemma coprime_of_primesIn_disjoint {S₁ S₂ : FinDivSieve N} {P₁ P₂ : Finset ℕ}
    (hP₁ : S₁.primesIn P₁) (hP₂ : S₂.primesIn P₂) (hdisj : Disjoint P₁ P₂)
    {d₁ d₂ : ℕ} (h1 : d₁ ∈ S₁.supp) (h2 : d₂ ∈ S₂.supp) : Nat.Coprime d₁ d₂ := by
  by_contra hnc
  have hne1 : Nat.gcd d₁ d₂ ≠ 1 := hnc
  set p := (Nat.gcd d₁ d₂).minFac
  have hp : p.Prime := Nat.minFac_prime hne1
  have hp_gcd : p ∣ Nat.gcd d₁ d₂ := Nat.minFac_dvd _
  have hp1 : p ∈ P₁ := hP₁ d₁ h1 p hp (dvd_trans hp_gcd (Nat.gcd_dvd_left d₁ d₂))
  have hp2 : p ∈ P₂ := hP₂ d₂ h2 p hp (dvd_trans hp_gcd (Nat.gcd_dvd_right d₁ d₂))
  exact Finset.disjoint_left.mp hdisj hp1 hp2

theorem eval_mulDisjoint {S₁ S₂ : FinDivSieve N} {P₁ P₂ : Finset ℕ}
    (hP₁ : S₁.primesIn P₁) (hP₂ : S₂.primesIn P₂) (hdisj : Disjoint P₁ P₂) (m : ℕ) :
    (S₁.mulDisjoint S₂).eval m = S₁.eval m * S₂.eval m := by
  unfold eval mulDisjoint; dsimp only
  have h1 : ∀ d ∈ (S₁.supp ×ˢ S₂.supp).image (fun x => x.1 * x.2),
      (∑ x ∈ (S₁.supp ×ˢ S₂.supp).filter (fun x => x.1 * x.2 = d), S₁.wt x.1 * S₂.wt x.2) *
        (if d ∣ m then (1 : ℝ) else 0) =
      ∑ x ∈ (S₁.supp ×ˢ S₂.supp).filter (fun x => x.1 * x.2 = d),
        S₁.wt x.1 * S₂.wt x.2 * (if x.1 * x.2 ∣ m then (1 : ℝ) else 0) := fun d _ => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl h1,
    Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem _ hx)]
  rw [Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d₁ h1 => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₂ h2 => ?_
  have hcop := coprime_of_primesIn_disjoint hP₁ hP₂ hdisj h1 h2
  have hiff : d₁ * d₂ ∣ m ↔ d₁ ∣ m ∧ d₂ ∣ m :=
    ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
     fun ⟨ha, hb⟩ => hcop.mul_dvd_of_dvd_of_dvd ha hb⟩
  simp only [hiff]
  by_cases ha : d₁ ∣ m <;> by_cases hb : d₂ ∣ m <;> simp [ha, hb]

theorem main_mulDisjoint {S₁ S₂ : FinDivSieve N} {P₁ P₂ : Finset ℕ}
    (hP₁ : S₁.primesIn P₁) (hP₂ : S₂.primesIn P₂) (hdisj : Disjoint P₁ P₂) :
    (S₁.mulDisjoint S₂).main = S₁.main * S₂.main := by
  unfold main mulDisjoint; dsimp only
  have h1 : ∀ d ∈ (S₁.supp ×ˢ S₂.supp).image (fun x => x.1 * x.2),
      (∑ x ∈ (S₁.supp ×ˢ S₂.supp).filter (fun x => x.1 * x.2 = d), S₁.wt x.1 * S₂.wt x.2) * totientInv d =
      ∑ x ∈ (S₁.supp ×ˢ S₂.supp).filter (fun x => x.1 * x.2 = d),
        S₁.wt x.1 * S₂.wt x.2 * totientInv (x.1 * x.2) := fun d _ => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl h1,
    Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem _ hx),
    Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d₁ h1 => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₂ h2 => ?_
  rw [totientInv_mul (coprime_of_primesIn_disjoint hP₁ hP₂ hdisj h1 h2)]; ring

theorem mainNotDvd_mulDisjoint {S₁ S₂ : FinDivSieve N} {P₁ P₂ : Finset ℕ}
    (hP₁ : S₁.primesIn P₁) (hP₂ : S₂.primesIn P₂) (hdisj : Disjoint P₁ P₂)
    {q : ℕ} (hq : q.Prime) :
    (S₁.mulDisjoint S₂).mainNotDvd q = S₁.mainNotDvd q * S₂.mainNotDvd q := by
  unfold mainNotDvd mulDisjoint; dsimp only
  have h1 : ∀ d ∈ (S₁.supp ×ˢ S₂.supp).image (fun x => x.1 * x.2),
      (∑ x ∈ (S₁.supp ×ˢ S₂.supp).filter (fun x => x.1 * x.2 = d), S₁.wt x.1 * S₂.wt x.2) *
        (if q ∣ d then 0 else totientInv d) =
      ∑ x ∈ (S₁.supp ×ˢ S₂.supp).filter (fun x => x.1 * x.2 = d),
        S₁.wt x.1 * S₂.wt x.2 * (if q ∣ x.1 * x.2 then 0 else totientInv (x.1 * x.2)) := fun d _ => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl h1,
    Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem _ hx),
    Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d₁ h1 => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₂ h2 => ?_
  simp only [hq.dvd_mul]
  rw [totientInv_mul (coprime_of_primesIn_disjoint hP₁ hP₂ hdisj h1 h2)]
  by_cases hq1 : q ∣ d₁ <;> by_cases hq2 : q ∣ d₂ <;> simp [hq1, hq2]
  ring

theorem l1_mulDisjoint_le (S₁ S₂ : FinDivSieve N) :
    (S₁.mulDisjoint S₂).l1 ≤ S₁.l1 * S₂.l1 := by
  unfold l1 mulDisjoint; dsimp only
  have h1 : ∑ d ∈ (S₁.supp ×ˢ S₂.supp).image (fun x => x.1 * x.2),
      |∑ x ∈ (S₁.supp ×ˢ S₂.supp).filter (fun x => x.1 * x.2 = d), S₁.wt x.1 * S₂.wt x.2| ≤
      ∑ d ∈ (S₁.supp ×ˢ S₂.supp).image (fun x => x.1 * x.2),
        ∑ x ∈ (S₁.supp ×ˢ S₂.supp).filter (fun x => x.1 * x.2 = d), |S₁.wt x.1 * S₂.wt x.2| :=
    Finset.sum_le_sum fun d _ => Finset.abs_sum_le_sum_abs _ _
  refine h1.trans (le_of_eq ?_)
  rw [Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem _ hx),
    Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d₂ _ => abs_mul _ _

theorem maxLog_mulDisjoint {S₁ S₂ : FinDivSieve N} {L₁ L₂ : ℝ}
    (h₁ : S₁.maxLog L₁) (h₂ : S₂.maxLog L₂) : (S₁.mulDisjoint S₂).maxLog (L₁ + L₂) := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
  rcases Finset.mem_product.mp hx with ⟨h1, h2⟩
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (S₁.hpos x.1 h1).ne')
    (Nat.cast_ne_zero.mpr (S₂.hpos x.2 h2).ne')]
  exact add_le_add (h₁ x.1 h1) (h₂ x.2 h2)

theorem primesIn_mulDisjoint {S₁ S₂ : FinDivSieve N} {P₁ P₂ : Finset ℕ}
    (h₁ : S₁.primesIn P₁) (h₂ : S₂.primesIn P₂) : (S₁.mulDisjoint S₂).primesIn (P₁ ∪ P₂) := by
  intro d hd p hp hpd
  rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
  rcases Finset.mem_product.mp hx with ⟨h1, h2⟩
  rcases hp.dvd_mul.mp hpd with h | h
  · exact Finset.mem_union_left _ (h₁ x.1 h1 p hp h)
  · exact Finset.mem_union_right _ (h₂ x.2 h2 p hp h)

theorem sqfreeSupp_one : (one N).sqfreeSupp := fun d hd => by
  simp [one] at hd; subst hd; exact squarefree_one

theorem wtAbsLeOne_one : (one N).wtAbsLeOne := fun d hd => by
  simp [one] at hd; subst hd; simp [one]

theorem sqfreeSupp_zero : (zero N).sqfreeSupp := fun _ h => False.elim (Finset.notMem_empty _ h)

theorem wtAbsLeOne_zero : (zero N).wtAbsLeOne := fun _ h => False.elim (Finset.notMem_empty _ h)

theorem sqfreeSupp_add {S₁ S₂ : FinDivSieve N} (h₁ : S₁.sqfreeSupp) (h₂ : S₂.sqfreeSupp) :
    (S₁.add S₂).sqfreeSupp := fun d hd => by
  rcases Finset.mem_union.mp hd with h | h; exact h₁ d h; exact h₂ d h

theorem wtAbsLeOne_add_of_disjoint {S₁ S₂ : FinDivSieve N} (hdisj : Disjoint S₁.supp S₂.supp)
    (h₁ : S₁.wtAbsLeOne) (h₂ : S₂.wtAbsLeOne) : (S₁.add S₂).wtAbsLeOne := fun d hd => by
  unfold add; dsimp only
  rcases Finset.mem_union.mp hd with h | h
  · have hnot : d ∉ S₂.supp := Finset.disjoint_left.mp hdisj h
    simp [h, hnot, h₁ d h]
  · have hnot : d ∉ S₁.supp := Finset.disjoint_right.mp hdisj h
    simp [h, hnot, h₂ d h]

theorem sqfreeSupp_mulDisjoint {S₁ S₂ : FinDivSieve N} {P₁ P₂ : Finset ℕ}
    (hP₁ : S₁.primesIn P₁) (hP₂ : S₂.primesIn P₂) (hdisj : Disjoint P₁ P₂)
    (h₁ : S₁.sqfreeSupp) (h₂ : S₂.sqfreeSupp) : (S₁.mulDisjoint S₂).sqfreeSupp := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
  rcases Finset.mem_product.mp hx with ⟨h1, h2⟩
  exact (Nat.squarefree_mul (coprime_of_primesIn_disjoint hP₁ hP₂ hdisj h1 h2)).mpr ⟨h₁ x.1 h1, h₂ x.2 h2⟩

theorem wtAbsLeOne_mulDisjoint {S₁ S₂ : FinDivSieve N} {P₁ P₂ : Finset ℕ}
    (hP₁ : S₁.primesIn P₁) (hP₂ : S₂.primesIn P₂) (hdisj : Disjoint P₁ P₂)
    (h₁ : S₁.wtAbsLeOne) (h₂ : S₂.wtAbsLeOne) : (S₁.mulDisjoint S₂).wtAbsLeOne := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
  rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
  unfold mulDisjoint; dsimp only
  have hfilt : (S₁.supp ×ˢ S₂.supp).filter (fun y => y.1 * y.2 = x.1 * x.2) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hy1, hy2⟩, heq⟩
      have hcop1 : Nat.Coprime x.1 y.2 := coprime_of_primesIn_disjoint hP₁ hP₂ hdisj hx1 hy2
      have hcop2 : Nat.Coprime y.1 x.2 := coprime_of_primesIn_disjoint hP₁ hP₂ hdisj hy1 hx2
      have hd1 : x.1 ∣ y.1 := hcop1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right x.1 x.2)
      have hd2 : y.1 ∣ x.1 := hcop2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right y.1 y.2)
      have h1eq : y.1 = x.1 := Nat.dvd_antisymm hd2 hd1
      have h2eq : y.2 = x.2 := Nat.eq_of_mul_eq_mul_left (S₁.hpos x.1 hx1) (h1eq ▸ heq)
      exact Prod.ext h1eq h2eq
    · rintro rfl; exact ⟨⟨hx1, hx2⟩, rfl⟩
  rw [hfilt, Finset.sum_singleton, abs_mul]
  nlinarith [h₁ x.1 hx1, h₂ x.2 hx2, abs_nonneg (S₁.wt x.1), abs_nonneg (S₂.wt x.2)]

private lemma prod_primes_odd {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime ∧ 3 ≤ p) : Odd (∏ p ∈ T, p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have haP := hT a (Finset.mem_insert_self a s)
    exact (haP.1.odd_of_ne_two (by omega)).mul (ih fun q hq => hT q (Finset.mem_insert_of_mem hq))

noncomputable def ofPrimeProd (N : ℕ) (T : Finset ℕ) (c : ℝ)
    (hT : ∀ p ∈ T, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N) : FinDivSieve N where
  supp := {∏ p ∈ T, p}
  wt := fun _ => c
  hodd := fun d hd => by
    rw [Finset.mem_singleton.mp hd]
    exact prod_primes_odd fun p hp => ⟨(hT p hp).1, (hT p hp).2.1⟩
  hcop := fun d hd => by
    rw [Finset.mem_singleton.mp hd]
    refine Nat.Coprime.prod_right fun p hp => ?_
    exact ((hT p hp).1.coprime_iff_not_dvd.mpr (hT p hp).2.2).symm
  hpos := fun d hd => by
    rw [Finset.mem_singleton.mp hd]
    exact Finset.prod_pos fun p hp => (hT p hp).1.pos

private lemma prime_dvd_prod_mem' {T : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ ∏ q ∈ T, q) : ∃ q ∈ T, p ∣ q := by
  induction T using Finset.induction_on with
  | empty => simp at hdvd; exact False.elim (hp.ne_one hdvd)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨q, hq, hpq⟩; exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩

private lemma prod_primes_dvd_iff' {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) {m : ℕ} :
    (∏ p ∈ T, p) ∣ m ↔ ∀ p ∈ T, p ∣ m := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have haP := hT a (Finset.mem_insert_self a s)
    have hsP : ∀ q ∈ s, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime a (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes haP (hsP q hq)).mpr (fun heq => ha (heq ▸ hq))
    have hiff : a * (∏ q ∈ s, q) ∣ m ↔ a ∣ m ∧ (∏ q ∈ s, q) ∣ m :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
       fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
    rw [hiff, ih hsP]
    exact ⟨fun ⟨h1, h2⟩ q hq => by rcases Finset.mem_insert.mp hq with rfl | hqs; exact h1; exact h2 q hqs,
      fun h => ⟨h a (Finset.mem_insert_self a s), fun q hq => h q (Finset.mem_insert_of_mem hq)⟩⟩

theorem totientInv_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    totientInv (∏ p ∈ T, p) = ∏ p ∈ T, totientInv p := by
  induction T using Finset.induction_on with
  | empty => simpa using totientInv_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have haP := hT a (Finset.mem_insert_self a s)
    have hsP : ∀ q ∈ s, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime a (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes haP (hsP q hq)).mpr (fun heq => ha (heq ▸ hq))
    rw [totientInv_mul hcop, ih hsP]

noncomputable def ofBonferroni (N : ℕ) (P : Finset ℕ) (M : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N) : FinDivSieve N where
  supp := (P.powerset.filter (fun T => T.card ≤ M)).image (fun T => ∏ p ∈ T, p)
  wt := fun d => ∑ T ∈ (P.powerset.filter (fun T => T.card ≤ M)).filter (fun T => ∏ p ∈ T, p = d),
    (-1 : ℝ) ^ T.card
  hodd := fun d hd => by
    rcases Finset.mem_image.mp hd with ⟨T, hT, rfl⟩
    have hTP := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    exact prod_primes_odd fun p hp => ⟨(hP p (hTP hp)).1, (hP p (hTP hp)).2.1⟩
  hcop := fun d hd => by
    rcases Finset.mem_image.mp hd with ⟨T, hT, rfl⟩
    have hTP := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    refine Nat.Coprime.prod_right fun p hp => ?_
    exact ((hP p (hTP hp)).1.coprime_iff_not_dvd.mpr (hP p (hTP hp)).2.2).symm
  hpos := fun d hd => by
    rcases Finset.mem_image.mp hd with ⟨T, hT, rfl⟩
    have hTP := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    exact Finset.prod_pos fun p hp => (hP p (hTP hp)).1.pos

theorem ofBonferroni_primesIn (N : ℕ) (P : Finset ℕ) (M : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N) :
    (ofBonferroni N P M hP).primesIn P := by
  intro d hd p hp hpd
  rcases Finset.mem_image.mp hd with ⟨T, hT, rfl⟩
  have hTP := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  rcases prime_dvd_prod_mem' hp hpd with ⟨q, hq, hpq⟩
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hP q (hTP hq)).1).mp hpq
  exact heq ▸ hTP hq

theorem ofBonferroni_maxLog (N : ℕ) (P : Finset ℕ) (M : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N) {hi : ℝ} (hhi0 : 0 ≤ hi)
    (hlog : ∀ p ∈ P, Real.log (p : ℝ) ≤ hi) :
    (ofBonferroni N P M hP).maxLog ((M : ℝ) * hi) := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨T, hT, rfl⟩
  have hTP := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  have hTcard : T.card ≤ M := (Finset.mem_filter.mp hT).2
  rw [Nat.cast_prod, Real.log_prod fun p hp => Nat.cast_ne_zero.mpr (hP p (hTP hp)).1.ne_zero]
  calc ∑ p ∈ T, Real.log (p : ℝ)
      ≤ ∑ _p ∈ T, hi := Finset.sum_le_sum fun p hp => hlog p (hTP hp)
    _ = (T.card : ℝ) * hi := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) * hi := mul_le_mul_of_nonneg_right (by exact_mod_cast hTcard) hhi0

theorem ofBonferroni_maxLog_sum (N : ℕ) (P : Finset ℕ) (M : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N) :
    (ofBonferroni N P M hP).maxLog (∑ p ∈ P, Real.log (p : ℝ)) := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨T, hT, rfl⟩
  have hTP := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  rw [Nat.cast_prod, Real.log_prod fun p hp => Nat.cast_ne_zero.mpr (hP p (hTP hp)).1.ne_zero]
  exact Finset.sum_le_sum_of_subset_of_nonneg hTP fun p hp _ =>
    Real.log_nonneg (by exact_mod_cast (hP p hp).1.one_lt.le)

private lemma sum_powerset_le_eq_range {α : Type*} [DecidableEq α] (P : Finset α) (M : ℕ)
    (f : Finset α → ℝ) :
    ∑ T ∈ P.powerset.filter (fun T => T.card ≤ M), f T =
      ∑ r ∈ Finset.range (M + 1), ∑ T ∈ P.powersetCard r, f T := by
  have h1 := (Finset.sum_fiberwise_of_maps_to (s := P.powerset.filter (fun T => T.card ≤ M))
    (t := Finset.range (M + 1)) (g := Finset.card) (f := f)
    (fun T hT => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hT).2))).symm
  rw [h1]
  refine Finset.sum_congr rfl fun r hr => Finset.sum_congr ?_ fun _ _ => rfl
  ext T
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard, Finset.mem_range] at hr ⊢
  exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, by omega⟩, h2⟩⟩

theorem ofBonferroni_eval (N : ℕ) (P : Finset ℕ) (M : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N) (m : ℕ) :
    (ofBonferroni N P M hP).eval m =
      ∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * (Nat.choose (P.filter (· ∣ m)).card r : ℝ) := by
  unfold eval ofBonferroni; dsimp only
  set F := P.powerset.filter (fun T => T.card ≤ M)
  have h1 : ∀ d ∈ F.image (fun T => ∏ p ∈ T, p),
      (∑ T ∈ F.filter (fun T => ∏ p ∈ T, p = d), (-1 : ℝ) ^ T.card) * (if d ∣ m then (1 : ℝ) else 0) =
      ∑ T ∈ F.filter (fun T => ∏ p ∈ T, p = d), (-1 : ℝ) ^ T.card * (if (∏ p ∈ T, p) ∣ m then (1 : ℝ) else 0) :=
    fun d _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2]
  rw [Finset.sum_congr rfl h1,
    Finset.sum_fiberwise_of_maps_to (fun T hT => Finset.mem_image_of_mem _ hT),
    sum_powerset_le_eq_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h2 : ∑ T ∈ P.powersetCard r, (-1 : ℝ) ^ T.card * (if (∏ p ∈ T, p) ∣ m then (1 : ℝ) else 0) =
      (-1 : ℝ) ^ r * ∑ T ∈ P.powersetCard r, if T ⊆ P.filter (· ∣ m) then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rcases Finset.mem_powersetCard.mp hT with ⟨hTP, hTc⟩
    rw [hTc]
    have hiff : (∏ p ∈ T, p) ∣ m ↔ T ⊆ P.filter (· ∣ m) :=
      (prod_primes_dvd_iff' fun p hp => (hP p (hTP hp)).1).trans
        ⟨fun h p hp => Finset.mem_filter.mpr ⟨hTP hp, h p hp⟩,
         fun h p hp => (Finset.mem_filter.mp (h hp)).2⟩
    simp only [hiff]
  rw [h2, ← Finset.sum_filter]
  have hfilt : (P.powersetCard r).filter (fun T => T ⊆ P.filter (· ∣ m)) = (P.filter (· ∣ m)).powersetCard r := by
    ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩, fun ⟨hs, hc⟩ => ⟨⟨hs.trans (Finset.filter_subset _ P), hc⟩, hs⟩⟩
  rw [hfilt, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one]

theorem ofBonferroni_eval_even (N : ℕ) (P : Finset ℕ) (M : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N) (hM : Even M) (m : ℕ) :
    (if ∀ p ∈ P, ¬ p ∣ m then (1 : ℝ) else 0) ≤ (ofBonferroni N P M hP).eval m := by
  rw [ofBonferroni_eval]
  by_cases hS : P.filter (· ∣ m) = ∅
  · have hno : ∀ p ∈ P, ¬ p ∣ m := fun p hp hd => by
      have : p ∈ P.filter (· ∣ m) := Finset.mem_filter.mpr ⟨hp, hd⟩
      rw [hS] at this; exact Finset.notMem_empty p this
    have hite : (if ∀ p ∈ P, ¬ p ∣ m then (1 : ℝ) else 0) = 1 := by split_ifs; rfl
    rw [hite, hS, Finset.card_empty, Finset.sum_range_succ']
    have hz : ∑ r ∈ Finset.range M, (-1 : ℝ) ^ (r + 1) * (Nat.choose 0 (r + 1) : ℝ) = 0 :=
      Finset.sum_eq_zero fun r _ => by simp
    rw [hz, zero_add]; simp
  · have hnot : ¬ (∀ p ∈ P, ¬ p ∣ m) := by
      rcases Finset.nonempty_iff_ne_empty.mpr hS with ⟨p, hp⟩
      exact fun h => h p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
    simp only [hnot, ↓reduceIte]
    have ht : 1 ≤ (P.filter (· ∣ m)).card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    rw [alt_choose_sum_eq M ht, Even.neg_one_pow hM, one_mul]
    exact Nat.cast_nonneg _

theorem ofBonferroni_eval_odd (N : ℕ) (P : Finset ℕ) (M : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N) (hM : Odd M) (m : ℕ) :
    (ofBonferroni N P M hP).eval m ≤ (if ∀ p ∈ P, ¬ p ∣ m then (1 : ℝ) else 0) := by
  rw [ofBonferroni_eval]
  by_cases hS : P.filter (· ∣ m) = ∅
  · have hno : ∀ p ∈ P, ¬ p ∣ m := fun p hp hd => by
      have : p ∈ P.filter (· ∣ m) := Finset.mem_filter.mpr ⟨hp, hd⟩
      rw [hS] at this; exact Finset.notMem_empty p this
    have hite : (if ∀ p ∈ P, ¬ p ∣ m then (1 : ℝ) else 0) = 1 := by split_ifs; rfl
    rw [hite, hS, Finset.card_empty, Finset.sum_range_succ']
    have hz : ∑ r ∈ Finset.range M, (-1 : ℝ) ^ (r + 1) * (Nat.choose 0 (r + 1) : ℝ) = 0 :=
      Finset.sum_eq_zero fun r _ => by simp
    rw [hz, zero_add]; simp
  · have hnot : ¬ (∀ p ∈ P, ¬ p ∣ m) := by
      rcases Finset.nonempty_iff_ne_empty.mpr hS with ⟨p, hp⟩
      exact fun h => h p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
    simp only [hnot, ↓reduceIte]
    have ht : 1 ≤ (P.filter (· ∣ m)).card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    rw [alt_choose_sum_eq M ht, Odd.neg_one_pow hM]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose ((P.filter (· ∣ m)).card - 1) M)]

theorem ofBonferroni_eval_full (N : ℕ) (P : Finset ℕ) (M : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N) (hM : P.card ≤ M) (m : ℕ) :
    (ofBonferroni N P M hP).eval m = (if ∀ p ∈ P, ¬ p ∣ m then (1 : ℝ) else 0) := by
  rw [ofBonferroni_eval]
  by_cases hS : P.filter (· ∣ m) = ∅
  · have hno : ∀ p ∈ P, ¬ p ∣ m := fun p hp hd => by
      have : p ∈ P.filter (· ∣ m) := Finset.mem_filter.mpr ⟨hp, hd⟩
      rw [hS] at this; exact Finset.notMem_empty p this
    have hite : (if ∀ p ∈ P, ¬ p ∣ m then (1 : ℝ) else 0) = 1 := by split_ifs; rfl
    rw [hite, hS, Finset.card_empty, Finset.sum_range_succ']
    have hz : ∑ r ∈ Finset.range M, (-1 : ℝ) ^ (r + 1) * (Nat.choose 0 (r + 1) : ℝ) = 0 :=
      Finset.sum_eq_zero fun r _ => by simp
    rw [hz, zero_add]; simp
  · have hnot : ¬ (∀ p ∈ P, ¬ p ∣ m) := by
      rcases Finset.nonempty_iff_ne_empty.mpr hS with ⟨p, hp⟩
      exact fun h => h p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
    simp only [hnot, ↓reduceIte]
    have ht : 1 ≤ (P.filter (· ∣ m)).card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    have hle : (P.filter (· ∣ m)).card ≤ P.card := Finset.card_le_card (Finset.filter_subset _ P)
    rw [alt_choose_sum_eq M ht, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem ofBonferroni_main (N : ℕ) (P : Finset ℕ) (M : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N) :
    (ofBonferroni N P M hP).main =
      ∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * coarseElemSymm r totientInv P := by
  unfold main ofBonferroni; dsimp only
  set F := P.powerset.filter (fun T => T.card ≤ M)
  have h1 : ∀ d ∈ F.image (fun T => ∏ p ∈ T, p),
      (∑ T ∈ F.filter (fun T => ∏ p ∈ T, p = d), (-1 : ℝ) ^ T.card) * totientInv d =
      ∑ T ∈ F.filter (fun T => ∏ p ∈ T, p = d), (-1 : ℝ) ^ T.card * totientInv (∏ p ∈ T, p) :=
    fun d _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2]
  rw [Finset.sum_congr rfl h1,
    Finset.sum_fiberwise_of_maps_to (fun T hT => Finset.mem_image_of_mem _ hT),
    sum_powerset_le_eq_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold coarseElemSymm; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rcases Finset.mem_powersetCard.mp hT with ⟨hTP, hTc⟩
  rw [hTc, totientInv_prod_primes fun p hp => (hP p (hTP hp)).1]

theorem ofBonferroni_l1_le (N : ℕ) (P : Finset ℕ) (M : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N) :
    (ofBonferroni N P M hP).l1 ≤ ∑ r ∈ Finset.range (M + 1), (Nat.choose P.card r : ℝ) := by
  unfold l1 ofBonferroni; dsimp only
  set F := P.powerset.filter (fun T => T.card ≤ M)
  refine (Finset.sum_le_sum fun d _ => Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  rw [Finset.sum_fiberwise_of_maps_to (fun T hT => Finset.mem_image_of_mem _ hT),
    sum_powerset_le_eq_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [abs_pow, abs_neg, abs_one, one_pow, Finset.sum_const, Finset.card_powersetCard,
    nsmul_eq_mul, mul_one]

theorem ofBonferroni_sub_succ_l1_le (N : ℕ) (P : Finset ℕ) (M : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N) :
    ((ofBonferroni N P (M + 1) hP).sub (ofBonferroni N P M hP)).l1 ≤
      (Nat.choose P.card (M + 1) : ℝ) := by

  set S1 := ofBonferroni N P (M + 1) hP
  set S0 := ofBonferroni N P M hP
  set F1 := P.powerset.filter (fun T => T.card ≤ M + 1)
  set F0 := P.powerset.filter (fun T => T.card ≤ M)
  have hFsub : F0 ⊆ F1 := fun T hT => by
    simp only [F0, F1, Finset.mem_filter] at hT ⊢; exact ⟨hT.1, by omega⟩
  have hSsub : S0.supp ⊆ S1.supp := Finset.image_subset_image hFsub
  have hunion : S1.supp ∪ S0.supp = S1.supp := Finset.union_eq_left.mpr hSsub
  have hdiff_wt : ∀ d ∈ S1.supp,
      (S1.sub S0).wt d =
        ∑ T ∈ (P.powersetCard (M + 1)).filter (fun T => ∏ p ∈ T, p = d), (-1 : ℝ) ^ (M + 1) := by
    intro d hd
    have hsplit_F : F1.filter (fun T => ∏ p ∈ T, p = d) =
        F0.filter (fun T => ∏ p ∈ T, p = d) ∪ (P.powersetCard (M + 1)).filter (fun T => ∏ p ∈ T, p = d) := by
      ext T; simp only [F1, F0, Finset.mem_union, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hTP, hle⟩, hpr⟩
        by_cases hM : T.card ≤ M
        · exact Or.inl ⟨⟨hTP, hM⟩, hpr⟩
        · exact Or.inr ⟨⟨hTP, by omega⟩, hpr⟩
      · rintro (⟨⟨hTP, hM⟩, hpr⟩ | ⟨⟨hTP, hEq⟩, hpr⟩)
        · exact ⟨⟨hTP, by omega⟩, hpr⟩
        · exact ⟨⟨hTP, by omega⟩, hpr⟩
    have hdisj_F : Disjoint (F0.filter (fun T => ∏ p ∈ T, p = d))
        ((P.powersetCard (M + 1)).filter (fun T => ∏ p ∈ T, p = d)) := by
      rw [Finset.disjoint_left]; intro T h1 h2
      simp only [F0, Finset.mem_filter, Finset.mem_powersetCard] at h1 h2; omega
    have hwt0 : (if d ∈ S0.supp then S0.wt d else 0) =
        ∑ T ∈ F0.filter (fun T => ∏ p ∈ T, p = d), (-1 : ℝ) ^ T.card := by
      by_cases h0 : d ∈ S0.supp
      · simp only [h0, ↓reduceIte]; rfl
      · simp only [h0, ↓reduceIte]
        symm; refine Finset.sum_eq_zero fun T hT => False.elim ?_
        apply h0
        exact Finset.mem_image.mpr ⟨T, (Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2⟩
    unfold sub add scale; dsimp only
    simp only [hd, ↓reduceIte]
    rw [show (if d ∈ S0.supp then (-1 : ℝ) * S0.wt d else 0) = -(if d ∈ S0.supp then S0.wt d else 0) by
      split_ifs <;> ring, hwt0]
    change (∑ T ∈ F1.filter (fun T => ∏ p ∈ T, p = d), (-1 : ℝ) ^ T.card) +
        -(∑ T ∈ F0.filter (fun T => ∏ p ∈ T, p = d), (-1 : ℝ) ^ T.card) = _
    have hcancel : ∀ a b : ℝ, (a + b) + -a = b := fun _ _ => by ring
    rw [hsplit_F, Finset.sum_union hdisj_F, hcancel]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2]
  unfold l1
  change ∑ d ∈ S1.supp ∪ S0.supp, |(S1.sub S0).wt d| ≤ _
  rw [hunion]
  have h1 : ∑ d ∈ S1.supp, |(S1.sub S0).wt d| ≤
      ∑ d ∈ S1.supp, ∑ T ∈ (P.powersetCard (M + 1)).filter (fun T => ∏ p ∈ T, p = d), |(-1 : ℝ) ^ (M + 1)| :=
    Finset.sum_le_sum fun d hd => by rw [hdiff_wt d hd]; exact Finset.abs_sum_le_sum_abs _ _
  refine h1.trans (le_of_eq ?_)
  have hmaps : ∀ T ∈ P.powersetCard (M + 1), (∏ p ∈ T, p) ∈ S1.supp := fun T hT => by
    rcases Finset.mem_powersetCard.mp hT with ⟨hTP, hTc⟩
    exact Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTP, by omega⟩, rfl⟩
  rw [Finset.sum_fiberwise_of_maps_to hmaps]
  simp only [abs_pow, abs_neg, abs_one, one_pow, Finset.sum_const, Finset.card_powersetCard,
    nsmul_eq_mul, mul_one]

private lemma prod_primes_squarefree {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    Squarefree (∏ p ∈ T, p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have haP := hT a (Finset.mem_insert_self a s)
    have hsP : ∀ q ∈ s, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime a (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes haP (hsP q hq)).mpr (fun heq => ha (heq ▸ hq))
    exact (Nat.squarefree_mul hcop).mpr ⟨haP.squarefree, ih hsP⟩

theorem prod_primes_inj {T₁ T₂ : Finset ℕ}
    (h₁ : ∀ p ∈ T₁, p.Prime) (h₂ : ∀ p ∈ T₂, p.Prime)
    (heq : ∏ p ∈ T₁, p = ∏ p ∈ T₂, p) : T₁ = T₂ := by
  ext p
  constructor
  · intro hp
    have hdvd : p ∣ ∏ q ∈ T₂, q := heq ▸ Finset.dvd_prod_of_mem _ hp
    rcases prime_dvd_prod_mem' (h₁ p hp) hdvd with ⟨q, hq, hpq⟩
    exact ((Nat.prime_dvd_prime_iff_eq (h₁ p hp) (h₂ q hq)).mp hpq) ▸ hq
  · intro hp
    have hdvd : p ∣ ∏ q ∈ T₁, q := heq.symm ▸ Finset.dvd_prod_of_mem _ hp
    rcases prime_dvd_prod_mem' (h₂ p hp) hdvd with ⟨q, hq, hpq⟩
    exact ((Nat.prime_dvd_prime_iff_eq (h₂ p hp) (h₁ q hq)).mp hpq) ▸ hq

theorem ofBonferroni_sqfreeSupp (N : ℕ) (P : Finset ℕ) (M : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N) :
    (ofBonferroni N P M hP).sqfreeSupp := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨T, hT, rfl⟩
  have hTP := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  exact prod_primes_squarefree fun p hp => (hP p (hTP hp)).1

theorem ofBonferroni_wtAbsLeOne (N : ℕ) (P : Finset ℕ) (M : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N) :
    (ofBonferroni N P M hP).wtAbsLeOne := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨T, hT, rfl⟩
  have hTP := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  unfold ofBonferroni; dsimp only
  have hfilt : (P.powerset.filter (fun U => U.card ≤ M)).filter (fun U => ∏ p ∈ U, p = ∏ p ∈ T, p) = {T} := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hU, heq⟩
      have hUP := Finset.mem_powerset.mp hU.1
      exact prod_primes_inj (fun p hp => (hP p (hUP hp)).1) (fun p hp => (hP p (hTP hp)).1) heq
    · rintro rfl; exact ⟨Finset.mem_filter.mp hT, rfl⟩
  rw [hfilt, Finset.sum_singleton, abs_pow, abs_neg, abs_one, one_pow]

noncomputable def sumList : List (FinDivSieve N) → FinDivSieve N
  | [] => zero N
  | S :: rest => S.add (sumList rest)

lemma mem_foldr_union_iff {bs : List CoarseBinSpec} {p : ℕ} :
    p ∈ bs.foldr (fun b acc => b.1 ∪ acc) ∅ ↔ ∃ b ∈ bs, p ∈ b.1 := by
  induction bs with
  | nil => simp
  | cons hd tl ih => simp [ih]

lemma validBinSpecs_prime_hs {bs : List CoarseBinSpec} (hv : ValidBinSpecs bs)
    {b : CoarseBinSpec} (hb : b ∈ bs) {p : ℕ} (hp : p ∈ b.1) : p.Prime := by
  induction bs with
  | nil => simp at hb
  | cons hd tl ih =>
    rcases hd with ⟨Q, c, m⟩; rcases hv with ⟨hQ, _, _, _, htl⟩
    rcases List.mem_cons.mp hb with rfl | hm
    · exact hQ p hp
    · exact ih htl hm

private lemma list_sum_map_toList {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

theorem eval_sumList (L : List (FinDivSieve N)) (m : ℕ) :
    (sumList L).eval m = (L.map (fun S => S.eval m)).sum := by
  induction L with
  | nil => simp [sumList]
  | cons S rest ih => simp [sumList, eval_add, ih]

theorem main_sumList (L : List (FinDivSieve N)) :
    (sumList L).main = (L.map (fun S => S.main)).sum := by
  induction L with
  | nil => simp [sumList]
  | cons S rest ih => simp [sumList, main_add, ih]

theorem mainNotDvd_sumList (L : List (FinDivSieve N)) (q : ℕ) :
    (sumList L).mainNotDvd q = (L.map (fun S => S.mainNotDvd q)).sum := by
  induction L with
  | nil => simp [sumList, mainNotDvd, zero]
  | cons S rest ih => simp [sumList, mainNotDvd_add, ih]

theorem l1_sumList_le (L : List (FinDivSieve N)) :
    (sumList L).l1 ≤ (L.map (fun S => S.l1)).sum := by
  induction L with
  | nil => simp [sumList]
  | cons S rest ih =>
    simp only [sumList, List.map_cons, List.sum_cons]
    exact (l1_add_le _ _).trans (add_le_add le_rfl ih)

theorem primesIn_sumList {L : List (FinDivSieve N)} {P : Finset ℕ}
    (h : ∀ S ∈ L, S.primesIn P) : (sumList L).primesIn P := by
  induction L with
  | nil => exact primesIn_zero P
  | cons S rest ih =>
    have h1 := primesIn_add (h S (by simp)) (ih fun T hT => h T (List.mem_cons_of_mem _ hT))
    exact primesIn_mono h1 (by simp)

theorem maxLog_sumList {L : List (FinDivSieve N)} {B : ℝ}
    (h : ∀ S ∈ L, S.maxLog B) : (sumList L).maxLog B := by
  induction L with
  | nil => exact maxLog_zero B
  | cons S rest ih =>
    simpa [sumList] using maxLog_add (h S (by simp)) (ih fun T hT => h T (List.mem_cons_of_mem _ hT))

theorem sqfreeSupp_sumList {L : List (FinDivSieve N)}
    (h : ∀ S ∈ L, S.sqfreeSupp) : (sumList L).sqfreeSupp := by
  induction L with
  | nil => exact sqfreeSupp_zero
  | cons S rest ih =>
    exact sqfreeSupp_add (h S (by simp)) (ih fun T hT => h T (List.mem_cons_of_mem _ hT))

theorem mem_supp_sumList {L : List (FinDivSieve N)} {d : ℕ} :
    d ∈ (sumList L).supp → ∃ S ∈ L, d ∈ S.supp := by
  induction L with
  | nil => intro h; exact False.elim (Finset.notMem_empty _ h)
  | cons S rest ih =>
    intro h
    rcases Finset.mem_union.mp h with h1 | h2
    · exact ⟨S, by simp, h1⟩
    · rcases ih h2 with ⟨T, hT, hdT⟩; exact ⟨T, List.mem_cons_of_mem _ hT, hdT⟩

theorem wtAbsLeOne_sumList {L : List (FinDivSieve N)}
    (hdisj : L.Pairwise (fun S₁ S₂ => Disjoint S₁.supp S₂.supp))
    (h : ∀ S ∈ L, S.wtAbsLeOne) : (sumList L).wtAbsLeOne := by
  induction L with
  | nil => exact wtAbsLeOne_zero
  | cons S rest ih =>
    rw [List.pairwise_cons] at hdisj
    refine wtAbsLeOne_add_of_disjoint ?_ (h S (by simp)) (ih hdisj.2 fun T hT => h T (List.mem_cons_of_mem _ hT))
    rw [Finset.disjoint_left]
    intro d hdS hdR
    rcases mem_supp_sumList hdR with ⟨T, hT, hdT⟩
    exact Finset.disjoint_left.mp (hdisj.1 T hT) hdS hdT

noncomputable def ofBinRosser (N : ℕ) (bins : List CoarseBinSpec)
    (hvalid : ValidBinSpecs bins)
    (hodd_cop : ∀ b ∈ bins, ∀ p ∈ b.1, 3 ≤ p ∧ ¬ p ∣ N)
    (side : Bool) (cap : ℕ) :
    { S : FinDivSieve N //
      (∀ m, S.eval m = binRosserWeight side cap bins m) ∧
      S.main = binRosserDivisorSum totientInv side cap bins ∧
      S.l1 ≤ (binRosserSupportCount side cap bins : ℝ) ∧
      S.primesIn (bins.foldr (fun b acc => b.1 ∪ acc) ∅) ∧
      S.sqfreeSupp ∧
      S.wtAbsLeOne ∧
      (∀ step : ℕ, (side = false ∨ ∀ b ∈ bins, b.2.1 ≤ cap) →
        (∀ b ∈ bins, ∀ p ∈ b.1, Real.log (p : ℝ) ≤ ((b.2.1 * step : ℕ) : ℝ)) →
        S.maxLog ((cap * step : ℕ) : ℝ)) ∧
      (∀ q : ℕ, q.Prime →
        S.mainNotDvd q = binRosserDivisorSum totientInv side cap (bins.map fun b => (b.1.erase q, b.2))) } := by
  induction bins generalizing side cap with
  | nil =>
    refine ⟨one N, fun _ => by simp [binRosserWeight, binRosserDivisorSum],
      by simp [binRosserDivisorSum, totientInv_one], by simp [binRosserSupportCount],
      primesIn_one, sqfreeSupp_one, wtAbsLeOne_one,
      fun _ _ _ => maxLog_mono maxLog_one (Nat.cast_nonneg _),
      fun q hq => by simp [mainNotDvd, one, hq.not_dvd_one, binRosserDivisorSum, totientInv_one]⟩
  | cons head rest ih =>
    rcases head with ⟨P, cost, ma0⟩
    rcases hvalid with ⟨hP_prime, hcost_pos, hma0_even, hrest_lt, hrest_valid⟩
    have hP_info : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N := fun p hp =>
      ⟨hP_prime p hp, (hodd_cop (P, cost, ma0) (by simp) p hp).1, (hodd_cop (P, cost, ma0) (by simp) p hp).2⟩
    have hrest_oc : ∀ b ∈ rest, ∀ p ∈ b.1, 3 ≤ p ∧ ¬ p ∣ N := fun b hb =>
      hodd_cop b (List.mem_cons_of_mem _ hb)
    have hdisj_PR : Disjoint P (rest.foldr (fun b acc => b.1 ∪ acc) ∅) := by
      rw [Finset.disjoint_left]; intro p hpP hpR
      rcases mem_foldr_union_iff.mp hpR with ⟨b, hb, hpb⟩
      exact Finset.disjoint_left.mp (hrest_lt b hb).2 hpP hpb
    set M := maxAccAt side cap cost ma0
    set U_all := P ∪ rest.foldr (fun b acc => b.1 ∪ acc) ∅
    let termSieve (r : ℕ) (T : Finset ℕ) : FinDivSieve N :=
      if hT : T ⊆ P then
        let S_T := ofPrimeProd N T ((-1 : ℝ) ^ r) (fun p hp => hP_info p (hT hp))
        let S_R := (ih hrest_valid hrest_oc (if r % 2 == 1 then !side else side) (cap - r * cost)).1
        S_T.mulDisjoint S_R
      else zero N
    have hterm_props : ∀ r ∈ Finset.range (M + 1), ∀ T ∈ P.powersetCard r,
        let S := termSieve r T
        (∀ m, S.eval m = (-1 : ℝ) ^ r *
          binRosserDivisorSum (fun d => if (∏ p ∈ T, p) * d ∣ m then (1 : ℝ) else 0)
            (if r % 2 == 1 then !side else side) (cap - r * cost) rest) ∧
        S.main = (-1 : ℝ) ^ r *
          binRosserDivisorSum (fun d => totientInv ((∏ p ∈ T, p) * d))
            (if r % 2 == 1 then !side else side) (cap - r * cost) rest ∧
        S.l1 ≤ (binRosserSupportCount (if r % 2 == 1 then !side else side) (cap - r * cost) rest : ℝ) ∧
        S.primesIn U_all ∧
        S.sqfreeSupp ∧
        S.wtAbsLeOne ∧
        (∀ d ∈ S.supp, ∀ p ∈ P, p ∣ d ↔ p ∈ T) ∧
        (∀ step : ℕ, (side = false ∨ ∀ b ∈ (P, cost, ma0) :: rest, b.2.1 ≤ cap) →
          (∀ b ∈ (P, cost, ma0) :: rest, ∀ p ∈ b.1, Real.log (p : ℝ) ≤ ((b.2.1 * step : ℕ) : ℝ)) →
          S.maxLog ((cap * step : ℕ) : ℝ)) ∧
        (∀ q : ℕ, q.Prime →
          S.mainNotDvd q = if q ∈ T then 0 else
            (-1 : ℝ) ^ r *
              binRosserDivisorSum (fun d => totientInv ((∏ p ∈ T, p) * d))
                (if r % 2 == 1 then !side else side) (cap - r * cost) (rest.map fun b => (b.1.erase q, b.2))) := by
      intro r hr T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hTP, hTc⟩
      have hterm_eq : termSieve r T =
          (ofPrimeProd N T ((-1 : ℝ) ^ r) (fun p hp => hP_info p (hTP hp))).mulDisjoint
            (ih hrest_valid hrest_oc (if r % 2 == 1 then !side else side) (cap - r * cost)).1 := by
        simp [termSieve, hTP]
      set S_T := ofPrimeProd N T ((-1 : ℝ) ^ r) (fun p hp => hP_info p (hTP hp))
      set subR := ih hrest_valid hrest_oc (if r % 2 == 1 then !side else side) (cap - r * cost)
      have hST_pr : S_T.primesIn P := fun d hd p hp hpd => by
        simp only [S_T, ofPrimeProd, Finset.mem_singleton] at hd; subst hd
        rcases prime_dvd_prod_mem' hp hpd with ⟨q, hq, hpq⟩
        exact ((Nat.prime_dvd_prime_iff_eq hp (hP_prime q (hTP hq))).mp hpq) ▸ hTP hq
      have hST_sqf : S_T.sqfreeSupp := fun d hd => by
        simp only [S_T, ofPrimeProd, Finset.mem_singleton] at hd; subst hd
        exact prod_primes_squarefree fun p hp => (hP_prime p (hTP hp))
      have hST_wt : S_T.wtAbsLeOne := fun d hd => by
        simp only [S_T, ofPrimeProd, Finset.mem_singleton] at hd; subst hd
        simp [S_T, ofPrimeProd]
      have hcop_T_rest : ∀ b' ∈ rest, ∀ q ∈ b'.1, Nat.Coprime (∏ p ∈ T, p) q := fun b' hb' q hq => by
        refine Nat.Coprime.prod_left fun p hp => ?_
        have hne : p ≠ q := fun heq => Finset.disjoint_left.mp (hrest_lt b' hb').2 (hTP hp) (heq ▸ hq)
        exact (Nat.coprime_primes (hP_prime p (hTP hp)) (validBinSpecs_prime_hs hrest_valid hb' hq)).mpr hne
      dsimp only
      rw [hterm_eq]
      refine ⟨fun m => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun step hside_ok hlog_all => ?_, fun q hq => ?_⟩
      · rw [eval_mulDisjoint hST_pr subR.2.2.2.2.1 hdisj_PR m]
        have hevT : S_T.eval m = (-1 : ℝ) ^ r * (if (∏ p ∈ T, p) ∣ m then (1 : ℝ) else 0) := by
          simp [eval, S_T, ofPrimeProd]
        rw [hevT, subR.2.1 m]
        have hfact : ∀ (bs : List CoarseBinSpec) (hvb : ValidBinSpecs bs)
            (hdisj : ∀ b ∈ bs, Disjoint T b.1) (s : Bool) (c k0 : ℕ)
            (hk0 : ∀ p ∈ T, ¬ p ∣ k0),
            binRosserDivisorSum (fun d => if (∏ p ∈ T, p) * (k0 * d) ∣ m then (1 : ℝ) else 0) s c bs =
              (if (∏ p ∈ T, p) ∣ m then (1 : ℝ) else 0) *
                binRosserDivisorSum (fun d => if k0 * d ∣ m then (1 : ℝ) else 0) s c bs := by
          intro bs; induction bs with
          | nil =>
            intro _ _ s c k0 hk0
            simp only [binRosserDivisorSum, mul_one]
            have hcop : Nat.Coprime (∏ p ∈ T, p) k0 := Nat.Coprime.prod_left fun p hp =>
              (hP_prime p (hTP hp)).coprime_iff_not_dvd.mpr (hk0 p hp)
            have hiff : (∏ p ∈ T, p) * k0 ∣ m ↔ (∏ p ∈ T, p) ∣ m ∧ k0 ∣ m :=
              ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
               fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
            simp only [hiff]; by_cases h1 : (∏ p ∈ T, p) ∣ m <;> by_cases h2 : k0 ∣ m <;> simp [h1, h2]
          | cons b1 bs1 ihb =>
            intro hvb hd1 s c k0 hk0
            rcases b1 with ⟨Q, qc, qm⟩
            rcases hvb with ⟨hQP, _, _, _, hvb1⟩
            simp only [binRosserDivisorSum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun U hU => ?_
            rw [mul_left_comm]
            congr 1
            have hUQ := (Finset.mem_powersetCard.mp hU).1
            have hk0U : ∀ p ∈ T, ¬ p ∣ k0 * ∏ q ∈ U, q := fun p hp hdvd => by
              rcases (hP_prime p (hTP hp)).dvd_mul.mp hdvd with h1 | h2
              · exact hk0 p hp h1
              · rcases prime_dvd_prod_mem' (hP_prime p (hTP hp)) h2 with ⟨q, hq, hpq⟩
                have heq : p = q := (Nat.prime_dvd_prime_iff_eq (hP_prime p (hTP hp)) (hQP q (hUQ hq))).mp hpq
                exact Finset.disjoint_left.mp (hd1 (Q, qc, qm) (by simp)) hp (heq ▸ hUQ hq)
            have hst := ihb hvb1 (fun b' hb' => hd1 b' (List.mem_cons_of_mem _ hb'))
              (if r1 % 2 == 1 then !s else s) (c - r1 * qc) (k0 * ∏ q ∈ U, q) hk0U
            simpa only [mul_assoc] using hst
        have hf := hfact rest hrest_valid (fun b hb => Disjoint.mono_left hTP (hrest_lt b hb).2)
          (if r % 2 == 1 then !side else side) (cap - r * cost) 1 (fun p hp => (hP_prime p (hTP hp)).not_dvd_one)
        simp only [one_mul] at hf
        rw [hf, ← mul_assoc]; rfl
      · rw [main_mulDisjoint hST_pr subR.2.2.2.2.1 hdisj_PR]
        have hmT : S_T.main = (-1 : ℝ) ^ r * totientInv (∏ p ∈ T, p) := by simp [main, S_T, ofPrimeProd]
        rw [hmT, subR.2.2.1, mul_assoc,
          ← binRosserDivisorSum_mult_mul totientInv_one (fun _ _ h => totientInv_mul h) rest hrest_valid _ _ hcop_T_rest]
      · refine (l1_mulDisjoint_le S_T subR.1).trans ?_
        have hl1T : S_T.l1 = 1 := by simp [l1, S_T, ofPrimeProd]
        rw [hl1T, one_mul]
        exact subR.2.2.2.1
      · exact primesIn_mulDisjoint hST_pr subR.2.2.2.2.1
      · exact sqfreeSupp_mulDisjoint hST_pr subR.2.2.2.2.1 hdisj_PR hST_sqf subR.2.2.2.2.2.1
      · exact wtAbsLeOne_mulDisjoint hST_pr subR.2.2.2.2.1 hdisj_PR hST_wt subR.2.2.2.2.2.2.1
      · intro d hd p hpP
        rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
        rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
        simp only [S_T, ofPrimeProd, Finset.mem_singleton] at hx1
        rw [hx1]
        have hnotR : ¬ p ∣ x.2 := fun hpd =>
          Finset.disjoint_left.mp hdisj_PR hpP (subR.2.2.2.2.1 x.2 hx2 p (hP_prime p hpP) hpd)
        constructor
        · intro hpd
          rcases (hP_prime p hpP).dvd_mul.mp hpd with h1 | h2
          · rcases prime_dvd_prod_mem' (hP_prime p hpP) h1 with ⟨q, hq, hpq⟩
            exact ((Nat.prime_dvd_prime_iff_eq (hP_prime p hpP) (hP_prime q (hTP hq))).mp hpq) ▸ hq
          · exact False.elim (hnotR h2)
        · intro hpT
          exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hpT) _
      ·
        have hr_le : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hrc_and_side : r * cost ≤ cap ∧
            ((if r % 2 == 1 then !side else side) = false ∨ ∀ b ∈ rest, b.2.1 ≤ cap - r * cost) := by
          cases r with
          | zero =>
            simp only [zero_mul, Nat.zero_le, Nat.sub_zero, Nat.zero_mod, show (0 == 1) = false by decide,
              Bool.false_eq_true, ↓reduceIte, true_and]
            rcases hside_ok with hs0 | hall
            · exact Or.inl hs0
            · exact Or.inr fun b hb => hall b (List.mem_cons_of_mem _ hb)
          | succ r' =>
            cases side with
            | false =>
              have hmc := ((le_maxAccAt_false_iff hma0_even (by omega : 1 ≤ r' + 1)).mp hr_le).2
              unfold minCapCoarse at hmc
              simp only [beq_self_eq_true, ↓reduceIte, Nat.add_sub_cancel] at hmc
              have hrc_le : (r' + 1) * cost ≤ cap := by
                have h1 : (r' + 1) * cost ≤ (2 * (r' / 2) + 3) * cost :=
                  Nat.mul_le_mul_right cost (by omega)
                omega
              refine ⟨hrc_le, ?_⟩
              by_cases hodd : (r' + 1) % 2 = 1
              · right
                have h2c : 2 * (r' / 2) + 3 = (r' + 1) + 2 := by omega
                rw [h2c, Nat.add_mul] at hmc
                intro b hb
                have hblt := (hrest_lt b hb).1
                omega
              · left; simp [beq_false_of_ne hodd]
            | true =>
              have hcost_le : cost ≤ cap := by
                rcases hside_ok with h | hall
                · simp at h
                · exact hall (P, cost, ma0) (by simp)
              have hmc := ((le_maxAccAt_true_iff hma0_even hcost_le (by omega : 1 ≤ r' + 1)).mp hr_le).2
              by_cases hr0 : r' = 0
              · subst hr0
                refine ⟨by simpa using hcost_le, Or.inl (by decide)⟩
              · unfold minCapCoarse at hmc
                simp only [show (1 == 0) = false by decide, show (r' + 1 == 1) = false by
                  exact beq_false_of_ne (by omega), Bool.false_eq_true, ↓reduceIte] at hmc
                by_cases hodd : (r' + 1) % 2 = 1
                · have h1 : (r' + 1) * cost ≤ (2 * ((r' + 1 - 2) / 2) + 4) * cost :=
                    Nat.mul_le_mul_right cost (by omega)
                  refine ⟨by omega, Or.inl (by simp [hodd])⟩
                · have h2c : 2 * ((r' + 1 - 2) / 2) + 4 = (r' + 1) + 2 := by omega
                  rw [h2c, Nat.add_mul] at hmc
                  refine ⟨by omega, Or.inr fun b hb => ?_⟩
                  have hblt := (hrest_lt b hb).1
                  omega
        have hT_ml : S_T.maxLog (((r * cost) * step : ℕ) : ℝ) := fun d hd => by
          simp only [S_T, ofPrimeProd, Finset.mem_singleton] at hd; subst hd
          rw [Nat.cast_prod, Real.log_prod fun p hp => Nat.cast_ne_zero.mpr (hP_prime p (hTP hp)).ne_zero]
          calc ∑ p ∈ T, Real.log (p : ℝ)
              ≤ ∑ _p ∈ T, ((cost * step : ℕ) : ℝ) := Finset.sum_le_sum fun p hp => hlog_all (P, cost, ma0) (by simp) p (hTP hp)
            _ = (T.card : ℝ) * ((cost * step : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = (((r * cost) * step : ℕ) : ℝ) := by rw [hTc]; push_cast; ring
        have hR_ml : subR.1.maxLog (((cap - r * cost) * step : ℕ) : ℝ) :=
          subR.2.2.2.2.2.2.2.1 step hrc_and_side.2 (fun b hb => hlog_all b (List.mem_cons_of_mem _ hb))
        have hadd := maxLog_mulDisjoint hT_ml hR_ml
        refine maxLog_mono hadd (le_of_eq ?_)
        have : (r * cost) * step + (cap - r * cost) * step = cap * step := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hrc_and_side.1]
        exact_mod_cast this
      · rw [mainNotDvd_mulDisjoint hST_pr subR.2.2.2.2.1 hdisj_PR hq, subR.2.2.2.2.2.2.2.2 q hq]
        have hST_mnd : S_T.mainNotDvd q = if q ∈ T then 0 else (-1 : ℝ) ^ r * totientInv (∏ p ∈ T, p) := by
          unfold mainNotDvd; simp only [S_T, ofPrimeProd, Finset.sum_singleton]
          have hdvd_iff : q ∣ ∏ p ∈ T, p ↔ q ∈ T := by
            constructor
            · intro hd
              rcases prime_dvd_prod_mem' hq hd with ⟨p, hpT, hqp⟩
              exact ((Nat.prime_dvd_prime_iff_eq hq (hP_prime p (hTP hpT))).mp hqp) ▸ hpT
            · exact Finset.dvd_prod_of_mem _
          by_cases hqT : q ∈ T
          · simp [hqT, hdvd_iff.mpr hqT]
          · simp [hqT, mt hdvd_iff.mp hqT]
        rw [hST_mnd]
        by_cases hqT : q ∈ T
        · simp [hqT]
        · simp only [hqT, ↓reduceIte, mul_assoc]
          have hv_er : ValidBinSpecs (rest.map fun b => (b.1.erase q, b.2)) := by
            have haux : ∀ bs : List CoarseBinSpec, ValidBinSpecs bs → ValidBinSpecs (bs.map fun b => (b.1.erase q, b.2)) := by
              intro bs
              induction bs with
              | nil => intro _; simp [ValidBinSpecs]
              | cons b1 bs1 ihb =>
                intro hv1
                rcases b1 with ⟨Q1, c1, m1⟩
                rcases hv1 with ⟨hQ1, hc1, hm1, hlt1, hbs1⟩
                refine ⟨fun p hp => hQ1 p (Finset.mem_of_mem_erase hp), hc1, hm1, ?_, ihb hbs1⟩
                intro b' hb'
                rcases List.mem_map.mp hb' with ⟨b0, hb0, rfl⟩
                exact ⟨(hlt1 b0 hb0).1, (hlt1 b0 hb0).2.mono (Finset.erase_subset q Q1) (Finset.erase_subset q b0.1)⟩
            exact haux rest hrest_valid
          have hcop_er : ∀ b' ∈ rest.map (fun b => (b.1.erase q, b.2)), ∀ p' ∈ b'.1, Nat.Coprime (∏ p ∈ T, p) p' := by
            intro b' hb' p' hp'
            rcases List.mem_map.mp hb' with ⟨b0, hb0, rfl⟩
            exact hcop_T_rest b0 hb0 p' (Finset.mem_of_mem_erase hp')
          rw [← binRosserDivisorSum_mult_mul totientInv_one (fun _ _ h => totientInv_mul h)
            (rest.map fun b => (b.1.erase q, b.2)) hv_er _ _ hcop_er]

    set S_idx := (Finset.range (M + 1)).sigma (fun r => P.powersetCard r)
    set L_sieves := S_idx.toList.map (fun x => termSieve x.1 x.2)
    refine ⟨sumList L_sieves, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m
      rw [eval_sumList, List.map_map]
      change (S_idx.toList.map (fun x => (termSieve x.1 x.2).eval m)).sum = _
      rw [list_sum_map_toList, Finset.sum_sigma]
      unfold binRosserWeight
      conv_rhs => unfold binRosserDivisorSum
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hp := (hterm_props r hr T hT).1 m
      simpa only [one_mul] using hp
    · rw [main_sumList, List.map_map]
      change (S_idx.toList.map (fun x => (termSieve x.1 x.2).main)).sum = _
      rw [list_sum_map_toList, Finset.sum_sigma]
      conv_rhs => unfold binRosserDivisorSum
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => (hterm_props r hr T hT).2.1
    · refine (l1_sumList_le L_sieves).trans ?_
      rw [List.map_map]
      change (S_idx.toList.map (fun x => (termSieve x.1 x.2).l1)).sum ≤ _
      rw [list_sum_map_toList, Finset.sum_sigma]
      conv_rhs => unfold binRosserSupportCount
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      rw [Nat.cast_mul, ← Finset.card_powersetCard, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun T hT => (hterm_props r hr T hT).2.2.1
    · refine primesIn_sumList fun S hS => ?_
      rcases List.mem_map.mp hS with ⟨x, hx, rfl⟩
      rcases Finset.mem_sigma.mp (Finset.mem_toList.mp hx) with ⟨hr, hT⟩
      exact (hterm_props x.1 hr x.2 hT).2.2.2.1
    · refine sqfreeSupp_sumList fun S hS => ?_
      rcases List.mem_map.mp hS with ⟨x, hx, rfl⟩
      rcases Finset.mem_sigma.mp (Finset.mem_toList.mp hx) with ⟨hr, hT⟩
      exact (hterm_props x.1 hr x.2 hT).2.2.2.2.1
    · refine wtAbsLeOne_sumList ?_ ?_
      · rw [List.pairwise_map]
        have hnd : S_idx.toList.Nodup := Finset.nodup_toList S_idx
        refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
        have hne : S_idx.toList[i] ≠ S_idx.toList[j] := fun heq => by
          have hfin : (⟨i, hi⟩ : Fin S_idx.toList.length) = ⟨j, hj⟩ :=
            (List.nodup_iff_injective_getElem.mp hnd) heq
          exact (Nat.ne_of_lt hij) (congrArg Fin.val hfin)
        have hi_mem := Finset.mem_sigma.mp (Finset.mem_toList.mp (List.getElem_mem hi))
        have hj_mem := Finset.mem_sigma.mp (Finset.mem_toList.mp (List.getElem_mem hj))
        rw [Finset.disjoint_left]
        intro d hdi hdj
        have hpi := (hterm_props _ hi_mem.1 _ hi_mem.2).2.2.2.2.2.2.1 d hdi
        have hpj := (hterm_props _ hj_mem.1 _ hj_mem.2).2.2.2.2.2.2.1 d hdj
        have hTeq : (S_idx.toList[i]).2 = (S_idx.toList[j]).2 := by
          ext p
          by_cases hpP : p ∈ P
          · rw [← hpi p hpP, hpj p hpP]
          · have hiP := (Finset.mem_powersetCard.mp hi_mem.2).1
            have hjP := (Finset.mem_powersetCard.mp hj_mem.2).1
            exact ⟨fun h => False.elim (hpP (hiP h)), fun h => False.elim (hpP (hjP h))⟩
        have hreq : (S_idx.toList[i]).1 = (S_idx.toList[j]).1 := by
          have h1 := (Finset.mem_powersetCard.mp hi_mem.2).2
          have h2 := (Finset.mem_powersetCard.mp hj_mem.2).2
          rw [← h1, ← h2, hTeq]
        exact hne (Sigma.ext hreq (heq_of_eq hTeq))
      · intro S hS
        rcases List.mem_map.mp hS with ⟨x, hx, rfl⟩
        rcases Finset.mem_sigma.mp (Finset.mem_toList.mp hx) with ⟨hr, hT⟩
        exact (hterm_props x.1 hr x.2 hT).2.2.2.2.2.1
    · intro step hside_ok hlog_all
      refine maxLog_sumList fun S hS => ?_
      rcases List.mem_map.mp hS with ⟨x, hx, rfl⟩
      rcases Finset.mem_sigma.mp (Finset.mem_toList.mp hx) with ⟨hr, hT⟩
      exact (hterm_props x.1 hr x.2 hT).2.2.2.2.2.2.2.1 step hside_ok hlog_all
    · intro q hq
      rw [mainNotDvd_sumList, List.map_map]
      change (S_idx.toList.map (fun x => (termSieve x.1 x.2).mainNotDvd q)).sum = _
      rw [list_sum_map_toList, Finset.sum_sigma]
      simp only [List.map_cons]
      conv_rhs => unfold binRosserDivisorSum
      refine Finset.sum_congr rfl fun r hr => ?_
      have hstep :
          ∑ T ∈ P.powersetCard r, (termSieve r T).mainNotDvd q =
          ∑ T ∈ (P.powersetCard r).filter (fun T => q ∉ T),
            (-1 : ℝ) ^ r *
              binRosserDivisorSum (fun d => totientInv ((∏ p ∈ T, p) * d))
                (if r % 2 == 1 then !side else side) (cap - r * cost) (rest.map fun b => (b.1.erase q, b.2)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [(hterm_props r hr T hT).2.2.2.2.2.2.2.2 q hq]
        by_cases hqT : q ∈ T <;> simp [hqT]
      have hfilt_eq : (P.powersetCard r).filter (fun T => q ∉ T) = (P.erase q).powersetCard r := by
        ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]; tauto
      rw [hstep, hfilt_eq, Finset.mul_sum]

end FinDivSieve

noncomputable def allOddSievePrimes (N : ℕ) (Z : ℝ) : Finset ℕ :=
  (Finset.Ioc 2 (Nat.floor Z)).filter (fun p => p.Prime ∧ ¬ p ∣ N)

noncomputable def headPrimes (step N : ℕ) : Finset ℕ :=
  allOddSievePrimes N (Real.exp ((gridHeadCutoff step : ℕ) : ℝ))

theorem sieveVolume_eq_prod_allOddSievePrimes {N : ℕ} (heven : Even N) (Z : ℝ) :
    sieveVolume N Z = ∏ p ∈ allOddSievePrimes N Z, (1 - totientInv p) := by
  unfold sieveVolume allOddSievePrimes
  have hset : (Finset.range (Nat.floor Z + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N) =
      (Finset.Ioc 2 (Nat.floor Z)).filter (fun p => p.Prime ∧ ¬ p ∣ N) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨hlt, hp, hnd⟩
      have hne2 : p ≠ 2 := fun h2 => hnd (h2 ▸ even_iff_two_dvd.mp heven)
      have h2le := hp.two_le
      exact ⟨⟨by omega, by omega⟩, hp, hnd⟩
    · rintro ⟨⟨_, hle⟩, hp, hnd⟩
      exact ⟨by omega, hp, hnd⟩
  rw [hset]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [totientInv_prime (Finset.mem_filter.mp hp).2.1]

theorem headPrimes_disjoint_gridBins {step : ℕ} (hstep : 2 ≤ step) (m N : ℕ) :
    Disjoint (headPrimes step N) ((gridBinsSpec step m N).foldr (fun b acc => b.1 ∪ acc) ∅) := by
  rw [Finset.disjoint_left]
  intro p hpH hpT
  simp only [headPrimes, allOddSievePrimes, Finset.mem_filter, Finset.mem_Ioc] at hpH
  have hgs := (gridBinsSpec_valid hstep m N).2.1
  rcases FinDivSieve.mem_foldr_union_iff.mp hpT with ⟨b, hb, hpb⟩
  have hgt := (hgs b hb p hpb).2.2.1
  omega

theorem allOddSievePrimes_eq_head_union_gridBins {step : ℕ} (hstep : 2 ≤ step) {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    allOddSievePrimes N (Real.exp ((m * step : ℕ) : ℝ)) =
      headPrimes step N ∪ (gridBinsSpec step m N).foldr (fun b acc => b.1 ∪ acc) ∅ := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      ext p
      simp only [Nat.zero_add, one_mul, gridBinsSpec, List.foldr_cons, List.foldr_nil, Finset.union_empty,
        Finset.mem_union, headPrimes, allOddSievePrimes, gridBinPrimes, binPrimes,
        Finset.mem_filter, Finset.mem_Ioc, beq_self_eq_true, ↓reduceIte]
      have hcut_lt : gridHeadCutoff step < step := by
        unfold gridHeadCutoff; split_ifs <;> omega
      have hfl_le : Nat.floor (Real.exp ((gridHeadCutoff step : ℕ) : ℝ)) ≤ Nat.floor (Real.exp (step : ℝ)) :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast hcut_lt.le))
      have hfl_ge2 : 2 ≤ Nat.floor (Real.exp ((gridHeadCutoff step : ℕ) : ℝ)) := by
        have h1 : 1 ≤ gridHeadCutoff step := by unfold gridHeadCutoff; split_ifs <;> omega
        have h2 : Nat.floor (Real.exp (1 : ℝ)) = 2 := by
          have := floorExpLe8_eq 1 (by decide); simpa [floorExpLe8] using this
        have h3 := Nat.floor_mono (Real.exp_le_exp.mpr (show (1 : ℝ) ≤ (gridHeadCutoff step : ℝ) by exact_mod_cast h1))
        omega
      constructor
      · rintro ⟨⟨hp2, hple⟩, hp, hnd⟩
        by_cases hle : p ≤ Nat.floor (Real.exp ((gridHeadCutoff step : ℕ) : ℝ))
        · exact Or.inl ⟨⟨hp2, hle⟩, hp, hnd⟩
        · exact Or.inr ⟨⟨⟨by omega, hple⟩, hp, by omega⟩, hnd⟩
      · rintro (⟨⟨hp2, hle⟩, hp, hnd⟩ | ⟨⟨⟨hgt, hple⟩, hp, _⟩, hnd⟩)
        · exact ⟨⟨hp2, hle.trans hfl_le⟩, hp, hnd⟩
        · exact ⟨⟨by omega, hple⟩, hp, hnd⟩
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      have hih := ih hk1
      have hunion_eq : headPrimes step N ∪ (gridBinsSpec step (k' + 1 + 1) N).foldr (fun b acc => b.1 ∪ acc) ∅ =
          gridBinPrimes step (k' + 1 + 1) N ∪ allOddSievePrimes N (Real.exp (((k' + 1) * step : ℕ) : ℝ)) := by
        simp only [gridBinsSpec, List.foldr_cons]
        rw [Finset.union_left_comm]
        exact congrArg (gridBinPrimes step (k' + 1 + 1) N ∪ ·) hih.symm
      rw [hunion_eq]
      have hne1 : (k' + 1 + 1 == 1) = false := beq_false_of_ne (by omega)
      ext p
      simp only [Finset.mem_union, allOddSievePrimes, gridBinPrimes, binPrimes,
        Finset.mem_filter, Finset.mem_Ioc, hne1, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      have hfl_le : Nat.floor (Real.exp (((k' + 1) * step : ℕ) : ℝ)) ≤
          Nat.floor (Real.exp (((k' + 1 + 1) * step : ℕ) : ℝ)) :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right step (by omega : k' + 1 ≤ k' + 1 + 1)))
      have hfl_ge2 : 2 ≤ Nat.floor (Real.exp (((k' + 1) * step : ℕ) : ℝ)) := by
        have h2 : Nat.floor (Real.exp (1 : ℝ)) = 2 := by
          have := floorExpLe8_eq 1 (by decide); simpa [floorExpLe8] using this
        have h3 := Nat.floor_mono (Real.exp_le_exp.mpr
          (show (1 : ℝ) ≤ (((k' + 1) * step : ℕ) : ℝ) by exact_mod_cast (by nlinarith : 1 ≤ (k' + 1) * step)))
        omega
      constructor
      · rintro ⟨⟨hp2, hple⟩, hp, hnd⟩
        by_cases hle : p ≤ Nat.floor (Real.exp (((k' + 1) * step : ℕ) : ℝ))
        · exact Or.inr ⟨⟨hp2, hle⟩, hp, hnd⟩
        · exact Or.inl ⟨⟨⟨by omega, hple⟩, hp, by omega⟩, hnd⟩
      · rintro (⟨⟨⟨hgt, hple⟩, hp, _⟩, hnd⟩ | ⟨⟨hp2, hle⟩, hp, hnd⟩)
        · exact ⟨⟨by omega, hple⟩, hp, hnd⟩
        · exact ⟨⟨hp2, hle.trans hfl_le⟩, hp, hnd⟩

theorem prod_foldr_eq_binSieveVol {bins : List CoarseBinSpec} (hvalid : ValidBinSpecs bins) :
    ∏ p ∈ bins.foldr (fun b acc => b.1 ∪ acc) ∅, (1 - totientInv p) = binSieveVol totientInv bins := by
  induction bins with
  | nil => simp [binSieveVol]
  | cons hd rest ih =>
    rcases hd with ⟨P, cost, ma0⟩
    rcases hvalid with ⟨_, _, _, hrest_lt, hrest_valid⟩
    have hdisj : Disjoint P (rest.foldr (fun b acc => b.1 ∪ acc) ∅) := by
      rw [Finset.disjoint_left]; intro p hpP hpR
      have hmem : ∃ b ∈ rest, p ∈ b.1 := by
        clear ih hrest_valid hrest_lt
        induction rest with
        | nil => simp at hpR
        | cons b1 bs1 ih1 =>
          simp only [List.foldr_cons, Finset.mem_union] at hpR
          rcases hpR with h1 | h2
          · exact ⟨b1, by simp, h1⟩
          · rcases ih1 h2 with ⟨b', hb', hpb'⟩; exact ⟨b', List.mem_cons_of_mem _ hb', hpb'⟩
      rcases hmem with ⟨b, hb, hpb⟩
      exact Finset.disjoint_left.mp (hrest_lt b hb).2 hpP hpb
    simp only [List.foldr_cons, binSieveVol]
    rw [Finset.prod_union hdisj, ih hrest_valid]

theorem sieveVolume_eq_head_mul_gridBins {N step m : ℕ} (heven : Even N)
    (hstep : 2 ≤ step) (hm : 1 ≤ m) :
    sieveVolume N (Real.exp ((m * step : ℕ) : ℝ)) =
      (∏ p ∈ headPrimes step N, (1 - totientInv p)) * binSieveVol totientInv (gridBinsSpec step m N) := by
  rw [sieveVolume_eq_prod_allOddSievePrimes heven,
    allOddSievePrimes_eq_head_union_gridBins hstep hm N,
    Finset.prod_union (headPrimes_disjoint_gridBins hstep m N),
    prod_foldr_eq_binSieveVol (gridBinsSpec_valid hstep m N).1]

theorem sum_abs_wt_div_le_inv_vol {N : ℕ} {S : FinDivSieve N} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p)
    (hpr : S.primesIn P) (hsqf : S.sqfreeSupp) (hwt : S.wtAbsLeOne) :
    ∑ d ∈ S.supp, |S.wt d| / (d : ℝ) ≤ (∏ p ∈ P, (1 - totientInv p))⁻¹ := by
  have hV_pos : 0 < ∏ p ∈ P, (1 - totientInv p) := Finset.prod_pos fun p hp =>
    sub_pos.mpr (totientInv_prime_bounds (hP p hp).1 (hP p hp).2).2

  have hsub : S.supp ⊆ P.powerset.image (fun T => ∏ p ∈ T, p) := by
    intro d hd
    have hpf_sub : d.primeFactors ⊆ P := fun p hp =>
      hpr d hd p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    exact Finset.mem_image.mpr ⟨d.primeFactors, Finset.mem_powerset.mpr hpf_sub,
      Nat.prod_primeFactors_of_squarefree (hsqf d hd)⟩
  have hstep1 : ∑ d ∈ S.supp, |S.wt d| / (d : ℝ) ≤
      ∑ d ∈ P.powerset.image (fun T => ∏ p ∈ T, p), (1 : ℝ) / (d : ℝ) := by
    refine (Finset.sum_le_sum fun d hd =>
      div_le_div_of_nonneg_right (hwt d hd) (Nat.cast_nonneg d)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (P.powerset : Set (Finset ℕ)) := by
    intro T₁ hT₁ T₂ hT₂ heq
    exact FinDivSieve.prod_primes_inj (fun p hp => (hP p (Finset.mem_powerset.mp hT₁ hp)).1)
      (fun p hp => (hP p (Finset.mem_powerset.mp hT₂ hp)).1) heq
  have hstep2 : ∑ d ∈ P.powerset.image (fun T => ∏ p ∈ T, p), (1 : ℝ) / (d : ℝ) =
      ∏ p ∈ P, (1 + (1 : ℝ) / (p : ℝ)) := by
    rw [Finset.sum_image hinj]
    have hpow : ∑ T ∈ P.powerset, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) =
        ∑ T ∈ P.powerset, ∏ p ∈ T, ((1 : ℝ) / (p : ℝ)) :=
      Finset.sum_congr rfl fun T _ => by rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]; simp only [one_div]
    rw [hpow, Finset.prod_one_add]
  have hstep3 : ∏ p ∈ P, (1 + (1 : ℝ) / (p : ℝ)) ≤ (∏ p ∈ P, (1 - totientInv p))⁻¹ := by
    have hmul_le1 : ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ 3 ≤ p) →
        (∏ p ∈ Q, (1 + (1 : ℝ) / (p : ℝ))) * (∏ p ∈ Q, (1 - totientInv p)) ≤ 1 := by
      intro Q
      induction Q using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hQ
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have haQ := hQ a (Finset.mem_insert_self a s)
        have ha3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast haQ.2
        have ha0 : (a : ℝ) ≠ 0 := by linarith
        have ham0 : (a : ℝ) - 1 ≠ 0 := by linarith
        have hfac : (1 + (1 : ℝ) / (a : ℝ)) * (1 - totientInv a) ≤ 1 := by
          rw [totientInv_prime haQ.1]
          have hmul : (1 + (1 : ℝ) / (a : ℝ)) * (1 - 1 / ((a : ℝ) - 1)) = 1 - 2 / ((a : ℝ) * ((a : ℝ) - 1)) := by
            field_simp [ha0, ham0]; ring
          rw [hmul]
          have : (0 : ℝ) ≤ 2 / ((a : ℝ) * ((a : ℝ) - 1)) := by
            have : (0 : ℝ) < (a : ℝ) - 1 := by linarith
            positivity
          linarith
        have hfac_nn : 0 ≤ (1 + (1 : ℝ) / (a : ℝ)) * (1 - totientInv a) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr (totientInv_prime_bounds haQ.1 haQ.2).2.le)
        have hih := ih fun p hp => hQ p (Finset.mem_insert_of_mem hp)
        have hih_nn : 0 ≤ (∏ p ∈ s, (1 + (1 : ℝ) / (p : ℝ))) * (∏ p ∈ s, (1 - totientInv p)) :=
          mul_nonneg (Finset.prod_nonneg fun p hp => by positivity)
            (Finset.prod_nonneg fun p hp =>
              sub_nonneg.mpr (totientInv_prime_bounds (hQ p (Finset.mem_insert_of_mem hp)).1 (hQ p (Finset.mem_insert_of_mem hp)).2).2.le)
        calc ((1 + (1 : ℝ) / (a : ℝ)) * ∏ p ∈ s, (1 + (1 : ℝ) / (p : ℝ))) *
              ((1 - totientInv a) * ∏ p ∈ s, (1 - totientInv p))
            = ((1 + (1 : ℝ) / (a : ℝ)) * (1 - totientInv a)) *
              ((∏ p ∈ s, (1 + (1 : ℝ) / (p : ℝ))) * (∏ p ∈ s, (1 - totientInv p))) := by ring
          _ ≤ 1 * 1 := mul_le_mul hfac hih hih_nn zero_le_one
          _ = 1 := one_mul 1
    exact (le_div_iff₀ hV_pos).mpr (hmul_le1 P hP) |>.trans_eq (one_div _)
  exact hstep1.trans (hstep2.le.trans hstep3)

lemma prod_one_sub_eq_alt_elemSymm {P : Finset ℕ} {g : ℕ → ℝ} :
    ∏ p ∈ P, (1 - g p) = ∑ r ∈ Finset.range (P.card + 1), (-1 : ℝ) ^ r * coarseElemSymm r g P := by
  have hcomm : ∏ p ∈ P, (1 - g p) = ∏ p ∈ P, (-g p + 1) :=
    Finset.prod_congr rfl fun _ _ => by ring
  rw [hcomm, Finset.prod_add]
  have hrew : ∀ T ∈ P.powerset,
      (∏ p ∈ T, -g p) * (∏ _p ∈ P \ T, (1 : ℝ)) = (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p := fun T _ => by
    rw [Finset.prod_const_one, mul_one, Finset.prod_neg]
  rw [Finset.sum_congr rfl hrew]
  have hfib := (Finset.sum_fiberwise_of_maps_to (s := P.powerset) (t := Finset.range (P.card + 1))
    (g := Finset.card) (f := fun T => (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p)
    (fun T hT => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hT))))).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold coarseElemSymm; rw [Finset.mul_sum]
  have hfilt : P.powerset.filter (fun T => T.card = r) = P.powersetCard r := by
    ext T; simp [Finset.mem_powersetCard]
  rw [hfilt]
  refine Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_powersetCard.mp hT).2]

lemma octaveCountSum_sound {n : ℕ} {nSci : SciHi} (hn : SciHi.MemUpper (n : ℝ) nSci) :
    ∀ (rem r : ℕ) (cp cu : SciHi), 1 ≤ r →
      SciHi.MemUpper ((n : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ)) cp →
      SciHi.MemUpper (∑ j ∈ Finset.range r, (n : ℝ) ^ j / (j.factorial : ℝ)) cu →
      let res := octaveCountSum rem r nSci cp cu
      SciHi.MemUpper ((n : ℝ) ^ (r + rem - 1) / ((r + rem - 1).factorial : ℝ)) res.1 ∧
      SciHi.MemUpper (∑ j ∈ Finset.range (r + rem), (n : ℝ) ^ j / (j.factorial : ℝ)) res.2
  | 0, r, cp, cu, _, hcp, hcu => ⟨by simpa [octaveCountSum] using hcp, by simpa [octaveCountSum] using hcu⟩
  | rem + 1, r, cp, cu, hr1, hcp, hcu => by
    have hS := SCALE_real_pos
    have hrS : (0 : ℤ) < (r : ℤ) * SCALE := mul_pos (by exact_mod_cast hr1) SCALE_pos
    set cpNext := (cp.mul nSci).divPosLo ((r : ℤ) * SCALE)
    have hmul := SciHi.mul_mem (by positivity) (Nat.cast_nonneg n) hcp hn
    have hdiv := SciHi.divPosLo_mem (by positivity) (bLo12 := (r : ℤ) * SCALE) hrS
      (by push_cast; rw [mul_div_cancel_right₀ _ hS.ne']) hmul
    have hpow_eq : ((n : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ) * (n : ℝ)) / (r : ℝ) =
        (n : ℝ) ^ r / (r.factorial : ℝ) := by
      have hr_eq : r = (r - 1) + 1 := by omega
      conv_rhs => rw [hr_eq, pow_succ, Nat.factorial_succ, Nat.cast_mul, ← hr_eq]
      have hne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      have hfne : (((r - 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne, hfne]
    rw [hpow_eq] at hdiv
    have hcuNext : SciHi.MemUpper (∑ j ∈ Finset.range (r + 1), (n : ℝ) ^ j / (j.factorial : ℝ)) (cu.add cpNext) := by
      rw [Finset.sum_range_succ]
      exact SciHi.add_mem (Finset.sum_nonneg fun _ _ => by positivity) (by positivity) hcu hdiv
    have hrec := octaveCountSum_sound hn rem (r + 1) cpNext (cu.add cpNext) (by omega)
      (by simpa using hdiv) hcuNext
    simpa [octaveCountSum, show r + 1 + rem = r + (rem + 1) by omega] using hrec

lemma computeCoarseBin_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    {loInt hiInt : ℕ} (hlo : loInt < hiInt) (hhi : hiInt ≤ 48) :
    let bx := computeCoarseBin primes loInt hiInt
    let P := binPrimes loInt hiInt
    0 ≤ bx.survivalLo ∧
    (hiInt ≤ 8 → P.card ≤ bx.knownCount) ∧
    SciHi.MemUpper (P.card : ℝ) bx.countSci ∧
    ((bx.survivalLo : ℝ) / (SCALE : ℝ) ≤ ∏ p ∈ P, (1 - totientInv p)) ∧
    (∀ (limit : ℕ) (Q : Finset ℕ), Q ⊆ P →
      (∀ r, 0 ≤ getListIntD (elem10 primes bx limit) r) ∧
      (∀ r ≤ limit, coarseElemSymm r totientInv Q ≤ (getListIntD (elem10 primes bx limit) r : ℝ) / (SCALE : ℝ)) ∧
      (∀ r ≤ limit, (elem10 primes bx limit).length ≤ r → coarseElemSymm r totientInv Q = 0)) := by
  intro bx P
  have hne0 : (hiInt == 0) = false := beq_false_of_ne (by omega)
  have hhi60 : hiInt ≤ 60000 := by omega
  have hsurv_nn : 0 ≤ bx.survivalLo := by
    have hgen : ∀ (e1 e2 : SciHi), 0 ≤ (computeCoarseBinWithExp primes loInt hiInt e1 e2).survivalLo := by
      intro e1 e2
      unfold computeCoarseBinWithExp
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      have hsm_mem := (smallPrimesInBin_spec hprimes loInt hiInt).2
      have hfold_nn : ∀ (l : List ℕ) (acc : ℤ × ℤ), (∀ p ∈ l, 3 ≤ p) → 0 ≤ acc.1 →
          0 ≤ (l.foldl (fun (a : ℤ × ℤ) p =>
            let p1 : ℤ := ((p - 1 : ℕ) : ℤ)
            let p2 : ℤ := ((p - 2 : ℕ) : ℤ)
            ((a.1 * p2) / p1, ceilDiv (a.2 * p2) p1)) acc).1 := by
        intro l; induction l with
        | nil => intro acc _ h; simpa using h
        | cons p tl ih =>
          intro acc hall h0a
          have hp3 := hall p (List.mem_cons_self ..)
          exact ih _ (fun q hq => hall q (List.mem_cons_of_mem _ hq))
            (Int.ediv_nonneg (mul_nonneg h0a (by omega)) (by omega))
      have hs0_nn := hfold_nn (smallPrimesInBin primes loInt hiInt) (SCALE, SCALE)
        (fun p hp => by have hm := (hsm_mem p).mp hp; simp only [binPrimes, Finset.mem_filter] at hm; exact hm.2.2) SCALE_nonneg
      have hexp_nn : ∀ n d : ℕ, 0 ≤ (expNegI n d).lo := fun n d => by
        have hsq : ∀ (k : ℕ) (iv : GridI), 0 ≤ iv.lo → 0 ≤ (sqGridINonneg k iv).lo := by
          intro k; induction k with
          | zero => intro iv h; exact h
          | succ k ih => intro iv h; exact ih _ (Int.ediv_nonneg (mul_nonneg h h) SCALE_nonneg)
        unfold expNegI
        split_ifs
        · exact SCALE_nonneg
        · exact le_rfl
        · dsimp only; split_ifs with hlt <;> [exact le_rfl; exact by simp only [bltInt_eq, decide_eq_true_eq] at hlt; omega]
        · dsimp only; refine hsq 5 _ ?_
          dsimp only; split_ifs with hlt <;> [exact le_rfl; exact by simp only [bltInt_eq, decide_eq_true_eq] at hlt; omega]
      have hite : ∀ (b : Bool) (s0 : ℤ) (n d : ℕ), 0 ≤ s0 →
          0 ≤ if b = true then (s0 * (expNegI n d).lo) / SCALE else s0 := fun b s0 n d hs => by
        cases b
        · exact hs
        · exact Int.ediv_nonneg (mul_nonneg hs (hexp_nn n d)) SCALE_nonneg
      exact hite _ _ _ _ hs0_nn
    dsimp [bx]; unfold computeCoarseBin; simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> exact hgen _ _
  have hbx_exp : ∃ e1 e2 : SciHi, bx = computeCoarseBinWithExp primes loInt hiInt e1 e2 ∧
      (8 < hiInt → SciHi.MemUpper (Real.exp (hiInt : ℝ)) e1) ∧
      (47 ≤ hiInt → SciHi.MemUpper (Real.exp ((3 * hiInt : ℕ) / (4 : ℝ))) e2) := by
    dsimp [bx]; unfold computeCoarseBin; simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    by_cases h8 : hiInt ≤ 8
    · simp only [Nat.ble_eq.mpr h8, ↓reduceIte]
      exact ⟨SciHi.zero, SciHi.zero, rfl, fun h => by omega, fun h => by omega⟩
    · have hb8 : Nat.ble hiInt 8 = false := by
        cases h : Nat.ble hiInt 8 with
        | false => rfl
        | true => exact False.elim (h8 (Nat.ble_eq.mp h))
      simp only [hb8, Bool.false_eq_true, ↓reduceIte]
      refine ⟨expSciHiRat (hiInt : ℤ) 1,
        if Nat.ble 47 hiInt then expSciHiRat (3 * (hiInt : ℤ)) 4 else SciHi.zero, rfl, ?_, ?_⟩
      · intro _
        have h := expSciHiRat_mem (num := (hiInt : ℤ)) (den := 1) (by decide)
          (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega)
        simpa using h
      · intro h47
        simp only [Nat.ble_eq.mpr h47, ↓reduceIte]
        have h := expSciHiRat_mem (num := 3 * (hiInt : ℤ)) (den := 4) (by decide)
          (by rw [abs_of_nonneg (by omega)]; omega)
        have hcast : ((3 * (hiInt : ℤ) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) = ((3 * hiInt : ℕ) : ℝ) / 4 := by push_cast; ring
        rwa [hcast] at h
  rcases hbx_exp with ⟨e1, e2, hbx_eq, he1, he2⟩
  have hbin := computeCoarseBinWithExp_sound hGRH hprimes hlo hhi60 he1 he2
  rw [← hbx_eq] at hbin
  have hknown : hiInt ≤ 8 → P.card ≤ bx.knownCount := by
    intro h8
    rw [hbx_eq]; unfold computeCoarseBinWithExp; simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hnd, hmem⟩ := smallPrimesInBin_spec hprimes loInt hiInt
    have hPe : P = (smallPrimesInBin primes loInt hiInt).toFinset := by
      ext p; simp only [P, binPrimes, List.mem_toFinset, hmem, Finset.mem_filter, Finset.mem_Ioc, Nat.min_eq_left h8]
    rw [hPe, List.toFinset_card_of_nodup hnd]
  have hprod_eq : ∏ p ∈ P, (1 - (1 : ℝ) / ((p : ℝ) - 1)) = ∏ p ∈ P, (1 - totientInv p) :=
    Finset.prod_congr rfl fun p hp => by
      simp only [P, binPrimes, Finset.mem_filter] at hp; rw [totientInv_prime hp.2.1]
  refine ⟨hsurv_nn, hknown, hbin.1, hprod_eq ▸ hbin.2.2.2.2.1, fun limit Q hQP => ?_⟩
  have hel := elem10_sound hGRH hprimes hlo hhi60 he1 he2 limit hQP
  rw [← hbx_eq] at hel
  refine ⟨hel.1, hel.2, fun r hr hlen => ?_⟩

  have hcard_lt : Q.card < r := by
    have hbx_fields : bx.loInt = loInt ∧ bx.hiInt = hiInt ∧ bx.knownCount = (smallPrimesInBin primes loInt hiInt).length := by
      rw [hbx_eq]; unfold computeCoarseBinWithExp; simp [hne0]
    unfold elem10 at hlen
    rw [hbx_fields.1, hbx_fields.2.1, hbx_fields.2.2] at hlen
    set small := smallPrimesInBin primes loInt hiInt
    set lim := if Nat.ble hiInt 8 && Nat.ble small.length limit then small.length else limit
    set sm := small.foldl (fun acc p => elemSmallStep lim acc (ceilDiv SCALE ((p - 1 : Nat) : Int))) [SCALE]
    have hrest_le0 : bx.restHi ≤ 0 := by
      by_contra hgt
      have hgt' : 0 < bx.restHi := by omega
      have hble : bleInt bx.restHi 0 = false := by simp [bleInt_eq]; omega
      simp only [hble, Bool.false_eq_true, ↓reduceIte] at hlen
      have hlim_eq : lim = limit := by
        dsimp [lim]
        by_cases h8 : hiInt ≤ 8
        · exfalso
          have hrest0 : bx.restHi = 0 := by
            rw [hbx_eq]; unfold computeCoarseBinWithExp
            simp only [hne0, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq.mpr h8, ↓reduceIte]
          omega
        · have hb8 : Nat.ble hiInt 8 = false := by
            cases h : Nat.ble hiInt 8 with
            | false => rfl
            | true => exact False.elim (h8 (Nat.ble_eq.mp h))
          simp only [hb8, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hrst_len : (SCALE :: elemMomentsLoop lim 1 bx.restHi SCALE).length = lim + 1 := by
        have hml : ∀ rem r0 cur, (elemMomentsLoop rem r0 bx.restHi cur).length = rem := by
          intro rem; induction rem with
          | zero => intro _ _; rfl
          | succ m ihm => intro r0 cur; simp [elemMomentsLoop, ihm]
        simp [hml]
      split_ifs at hlen
      · rw [hrst_len, hlim_eq] at hlen; omega
      · rw [List.length_map, List.length_range, hlim_eq] at hlen; omega
    have hble_t : bleInt bx.restHi 0 = true := by simp [bleInt_eq, hrest_le0]
    simp only [hble_t, ↓reduceIte] at hlen
    have hsm_len : sm.length = min (lim + 1) (small.length + 1) := by
      have hstep_len : ∀ (xs : List ℤ) (gp : ℤ), 1 ≤ xs.length →
          (elemSmallStep lim xs gp).length = min (lim + 1) (xs.length + 1) := by
        intro xs gp hxs
        cases xs with
        | nil => simp at hxs
        | cons h tl =>
          unfold elemSmallStep; dsimp only [List.length_cons]
          have hgo : ∀ k prev (l : List ℤ), (elemSmallStep.go gp k prev l).length = min k (l.length + 1) := by
            intro k; induction k with
            | zero => intro _ _; simp [elemSmallStep.go]
            | succ k' ihk =>
              intro prev l; cases l with
              | nil => simp [elemSmallStep.go]
              | cons c rest => simp [elemSmallStep.go, ihk]
          rw [hgo]; omega
      have hfold_len' : ∀ (ps : List ℕ) (acc : List ℤ), 1 ≤ acc.length → acc.length ≤ lim + 1 →
          (ps.foldl (fun a p => elemSmallStep lim a (ceilDiv SCALE ((p - 1 : ℕ) : ℤ))) acc).length =
            min (lim + 1) (acc.length + ps.length) := by
        intro ps; induction ps with
        | nil => intro acc _ hle; simp [Nat.min_eq_right hle]
        | cons p tl ihp =>
          intro acc h1 hle
          simp only [List.foldl_cons, List.length_cons]
          have hst := hstep_len acc (ceilDiv SCALE ((p - 1 : ℕ) : ℤ)) h1
          rw [ihp _ (by omega) (by omega), hst]; omega
      simpa [Nat.add_comm] using hfold_len' small [SCALE] le_rfl (by simp)
    rw [hsm_len] at hlen
    have hsm_lt : small.length < r := by
      dsimp [lim] at hlen
      by_cases hcond : Nat.ble hiInt 8 && Nat.ble small.length limit
      · simp only [hcond, ↓reduceIte] at hlen; omega
      · simp only [Bool.not_eq_true] at hcond; simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hlen; omega

    have hPbig_emp : P.filter (fun p => 2980 < p) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
      have hS := SCALE_real_pos
      have hsum0 : ∑ q ∈ P.filter (fun p => 2980 < p), (1 : ℝ) / ((q : ℝ) - 1) = 0 :=
        le_antisymm (hbin.2.1.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hrest_le0) hS.le))
          (Finset.sum_nonneg fun q hq => by
            have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
              have := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.2; exact_mod_cast this
            have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
            positivity)
      have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun q hq => by
        have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.2; exact_mod_cast this
        have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
        positivity).mp hsum0 p hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2; exact_mod_cast this
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have : (0 : ℝ) < 1 / ((p : ℝ) - 1) := by positivity
      linarith
    have hP_sub_sm : P ⊆ small.toFinset := by
      intro p hp
      have hnotbig : ¬ 2980 < p := fun h => by
        have : p ∈ P.filter (fun q => 2980 < q) := Finset.mem_filter.mpr ⟨hp, h⟩
        rw [hPbig_emp] at this; exact Finset.notMem_empty p this
      have hmem := (smallPrimesInBin_spec hprimes loInt hiInt).2 p
      rw [List.mem_toFinset, hmem]
      simp only [P, binPrimes, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
      refine ⟨⟨hp.1.1, ?_⟩, hp.2.1, hp.2.2⟩
      by_cases h8 : hiInt ≤ 8
      · rw [Nat.min_eq_left h8]; exact hp.1.2
      · rw [Nat.min_eq_right (by omega), floorExpLe8_eq 8 (by decide)]; simp [floorExpLe8]; omega
    have hQc : Q.card ≤ small.length :=
      (Finset.card_le_card (hQP.trans hP_sub_sm)).trans (List.toFinset_card_le small)
    omega
  unfold coarseElemSymm
  rw [Finset.powersetCard_eq_empty.mpr hcard_lt, Finset.sum_empty]

lemma product_combine_triples {N : ℕ} {P_A P_B : Finset ℕ}
    (hPA : ∀ p ∈ P_A, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N)
    (hPB : ∀ p ∈ P_B, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N)
    (hdisj : Disjoint P_A P_B)
    {A_up A_lo A_diff B_up B_lo B_diff : FinDivSieve N}
    (hA_pr : A_up.primesIn P_A ∧ A_lo.primesIn P_A ∧ A_diff.primesIn P_A)
    (hB_pr : B_up.primesIn P_B ∧ B_lo.primesIn P_B ∧ B_diff.primesIn P_B)
    (hA_ev : ∀ m, A_lo.eval m ≤ (if ∀ p ∈ P_A, ¬ p ∣ m then 1 else 0) ∧
      (if ∀ p ∈ P_A, ¬ p ∣ m then 1 else 0) ≤ A_up.eval m ∧
      A_diff.eval m = A_up.eval m - A_lo.eval m)
    (hB_ev : ∀ m, B_lo.eval m ≤ (if ∀ p ∈ P_B, ¬ p ∣ m then 1 else 0) ∧
      (if ∀ p ∈ P_B, ¬ p ∣ m then 1 else 0) ≤ B_up.eval m ∧
      B_diff.eval m = B_up.eval m - B_lo.eval m)
    (hA_diff_m : A_diff.main = A_up.main - A_lo.main)
    (hB_diff_m : B_diff.main = B_up.main - B_lo.main)
    {gAu gAl gBu gBl : ℤ} (hgAu0 : 0 ≤ gAu) (hgAl0 : 0 ≤ gAl) (hgBu0 : 0 ≤ gBu) (hgBl0 : 0 ≤ gBl)
    (hA_main : let V := ∏ p ∈ P_A, (1 - totientInv p)
      V ≤ A_up.main ∧ (A_up.main - V) / V ≤ (gAu : ℝ) / (SCALE : ℝ) ∧
      A_lo.main ≤ V ∧ (V - A_lo.main) / V ≤ (gAl : ℝ) / (SCALE : ℝ))
    (hB_main : let V := ∏ p ∈ P_B, (1 - totientInv p)
      V ≤ B_up.main ∧ (B_up.main - V) / V ≤ (gBu : ℝ) / (SCALE : ℝ) ∧
      B_lo.main ≤ V ∧ (V - B_lo.main) / V ≤ (gBl : ℝ) / (SCALE : ℝ))
    {LA LB : ℝ}
    (hA_ml : A_up.maxLog LA ∧ A_lo.maxLog LA ∧ A_diff.maxLog LA)
    (hB_ml : B_up.maxLog LB ∧ B_lo.maxLog LB ∧ B_diff.maxLog LB)
    (hA_sq : A_up.sqfreeSupp ∧ A_up.wtAbsLeOne)
    (hB_sq : B_up.sqfreeSupp ∧ B_up.wtAbsLeOne) :
    let P_up := A_up.mulDisjoint B_up
    let P_lo := (A_up.mulDisjoint B_lo).sub (A_diff.mulDisjoint B_up)
    let P_diff := (A_diff.mulDisjoint B_up).add (A_up.mulDisjoint B_diff)
    let V := ∏ p ∈ P_A ∪ P_B, (1 - totientInv p)
    let newUp := gAu + gBu + ceilDiv (gAu * gBu) SCALE
    let newLo := ceilDiv (gAl * (SCALE + gBu)) SCALE +
                 ceilDiv (gBl * (SCALE + gAu)) SCALE +
                 ceilDiv (gAu * gBu) SCALE
    (P_up.primesIn (P_A ∪ P_B) ∧ P_lo.primesIn (P_A ∪ P_B) ∧ P_diff.primesIn (P_A ∪ P_B)) ∧
    (∀ m, P_lo.eval m ≤ (if ∀ p ∈ P_A ∪ P_B, ¬ p ∣ m then 1 else 0) ∧
      (if ∀ p ∈ P_A ∪ P_B, ¬ p ∣ m then 1 else 0) ≤ P_up.eval m ∧
      P_diff.eval m = P_up.eval m - P_lo.eval m) ∧
    P_diff.main = P_up.main - P_lo.main ∧
    (0 ≤ newUp ∧ 0 ≤ newLo) ∧
    (V ≤ P_up.main ∧ (P_up.main - V) / V ≤ (newUp : ℝ) / (SCALE : ℝ) ∧
     P_lo.main ≤ V ∧ (V - P_lo.main) / V ≤ (newLo : ℝ) / (SCALE : ℝ)) ∧
    (P_up.l1 ≤ A_up.l1 * B_up.l1 ∧
     P_lo.l1 ≤ A_up.l1 * B_lo.l1 + A_diff.l1 * B_up.l1 ∧
     P_diff.l1 ≤ A_diff.l1 * B_up.l1 + A_up.l1 * B_diff.l1) ∧
    (P_up.maxLog (LA + LB) ∧ P_lo.maxLog (LA + LB) ∧ P_diff.maxLog (LA + LB)) ∧
    (P_up.sqfreeSupp ∧ P_up.wtAbsLeOne) := by
  intro P_up P_lo P_diff V newUp newLo
  have hS := SCALE_real_pos
  have hVA_pos : 0 < ∏ p ∈ P_A, (1 - totientInv p) := Finset.prod_pos fun p hp =>
    sub_pos.mpr (totientInv_prime_bounds (hPA p hp).1 (hPA p hp).2.1).2
  have hVB_pos : 0 < ∏ p ∈ P_B, (1 - totientInv p) := Finset.prod_pos fun p hp =>
    sub_pos.mpr (totientInv_prime_bounds (hPB p hp).1 (hPB p hp).2.1).2
  have hV_eq : V = (∏ p ∈ P_A, (1 - totientInv p)) * (∏ p ∈ P_B, (1 - totientInv p)) :=
    Finset.prod_union hdisj
  have hV_pos : 0 < V := hV_eq ▸ mul_pos hVA_pos hVB_pos
  have hcd_nn : ∀ x : ℤ, 0 ≤ x → 0 ≤ ceilDiv x SCALE := fun x hx => by
    have hSp := SCALE_pos
    have h := self_le_ceilDiv_mul x hSp; nlinarith
  have hnewUp_nn : 0 ≤ newUp := add_nonneg (add_nonneg hgAu0 hgBu0) (hcd_nn _ (mul_nonneg hgAu0 hgBu0))
  have hnewLo_nn : 0 ≤ newLo := by
    have h1 := hcd_nn _ (mul_nonneg hgAl0 (add_nonneg SCALE_nonneg hgBu0))
    have h2 := hcd_nn _ (mul_nonneg hgBl0 (add_nonneg SCALE_nonneg hgAu0))
    have h3 := hcd_nn _ (mul_nonneg hgAu0 hgBu0)
    exact add_nonneg (add_nonneg h1 h2) h3
  refine ⟨?_, ?_, ?_, ⟨hnewUp_nn, hnewLo_nn⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨FinDivSieve.primesIn_mulDisjoint hA_pr.1 hB_pr.1,
      FinDivSieve.primesIn_mono (FinDivSieve.primesIn_sub
        (FinDivSieve.primesIn_mulDisjoint hA_pr.1 hB_pr.2.1)
        (FinDivSieve.primesIn_mulDisjoint hA_pr.2.2 hB_pr.1)) (by simp),
      FinDivSieve.primesIn_mono (FinDivSieve.primesIn_add
        (FinDivSieve.primesIn_mulDisjoint hA_pr.2.2 hB_pr.1)
        (FinDivSieve.primesIn_mulDisjoint hA_pr.1 hB_pr.2.2)) (by simp)⟩
  · intro m
    have hI_eq : (if ∀ p ∈ P_A ∪ P_B, ¬ p ∣ m then (1 : ℝ) else 0) =
        (if ∀ p ∈ P_A, ¬ p ∣ m then (1 : ℝ) else 0) * (if ∀ p ∈ P_B, ¬ p ∣ m then (1 : ℝ) else 0) := by
      have hiff : (∀ p ∈ P_A ∪ P_B, ¬ p ∣ m) ↔ (∀ p ∈ P_A, ¬ p ∣ m) ∧ (∀ p ∈ P_B, ¬ p ∣ m) := by
        simp [Finset.mem_union, or_imp, forall_and]
      have hbool : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
          (if P ∧ Q then (1 : ℝ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
        intro P Q _ _; by_cases h1 : P <;> by_cases h2 : Q <;> simp [h1, h2]
      rw [if_congr hiff rfl rfl, hbool]
    have hPup_ev : P_up.eval m = A_up.eval m * B_up.eval m :=
      FinDivSieve.eval_mulDisjoint hA_pr.1 hB_pr.1 hdisj m
    have hPlo_ev : P_lo.eval m = A_up.eval m * B_lo.eval m - (A_up.eval m - A_lo.eval m) * B_up.eval m := by
      rw [FinDivSieve.eval_sub, FinDivSieve.eval_mulDisjoint hA_pr.1 hB_pr.2.1 hdisj m,
        FinDivSieve.eval_mulDisjoint hA_pr.2.2 hB_pr.1 hdisj m, (hA_ev m).2.2]
    have hPdiff_ev : P_diff.eval m = (A_up.eval m - A_lo.eval m) * B_up.eval m + A_up.eval m * (B_up.eval m - B_lo.eval m) := by
      rw [FinDivSieve.eval_add, FinDivSieve.eval_mulDisjoint hA_pr.2.2 hB_pr.1 hdisj m,
        FinDivSieve.eval_mulDisjoint hA_pr.1 hB_pr.2.2 hdisj m, (hA_ev m).2.2, (hB_ev m).2.2]
    set IA := if ∀ p ∈ P_A, ¬ p ∣ m then (1 : ℝ) else 0
    set IB := if ∀ p ∈ P_B, ¬ p ∣ m then (1 : ℝ) else 0
    have hIA0 : 0 ≤ IA := by dsimp [IA]; split_ifs <;> norm_num
    have hIB0 : 0 ≤ IB := by dsimp [IB]; split_ifs <;> norm_num
    have hAu_nn : 0 ≤ A_up.eval m := hIA0.trans (hA_ev m).2.1
    have hBu_nn : 0 ≤ B_up.eval m := hIB0.trans (hB_ev m).2.1
    rw [hI_eq, hPup_ev, hPlo_ev, hPdiff_ev]
    refine ⟨?_, ?_, by ring⟩
    · have hid : IA * IB - (A_up.eval m * B_lo.eval m - (A_up.eval m - A_lo.eval m) * B_up.eval m) =
          (IA - A_lo.eval m) * B_up.eval m + IA * (IB - B_lo.eval m) +
          (A_up.eval m - IA) * (B_up.eval m - B_lo.eval m) := by ring
      have h1 : 0 ≤ (IA - A_lo.eval m) * B_up.eval m := mul_nonneg (sub_nonneg.mpr (hA_ev m).1) hBu_nn
      have h2 : 0 ≤ IA * (IB - B_lo.eval m) := mul_nonneg hIA0 (sub_nonneg.mpr (hB_ev m).1)
      have h3 : 0 ≤ (A_up.eval m - IA) * (B_up.eval m - B_lo.eval m) :=
        mul_nonneg (sub_nonneg.mpr (hA_ev m).2.1) (sub_nonneg.mpr ((hB_ev m).1.trans (hB_ev m).2.1))
      linarith
    · exact mul_le_mul (hA_ev m).2.1 (hB_ev m).2.1 hIB0 hAu_nn
  · rw [FinDivSieve.main_add, FinDivSieve.main_sub,
      FinDivSieve.main_mulDisjoint hA_pr.1 hB_pr.1 hdisj,
      FinDivSieve.main_mulDisjoint hA_pr.1 hB_pr.2.1 hdisj,
      FinDivSieve.main_mulDisjoint hA_pr.2.2 hB_pr.1 hdisj,
      FinDivSieve.main_mulDisjoint hA_pr.1 hB_pr.2.2 hdisj,
      hA_diff_m, hB_diff_m]
    ring
  · set VA := ∏ p ∈ P_A, (1 - totientInv p)
    set VB := ∏ p ∈ P_B, (1 - totientInv p)
    set gA_up := (A_up.main - VA) / VA
    set gA_lo := (VA - A_lo.main) / VA
    set gB_up := (B_up.main - VB) / VB
    set gB_lo := (VB - B_lo.main) / VB
    have hgA_up_nn : 0 ≤ gA_up := div_nonneg (sub_nonneg.mpr hA_main.1) hVA_pos.le
    have hgA_lo_nn : 0 ≤ gA_lo := div_nonneg (sub_nonneg.mpr hA_main.2.2.1) hVA_pos.le
    have hgB_up_nn : 0 ≤ gB_up := div_nonneg (sub_nonneg.mpr hB_main.1) hVB_pos.le
    have hgB_lo_nn : 0 ≤ gB_lo := div_nonneg (sub_nonneg.mpr hB_main.2.2.1) hVB_pos.le
    have hAup_eq : A_up.main = VA * (1 + gA_up) := by dsimp [gA_up]; field_simp [hVA_pos.ne']; ring
    have hAlo_eq : A_lo.main = VA * (1 - gA_lo) := by dsimp [gA_lo]; field_simp [hVA_pos.ne']; ring
    have hBup_eq : B_up.main = VB * (1 + gB_up) := by dsimp [gB_up]; field_simp [hVB_pos.ne']; ring
    have hBlo_eq : B_lo.main = VB * (1 - gB_lo) := by dsimp [gB_lo]; field_simp [hVB_pos.ne']; ring
    have hPup_m : P_up.main = V * (1 + (gA_up + gB_up + gA_up * gB_up)) := by
      rw [FinDivSieve.main_mulDisjoint hA_pr.1 hB_pr.1 hdisj, hAup_eq, hBup_eq, hV_eq]; ring
    have hPlo_m : P_lo.main = V * (1 - (gA_lo * (1 + gB_up) + gB_lo * (1 + gA_up) + gA_up * gB_up)) := by
      rw [FinDivSieve.main_sub, FinDivSieve.main_mulDisjoint hA_pr.1 hB_pr.2.1 hdisj,
        FinDivSieve.main_mulDisjoint hA_pr.2.2 hB_pr.1 hdisj, hA_diff_m,
        hAup_eq, hAlo_eq, hBup_eq, hBlo_eq, hV_eq]; ring
    have hprod_bd : gA_up * gB_up ≤ (ceilDiv (gAu * gBu) SCALE : ℝ) / (SCALE : ℝ) := by
      have h1 := mul_le_mul hA_main.2.1 hB_main.2.1 hgB_up_nn (div_nonneg (by exact_mod_cast hgAu0) hS.le)
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (gAu * gBu) SCALE_pos) hS.le
      have hrew : ((gAu : ℝ) / (SCALE : ℝ)) * ((gBu : ℝ) / (SCALE : ℝ)) =
          ((gAu * gBu : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) := by push_cast; ring
      exact h1.trans (hrew.le.trans hcd)
    have hterm1 : gA_lo * (1 + gB_up) ≤ (ceilDiv (gAl * (SCALE + gBu)) SCALE : ℝ) / (SCALE : ℝ) := by
      have h1 : 1 + gB_up ≤ ((SCALE + gBu : ℤ) : ℝ) / (SCALE : ℝ) := by
        push_cast; rw [add_div, div_self hS.ne']; linarith [hB_main.2.1]
      have h2 := mul_le_mul hA_main.2.2.2 h1 (by linarith) (div_nonneg (by exact_mod_cast hgAl0) hS.le)
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (gAl * (SCALE + gBu)) SCALE_pos) hS.le
      have hrew : ((gAl : ℝ) / (SCALE : ℝ)) * (((SCALE + gBu : ℤ) : ℝ) / (SCALE : ℝ)) =
          ((gAl * (SCALE + gBu) : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) := by push_cast; ring
      exact h2.trans (hrew.le.trans hcd)
    have hterm2 : gB_lo * (1 + gA_up) ≤ (ceilDiv (gBl * (SCALE + gAu)) SCALE : ℝ) / (SCALE : ℝ) := by
      have h1 : 1 + gA_up ≤ ((SCALE + gAu : ℤ) : ℝ) / (SCALE : ℝ) := by
        push_cast; rw [add_div, div_self hS.ne']; linarith [hA_main.2.1]
      have h2 := mul_le_mul hB_main.2.2.2 h1 (by linarith) (div_nonneg (by exact_mod_cast hgBl0) hS.le)
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (gBl * (SCALE + gAu)) SCALE_pos) hS.le
      have hrew : ((gBl : ℝ) / (SCALE : ℝ)) * (((SCALE + gAu : ℤ) : ℝ) / (SCALE : ℝ)) =
          ((gBl * (SCALE + gAu) : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) := by push_cast; ring
      exact h2.trans (hrew.le.trans hcd)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hPup_m]; nlinarith [mul_nonneg hgA_up_nn hgB_up_nn]
    · have hgap : (P_up.main - V) / V = gA_up + gB_up + gA_up * gB_up := by
        rw [hPup_m]; field_simp [hV_pos.ne']; ring
      rw [hgap]
      have hcast : (newUp : ℝ) / (SCALE : ℝ) = (gAu : ℝ) / (SCALE : ℝ) + (gBu : ℝ) / (SCALE : ℝ) +
          (ceilDiv (gAu * gBu) SCALE : ℝ) / (SCALE : ℝ) := by dsimp [newUp]; push_cast; ring
      linarith [hA_main.2.1, hB_main.2.1, hprod_bd]
    · rw [hPlo_m]
      have hnn : 0 ≤ gA_lo * (1 + gB_up) + gB_lo * (1 + gA_up) + gA_up * gB_up := by nlinarith
      nlinarith
    · have hgap : (V - P_lo.main) / V = gA_lo * (1 + gB_up) + gB_lo * (1 + gA_up) + gA_up * gB_up := by
        rw [hPlo_m]; field_simp [hV_pos.ne']; ring
      rw [hgap]
      have hcast : (newLo : ℝ) / (SCALE : ℝ) =
          (ceilDiv (gAl * (SCALE + gBu)) SCALE : ℝ) / (SCALE : ℝ) +
          (ceilDiv (gBl * (SCALE + gAu)) SCALE : ℝ) / (SCALE : ℝ) +
          (ceilDiv (gAu * gBu) SCALE : ℝ) / (SCALE : ℝ) := by dsimp [newLo]; push_cast; ring
      linarith [hterm1, hterm2, hprod_bd]
  · refine ⟨FinDivSieve.l1_mulDisjoint_le _ _,
      (FinDivSieve.l1_sub_le _ _).trans (add_le_add (FinDivSieve.l1_mulDisjoint_le _ _) (FinDivSieve.l1_mulDisjoint_le _ _)),
      (FinDivSieve.l1_add_le _ _).trans (add_le_add (FinDivSieve.l1_mulDisjoint_le _ _) (FinDivSieve.l1_mulDisjoint_le _ _))⟩
  · refine ⟨FinDivSieve.maxLog_mulDisjoint hA_ml.1 hB_ml.1,
      by simpa using (FinDivSieve.maxLog_sub (FinDivSieve.maxLog_mulDisjoint hA_ml.1 hB_ml.2.1)
        (FinDivSieve.maxLog_mulDisjoint hA_ml.2.2 hB_ml.1)),
      by simpa using (FinDivSieve.maxLog_add (FinDivSieve.maxLog_mulDisjoint hA_ml.2.2 hB_ml.1)
        (FinDivSieve.maxLog_mulDisjoint hA_ml.1 hB_ml.2.2))⟩
  · exact ⟨FinDivSieve.sqfreeSupp_mulDisjoint hA_pr.1 hB_pr.1 hdisj hA_sq.1 hB_sq.1,
      FinDivSieve.wtAbsLeOne_mulDisjoint hA_pr.1 hB_pr.1 hdisj hA_sq.2 hB_sq.2⟩

end BuchstabSwitchingK2.FiniteSlabs
