import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsOriginSieve024
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPActual061
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPLow066
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPRough056

section PsLibPSieve059Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Sieve059
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of HighCenterLoss, HighDiscard, HighAverage, HighMainAux.
section SourceHighCenterLoss

namespace DistributionSieve.High

open Finset Real
open scoped Classical

noncomputable section

def primeMass (t : ℕ) : ℝ := ∑ p ∈ t.primeFactors, (1:ℝ)/p

theorem cast_totient_product (t : ℕ) :
    (t.totient : ℝ) = (t:ℝ) * ∏ p ∈ t.primeFactors, (1-(1:ℝ)/p) := by
  have h := congrArg (fun a : ℚ => (a : ℝ)) (Nat.totient_eq_mul_prod_factors t)
  simpa only [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast,
    Rat.cast_inv, one_div] using h

private theorem one_sub_prod_le_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ}
    (hf : ∀ p ∈ S, f p ∈ Set.Icc 0 1) :
    1 - (∏ p ∈ S, (1-f p)) ≤ ∑ p ∈ S, f p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    rw [prod_insert hp,sum_insert hp]
    have hS : ∀ q ∈ S, f q ∈ Set.Icc 0 1 := fun q hq => hf q (mem_insert_of_mem hq)
    have hP : (∏ q ∈ S, (1-f q)) ≤ 1 := prod_le_one₀ (fun q hq => sub_nonneg.mpr (hS q hq).2)
      (fun q hq => sub_le_self _ (hS q hq).1)
    have hM := mul_le_mul_of_nonneg_left hP (hf p (mem_insert_self ..)).1
    linarith only [ih hS,hM]

private theorem prime_inverse_interval {q p : ℕ} (hp : p ∈ q.primeFactors) :
    (1:ℝ)/p ∈ Set.Icc 0 1 := by
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hp' : 0 < (p:ℝ) := by linarith
  exact ⟨div_nonneg zero_le_one hp'.le,(div_le_one hp').mpr (by linarith)⟩

theorem primeMass_nonneg (t : ℕ) : 0 ≤ primeMass t :=
  sum_nonneg fun _ hp => (prime_inverse_interval hp).1

theorem primeMass_le_card_divisors {t : ℕ} {W : ℝ} (hW : 0 < W)
    (hw : ∀ p ∈ t.primeFactors, W ≤ (p:ℝ)) :
    primeMass t ≤ (t.divisors.card:ℝ)/W := by
  have hsub : t.primeFactors ⊆ t.divisors := by
    intro p hp
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp,by
      intro h
      simp [h] at hp⟩
  calc
    _ ≤ ∑ _p ∈ t.primeFactors, (1:ℝ)/W :=
      sum_le_sum fun p hp => one_div_le_one_div_of_le hW (hw p hp)
    _ = (t.primeFactors.card:ℝ)/W := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) hW.le

theorem totient_mixed {q t : ℕ} (hq : 0 < q) (ht : 0 < t) :
    ((q*t).totient:ℝ) =
      ((q.totient:ℝ)*t) * ∏ p ∈ t.primeFactors \ q.primeFactors, (1-(1:ℝ)/p) := by
  let S := t.primeFactors \ q.primeFactors
  have hS : (q*t).primeFactors = q.primeFactors ∪ S := by
    rw [Nat.primeFactors_mul hq.ne' ht.ne']
    ext p
    simp only [S,mem_union,mem_sdiff]
    tauto
  have hdis : Disjoint q.primeFactors S :=
    disjoint_left.mpr fun p hp hp' => (mem_sdiff.mp hp').2 hp
  rw [cast_totient_product (q*t),hS,prod_union hdis,cast_totient_product q,Nat.cast_mul]
  ring

 
theorem reciprocal_totient_loss {q t : ℕ} (hq : 0<q) (ht : 0<t) :
    (1:ℝ)/((q*t).totient) - 1/((q.totient:ℝ)*t) ∈
      Set.Icc 0 (primeMass t/((q*t).totient:ℝ)) := by
  let S := t.primeFactors \ q.primeFactors
  let P : ℝ := ∏ p ∈ S, (1-(1:ℝ)/p)
  let D : ℝ := (q*t).totient
  let D₀ : ℝ := (q.totient:ℝ)*t
  have hD : 0 < D := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos hq ht))
  have hD₀ : 0 < D₀ := mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)) (Nat.cast_pos.mpr ht)
  have he : D = D₀*P := totient_mixed hq ht
  have hP : P ≤ 1 := prod_le_one₀
    (fun p hp => sub_nonneg.mpr (prime_inverse_interval (mem_sdiff.mp hp).1).2)
    (fun p hp => sub_le_self _ (prime_inverse_interval (mem_sdiff.mp hp).1).1)
  have hP' : 1-P ≤ primeMass t := by
    refine (one_sub_prod_le_sum S (fun p hp => prime_inverse_interval (mem_sdiff.mp hp).1)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (sdiff_subset) (fun p hp _ => (prime_inverse_interval hp).1)
  have he' : (1:ℝ)/D - 1/D₀ = (1-P)/D := by
    field_simp [hD.ne',hD₀.ne']; nlinarith only [he]
  change (1:ℝ)/D - 1/D₀ ∈ Set.Icc 0 (primeMass t/D)
  rw [he']
  exact ⟨div_nonneg (sub_nonneg.mpr hP) hD.le,div_le_div_of_nonneg_right hP' hD.le⟩

theorem count_bad_coprime {U t : ℕ} (ht : 0<t) :
    (((Icc 1 U).filter (fun m => ¬ m.Coprime t)).card:ℝ) ≤ (U:ℝ)*primeMass t := by
  let M := (Icc 1 U).filter (fun m => ¬ m.Coprime t)
  let F := fun p : ℕ => (Icc 1 U).filter (fun m => p ∣ m)
  have hsub : M ⊆ t.primeFactors.biUnion F := by
    intro m hm
    obtain ⟨hl,hc⟩ := mem_filter.mp hm
    obtain ⟨p,hp,hpm,hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact mem_biUnion.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpt,ht.ne'⟩,mem_filter.mpr ⟨hl,hpm⟩⟩
  have hcard (p : ℕ) : (F p).card = U/p := by
    have he : F p = (range (U+1)).filter (fun m => m ≠ 0 ∧ p ∣ m) := by
      ext m
      simp only [F,mem_filter,mem_Icc,mem_range]
      constructor
      · exact fun ⟨⟨h₁,h₂⟩,h₃⟩ => ⟨by omega,by omega,h₃⟩
      · exact fun ⟨h₁,h₂,h₃⟩ => ⟨⟨by omega,by omega⟩,h₃⟩
    rw [he]
    exact Nat.card_multiples' ..
  have h' := (card_le_card hsub).trans card_biUnion_le
  change M.card ≤ ∑ p ∈ t.primeFactors, (F p).card at h'
  simp_rw [hcard] at h'
  calc
    _ ≤ (∑ p ∈ t.primeFactors, ((U/p:ℕ):ℝ)) := by exact_mod_cast h'
    _ ≤ ∑ p ∈ t.primeFactors, (U:ℝ)/p := sum_le_sum fun _ _ => Nat.cast_div_le
    _ = _ := by unfold primeMass; rw [mul_sum]; simp_rw [mul_one_div]

 
theorem sum_center_loss (M : Finset ℕ) {U q t : ℕ} (hM : M ⊆ Icc 1 U)
    (hq : 0 < q) (ht : 0 < t) :
    (∑ m ∈ M, |(if m.Coprime t then (1:ℝ)/((q*t).totient) else 0) -
      1/((q.totient:ℝ)*t)|) ≤ (2*(U:ℝ))*primeMass t/((q*t).totient:ℝ) := by
  let d : ℝ := (q*t).totient
  let d₀ : ℝ := (q.totient:ℝ)*t
  let c : ℝ := primeMass t / d
  have hd : 0 < d := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos hq ht))
  have hd₀ : 0 < d₀ := mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)) (Nat.cast_pos.mpr ht)
  have hc : 0 ≤ c := div_nonneg (primeMass_nonneg t) hd.le
  obtain ⟨hdiff,hB⟩ := reciprocal_totient_loss hq ht
  change 0 ≤ 1/d - 1/d₀ at hdiff
  change 1/d - 1/d₀ ≤ c at hB
  have hpoint (m : ℕ) :
      |(if m.Coprime t then 1/d else 0) - 1/d₀| ≤
        c + if ¬m.Coprime t then 1/d else 0 := by
    by_cases h : m.Coprime t
    · rw [ite_eq_left h,ite_eq_right (not_not_intro h),add_zero,abs_of_nonneg hdiff]
      exact hB
    · simp only [h,ite_false,not_false_eq_true,ite_true,zero_sub,abs_neg,
        abs_of_nonneg (div_nonneg zero_le_one hd₀.le)]
      linarith only [hc,hdiff]
  have hCard : (M.card:ℝ) ≤ U := by
    have h := card_le_card hM
    rw [Nat.card_Icc] at h
    exact_mod_cast (show M.card ≤ U by omega)
  have hCoprime : ((M.filter (fun m => ¬m.Coprime t)).card:ℝ) ≤ (U:ℝ)*primeMass t :=
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hM))).trans (count_bad_coprime ht)
  calc
    _ ≤ ∑ m ∈ M, (c + if ¬m.Coprime t then 1/d else 0) := sum_le_sum fun m _ => hpoint m
    _ = (M.card:ℝ)*c + (M.filter (fun m => ¬m.Coprime t)).card*(1/d) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ (U:ℝ)*c + ((U:ℝ)*primeMass t)*(1/d) := add_le_add
      (mul_le_mul_of_nonneg_right hCard hc)
      (mul_le_mul_of_nonneg_right hCoprime (div_nonneg zero_le_one hd.le))
    _ = _ := by dsimp [c,d]; ring

end
end DistributionSieve.High

end SourceHighCenterLoss

section SourceHighDiscard

namespace DistributionSieve.High

open Finset
open scoped Classical

noncomputable section

 
def badAuxiliary (A T R : Finset ℕ) (m i : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (A ×ˢ (T ×ˢ R)).filter (fun p => p.1*p.2.1 ∣ m*i+2 ∧ p.2.2 ∣ p.1*p.2.1*i)

theorem badAuxiliary_subset (A T R : Finset ℕ) {m i : ℕ} (hm : 0 < m) (hi : 0 < i) :
    badAuxiliary A T R m i ⊆
      (m*i+2).divisors ×ˢ ((m*i+2).divisors ×ˢ ((m*i+2)*(m*i)).divisors) := by
  intro p hp
  obtain ⟨_,hqt,he⟩ := mem_filter.mp hp
  have hz : 0 < m*i := Nat.mul_pos hm hi
  have hz' : 0 < m*i+2 := by omega
  have hq : p.1 ∣ m*i+2 := (dvd_mul_right p.1 p.2.1).trans hqt
  have ht : p.2.1 ∣ m*i+2 := (dvd_mul_left p.2.1 p.1).trans hqt
  have hi' : i ∣ m*i := dvd_mul_left i m
  have he' : p.2.2 ∣ (m*i+2)*(m*i) := he.trans (Nat.mul_dvd_mul hqt hi')
  exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hq,hz'.ne'⟩,
    mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ht,hz'.ne'⟩,
      Nat.mem_divisors.mpr ⟨he',(Nat.mul_pos hz' hz).ne'⟩⟩⟩

theorem card_badAuxiliary_le (A T R : Finset ℕ) {m i : ℕ} (hm : 0 < m) (hi : 0 < i) :
    (badAuxiliary A T R m i).card ≤
      (m*i+2).divisors.card^2 * ((m*i+2)*(m*i)).divisors.card := by
  apply (card_le_card (badAuxiliary_subset A T R hm hi)).trans_eq
  rw [card_product,card_product,pow_two,mul_assoc]

theorem norm_sum_badAuxiliary_le (A T R M I : Finset ℕ)
    (hm : ∀ m ∈ M, 0 < m) (hi : ∀ i ∈ I, 0 < i)
    (g : ℕ → ℕ → (ℕ × ℕ × ℕ) → ℂ) {C D : ℝ} (hC : 0 ≤ C)
    (hg : ∀ m ∈ M, ∀ i ∈ I, ∀ p ∈ badAuxiliary A T R m i, ‖g m i p‖ ≤ C)
    (hD : ∀ m ∈ M, ∀ i ∈ I,
      ((m*i+2).divisors.card:ℝ) ≤ D ∧ (((m*i+2)*(m*i)).divisors.card:ℝ) ≤ D) :
    ‖∑ m ∈ M, ∑ i ∈ I, ∑ p ∈ badAuxiliary A T R m i, g m i p‖ ≤
      (M.card:ℝ)*I.card*(D^3*C) := by
  have hRow (m : ℕ) (hM : m ∈ M) (i : ℕ) (hI : i ∈ I) :
      ‖∑ p ∈ badAuxiliary A T R m i, g m i p‖ ≤ D^3*C := by
    have hcard : ((badAuxiliary A T R m i).card:ℝ) ≤
        ((m*i+2).divisors.card:ℝ)^2 * (((m*i+2)*(m*i)).divisors.card:ℝ) := by
      exact_mod_cast card_badAuxiliary_le A T R (hm m hM) (hi i hI)
    obtain ⟨h₁,h₂⟩ := hD m hM i hI
    have hD' : 0 ≤ D := (Nat.cast_nonneg _).trans h₁
    have hD₃ : ((m*i+2).divisors.card:ℝ)^2 * (((m*i+2)*(m*i)).divisors.card:ℝ) ≤ D^3 := by
      rw [pow_succ D 2]
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ _) h₂ (Nat.cast_nonneg _) (by positivity)
    calc
      _ ≤ ∑ p ∈ badAuxiliary A T R m i, ‖g m i p‖ := norm_sum_le ..
      _ ≤ ∑ _p ∈ badAuxiliary A T R m i, C := sum_le_sum (hg m hM i hI)
      _ = ((badAuxiliary A T R m i).card:ℝ)*C := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcard.trans hD₃) hC
  calc
    _ ≤ ∑ m ∈ M, ‖∑ i ∈ I, ∑ p ∈ badAuxiliary A T R m i, g m i p‖ := norm_sum_le ..
    _ ≤ ∑ m ∈ M, ∑ i ∈ I, D^3*C := by
      refine sum_le_sum fun m hm => (norm_sum_le ..).trans (sum_le_sum (hRow m hm))
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

theorem norm_average_badAuxiliary_le (A T R M I : Finset ℕ)
    (hm : ∀ m ∈ M, 0 < m) (hi : ∀ i ∈ I, 0 < i)
    (g : ℕ → ℕ → (ℕ × ℕ × ℕ) → ℂ) {C D : ℝ} (hC : 0 ≤ C)
    (hg : ∀ m ∈ M, ∀ i ∈ I, ∀ p ∈ badAuxiliary A T R m i, ‖g m i p‖ ≤ C)
    (hD : ∀ m ∈ M, ∀ i ∈ I,
      ((m*i+2).divisors.card:ℝ) ≤ D ∧ (((m*i+2)*(m*i)).divisors.card:ℝ) ≤ D) :
    ‖(∑ m ∈ M, ∑ i ∈ I, ∑ p ∈ badAuxiliary A T R m i, g m i p)/(R.card:ℂ)‖ ≤
      ((M.card:ℝ)*I.card*(D^3*C))/(R.card:ℝ) := by
  rw [norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_badAuxiliary_le A T R M I hm hi g hC hg hD)
    (Nat.cast_nonneg _)

end
end DistributionSieve.High

end SourceHighDiscard

section SourceHighAverage

namespace DistributionSieve.High

open Finset Goldbach.Dyadic2k.HighModulus TwinSwitch.ETwo
open scoped Classical

noncomputable section

def shortRow (N : ℕ) : Finset ℕ := Ioc N (2*N)
def longRow (M : ℕ) : Finset ℕ := (Ioc M (2*M)).filter Odd
def sharpMods (Q : ℕ) : Finset ℕ := (Icc Q (2*Q)).filter Odd

def accepted (q t i e : ℕ) : Prop := q.Coprime e ∧ i.Coprime e ∧ t.Coprime e

def cellSum (M N : ℕ) (Q T : Finset ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ)
    (K : ℕ → ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ m ∈ longRow M, ∑ i ∈ shortRow N, ∑ q ∈ Q, ∑ t ∈ T,
    (B m:ℂ)*(F i:ℂ)*α q*β t*K q t m i

def exactColumn (M N : ℕ) (Q T : Finset ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ) : ℂ :=
  cellSum M N Q T α β B F
    (fun q t m i => (if q*t ∣ m*i+2 then 1 else 0) - (exactMain q t m i : ℂ))

def rowColumn (M N : ℕ) (Q T : Finset ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ) (e : ℕ) : ℂ :=
  cellSum M N Q T α β B F
    (fun q t m i => if accepted q t i e then (rowKernel q t m i:ℂ) else 0)

def mainColumn (M N : ℕ) (Q T : Finset ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ) : ℂ :=
  cellSum M N Q T α β B F (fun q t m i => ((rowMain q t m i - exactMain q t m i : ℝ):ℂ))

def discardedCount (M N : ℕ) (Q T : Finset ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ) (e : ℕ) : ℂ :=
  cellSum M N Q T α β B F
    (fun q t m i => if ¬ accepted q t i e ∧ q*t ∣ m*i+2 then 1 else 0)

def discardedMain (M N : ℕ) (Q T : Finset ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ) (e : ℕ) : ℂ :=
  cellSum M N Q T α β B F
    (fun q t m i => if ¬ accepted q t i e then (rowMain q t m i:ℂ) else 0)

theorem exactMain_sub_rowMain {q t m i : ℕ} :
    |exactMain q t m i - rowMain q t m i| ≤
      |(if m.Coprime t then (1:ℝ)/((q*t).totient) else 0) - 1/((q.totient:ℝ)*t)| := by
  unfold exactMain rowMain
  simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right]
  by_cases h : m.Coprime q ∧ i.Coprime q ∧ i.Coprime t
  · obtain ⟨hm,hi,ht⟩ := h
    by_cases ht' : m.Coprime t
    · rw [ite_eq_left ⟨⟨hm,hi⟩,ht',ht⟩,ite_eq_left ⟨hm,hi,ht⟩,ite_eq_left ht']
    · rw [ite_eq_right (fun hh => ht' hh.2.1),ite_eq_left ⟨hm,hi,ht⟩,ite_eq_right ht']
  · rw [ite_eq_right h, ite_eq_right (fun hh => h ⟨hh.1.1,hh.1.2,hh.2.2⟩), sub_self, abs_zero]
    exact abs_nonneg _

theorem cellSum_sub {M N : ℕ} {Q T : Finset ℕ} {α β : ℕ → ℂ} {B F : ℕ → ℝ}
    (K L : ℕ → ℕ → ℕ → ℕ → ℂ) :
    cellSum M N Q T α β B F (fun q t m i => K q t m i - L q t m i) =
      cellSum M N Q T α β B F K - cellSum M N Q T α β B F L := by
  unfold cellSum
  simp only [mul_sub,sum_sub_distrib]

theorem cellSum_add {M N : ℕ} {Q T : Finset ℕ} {α β : ℕ → ℂ} {B F : ℕ → ℝ}
    (K L : ℕ → ℕ → ℕ → ℕ → ℂ) :
    cellSum M N Q T α β B F (fun q t m i => K q t m i + L q t m i) =
      cellSum M N Q T α β B F K + cellSum M N Q T α β B F L := by
  unfold cellSum
  simp only [mul_add,sum_add_distrib]

theorem exact_sub_row (M N : ℕ) (Q T : Finset ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ) (e : ℕ) :
    exactColumn M N Q T α β B F - rowColumn M N Q T α β B F e =
      mainColumn M N Q T α β B F + discardedCount M N Q T α β B F e -
        discardedMain M N Q T α β B F e := by
  unfold exactColumn rowColumn mainColumn discardedCount discardedMain
  rw [← cellSum_sub, ← cellSum_add, ← cellSum_sub]
  apply congrArg (cellSum M N Q T α β B F)
  funext q t m i
  unfold rowKernel
  by_cases h : accepted q t i e <;> by_cases hh : q*t ∣ m*i+2 <;> simp [h,hh] <;> ring

theorem exactColumn_eq_rect {M N : ℕ} (Q T : Finset ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ)
    (hq : ∀ q ∈ Q, 0 < q) (ht : ∀ t ∈ T, 0 < t) :
    exactColumn M N Q T α β B F =
      ∑ q ∈ Q, ∑ t ∈ T, α q * β t *
        (∑ m ∈ longRow M, ∑ i ∈ shortRow N, B m * F i *
          hbKernel (Prime.residue (q*t)) (q*t) (m*i) : ℝ) := by
  unfold exactColumn cellSum
  simp only [Complex.ofReal_sum,mul_sum]
  let g (m i q t : ℕ) : ℂ :=
    (B m:ℂ)*(F i:ℂ)*α q*β t*((if q*t ∣ m*i+2 then 1 else 0) - (exactMain q t m i:ℂ))
  have hswap : (∑ m ∈ longRow M, ∑ i ∈ shortRow N, ∑ q ∈ Q, ∑ t ∈ T, g m i q t) =
      ∑ q ∈ Q, ∑ t ∈ T, ∑ m ∈ longRow M, ∑ i ∈ shortRow N, g m i q t := by
    calc
      _ = ∑ m ∈ longRow M, ∑ q ∈ Q, ∑ t ∈ T, ∑ i ∈ shortRow N, g m i q t := by
        apply sum_congr rfl
        intro m _
        calc
          _ = ∑ q ∈ Q, ∑ i ∈ shortRow N, ∑ t ∈ T, g m i q t := sum_comm
          _ = _ := sum_congr rfl fun _ _ => sum_comm
      _ = ∑ q ∈ Q, ∑ m ∈ longRow M, ∑ t ∈ T, ∑ i ∈ shortRow N, g m i q t := sum_comm
      _ = _ := sum_congr rfl fun _ _ => sum_comm
  change (∑ m ∈ longRow M, ∑ i ∈ shortRow N, ∑ q ∈ Q, ∑ t ∈ T, g m i q t) = _
  rw [hswap]
  apply sum_congr rfl
  intro q hq'
  apply sum_congr rfl
  intro t ht'
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro i _
  unfold g
  simp only [hbKernel, ← Prime.dvd_shift_iff (Nat.mul_pos (hq q hq') (ht t ht'))]
  unfold exactMain
  push_cast
  by_cases h : q*t ∣ m*i+2 <;> by_cases h' : (m*i).Coprime (q*t) <;> simp [h,h'] <;> ring

set_option maxHeartbeats 1000000 in
theorem rowColumn_eq {M N : ℕ} (Q T : Finset ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ) {e : ℕ} (he : 0<e) :
    rowColumn M N Q T α β B F e =
      ∑ q ∈ Q, ∑ m ∈ longRow M,
        ∑ v ∈ range e, if q.Coprime e then α q * (B m:ℂ) *
          (count N T β F e q v m - center N T β F e q v m) else 0 := by
  unfold rowColumn cellSum
  have hswap : (∑ m ∈ longRow M, ∑ i ∈ shortRow N, ∑ q ∈ Q, ∑ t ∈ T,
      (B m:ℂ)*(F i:ℂ)*α q*β t*(if accepted q t i e then (rowKernel q t m i:ℂ) else 0)) =
    ∑ q ∈ Q, ∑ m ∈ longRow M, ∑ i ∈ shortRow N, ∑ t ∈ T,
      (B m:ℂ)*(F i:ℂ)*α q*β t*(if accepted q t i e then (rowKernel q t m i:ℂ) else 0) := by
    calc
      _ = ∑ m ∈ longRow M, ∑ q ∈ Q, ∑ i ∈ shortRow N, ∑ t ∈ T,
          (B m:ℂ)*(F i:ℂ)*α q*β t*(if accepted q t i e then (rowKernel q t m i:ℂ) else 0) :=
        sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  rw [hswap]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro m _
  by_cases hq : q.Coprime e
  · simp only [ite_eq_left hq,← mul_sum,sum_centered_rows he]
    rw [mul_sum,shortRow,Finset.sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : i.Coprime e
    · rw [ite_eq_left hi,mul_sum,inner,Finset.sum_filter]
      apply sum_congr rfl
      intro t _
      by_cases ht : t.Coprime e
      · have hy : accepted q t i e := ⟨hq,hi,ht⟩
        rw [ite_eq_left hy,ite_eq_left ht]
        ring
      · rw [ite_eq_right (fun h : accepted q t i e => ht h.2.2),ite_eq_right ht,mul_zero]
    · rw [ite_eq_right hi]
      exact sum_eq_zero fun t _ => by
        rw [ite_eq_right (fun h : accepted q t i e => hi h.2.1),mul_zero]
  · simp only [ite_eq_right hq,sum_const_zero]
    exact sum_eq_zero fun i _ => sum_eq_zero fun t _ => by
      rw [ite_eq_right (fun h : accepted q t i e => hq h.1),mul_zero]

end
end DistributionSieve.High

end SourceHighAverage

section SourceHighMainAux

namespace DistributionSieve.High

open Finset
open scoped Classical

noncomputable section

theorem totient_ratio_le_divisors {n : ℕ} (hn : 0 < n) :
    (n:ℝ)/(n.totient:ℝ) ≤ n.divisors.card := by
  rw [cast_totient_product n]
  have hF (p : ℕ) (hp : p ∈ n.primeFactors) : (1:ℝ)/2 ≤ 1 - (1:ℝ)/p := by
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hp']
  let R : ℝ := ∏ p ∈ n.primeFactors, (1-(1:ℝ)/p)
  have hR0 : 0 < R := prod_pos fun p hp => (by norm_num : (0:ℝ)<1/2).trans_le (hF p hp)
  have hc : (n:ℝ)/(n*R) = R⁻¹ := by
    have h₀ : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    field_simp
  change (n:ℝ)/(n*R) ≤ _
  rw [hc]
  have hC : (1/2:ℝ)^n.primeFactors.card ≤ R := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by norm_num) hF
  have h₂ : (2:ℝ)^n.primeFactors.card ≤ n.divisors.card := by
    rw [Nat.card_divisors hn.ne', ← prod_const]
    exact_mod_cast (show (∏ _p ∈ n.primeFactors, (2:ℕ)) ≤ _ from
      prod_le_prod fun p hp => by
        have h := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.ne'
          (Nat.dvd_of_mem_primeFactors hp)
        omega)
  have hP := inv_le_inv₀ hR0 (by positivity : (0:ℝ)<(1/2:ℝ)^n.primeFactors.card) |>.mpr hC
  have hP' : R⁻¹ ≤ (2:ℝ)^n.primeFactors.card := by
    simpa only [one_div,inv_pow,inv_inv] using hP
  exact hP'.trans h₂

theorem accepted_drop {E e q t i : ℕ} (he : e ∈ aux E) (h : ¬accepted q t i e) :
    E ≠ 1 ∧ e.Prime ∧ E < e ∧ e ∣ q*t*i := by
  unfold aux at he
  split_ifs at he with hE
  · have he' : e=1 := mem_singleton.mp he
    subst e
    exact False.elim (h (by simp [accepted]))
  · obtain ⟨he',heP⟩ := mem_filter.mp he
    exact ⟨hE,heP,(mem_Ioc.mp he').1,not_not.mp ((coprime_conditions_iff heP).not.mp h)⟩

theorem bad_with_aux_subset {E : ℕ} (A T : Finset ℕ) {m i : ℕ}
    (hm : 0 < m) (hi : 0 < i) :
    (∑ q ∈ A, ∑ t ∈ T, ∑ e ∈ aux E,
      if ¬ accepted q t i e ∧ q*t ∣ m*i+2 then (1:ℝ) else 0) ≤
    ((m*i+2).divisors.card:ℝ)^2 * (((m*i+2)*(m*i)).divisors.card:ℝ) := by
  have h : (∑ q ∈ A, ∑ t ∈ T, ∑ e ∈ aux E,
      if ¬ accepted q t i e ∧ q*t ∣ m*i+2 then (1:ℝ) else 0) ≤
      ((badAuxiliary A T (aux E) m i).card:ℝ) := by
    rw [card_eq_sum_ones]
    push_cast
    unfold badAuxiliary
    simp only [Finset.sum_filter, Finset.sum_product]
    refine sum_le_sum fun q _ => sum_le_sum fun t _ => sum_le_sum fun e he => ?_
    split_ifs with hh hh'
    · exact le_rfl
    · exact False.elim (hh' ⟨hh.2,(accepted_drop he hh.1).2.2.2⟩)
    · norm_num
    · exact le_rfl
  exact h.trans (by exact_mod_cast card_badAuxiliary_le A T (aux E) hm hi)

private theorem mod_prod_qti_nonzero {q t i : ℕ} (hq : 0 < q) (ht : 0 < t) (hi : 0 < i) :
    q*t*i ≠ 0 := (Nat.mul_pos (Nat.mul_pos hq ht) hi).ne'

theorem card_rejected {E q t i : ℕ} (hq : 0 < q) (ht : 0 < t) (hi : 0 < i) :
    ((aux E).filter (fun e => ¬ accepted q t i e)).card ≤ (q*t*i).divisors.card := by
  apply card_le_card
  intro e he
  obtain ⟨he,h⟩ := mem_filter.mp he
  exact Nat.mem_divisors.mpr ⟨(accepted_drop he h).2.2.2, mod_prod_qti_nonzero hq ht hi⟩

theorem card_rejected_one {q t i : ℕ} :
    ((aux 1).filter (fun e => ¬ accepted q t i e)).card = 0 := by simp [aux,accepted]

end
end DistributionSieve.High

end SourceHighMainAux

end PsLibPSieve059Scope

section PsLibPCs060Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Cs060
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of CsCorrection, CsCompare, CsGap, CsCauchy, CsFinal.
section SourceCsCorrection

noncomputable section
open Finset Real DistributionSieve.High
open scoped Classical

namespace Pascal.CS

lemma gap_sq {q t m i : ℕ} (hq : 0 < q) (ht : 0 < t) :
    |exactMain q t m i - rowMain q t m i| ^ 2 ≤
    (1:ℝ)/(q*t).totient * |(if m.Coprime t then (1:ℝ)/((q*t).totient) else 0) -
      1/((q.totient:ℝ)*t)| := by
  let x : ℝ := 1/((q*t).totient:ℝ)
  let y : ℝ := 1/((q.totient:ℝ)*t)
  have hxy : y ≤ x := sub_nonneg.mp (reciprocal_totient_loss hq ht).1
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have h : |(if m.Coprime t then x else 0)-y| ≤ x := by
    split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [pow_two]
  exact mul_le_mul (exactMain_sub_rowMain.trans h) exactMain_sub_rowMain (abs_nonneg _) hx

lemma gap_total {H M q t W K : ℕ} (hl : 24576 ≤ log H)
    (hq : 0 < q) (ht : 0 < t) (hK : 2*W ≤ K)
    (hr : Pascal.RoughAt (log H ^ K) t) (i : ℕ) :
    (∑ m ∈ Ioc M (2*M), |exactMain q t m i - rowMain q t m i| ^ 2) ≤
      M * (2*(t.divisors.card:ℝ)/((q*t).totient * log H ^ W))^2 := by
  have hl₁ : 1 ≤ log H := by linarith
  have hl₀ : 0 < log H := zero_lt_one.trans_le hl₁
  have ht₁ : (1:ℝ) ≤ t.divisors.card := by
    exact_mod_cast card_pos.mpr ⟨t,Nat.mem_divisors_self _ ht.ne'⟩
  have hs : Ioc M (2*M) ⊆ Icc 1 (2*M) := fun m hm =>
    mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hm).1,(mem_Ioc.mp hm).2⟩
  have hpm : primeMass t ≤ (t.divisors.card:ℝ)^2/(log H ^ W)^2 := by
    refine (primeMass_le_card_divisors (t:=t) (W:=log H ^ K) (by positivity)
      (fun p hp => hr p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))).trans ?_
    refine div_le_div₀ (by positivity) (le_self_pow₀ ht₁ (by decide : (2:ℕ) ≠ 0)) (by positivity) ?_
    rw [← pow_mul,mul_comm W]
    exact pow_le_pow_right₀ hl₁ hK
  refine (sum_le_sum fun m _ => gap_sq (i:=i) (m:=m) hq ht).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_center_loss _ hs hq ht) (by positivity)).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpm (by positivity)) (Nat.cast_nonneg _)) (by positivity)).trans_eq ?_
  ring

lemma weighted_gap {H M q t W K : ℕ} (hl : 24576 ≤ log H) (hM : 0 < M) (hMH : M ≤ H)
    (hq : 0 < q) (ht : 0 < t) (hK : 2*W ≤ K)
    (hr : Pascal.RoughAt (log H ^ K) t) (G : ℕ → ℝ)
    (hG : ∀ m ∈ Ioc M (2*M), |G m| ≤ (log H*(m.divisors.card:ℝ))^6) (i : ℕ) :
    (∑ m ∈ Ioc M (2*M), |G m| * |exactMain q t m i - rowMain q t m i|) ≤
      M * log H ^ longCost * (2*(t.divisors.card:ℝ)/((q*t).totient * log H ^ W)) := by
  have hn := log_natCast_nonneg H
  refine le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_) (by positivity)
  refine (mul_le_mul (weight_sq hl hM hMH G hG) (gap_total (M:=M) hl hq ht hK hr i)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow,mul_pow]
  ring

lemma totient_inverse {q t : ℕ} (hq : 0 < q) (ht : 0 < t) :
    (1:ℝ)/(q*t).totient ≤ ((q.divisors.card:ℝ)/q) * ((t.divisors.card:ℝ)/t) := by
  have htau : ((q*t).divisors.card:ℝ) ≤ (q.divisors.card:ℝ) * t.divisors.card := by
    rw [← Nat.cast_mul,Nat.divisors_mul]
    exact Nat.cast_le.mpr card_mul_le
  have h := (totient_ratio_le_divisors (Nat.mul_pos hq ht)).trans htau
  rw [Nat.cast_mul] at h
  rw [div_mul_div_comm,le_div_iff₀ (by positivity),div_mul_eq_mul_div,one_mul]
  exact h

end Pascal.CS
end

end SourceCsCorrection

section SourceCsCompare

noncomputable section
open Finset Real TwinSwitch.Disp
open scoped Classical

namespace Pascal.CS

def base (M N : ℕ) (L : ℝ) (W : ℕ) : ℝ :=
  2 * M * N * L ^ (longCost+longCost) / L ^ W

lemma base_nonneg (M N H W : ℕ) : 0 ≤ base M N (log H) W := by
  have h := log_natCast_nonneg H
  unfold base
  positivity

lemma rectangle_gap {H M N q t W K : ℕ} (hl : 24576 ≤ log H)
    (hM : 0 < M) (hN : 0 < N) (hmn : M*N ≤ H)
    (hq : 0 < q) (ht : 0 < t) (hK : 2*W ≤ K) (hr : RoughAt (log H ^ K) t)
    (a : ℕ) (G F : ℕ → ℝ)
    (hG : ∀ m ∈ Ioc M (2*M), |G m| ≤ (log H*(m.divisors.card:ℝ))^6)
    (hF : ∀ i ∈ Ioc N (2*N), |F i| ≤ (log H*(i.divisors.card:ℝ))^6) :
    |Prime.rectangle a (q*t) M N G F - rowRect a q t M N G F| ≤
      base M N (log H) W * ((q.divisors.card:ℝ)/q) * ((t.divisors.card:ℝ)^2/t) := by
  have hn := log_natCast_nonneg H
  have h₁ := (Nat.le_mul_of_pos_right M hN).trans hmn
  have h₂ := (Nat.le_mul_of_pos_left N hM).trans hmn
  refine (rectangle_diff a q t M N G F).trans ?_
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (weighted_gap hl hM h₁ hq ht hK hr G hG i) (abs_nonneg (F i))).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (weight_sum hl hN h₂ F hF) (by positivity)).trans ?_
  calc
    _ = (base M N (log H) W * t.divisors.card) * ((1:ℝ)/(q*t).totient) := by
      unfold base
      rw [pow_add]
      ring
    _ ≤ (base M N (log H) W * t.divisors.card) *
        (((q.divisors.card:ℝ)/q) * ((t.divisors.card:ℝ)/t)) :=
      mul_le_mul_of_nonneg_left (totient_inverse hq ht)
        (mul_nonneg (base_nonneg ..) (Nat.cast_nonneg _))
    _ = _ := by ring

lemma column_gap {H M N R S q W K J : ℕ} (hl : 24576 ≤ log H)
    (hM : 0 < M) (hN : 0 < N) (hmn : M*N ≤ H) (htop : 4*(R*S) ≤ H)
    (hq : 0 < q) (hK : 2*W ≤ K) (a : ℕ) (β : ℕ → ℂ) (G F : ℕ → ℝ)
    (hβ : ColumnWeight H R S J K β)
    (hG : ∀ m ∈ Ioc M (2*M), |G m| ≤ (log H*(m.divisors.card:ℝ))^6)
    (hF : ∀ i ∈ Ioc N (2*N), |F i| ≤ (log H*(i.divisors.card:ℝ))^6) :
    ‖(∑ t ∈ bulkT R S, β t * (Prime.rectangle a (q*t) M N G F:ℂ)) -
      rowValue a M N (bulkT R S) β G F q‖ ≤
      (base M N (log H) W * log H ^ cost (J+2)) * ((q.divisors.card:ℝ)/q) := by
  have hn := log_natCast_nonneg H
  have hbn := base_nonneg M N H W
  have hs : bulkT R S ⊆ Icc 1 (2*H) := by
    intro t ht
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ht
    exact mem_Icc.mpr ⟨h₂.pos,(mem_Icc.mp h₁).2.trans (by omega)⟩
  rw [row_eq,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ t ∈ bulkT R S, (base M N (log H) W * ((q.divisors.card:ℝ)/q)) *
          ((t.divisors.card:ℝ)^(J+2)/t) := by
      refine sum_le_sum fun t ht => ?_
      by_cases hb : β t = 0
      · rw [hb,zero_mul,zero_mul,sub_zero,norm_zero]
        positivity
      rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      refine (mul_le_mul (hβ.size t ht)
        (rectangle_gap hl hM hN hmn hq (mem_filter.mp ht).2.pos hK (hβ.rough t ht hb) a G F hG hF)
        (abs_nonneg _) (by positivity)).trans_eq ?_
      rw [pow_add]
      ring
    _ ≤ _ := by
      rw [← mul_sum,mul_right_comm (base M N (log H) W) (log H ^ cost (J+2))]
      exact mul_le_mul_of_nonneg_left
        (divisor_ratio_sum hl ((Nat.mul_pos hM hN).trans_le hmn) _ hs (J+2)) (by positivity)

end Pascal.CS
end

end SourceCsCompare

section SourceCsGap

noncomputable section
open Finset Real TwinSwitch.Disp
open scoped Classical

namespace Pascal.CS

def gapCost (A J B : ℕ) := longCost + longCost + cost (J+2) + cost (B+1) + 1 + A

lemma gap_save {M N H : ℕ} (hl : 24576 ≤ log H) (hmn : M*N ≤ H) (A J B : ℕ) :
    base M N (log H) (gapCost A J B) * log H ^ cost (J+2) * log H ^ cost (B+1) ≤
      (H:ℝ)/log H ^ A := by
  have hp : 0 < log H := by linarith
  have h₂ : (2:ℝ) ≤ log H := by linarith
  have hm : (M:ℝ)*N ≤ H := by exact_mod_cast hmn
  calc
    _ = (2:ℝ) * ((M:ℝ)*N) / (log H * log H ^ A) := by
      unfold base gapCost
      simp only [pow_add,pow_one]
      field_simp
    _ ≤ log H * H / (log H * log H ^ A) := by gcongr
    _ = _ := by field_simp

lemma gap_group {ι : Type} [DecidableEq ι] {H M N Q R S K A J B : ℕ}
    (hl : 24576 ≤ log H) (hM : 0 < M) (hN : 0 < N) (hmn : M*N ≤ H)
    (hQ : 0 < Q) (hQH : Q ≤ H) (htop : 4*(R*S) ≤ H)
    (hK : 2*gapCost A J B ≤ K) (a : ℕ)
    (I : Finset ι) (mods : ι → Finset ℕ) (hW : ∀ b ∈ I, mods b ⊆ Icc Q (2*Q))
    (hmult : ∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B)
    (β : ι → ℕ → ℂ) (G F : ℕ → ℝ)
    (hβ : ∀ b ∈ I, ColumnWeight H R S J K (β b))
    (hG : ∀ m ∈ Ioc M (2*M), |G m| ≤ (log H*(m.divisors.card:ℝ))^6)
    (hF : ∀ i ∈ Ioc N (2*N), |F i| ≤ (log H*(i.divisors.card:ℝ))^6) :
    (∑ b ∈ I,∑ q ∈ mods b,
      ‖(∑ t ∈ bulkT R S, β b t * (Prime.rectangle a (q*t) M N G F:ℂ)) -
        rowValue a M N (bulkT R S) (β b) G F q‖) ≤ (H:ℝ)/log H ^ A := by
  refine (sum_le_sum fun b hb => sum_le_sum fun q hq =>
    column_gap hl hM hN hmn htop (hQ.trans_le (mem_Icc.mp (hW b hb hq)).1)
      hK a (β b) G F (hβ b hb) hG hF).trans ?_
  simp only [← mul_sum]
  have hn := log_natCast_nonneg H
  exact (mul_le_mul_of_nonneg_left (group_ratio_sum hl hQ hQH I mods hW hmult)
    (mul_nonneg (base_nonneg ..) (by positivity))).trans (gap_save hl hmn A J B)

end Pascal.CS
end

end SourceCsGap

section SourceCsCauchy

noncomputable section
open Finset Real TwinSwitch.Disp SwitchSqrt
open scoped Classical

namespace Pascal.CS

lemma bump_on_row {m M : ℕ} (hM : 0 < M) (hm : m ∈ Ioc M (2*M)) :
    bumpFun ((m:ℝ)/M) = 1 := by
  have h : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  apply bumpFun_eq_one
  · rw [le_div_iff₀ h,one_mul]
    exact Nat.cast_le.mpr (mem_Ioc.mp hm).1.le
  · exact (div_le_iff₀ h).mpr (by exact_mod_cast (mem_Ioc.mp hm).2)

lemma row_cauchy {H M : ℕ} (hl : 24576 ≤ log H) (hM : 0 < M) (hMH : M ≤ H)
    (a N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (G F : ℕ → ℝ) (q : ℕ)
    (hG : ∀ m ∈ Ioc M (2*M), |G m| ≤ (log H*(m.divisors.card:ℝ))^6) :
    ‖rowValue a M N T β G F q‖^2 ≤
      M * (log H ^ longCost)^2 * variance a M N T β F q := by
  let D := fun m => count a N T β F q m - center N T β F q m
  have hd : (∑ m ∈ Ioc M (2*M), ‖D m‖^2) ≤ variance a M N T β F q := by
    have hs : Ioc M (2*M) ⊆ Icc 1 (3*M) := by
      intro m hm
      obtain ⟨_,_⟩ := mem_Ioc.mp hm
      exact mem_Icc.mpr (by omega)
    calc
      _ = ∑ m ∈ Ioc M (2*M), bumpFun ((m:ℝ)/M) * ‖D m‖^2 := by
        exact sum_congr rfl fun m hm => by rw [bump_on_row hM hm,one_mul]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs
        (fun m _ _ => mul_nonneg (bumpFun_nonneg _) (sq_nonneg _))
  unfold rowValue
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul (weight_sq hl hM hMH G hG) hd (sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity))

lemma cauchy_group {ι : Type} [DecidableEq ι] {H M Q B : ℕ} (hl : 24576 ≤ log H)
    (hM : 0 < M) (hMH : M ≤ H) (hQ : 0 < Q) (hQH : Q ≤ H)
    (I : Finset ι) (mods : ι → Finset ℕ) (hW : ∀ b ∈ I, mods b ⊆ Icc Q (2*Q))
    (hmult : ∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B) (a N : ℕ) (T : Finset ℕ) (β : ι → ℕ → ℂ) (G F : ℕ → ℝ)
    (hG : ∀ m ∈ Ioc M (2*M), |G m| ≤ (log H*(m.divisors.card:ℝ))^6) :
    (∑ b ∈ I,∑ q ∈ mods b,‖rowValue a M N T (β b) G F q‖)^2 ≤
      (2*Q * log H ^ cost B) * (M * (log H ^ longCost)^2 *
        ∑ b ∈ I, ∑ q ∈ mods b, variance a M N T (β b) F q) := by
  have hn := log_natCast_nonneg H
  rw [sum_sigma']
  refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul (group_card hl hQ hQH I mods hW hmult)
    ?_ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  rw [sum_sigma,mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun q _ => row_cauchy hl hM hMH a N T (β b) G F q hG

def varianceCost (A B : ℕ) := cost B + 2*longCost + 1 + 2*A

lemma cauchy_save {H M N Q A B : ℕ} (hl : 24576 ≤ log H)
    (hQ : 0 < Q) (hmn : M*N ≤ H) :
    (2*Q * log H ^ cost B) * (M * (log H ^ longCost)^2 *
      ((M:ℝ)*(N:ℝ)^2/(Q*log H ^ varianceCost A B))) ≤ ((H:ℝ)/log H ^ A)^2 := by
  have hp : 0 < log H := by linarith
  have h₂ : (2:ℝ) ≤ log H := by linarith
  have hm : (M:ℝ)*N ≤ H := by exact_mod_cast hmn
  calc
    _ = (2:ℝ) * ((M:ℝ)*N)^2 / (log H * (log H ^ A)^2) := by
      rw [varianceCost,pow_add (log H) (cost B+2*longCost+1),pow_succ (log H) (cost B+2*longCost),
        pow_add (log H) (cost B),Nat.mul_comm 2 longCost,Nat.mul_comm 2 A,
        pow_mul (log H) longCost,pow_mul (log H) A]
      field_simp
    _ ≤ log H * (H:ℝ)^2 / (log H * (log H ^ A)^2) := by gcongr
    _ = _ := by field_simp

end Pascal.CS
end

end SourceCsCauchy

section SourceCsFinal

noncomputable section
open Finset Real Filter TwinSwitch.Disp
open scoped Classical

namespace Pascal

theorem rectangle_of_variance (A J B : ℕ) :
    ∃ K₀ V : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ᶠ H : ℕ in atTop,
    ∀ a M N Q R S : ℕ, 0 < M → 0 < N → M*N ≤ H → 0 < Q → Q ≤ H → 4*(R*S) ≤ H →
    ∀ {ι : Type} [DecidableEq ι] (I : Finset ι) (mods : ι → Finset ℕ),
    (∀ b ∈ I, mods b ⊆ Icc Q (2*Q)) →
    (∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B) →
    ∀ (β : ι → ℕ → ℂ) (G F : ℕ → ℝ), (∀ b ∈ I, ColumnWeight H R S J K (β b)) →
    (∀ m ∈ Ioc M (2*M), |G m| ≤ (log H*(m.divisors.card:ℝ))^6) →
    (∀ i ∈ Ioc N (2*N), |F i| ≤ (log H*(i.divisors.card:ℝ))^6) →
    (∑ b ∈ I,∑ q ∈ mods b, variance a M N (bulkT R S) (β b) F q) ≤
      (M:ℝ)*(N:ℝ)^2/(Q*log H ^ V) →
    (∑ b ∈ I,∑ q ∈ mods b, ‖∑ t ∈ bulkT R S,
      β b t * (Prime.rectangle a (q*t) M N G F:ℂ)‖) ≤ (H:ℝ)/log H ^ A := by
  refine ⟨2*CS.gapCost (A+1) J B, CS.varianceCost (A+1) B, ?_⟩
  intro K hK
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (24576:ℝ)] with H hl
  change 24576 ≤ log H at hl
  intro a M N Q R S hM hN hmn hQ hQH htop ι _ I mods hW hmult β G F hβ hG hF hV
  have hp : 0 < log H := by linarith
  have hMH := (Nat.le_mul_of_pos_right M hN).trans hmn
  have he := CS.gap_group hl hM hN hmn hQ hQH htop hK a I mods hW hmult β G F hβ hG hF
  have hc : (∑ b ∈ I,∑ q ∈ mods b,‖CS.rowValue a M N (bulkT R S) (β b) G F q‖) ≤
      (H:ℝ)/log H ^ (A+1) := by
    refine le_of_sq_le_sq ((CS.cauchy_group hl hM hMH hQ hQH I mods hW hmult a N
      (bulkT R S) β G F hG).trans ?_) (by positivity)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV (by positivity))
      (by positivity)).trans (CS.cauchy_save hl hQ hmn)
  refine le_trans ?_ ((add_le_add he hc).trans ?_)
  · simp only [← sum_add_distrib]
    exact sum_le_sum fun b _ => sum_le_sum fun q _ => norm_le_norm_sub_add _ _
  · rw [← add_div,pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
    have h₂ : (2:ℝ) ≤ log H := by linarith
    linarith only [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (H:ℝ)*log H^A)]

end Pascal
end

end SourceCsFinal

end PsLibPCs060Scope
