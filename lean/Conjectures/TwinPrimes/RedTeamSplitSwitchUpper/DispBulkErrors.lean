import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispBulkBound
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS3
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.TwoFactorBridge
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispZeroThree

section PartDispBulkCompare

open Finset SwitchSqrt TwinSwitch.ETwo
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

noncomputable section

def smoothThree (I : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ) : ℂ :=
  ∑ q ∈ qWindow Q, bumpC ((q : ℝ)/Q) *
    ∑ m ∈ Icc 1 (3*M), bumpC ((m : ℝ)/M) *
      ((∑ t ∈ bulkT R S, β t * countRow I (q*t) m) *
        conj (∑ u ∈ bulkT R S, β u * countRow I (q*u) m))

def jointHits (M q t u i j : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 (3*M),
    if (m*i) ≡ 2 [MOD q*t] ∧ (m*j) ≡ 2 [MOD q*u] then 1 else 0

def badCountThree (I Qs T : Finset ℕ) (M : ℕ) : ℝ :=
  ∑ q ∈ Qs, ∑ i ∈ I, ∑ j ∈ I, ∑ t ∈ T, ∑ u ∈ T,
    if i = j ∨ ¬ Nat.Coprime t u then jointHits M q t u i j else 0

lemma norm_jointCount_le (M q t u i j : ℕ) :
    ‖jointCount (3*M) M q t u i j‖ ≤ jointHits M q t u i j := by
  rw [jointCount, jointHits, sum_filter]
  refine norm_sum_le_of_le _ fun m _ => ?_
  split_ifs
  · rw [bumpC, Complex.norm_real, Real.norm_of_nonneg (bumpFun_nonneg _)]
    exact bumpFun_le_one _
  · simp

lemma smoothThree_eq (I : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ) :
    smoothThree I β M Q R S =
      ∑ q ∈ qWindow Q, bumpC ((q:ℝ)/Q) *
        ∑ i ∈ I, ∑ j ∈ I, ∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S,
          β t * conj (β u) * jointCount (3*M) M q t u i j := by
  unfold smoothThree
  refine sum_congr rfl fun q _ => ?_
  rw [sum_s3_expand]
  simp_rw [mul_sum, sum_comm (s := bulkT R S) (t := I)]

lemma bulk3_eq_full (I : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ) :
    bulk3 I β (3*M) M Q R S =
      ∑ q ∈ qWindow Q, bumpC ((q:ℝ)/Q) *
        ∑ i ∈ I, ∑ j ∈ I, ∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S,
          if i = j ∨ ¬ Nat.Coprime t u then 0
          else β t * conj (β u) * jointCount (3*M) M q t u i j := by
  unfold bulk3 bulkSum
  refine sum_congr rfl fun q hq => congrArg (_ * ·) ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  by_cases he : i ≡ j [MOD q]
  · rw [ite_eq_left ⟨hij,he⟩]
    refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
    by_cases ht : t.Coprime u <;> simp [ht,hij]
  · rw [ite_eq_right (fun h => he h.2)]
    obtain ⟨hq₁,_,hodd⟩ := mem_filter.mp hq
    have hq' : 0 < q := (mem_Icc.mp hq₁).1
    simp [jointCount_eq_zero_of_ne hq' hodd he]

private lemma norm_sum_on_support {A T : Finset ℕ} {f : ℕ → ℂ} {g : ℕ → ℝ}
    (hT : T ⊆ A) (hz : ∀ t ∈ A, t ∉ T → f t = 0)
    (h : ∀ t ∈ T, ‖f t‖ ≤ g t) :
    ‖∑ t ∈ A, f t‖ ≤ ∑ t ∈ T, g t := by
  rw [← sum_subset hT hz]
  exact norm_sum_le_of_le _ h

lemma smoothThree_sub_bulk3_aux (I T : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ)
    {B : ℝ} (hT : T ⊆ bulkT R S) (hz : ∀ t ∈ bulkT R S, t ∉ T → β t = 0)
    (hB : 0 ≤ B) (hβ : ∀ t ∈ T, ‖β t‖ ≤ B) :
    ‖smoothThree I β M Q R S - bulk3 I β (3*M) M Q R S‖ ≤
      B^2 * badCountThree I (qWindow Q) T M := by
  rw [smoothThree_eq, bulk3_eq_full, ← sum_sub_distrib, badCountThree, mul_sum]
  refine norm_sum_le_of_le _ fun q _ => ?_
  rw [← mul_sub, norm_mul]
  have hb : ‖bumpC ((q:ℝ)/Q)‖ ≤ 1 := by
    rw [bumpC, Complex.norm_real, Real.norm_of_nonneg (bumpFun_nonneg _)]
    exact bumpFun_le_one _
  refine (mul_le_of_le_one_left (norm_nonneg _) hb).trans ?_
  simp only [← sum_sub_distrib, mul_sum]
  refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ =>
    norm_sum_on_support hT ?_ fun t ht => norm_sum_on_support hT ?_ fun u hu => ?_
  · intro t ht hnot
    simp [hz t ht hnot]
  · intro u hu hnot
    simp [hz u hu hnot]
  split_ifs
  · rw [sub_zero, norm_mul, norm_mul, RCLike.norm_conj, sq]
    exact mul_le_mul (mul_le_mul (hβ _ ht) (hβ _ hu) (norm_nonneg _) hB)
      (norm_jointCount_le _ _ _ _ _ _) (norm_nonneg _) (by positivity)
  · simp

private lemma badHits_eq (M q t u i j : ℕ) :
    (if i = j ∨ ¬Nat.Coprime t u then jointHits M q t u i j else 0) =
      ∑ m ∈ Icc 1 (3*M),
        if (m*i) ≡ 2 [MOD q*t] then
          if (m*j) ≡ 2 [MOD q*u] ∧ (i=j ∨ ¬ Nat.Coprime t u) then (1:ℝ) else 0
        else 0 := by
  by_cases h : i=j ∨ ¬ Nat.Coprime t u
  · rw [ite_eq_left h, jointHits]
    refine sum_congr rfl fun m _ => ?_
    simp [h, ite_and]
  · simp [h]

lemma badCountThree_eq (I Qs T : Finset ℕ) (M : ℕ) :
    badCountThree I Qs T M =
      ((∑ m ∈ Icc 1 (3*M), ∑ i ∈ I, ∑ q ∈ Qs, ∑ t ∈ T,
         if (m*i) ≡ 2 [MOD q*t] then
           ((I ×ˢ T).filter (fun z => (m*z.1) ≡ 2 [MOD q*z.2] ∧
             (i=z.1 ∨ ¬ Nat.Coprime t z.2))).card
         else 0 : ℕ) : ℝ) := by
  simp only [badCountThree, badHits_eq, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  simp_rw [sum_comm (s := T) (t := Icc 1 (3*M)),
    sum_comm (s := I) (t := Icc 1 (3*M)), sum_comm (s := Qs) (t := Icc 1 (3*M))]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : (m*i) ≡ 2 [MOD q*t]
  · simp only [ite_eq_left h]
    rw [← sum_product', sum_boole]
  · simp [h]

end
end TwinSwitch.Disp

end PartDispBulkCompare

section PartDispExceptional

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

/-- The size of a rectangular relation, bounded using its fibers over the first coordinate. -/
lemma card_filter_product_le {α β : Type*} (I : Finset α) (T : Finset β) (P : α → β → Prop)
    [∀ i, DecidablePred (P i)] (K : ℕ) (h : ∀ i ∈ I, (T.filter (P i)).card ≤ K) :
    ((I ×ˢ T).filter (fun p => P p.1 p.2)).card ≤ I.card*K := by
  classical
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  calc _ ≤ ∑ _i ∈ I, K := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact h i hi
    _ = _ := by simp

lemma dvd_shift_of_mul_cong {q m i : ℕ} (hmi : 2 ≤ m*i) (h : m*i ≡ 2 [MOD q]) : q ∣ m*i - 2 :=
  (Nat.modEq_iff_dvd' hmi).mp h.symm

lemma card_secondary_coprime_or_diag (I T : Finset ℕ) {q r i m N Q₀ W K : ℕ}
    (hQ₀ : 0 < Q₀) (hQ : Q₀ ≤ q) (hQr : Odd q) (hr0 : 0 < r) (hro : Odd r)
    (hW : 0 < W) (hm : 1 ≤ m) (hi : i ∈ I) (hI : ∀ j ∈ I, 3 ≤ j ∧ j ≤ N)
    (hrough : ∀ f : ℕ, Nat.Prime f → f ∣ r → W ≤ f)
    (hτr : r.divisors.card ≤ K) (hτ : ∀ j ∈ I, (m*j-2).divisors.card ≤ K)
    (hmi : m*i ≡ 2 [MOD q*r]) :
    ((I ×ˢ T).filter (fun z =>
      (m*z.1) ≡ 2 [MOD q*z.2] ∧ (i=z.1 ∨ ¬ Nat.Coprime r z.2))).card ≤
        K + K * (N/(Q₀*W)+1) * K := by
  classical
  let valid (j s : ℕ) : Prop := (m*j) ≡ 2 [MOD q*s]
  letI : ∀ j, DecidablePred (valid j) := fun _ _ => Nat.instDecidableModEq
  let Diag := (({i} : Finset ℕ) ×ˢ T).filter (fun z => valid z.1 z.2)
  let Fs := r.divisors.filter (fun f => Nat.Prime f ∧ W ≤ f)
  let fiber (f : ℕ) := (((I.filter (fun j => j ≡ i [MOD q*f])) ×ˢ T).filter (fun z => valid z.1 z.2))
  have hτpair (j : ℕ) (hj : j ∈ I) : (T.filter (valid j)).card ≤ K := by
    refine (Finset.card_le_card (t := (m*j-2).divisors) ?_).trans (hτ j hj)
    intro s hs
    have hpos : 2 < m*j := by
      have hj3 := (hI j hj).1
      calc 2 < j := by omega
        _ ≤ m*j := Nat.le_mul_of_pos_left j hm
    have hd := dvd_shift_of_mul_cong hpos.le (Finset.mem_filter.mp hs).2
    exact Nat.mem_divisors.mpr ⟨(dvd_mul_left s q).trans hd, by omega⟩
  have hDiag : Diag.card ≤ K := by
    have h := card_filter_product_le ({i} : Finset ℕ) T valid K (by simpa using hτpair i hi)
    simpa [Diag] using h
  have hFs : Fs.card ≤ K := (Finset.card_filter_le _ _).trans hτr
  have hfiber (f : ℕ) (hf : f ∈ Fs) : (fiber f).card ≤ (N/(Q₀*W)+1)*K := by
    have hWf := (Finset.mem_filter.mp hf).2.2
    have hap : (I.filter (fun j => j ≡ i [MOD q*f])).card ≤ N/(q*f)+1 := by
      refine (Finset.card_le_card (t := (Icc 1 N).filter (fun j => j % (q*f) = i % (q*f))) ?_).trans
        (WeakChen17693.card_Icc_mod_eq_le N (q*f) (i % (q*f)))
      intro j hj
      obtain ⟨hjI,hcon⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(by have := (hI j hjI).1; omega), (hI j hjI).2⟩, hcon⟩
    have hden : Q₀*W ≤ q*f := Nat.mul_le_mul hQ hWf
    have hnew : N/(q*f) ≤ N/(Q₀*W) := Nat.div_le_div_left hden (Nat.mul_pos hQ₀ hW)
    apply (card_filter_product_le _ T valid K (fun j hj => hτpair j (Finset.mem_filter.mp hj).1)).trans
    exact Nat.mul_le_mul_right K (hap.trans (Nat.add_le_add_right hnew 1))
  have hs : ((I ×ˢ T).filter (fun z => valid z.1 z.2 ∧ (i=z.1 ∨ ¬ Nat.Coprime r z.2))) ⊆
      Diag ∪ Fs.biUnion fiber := by
    intro z hz
    obtain ⟨_,hvalid,hbad⟩ := Finset.mem_filter.mp hz
    rcases hbad with he | hc
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_singleton.mpr he.symm, (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2⟩, hvalid⟩)
    · obtain ⟨f,hf,hfg⟩ := Nat.exists_prime_and_dvd (show r.gcd z.2 ≠ 1 from hc)
      have hfr := hfg.trans (Nat.gcd_dvd_left r z.2)
      have hfs := hfg.trans (Nat.gcd_dvd_right r z.2)
      have hmif := hmi.of_dvd (Nat.mul_dvd_mul_left q hfr)
      have hmjf := hvalid.of_dvd (Nat.mul_dvd_mul_left q hfs)
      have hmco := (coprime_left_of_mul_modEq_two (Nat.mul_pos (hQ₀.trans_le hQ) hr0)
        (hQr.mul hro) hmi).of_dvd_right (Nat.mul_dvd_mul_left q hfr)
      have hjcon := Nat.ModEq.cancel_left_of_coprime hmco.symm.gcd_eq_one (hmjf.trans hmif.symm)
      have hzP := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨f,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hfr,hr0.ne'⟩,
        hf,hrough f hf hfr⟩,Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hzP.1,hjcon⟩,hzP.2⟩,hvalid⟩⟩
  calc
    _ ≤ (Diag ∪ Fs.biUnion fiber).card := Finset.card_le_card hs
    _ ≤ Diag.card + (Fs.biUnion fiber).card := Finset.card_union_le _ _
    _ ≤ K + ∑ f ∈ Fs, (fiber f).card := Nat.add_le_add hDiag (Finset.card_biUnion_le)
    _ ≤ K + ∑ _f ∈ Fs, (N/(Q₀*W)+1)*K := Nat.add_le_add_left (Finset.sum_le_sum hfiber) _
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      simpa [mul_assoc] using Nat.add_le_add_left (Nat.mul_le_mul_right ((N/(Q₀*W)+1)*K) hFs) K

/-- Unweighted count of the actual tuples omitted from the second Poisson sum. -/
def exceptionalCount (I Qs T : Finset ℕ) (M : ℕ) : ℕ :=
  ∑ m ∈ Icc 1 (3*M), ∑ i ∈ I, ∑ q ∈ Qs, ∑ r ∈ T,
    if (m*i) ≡ 2 [MOD q*r] then
      ((I ×ˢ T).filter (fun z => (m*z.1) ≡ 2 [MOD q*z.2] ∧
        (i=z.1 ∨ ¬ Nat.Coprime r z.2))).card
    else 0

lemma exceptionalCount_bound (I Qs T : Finset ℕ) {M N Q₀ W K : ℕ}
    (hQ₀ : 0 < Q₀) (hW : 0 < W)
    (hQs : ∀ q ∈ Qs, Q₀ ≤ q ∧ Odd q)
    (hT : ∀ r ∈ T, 0 < r ∧ Odd r ∧ r.divisors.card ≤ K ∧
      ∀ f : ℕ, Nat.Prime f → f ∣ r → W ≤ f)
    (hI : ∀ i ∈ I, 3 ≤ i ∧ i ≤ N)
    (hτ : ∀ m ∈ Icc 1 (3*M), ∀ i ∈ I, (m*i-2).divisors.card ≤ K) :
    exceptionalCount I Qs T M ≤ 3*M*I.card*K^2*(K+K*(N/(Q₀*W)+1)*K) := by
  classical
  let B := K+K*(N/(Q₀*W)+1)*K
  have hlocal (m : ℕ) (hm : m ∈ Icc 1 (3*M)) (i : ℕ) (hi : i ∈ I) :
      (∑ q ∈ Qs, ∑ r ∈ T, if (m*i) ≡ 2 [MOD q*r] then
        ((I ×ˢ T).filter (fun z => (m*z.1) ≡ 2 [MOD q*z.2] ∧
          (i=z.1 ∨ ¬ Nat.Coprime r z.2))).card else 0) ≤ K^2*B := by
    let E := m*i-2
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hmi : 2 < m*i := ((show 2 < i from (hI i hi).1)).trans_le (Nat.le_mul_of_pos_left i hm1)
    have hE0 : E ≠ 0 := by dsimp [E]; omega
    have hq (q : ℕ) (hq : q ∈ Qs) :
        (∑ r ∈ T, if (m*i) ≡ 2 [MOD q*r] then
          ((I ×ˢ T).filter (fun z => (m*z.1) ≡ 2 [MOD q*z.2] ∧
            (i=z.1 ∨ ¬ Nat.Coprime r z.2))).card else 0) ≤
        ∑ r ∈ T, if q ∣ E ∧ r ∣ E then B else 0 := by
      apply Finset.sum_le_sum
      intro r hr
      by_cases hc : (m*i) ≡ 2 [MOD q*r]
      · have hdiv : q*r ∣ E := dvd_shift_of_mul_cong hmi.le hc
        have hd : q ∣ E ∧ r ∣ E := ⟨(dvd_mul_right q r).trans hdiv, (dvd_mul_left r q).trans hdiv⟩
        simp only [ite_eq_left hc, ite_eq_left hd]
        exact card_secondary_coprime_or_diag I T hQ₀ (hQs q hq).1 (hQs q hq).2
          (hT r hr).1 (hT r hr).2.1 hW hm1 hi hI (hT r hr).2.2.2 (hT r hr).2.2.1 (hτ m hm) hc
      · rw [ite_eq_right hc]
        exact Nat.zero_le _
    have hcard (U : Finset ℕ) : (U.filter (fun d => d ∣ E)).card ≤ K := by
      exact (Finset.card_le_card (t := E.divisors) (fun d hd =>
        Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2,hE0⟩)).trans (hτ m hm i hi)
    calc
      _ ≤ ∑ q ∈ Qs, ∑ r ∈ T, if q ∣ E ∧ r ∣ E then B else 0 := Finset.sum_le_sum hq
      _ = ∑ q ∈ Qs, if q ∣ E then ∑ r ∈ T, if r ∣ E then B else 0 else 0 := by
        apply Finset.sum_congr rfl
        intro q _
        by_cases hqE : q ∣ E <;> simp [hqE]
      _ = (Qs.filter (fun q => q ∣ E)).card * (T.filter (fun r => r ∣ E)).card * B := by
        rw [← Finset.sum_filter]
        simp [← Finset.sum_filter, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right B (by simpa [pow_two] using Nat.mul_le_mul (hcard Qs) (hcard T))
  unfold exceptionalCount
  calc _ ≤ ∑ _m ∈ Icc 1 (3*M), ∑ _i ∈ I, K^2*B :=
      Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun i hi => hlocal m hm i hi
    _ = _ := by simp [B, Nat.card_Icc, mul_assoc]

end
end TwinSwitch.Disp

end PartDispExceptional

section PartDispBulkException

open Finset TwinSwitch.ETwo
open scoped Classical

namespace TwinSwitch.Disp

/-- Only the support of the coefficient sequence enters the exceptional count. -/
theorem smoothThree_sub_bulk3 (I T : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ)
    {B : ℝ} (hT : T ⊆ bulkT R S) (hz : ∀ t ∈ bulkT R S, t ∉ T → β t = 0)
    (hB : 0 ≤ B) (hβ : ∀ t ∈ T, ‖β t‖ ≤ B) :
    ‖smoothThree I β M Q R S - bulk3 I β (3*M) M Q R S‖ ≤
      B^2 * exceptionalCount I (qWindow Q) T M := by
  rw [exceptionalCount, ← badCountThree_eq]
  exact smoothThree_sub_bulk3_aux I T β M Q R S hT hz hB hβ

end TwinSwitch.Disp

end PartDispBulkException

section PartDispBulkErrors

open Finset TwinSwitch.ETwo
open scoped Classical

namespace TwinSwitch.Disp

lemma card_I_le_two {I : Finset ℕ} {N : ℕ} (hn : 1 ≤ N) (hsub : I ⊆ Icc N (2*N)) :
    (I.card:ℝ) ≤ 2*N := by
  exact_mod_cast (card_le_card hsub).trans (show (Icc N (2*N)).card ≤ 2*N by
    rw [Nat.card_Icc]; omega)

private lemma exception_nat_ratio {N Q W : ℕ} (hq : 0 < Q) (hw : 0 < W) :
    ((2*N / (((Q+1)/2)*W) : ℕ):ℝ) ≤ 4*N/((Q:ℝ)*W) := by
  have h : Q*W ≤ 2*(((Q+1)/2)*W) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have h' : (2*N / (((Q+1)/2)*W)) * (Q*W) ≤ 4*N := by
    calc
      _ ≤ (2*N / (((Q+1)/2)*W)) * (2*(((Q+1)/2)*W)) := Nat.mul_le_mul_left _ h
      _ = 2*((2*N / (((Q+1)/2)*W))*(((Q+1)/2)*W)) := by ring
      _ ≤ 2*(2*N) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = _ := by ring
  exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast h')

private lemma exception_scale {B M N Q K W A j : ℝ}
    (hm : 0 ≤ M) (hn : 0 < N) (hq : 0 < Q) (hK : 1 ≤ K) (hW : 0 < W)
    (_hA : 0 ≤ A) (ha : A ≤ 2*N) (hj : 0 ≤ j) (hj' : j ≤ 4*N/(Q*W)) :
    (K*B)^2 * (3*M*A*K^2*(K+K*(j+1)*K)) ≤
      M*N^2/Q*B^2 * (24*K^6 * (Q/N + 1/W)) := by
  have hK2 : K ≤ K^2 := by nlinarith only [hK]
  calc
    _ ≤ (K*B)^2 * (3*M*(2*N)*K^2*(K^2+K*(4*N/(Q*W)+1)*K)) := by gcongr
    _ = M*N^2/Q*B^2 * (K^6 * (12*(Q/N) + 24*(1/W))) := by field_simp; ring
    _ ≤ _ := by
      rw [mul_assoc 24, mul_left_comm 24, mul_add 24]
      gcongr
      norm_num

theorem three_exception_le {I T : Finset ℕ} {M N Q R S W K : ℕ}
    {β : ℕ → ℂ} {B : ℝ}
    (m : BulkRange I N Q R S) (hn : 3 ≤ N) (hq : 0 < Q) (hw : 0 < W) (hK : 1 ≤ K)
    (hT : T ⊆ bulkT R S) (hz : ∀ t ∈ bulkT R S, t ∉ T → β t = 0)
    (hrough : ∀ t ∈ T, ∀ p : ℕ, p.Prime → p ∣ t → W ≤ p)
    (hd : ∀ t ∈ bulkT R S, t.divisors.card ≤ K)
    (hτ : ∀ a ∈ Icc 1 (3*M), ∀ i ∈ I, (a*i-2).divisors.card ≤ K)
    (hB : 0 ≤ B) (hβ : ∀ t ∈ bulkT R S, ‖β t‖ ≤ K*B) :
    ‖smoothThree I β M Q R S - bulk3 I β (3*M) M Q R S‖ ≤
      (M:ℝ)*(N:ℝ)^2/Q*B^2 * (24*(K:ℝ)^6 * ((Q:ℝ)/N + 1/(W:ℝ))) := by
  have hq₀ : 0 < (Q+1)/2 := by omega
  have hqs (q : ℕ) (h : q ∈ qWindow Q) : (Q+1)/2 ≤ q ∧ Odd q :=
    ⟨by have := (mem_filter.mp h).2.1; omega, (mem_filter.mp h).2.2⟩
  have hts (t : ℕ) (h : t ∈ T) : 0 < t ∧ Odd t ∧ t.divisors.card ≤ K ∧
      ∀ p : ℕ, p.Prime → p ∣ t → W ≤ p :=
    ⟨m.ht0.trans (mem_Icc.mp (mem_filter.mp (hT h)).1).1,
      (mem_filter.mp (hT h)).2, hd _ (hT h), hrough _ h⟩
  have his (i : ℕ) (h : i ∈ I) : 3 ≤ i ∧ i ≤ 2*N :=
    ⟨hn.trans (mem_Icc.mp (m.hsub h)).1, (mem_Icc.mp (m.hsub h)).2⟩
  have hh := exceptionalCount_bound I (qWindow Q) T hq₀ hw hqs hts his hτ
  refine (smoothThree_sub_bulk3 I T β M Q R S hT hz (mul_nonneg (Nat.cast_nonneg K) hB)
    (fun t h => hβ t (hT h))).trans ?_
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (sq_nonneg _)).trans ?_
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  exact exception_scale (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hK) (by positivity) (by positivity)
    (card_I_le_two (by omega) m.hsub) (by positivity) (exception_nat_ratio hq hw)

theorem three_diagonal_le {I : Finset ℕ} {M N Q R S W K : ℕ} {β : ℕ → ℂ} {B : ℝ}
    (m : BulkRange I N Q R S) (hn : 1 ≤ N) (hq : 0 < Q) (hK : 1 ≤ K)
    (hB : 0 ≤ B) (hβ : ∀ t ∈ bulkT R S, ‖β t‖ ≤ K*B) :
    ‖zero3full I β M Q R S - zero3bulk I β M Q R S‖ ≤
      (M:ℝ)*(N:ℝ)^2/Q*B^2 * (384*(K:ℝ)^6 * ((Q:ℝ)/N + 1/(W:ℝ))) := by
  have hc : ((qWindow Q).card:ℝ) ≤ 3*Q := by
    exact_mod_cast (card_filter_le _ _).trans
      (show (Icc 1 (3*Q)).card ≤ 3*Q by rw [Nat.card_Icc]; omega)
  have hi := card_I_le_two hn m.hsub
  have hk : (K:ℝ)^2 ≤ (K:ℝ)^6 := pow_le_pow_right₀ (by exact_mod_cast hK) (by norm_num)
  rw [zero3_diagonal]
  refine (norm_commonMain_le β _ hq m.ht0 (mul_nonneg (Nat.cast_nonneg K) hB) hβ).trans ?_
  simp only [sum_const, nsmul_eq_mul, Complex.norm_natCast]
  calc
    _ ≤ 64*((K:ℝ)*B)^2*M/Q * (3*Q*(2*N)) := by gcongr
    _ = (M:ℝ)*(N:ℝ)^2/Q*B^2 * (384*(K:ℝ)^2 * ((Q:ℝ)/N)) := by field_simp; ring
    _ ≤ _ := by
      gcongr
      exact le_add_of_nonneg_right (by positivity)

end TwinSwitch.Disp

end PartDispBulkErrors
