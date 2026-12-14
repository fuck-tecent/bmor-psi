import Conjectures.Goldbach.KcOmegaNestedSieveBound.HarmonicBoxes
import Conjectures.Goldbach.KcOmegaNestedSieveBound.CountReduction
import Conjectures.Goldbach.KcOmegaMertensSums.Helpers

namespace KcNestedSieve

open Finset
open scoped BigOperators Classical

noncomputable section

def harmonicPrimes (b : ℤ) (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun p => p.Prime ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b)

def closeFactors (A : Finset ℕ) : Prop :=
  ∃ p ∈ A, ∃ q ∈ A, p < q ∧ Real.log (q : ℝ) < 8 * Real.log (p : ℝ)

lemma countingRows_mertens (b : ℤ) (r K : ℕ) (Y : ℝ) (W Wp : ℕ → Finset ℕ) :
    (∑ d ∈ countingRows r K b Y W Wp, rho d / (d : ℝ)) =
      KcOMS.MrDef r b (countingRows r K b Y W Wp) := by
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨_, ⟨_, hc, he⟩, hr, _⟩ := mem_filter.mp hd
  have hc' : d.Coprime b.natAbs ∧ Even (b * (d : ℤ)) := ⟨hc, he⟩
  change rho d / (d : ℝ) =
    (if ArithmeticFunction.cardFactors d = r then KcOMS.rfunDef b d / (d : ℝ) else 0)
  unfold KcOMS.rfunDef
  rw [if_pos hr, if_pos hc']
  rfl

lemma reconstruct_hit {b : ℤ} {K : ℕ} {x C : ℝ}
    {W Wp : ℕ → Finset ℕ} {v : ℕ → ℝ} (hK : 7 ≤ K)
    (hW : WindowHyp b K x C W Wp v) {a : ℕ}
    (hsq : Squarefree a) (h₂ : ¬ 2 ∣ a)
    (hclose : ¬ closeFactors a.primeFactors)
    (hcross : crosses (occupancy (K := K) W a.primeFactors)) :
    hit K W Wp (2 ^ evenShiftFactor b * a) := by
  have ha : a ≠ 0 := hsq.ne_zero
  have hK' : K ∈ Icc 7 K := mem_Icc.mpr ⟨hK, le_rfl⟩
  have h2Wp : 2 ∉ Wp K := fun h =>
    Nat.not_even_iff_odd.mpr (hW.primes K hK' 2 h).2.1 (by decide)
  let d := 2 ^ evenShiftFactor b * a
  have hdata : Squarefree d ∧ d.primeFactors ⊆ insert 2 a.primeFactors ∧
      a.primeFactors ⊆ d.primeFactors := by
    unfold d evenShiftFactor
    split_ifs
    · simp only [pow_zero, one_mul]
      exact ⟨hsq, subset_insert _ _, Subset.rfl⟩
    · simp only [pow_one]
      have hcop : Nat.Coprime 2 a := Nat.prime_two.coprime_iff_not_dvd.mpr h₂
      refine ⟨Nat.squarefree_mul_iff.mpr ⟨hcop, Nat.prime_two.squarefree, hsq⟩, ?_, ?_⟩
      · rw [Nat.primeFactors_mul (by decide) ha, Nat.prime_two.primeFactors, singleton_union]
      · rw [Nat.primeFactors_mul (by decide) ha, Nat.prime_two.primeFactors, singleton_union]
        exact subset_insert _ _
  refine ⟨hdata.1, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hcross
    refine ⟨k, k.property, hk.trans ?_⟩
    rw [← occupancy_prefix hW]
    exact card_le_card (filter_subset_filter _ hdata.2.2)
  · intro p hp q hq hpW hqW hlt
    have hp' := (mem_insert.mp (hdata.2.1 hp)).resolve_left (fun h => h2Wp (h ▸ hpW))
    have hq' := (mem_insert.mp (hdata.2.1 hq)).resolve_left (fun h => h2Wp (h ▸ hqW))
    exact le_of_not_gt (fun h => hclose ⟨p, hp', q, hq', hlt, h⟩)

private lemma weighted_cover {ι : Type*} {A S B C D : Finset ι} {f : ι → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hAS : A ⊆ S)
    (hcov : ∀ a ∈ A, a ∈ B ∨ a ∈ C ∨ a ∈ D)
    (hBS : B ⊆ S) (hCS : C ⊆ S) (hDS : D ⊆ S) :
    (∑ a ∈ A, f a) ≤ (∑ a ∈ B, f a) + (∑ a ∈ C, f a) + ∑ a ∈ D, f a := by
  have hfilter (F : Finset ι) (hFS : F ⊆ S) : S.filter (· ∈ F) = F := by
    ext a
    simpa only [mem_filter] using show (a ∈ S ∧ a ∈ F) ↔ a ∈ F from
      ⟨And.right, fun h => ⟨hFS h, h⟩⟩
  calc
    _ = ∑ a ∈ S, if a ∈ A then f a else 0 := by rw [← sum_filter, hfilter A hAS]
    _ ≤ ∑ a ∈ S,
        ((if a ∈ B then f a else 0) + (if a ∈ C then f a else 0) +
          if a ∈ D then f a else 0) := by
      refine sum_le_sum fun a _ => ?_
      by_cases ha : a ∈ A
      · rcases hcov a ha with h | h | h <;> simp only [if_pos ha, if_pos h] <;>
          split_ifs <;> linarith only [hf a]
      · rw [if_neg ha]
        split_ifs <;> linarith only [hf a]
    _ = _ := by
      simp_rw [sum_add_distrib, ← sum_filter,
        hfilter B hBS, hfilter C hCS, hfilter D hDS]

set_option maxHeartbeats 600000 in
lemma harmonic_finite_bound (b : ℤ) (r K N : ℕ) (W Wp : ℕ → Finset ℕ) (v : ℕ → ℝ)
    {x C Y L : ℝ} (hK : 7 ≤ K) (hW : WindowHyp b K x C W Wp v)
    (hr : evenShiftFactor b ≤ r) (hm : 1 ≤ r - evenShiftFactor b)
    (hN : ⌊Y⌋₊ ≤ N) (hL : 1 ≤ L)
    (hP2 : ∑ p ∈ insert 2 (harmonicPrimes b N), 1 / (p : ℝ) ≤ 2 * L) :
    let m := r - evenShiftFactor b
    let P := harmonicPrimes b N
    let z (i : Option (Box K)) := colorMass (windowColor W) P i / L
    (∑ d ∈ countingRows r K b Y W Wp, rho d / (d : ℝ)) ≤
      (1 / (2 : ℝ) ^ evenShiftFactor b) *
      (complementPolynomial m K z * L ^ m / (m.factorial : ℝ) +
        (10 * 2 ^ (2 * m) + 1403 * 2 ^ (m - 1)) * L ^ (m - 1)) := by
  intro m P z
  let R := countingRows r K b Y W Wp
  let D := range (N + 1)
  let P₂ := insert 2 P
  let V (d : ℕ) := ArithmeticFunction.cardFactors d = m ∧ ∀ p ∈ d.primeFactors, p ∈ P₂
  let F := D.filter V
  let S := D.filter fun d => 2 ^ evenShiftFactor b * d ∈ R ∧ V d
  let bad (d : ℕ) : Prop := ¬ Squarefree d ∨ 2 ∣ d
  let small (d : ℕ) : Prop := ∃ p ∈ P₂.filter (· < 100), p ∣ d
  let Pbig := P.filter (100 ≤ ·)
  let B (A : Finset ℕ) : Prop := A ⊆ Pbig ∧ closeFactors A
  let J (A : Finset ℕ) : Prop := ¬ crosses (occupancy (K := K) W A)
  have hR : R ⊆ D := fun d hd => mem_range.mpr
    ((mem_range.mp (mem_filter.mp hd).1).trans_le (Nat.succ_le_succ hN))
  have hp (p : ℕ) (hp : p ∈ P) : p.Prime := (mem_filter.mp hp).2.1
  have hp₂ (p : ℕ) : p ∈ P₂ → p.Prime :=
    fun h => (mem_insert.mp h).elim (fun h => h ▸ Nat.prime_two) (hp p)
  have hred : KcOMS.MrDef r b R ≤ (1 / (2 : ℝ) ^ evenShiftFactor b) *
      ∑ d ∈ S, KcOMS.rhoFn d / (d : ℝ) := KcOMS.helper_Mr_reduce_le hr hm R hR
  have hSF : S ⊆ F := fun d hd => mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.2⟩
  have hSplit (d : ℕ) : KcOMS.rhoFn d / (d : ℝ) =
      (KcOMS.rhoFn d - 1) / (d : ℝ) + 1 / (d : ℝ) := by ring
  obtain ⟨hbad, hrho⟩ := KcOMS.helper_bad_and_rho_err (N := N) (r' := m)
    hm hp₂ (mem_insert_self ..) hL hP2
  have hbad' : (∑ d ∈ S.filter bad, KcOMS.rhoFn d / (d : ℝ)) ≤
      4 * 2 ^ (2 * m) * L ^ (m - 1) :=
    (sum_le_sum_of_subset_of_nonneg
      (show S.filter bad ⊆ D.filter (fun d => V d ∧ bad d) from fun d hd =>
        mem_filter.mpr ⟨(mem_filter.mp (hSF (mem_filter.mp hd).1)).1,
          (mem_filter.mp (hSF (mem_filter.mp hd).1)).2, (mem_filter.mp hd).2⟩)
      (fun d _ _ => div_nonneg (zero_le_one.trans (KcOMS.rhoFn_ge_one d))
        (Nat.cast_nonneg _))).trans hbad
  have hrho' : (∑ d ∈ S.filter (fun d => ¬ bad d), (KcOMS.rhoFn d - 1) / (d : ℝ)) ≤
      6 * 2 ^ (2 * m) * L ^ (m - 1) :=
    (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hSF)
      (fun d _ _ => div_nonneg (sub_nonneg.mpr (KcOMS.rhoFn_ge_one d))
        (Nat.cast_nonneg _))).trans hrho
  let A₁ := D.filter fun d => V d ∧ small d
  let A₂ := D.filter fun d => V d ∧ Squarefree d ∧ ¬ 2 ∣ d ∧ B d.primeFactors
  let A₃ := D.filter fun d => V d ∧ Squarefree d ∧ ¬ 2 ∣ d ∧ J d.primeFactors
  have hraw := weighted_cover (A := S.filter (fun d => ¬ bad d)) (S := F)
    (B := A₁) (C := A₂) (D := A₃) (f := fun d : ℕ => 1 / (d : ℝ))
    (fun d => by positivity) ((filter_subset _ _).trans hSF)
    (by
      intro d hd
      obtain ⟨hdS, hdgood⟩ := mem_filter.mp hd
      obtain ⟨hdD, hdR, hdV⟩ := mem_filter.mp hdS
      have hsq : Squarefree d := not_not.mp (not_or.mp hdgood).1
      have h₂ : ¬ 2 ∣ d := (not_or.mp hdgood).2
      by_cases hs : small d
      · exact Or.inl (mem_filter.mpr ⟨hdD, hdV, hs⟩)
      · by_cases hc : closeFactors d.primeFactors
        · refine Or.inr (Or.inl (mem_filter.mpr ⟨hdD, hdV, hsq, h₂, ?_, hc⟩))
          intro p hpd
          have hp₂' := hdV.2 p hpd
          have hPp := (mem_insert.mp hp₂').resolve_left
            (fun h => h₂ (h ▸ Nat.dvd_of_mem_primeFactors hpd))
          refine mem_filter.mpr ⟨hPp, le_of_not_gt fun h => ?_⟩
          exact hs ⟨p, mem_filter.mpr ⟨hp₂', h⟩, Nat.dvd_of_mem_primeFactors hpd⟩
        · refine Or.inr (Or.inr (mem_filter.mpr ⟨hdD, hdV, hsq, h₂, ?_⟩))
          intro hcross
          exact (mem_filter.mp hdR).2.2.2 (reconstruct_hit hK hW hsq h₂ hc hcross))
    (fun d hd => mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.1⟩)
    (fun d hd => mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.1⟩)
    (fun d hd => mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.1⟩)
  have hsmall : (∑ d ∈ A₁, 1 / (d : ℝ)) ≤ 100 * (2 * L) ^ (m - 1) := by
    have h := KcOMS.sum_cardFactors_with_factor_le m N P₂ (P₂.filter (· < 100))
      hp₂ (filter_subset _ _) hm
    have hQ : (∑ p ∈ P₂.filter (· < 100), 1 / (p : ℝ)) ≤ 100 := by
      calc
        _ ≤ ∑ p ∈ P₂.filter (· < 100), (1 : ℝ) := sum_le_sum fun p hq =>
          div_le_one_of_le₀ (by exact_mod_cast (hp₂ p (mem_filter.mp hq).1).one_le)
            (Nat.cast_nonneg _)
        _ ≤ ∑ _p ∈ range 100, (1 : ℝ) := sum_le_sum_of_subset_of_nonneg
          (fun p hq => mem_range.mpr (mem_filter.mp hq).2) (fun _ _ _ => by norm_num)
        _ = _ := by simp
    refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul hQ
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hP2 _) (by positivity) (by norm_num)))
    refine sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [A₁, D, V, small, mem_filter, and_assoc]
  have hSqUpper (Q : Finset ℕ → Prop) [DecidablePred Q] :
      (∑ d ∈ D.filter (fun d => V d ∧ Squarefree d ∧ ¬ 2 ∣ d ∧ Q d.primeFactors), 1 / (d : ℝ)) ≤
        ∑ A ∈ (P.powersetCard m).filter Q, ∏ p ∈ A, 1 / (p : ℝ) := by
    refine (le_of_eq ?_).trans ((KcOMS.helper_sqfree_upper (N := N) (r' := m) (Pall := P) Q).trans
      (le_of_eq ?_))
    · refine sum_congr ?_ fun _ _ => rfl
      ext d
      simp only [D, V, P₂, mem_filter]
    · refine sum_congr ?_ fun _ _ => rfl
      ext A
      simp only [mem_filter]
  have hclose : (∑ d ∈ A₂, 1 / (d : ℝ)) ≤ 1303 * (2 * L) ^ (m - 1) := by
    let T := (P.powersetCard m).filter B
    have hb : (∑ d ∈ A₂, 1 / (d : ℝ)) ≤ ∑ A ∈ T, ∏ p ∈ A, 1 / (p : ℝ) := hSqUpper B
    have hsub : T ⊆ (Pbig.powersetCard m).filter closeFactors := by
      intro a ha
      obtain ⟨hap, hab, hac⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hab, (mem_powersetCard.mp hap).2⟩, hac⟩
    have hsum : (∑ A ∈ T, ∏ p ∈ A, 1 / (p : ℝ)) ≤
        ∑ A ∈ (Pbig.powersetCard m).filter closeFactors, ∏ p ∈ A, 1 / (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    refine hb.trans (hsum.trans ?_)
    by_cases hm' : 2 ≤ m
    · have hc := KcOMS.sum_close_pairs_W_le m Pbig (fun p hp' =>
        ⟨hp p (mem_filter.mp hp').1, by exact_mod_cast (mem_filter.mp hp').2⟩) hm'
      refine (le_of_eq ?_).trans (hc.trans ?_)
      · refine sum_congr ?_ fun _ _ => rfl
        ext A
        simp only [mem_filter, closeFactors]
      · gcongr
        exact (sum_le_sum_of_subset_of_nonneg (show Pbig ⊆ P₂ from
          (filter_subset _ _).trans (subset_insert _ _)) (fun _ _ _ => by positivity)).trans hP2
    · have he : (Pbig.powersetCard m).filter closeFactors = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        obtain ⟨ha, p, hp', q, hq, hpq, _⟩ := mem_filter.mp ha
        have hcard := card_le_card (show {p,q} ⊆ a from by
          simp only [insert_subset_iff, singleton_subset_iff]
          exact ⟨hp', hq⟩)
        rw [card_pair hpq.ne] at hcard
        have := (mem_powersetCard.mp ha).2
        omega
      rw [he, sum_empty]
      positivity
  have hmain : (∑ d ∈ A₃, 1 / (d : ℝ)) ≤
      complementPolynomial m K z * L ^ m / (m.factorial : ℝ) := by
    refine (hSqUpper J).trans ((le_of_eq ?_).trans
      (squarefree_box_mass_le m K W P (zero_lt_one.trans_le hL)))
    refine sum_congr ?_ fun _ _ => rfl
    ext A
    simp only [mem_filter, J]
  rw [countingRows_mertens]
  refine hred.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hgood : (∑ d ∈ S.filter (fun d => ¬ bad d), KcOMS.rhoFn d / (d : ℝ)) =
      (∑ d ∈ S.filter (fun d => ¬ bad d), (KcOMS.rhoFn d - 1) / (d : ℝ)) +
      ∑ d ∈ S.filter (fun d => ¬ bad d), 1 / (d : ℝ) := by
    simp_rw [hSplit, sum_add_distrib]
  rw [← sum_filter_add_sum_filter_not S bad, hgood]
  have hbound := hraw.trans (add_le_add (add_le_add hsmall hclose) hmain)
  have h := add_le_add hbad' (add_le_add hrho' hbound)
  exact h.trans_eq (by simp only [mul_pow]; ring)

end
end KcNestedSieve
