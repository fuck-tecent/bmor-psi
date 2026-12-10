import Mathlib
import Conjectures.Goldbach.KcShiftAlmostEveryPrimeCofactor.GrhAP
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.SharpDefs
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Wrap.PerronS
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Defs

/-!
# Section 10 / 15 setup: dyadic multiplier set `D_Q`, scales, parameters, and counts

Sets up `dq`, `dset`, `Qset`, `a0`, `xQ`, `lamQ`, sharp parameter choices valid for any
`k ≥ 7`, `D ≥ 0`, `γ > 0` with `γ < (k - 6) / 4 - D`, and proves the inclusion
`dset ⊆ Aset`, unique prime factorization, bijection with `P₀ × D_tail`, product bounds,
and GRH cardinality bounds.
-/

namespace KcShiftSec10

open scoped BigOperators
open Finset Filter KcShiftP71 KcShiftTII KcShiftSharp

def dq (k : ℕ) (B Q : ℝ) (a : ℕ) : Prop :=
  ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧
    (∀ i : Fin k, 2 * (Real.log Q) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧
      (f i : ℝ) ≤ 4 * (Real.log Q) ^ ((7 : ℝ) ^ (i : ℕ) * B)) ∧
    a = ∏ i : Fin k, f i

noncomputable def dset (k : ℕ) (B Q : ℝ) : Finset ℕ :=
  @Finset.filter ℕ (dq k B Q) (Classical.decPred (dq k B Q))
    (Finset.range (Nat.ceil (4 ^ k * (Real.log Q) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 6)) + 1))

noncomputable def Qset (Q : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter Nat.Prime

noncomputable def wi (B Q : ℝ) (i : ℕ) : ℝ :=
  2 * (Real.log Q) ^ ((7 : ℝ) ^ i * B)

noncomputable def Pbox (B Q : ℝ) (i : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊wi B Q i⌋₊ ⌊2 * wi B Q i⌋₊).filter Nat.Prime

noncomputable def a0 (k : ℕ) (B Q : ℝ) : ℝ :=
  (2 : ℝ) ^ k * (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6)

noncomputable def xQ (k : ℕ) (B Q : ℝ) : ℝ :=
  3 * (2 : ℝ) ^ k * a0 k B Q * Q

noncomputable def lamQ (k : ℕ) (B Q : ℝ) (i : ℕ) : ℝ :=
  (7 : ℝ) ^ (i - 1) * B * Real.log (Real.log (xQ k B Q))

/-- Sharp parameter choice for `k ≥ 7`, `D ≥ 0`, `γ > 0`, `γ < (k - 6) / 4 - D`. -/
noncomputable def gPar (k : ℕ) (D γ : ℝ) : ℝ := ((k : ℝ) - 6) / 4 - D - γ
noncomputable def epsPar (k : ℕ) (D γ : ℝ) : ℝ :=
  min (1 / 1000 : ℝ) (gPar k D γ / (10 * (k : ℝ) + 20))
noncomputable def theta2Par (k : ℕ) (D γ : ℝ) : ℝ := epsPar k D γ
noncomputable def zetaPar (k : ℕ) (D γ : ℝ) : ℝ := 1 - epsPar k D γ
noncomputable def iotaPar (k : ℕ) (D γ : ℝ) : ℝ := 1 - 3 * epsPar k D γ
noncomputable def rhoPar (k : ℕ) (D γ : ℝ) : ℝ := 1 - (3 / 2) * epsPar k D γ
noncomputable def CPar (k : ℕ) (D γ : ℝ) : ℝ := epsPar k D γ
noncomputable def EPar (k : ℕ) (D γ : ℝ) : ℝ := 5 + 2 * D + 2 * γ + gPar k D γ

noncomputable def B1Dyadic (k : ℕ) (D γ : ℝ) : ℝ :=
  max 36 (KcShiftSharp.B071S (theta2Par k D γ) (zetaPar k D γ) (iotaPar k D γ)
    (rhoPar k D γ) (CPar k D γ) (EPar k D γ) k)

lemma B1Dyadic_ge_36 (k : ℕ) (D γ : ℝ) : 36 ≤ B1Dyadic k D γ := le_max_left _ _
lemma B1Dyadic_ge_2 (k : ℕ) (D γ : ℝ) : 2 ≤ B1Dyadic k D γ := by linarith [B1Dyadic_ge_36 k D γ]

lemma paramHypS_dyadic {k : ℕ} (hk : 7 ≤ k) {D γ : ℝ} (hD : 0 ≤ D) (hγ : 0 < γ)
    (hγk : γ < ((k : ℝ) - 6) / 4 - D) :
    KcShiftSharp.ParamHypS (theta2Par k D γ) (zetaPar k D γ) (iotaPar k D γ)
      (rhoPar k D γ) (1 / 11 : ℝ) (CPar k D γ) (EPar k D γ) (zetaPar k D γ) k := by
  have hk7 : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hg : 0 < gPar k D γ := by unfold gPar; linarith
  have hε0 : 0 < epsPar k D γ := lt_min (by norm_num) (div_pos hg (by linarith))
  have hε1 : epsPar k D γ ≤ 1 / 1000 := min_le_left _ _
  have hε2 : epsPar k D γ ≤ gPar k D γ / (10 * (k : ℝ) + 20) := min_le_right _ _
  have h10k : (10 * (k : ℝ) + 20) * epsPar k D γ ≤ gPar k D γ := by
    have hpos : 0 < 10 * (k : ℝ) + 20 := by linarith
    have := (le_div_iff₀ hpos).mp hε2
    linarith
  have hF_eq : Fpar (CPar k D γ) (EPar k D γ) (zetaPar k D γ) (zetaPar k D γ) =
      3 + 2 * D + 2 * γ + gPar k D γ + 6 * epsPar k D γ := by
    unfold Fpar CPar EPar zetaPar; ring
  have h4g : 4 * D + 4 * γ + 4 * gPar k D γ = (k : ℝ) - 6 := by unfold gPar; ring
  have h3k12 : (3 * (k : ℝ) + 12) * epsPar k D γ < 2 * gPar k D γ := by nlinarith
  refine ⟨hε0, by unfold theta2Par; linarith, by unfold theta2Par zetaPar; linarith,
    by unfold zetaPar; linarith, by unfold zetaPar; linarith, by unfold iotaPar; linarith,
    by unfold theta2Par iotaPar rhoPar; linarith, by unfold theta2Par rhoPar; linarith,
    by norm_num, by norm_num, hε0, by unfold EPar; linarith, Or.inr rfl,
    by rw [hF_eq]; linarith, by omega, ?_, ?_⟩
  · rw [hF_eq]; unfold iotaPar; nlinarith
  · rw [hF_eq]; unfold iotaPar rhoPar; nlinarith

lemma sum_seven_pow_range (k : ℕ) :
    ∑ i ∈ Finset.range k, (7 : ℝ) ^ i = ((7 : ℝ) ^ k - 1) / 6 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

lemma sum_seven_pow_fin (k : ℕ) :
    ∑ i : Fin k, (7 : ℝ) ^ (i : ℕ) = ((7 : ℝ) ^ k - 1) / 6 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (7 : ℝ) ^ j), sum_seven_pow_range]

lemma sum_seven_pow_Icc (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, (7 : ℝ) ^ (i - 1) = ((7 : ℝ) ^ k - 1) / 6 := by
  have h1 : ∑ i ∈ Finset.Icc 1 k, (7 : ℝ) ^ (i - 1) = ∑ j ∈ Finset.range k, (7 : ℝ) ^ j := by
    refine Finset.sum_nbij (fun i => i - 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi; exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ h; dsimp only at h
      rw [Finset.mem_coe, Finset.mem_Icc] at hi₁ hi₂; omega
    · intro j hj; rw [Finset.mem_coe, Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        Nat.add_sub_cancel j 1⟩
    · intro _ _; rfl
  rw [h1, sum_seven_pow_range]

lemma mem_Qset_iff {Q : ℝ} (hQ : 0 ≤ Q) {q : ℕ} :
    q ∈ Qset Q ↔ Nat.Prime q ∧ Q < (q : ℝ) ∧ (q : ℝ) ≤ 2 * Q := by
  unfold Qset
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · intro ⟨⟨h1, h2⟩, hp⟩
    refine ⟨hp, ?_, ?_⟩
    · exact lt_of_lt_of_le (Nat.lt_floor_add_one Q) (by exact_mod_cast h1)
    · exact le_trans (by exact_mod_cast h2) (Nat.floor_le (by linarith))
  · intro ⟨hp, h1, h2⟩
    exact ⟨⟨(Nat.floor_lt hQ).mpr h1, Nat.le_floor h2⟩, hp⟩

lemma mem_Pbox_iff {B Q : ℝ} (hQ : 3 ≤ Q) {i p : ℕ} :
    p ∈ Pbox B Q i ↔ Nat.Prime p ∧ wi B Q i < (p : ℝ) ∧ (p : ℝ) ≤ 2 * wi B Q i := by
  have hLQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hwi : 0 ≤ wi B Q i := by unfold wi; positivity
  unfold Pbox
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · intro ⟨⟨h1, h2⟩, hp⟩
    refine ⟨hp, ?_, ?_⟩
    · exact lt_of_lt_of_le (Nat.lt_floor_add_one (wi B Q i)) (by exact_mod_cast h1)
    · exact le_trans (by exact_mod_cast h2) (Nat.floor_le (by linarith))
  · intro ⟨hp, h1, h2⟩
    exact ⟨⟨(Nat.floor_lt hwi).mpr h1, Nat.le_floor h2⟩, hp⟩

lemma wi_strict_sep {B Q : ℝ} (hB : 2 ≤ B) (hQ : 10 ≤ Q) {i j : ℕ} (hij : i < j) :
    2 * wi B Q i < wi B Q j := by
  unfold wi
  have hLQ : 2 ≤ Real.log Q := by
    have : Real.exp 2 ≤ 10 := by
      have h1 : Real.exp 1 ≤ 2.72 := by have := Real.exp_one_lt_d9; linarith
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h10 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      rw [h2]; nlinarith
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have hLQ0 : 0 < Real.log Q := by linarith
  have h7i : (1 : ℝ) ≤ (7 : ℝ) ^ i := one_le_pow₀ (by norm_num)
  have h7j : (7 : ℝ) ^ i * 7 ≤ (7 : ℝ) ^ j := by
    have h1 : i + 1 ≤ j := hij
    calc (7 : ℝ) ^ i * 7 = (7 : ℝ) ^ (i + 1) := by rw [pow_succ]
      _ ≤ (7 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) h1
  have hdiff : (12 : ℝ) ≤ (7 : ℝ) ^ j * B - (7 : ℝ) ^ i * B := by nlinarith
  have h2_le : (2 : ℝ) < (Real.log Q) ^ ((7 : ℝ) ^ j * B - (7 : ℝ) ^ i * B) := by
    calc (2 : ℝ) < (2 : ℝ) ^ (12 : ℝ) := by norm_num
      _ ≤ (Real.log Q) ^ (12 : ℝ) := Real.rpow_le_rpow (by norm_num) hLQ (by norm_num)
      _ ≤ (Real.log Q) ^ ((7 : ℝ) ^ j * B - (7 : ℝ) ^ i * B) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hdiff
  have hmul : (Real.log Q) ^ ((7 : ℝ) ^ i * B) *
      (Real.log Q) ^ ((7 : ℝ) ^ j * B - (7 : ℝ) ^ i * B) =
      (Real.log Q) ^ ((7 : ℝ) ^ j * B) := by
    rw [← Real.rpow_add hLQ0]; congr 1; ring
  have hpos : 0 < (Real.log Q) ^ ((7 : ℝ) ^ i * B) := Real.rpow_pos_of_pos hLQ0 _
  nlinarith

lemma dq_bounds {k : ℕ} (hk : 1 ≤ k) {B Q : ℝ} (hQ : 3 ≤ Q) {a : ℕ} (ha : dq k B Q a) :
    a0 k B Q < (a : ℝ) ∧ (a : ℝ) ≤ (2 : ℝ) ^ k * a0 k B Q := by
  obtain ⟨f, _, hfb, rfl⟩ := ha
  have hLQ0 : 0 < Real.log Q := Real.log_pos (by linarith)
  have hprod_lo : ∏ i : Fin k, (2 * (Real.log Q) ^ ((7 : ℝ) ^ (i : ℕ) * B)) = a0 k B Q := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow : ∏ i : Fin k, (Real.log Q) ^ ((7 : ℝ) ^ (i : ℕ) * B) =
        (Real.log Q) ^ (∑ i : Fin k, (7 : ℝ) ^ (i : ℕ) * B) :=
      (Real.rpow_sum_of_pos hLQ0 _ _).symm
    rw [hpow, ← Finset.sum_mul, sum_seven_pow_fin]
    unfold a0; congr 2; ring
  have hprod_hi : ∏ i : Fin k, (4 * (Real.log Q) ^ ((7 : ℝ) ^ (i : ℕ) * B)) =
      (2 : ℝ) ^ k * a0 k B Q := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow : ∏ i : Fin k, (Real.log Q) ^ ((7 : ℝ) ^ (i : ℕ) * B) =
        (Real.log Q) ^ (∑ i : Fin k, (7 : ℝ) ^ (i : ℕ) * B) :=
      (Real.rpow_sum_of_pos hLQ0 _ _).symm
    rw [hpow, ← Finset.sum_mul, sum_seven_pow_fin]
    unfold a0
    have hexp : ((7 : ℝ) ^ k - 1) / 6 * B = ((7 : ℝ) ^ k - 1) * B / 6 := by ring
    rw [hexp, show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num]
    ring
  rw [Nat.cast_prod]
  constructor
  · rw [← hprod_lo]
    have haux : ∀ s : Finset (Fin k), s.Nonempty →
        ∏ i ∈ s, (2 * (Real.log Q) ^ ((7 : ℝ) ^ (i : ℕ) * B)) < ∏ i ∈ s, (f i : ℝ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro h; exact absurd h (by simp)
      | @insert i s hi ih =>
        intro _
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        have hi0 : 0 < 2 * (Real.log Q) ^ ((7 : ℝ) ^ (i : ℕ) * B) := by positivity
        have hilt := (hfb i).1
        by_cases hs : s.Nonempty
        · have hs0 : 0 < ∏ j ∈ s, (2 * (Real.log Q) ^ ((7 : ℝ) ^ (j : ℕ) * B)) :=
            Finset.prod_pos fun j _ => by positivity
          exact mul_lt_mul'' hilt (ih hs) hi0.le hs0.le
        · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp [hilt]
    exact haux Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  · rw [← hprod_hi]
    exact Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (hfb i).2)

lemma mem_dset_iff {k : ℕ} (hk : 1 ≤ k) {B Q : ℝ} (hQ : 3 ≤ Q) {a : ℕ} :
    a ∈ dset k B Q ↔ dq k B Q a := by
  unfold dset
  simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro ha
  have hhi := (dq_bounds hk hQ ha).2
  have heq : (2 : ℝ) ^ k * a0 k B Q =
      4 ^ k * (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6) := by
    unfold a0
    rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num]
    ring
  rw [heq] at hhi
  have hle : a ≤ Nat.ceil (4 ^ k * (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6)) :=
    Nat.le_ceil _ |> fun h => by exact_mod_cast le_trans hhi h
  omega

lemma dq_strictMono {k : ℕ} {B Q : ℝ} (hB : 2 ≤ B) (hQ : 10 ≤ Q) {f : Fin k → ℕ}
    (hfb : ∀ i : Fin k, wi B Q (i : ℕ) < (f i : ℝ) ∧ (f i : ℝ) ≤ 2 * wi B Q (i : ℕ)) :
    StrictMono f := by
  intro i j hij
  have hsep := wi_strict_sep hB hQ hij
  have hlt : (f i : ℝ) < (f j : ℝ) := lt_trans (lt_of_le_of_lt (hfb i).2 hsep) (hfb j).1
  exact_mod_cast hlt

lemma squarefree_prod_fin_primes {k : ℕ} {f : Fin k → ℕ}
    (hfp : ∀ i : Fin k, Nat.Prime (f i)) (hinj : Function.Injective f) :
    Squarefree (∏ i : Fin k, f i) := by
  have aux : ∀ s : Finset (Fin k), Squarefree (∏ i ∈ s, f i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) := by
        refine Nat.Coprime.prod_right fun i hi => ?_
        have hne : f a ≠ f i := fun h => ha (hinj h ▸ hi)
        exact (Nat.coprime_primes (hfp a) (hfp i)).mpr hne
      exact Nat.squarefree_mul_iff.mpr ⟨hcop, (hfp a).prime.squarefree, ih⟩
  exact aux Finset.univ

lemma primeFactors_prod_fin_primes {k : ℕ} {f : Fin k → ℕ}
    (hfp : ∀ i : Fin k, Nat.Prime (f i)) :
    (∏ i : Fin k, f i).primeFactors = Finset.univ.image f := by
  have aux : ∀ s : Finset (Fin k), (∏ i ∈ s, f i).primeFactors = s.image f := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.image_insert]
      have hne1 : f a ≠ 0 := (hfp a).ne_zero
      have hne2 : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hfp i).ne_zero
      rw [Nat.primeFactors_mul hne1 hne2, (hfp a).primeFactors, ih, Finset.singleton_union]
  exact aux Finset.univ

lemma dq_rep_unique {k : ℕ} {B Q : ℝ} (hB : 2 ≤ B) (hQ : 10 ≤ Q) {f g : Fin k → ℕ}
    (hfp : ∀ i : Fin k, Nat.Prime (f i)) (hgp : ∀ i : Fin k, Nat.Prime (g i))
    (hfb : ∀ i : Fin k, wi B Q (i : ℕ) < (f i : ℝ) ∧ (f i : ℝ) ≤ 2 * wi B Q (i : ℕ))
    (hgb : ∀ i : Fin k, wi B Q (i : ℕ) < (g i : ℝ) ∧ (g i : ℝ) ≤ 2 * wi B Q (i : ℕ))
    (heq : ∏ i : Fin k, f i = ∏ i : Fin k, g i) : f = g := by
  funext i
  have hpf : f i ∈ (∏ j : Fin k, f j).primeFactors := by
    rw [primeFactors_prod_fin_primes hfp]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
  rw [heq, primeFactors_prod_fin_primes hgp] at hpf
  obtain ⟨j, -, hgf⟩ := Finset.mem_image.mp hpf
  have hij : i = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := wi_strict_sep hB hQ hlt
      have h1 := (hfb i).2; have h2 := (hgb j).1; rw [hgf] at h2; linarith
    · have := wi_strict_sep hB hQ hlt
      have h1 := (hgb j).2; have h2 := (hfb i).1; rw [hgf] at h1; linarith
  subst hij; exact hgf.symm

lemma dset_card_eq_prod {k : ℕ} (hk : 1 ≤ k) {B Q : ℝ} (hB : 2 ≤ B) (hQ : 10 ≤ Q) :
    (dset k B Q).card = ∏ i : Fin k, (Pbox B Q (i : ℕ)).card := by
  let S : Finset (Fin k → ℕ) := Fintype.piFinset (fun i : Fin k => Pbox B Q (i : ℕ))
  have hcardS : S.card = ∏ i : Fin k, (Pbox B Q (i : ℕ)).card := Fintype.card_piFinset _
  rw [← hcardS]
  symm
  refine Finset.card_bij (fun f _ => ∏ i : Fin k, f i) ?_ ?_ ?_
  · intro f hf
    rw [mem_dset_iff hk (by linarith)]
    rw [Fintype.mem_piFinset] at hf
    refine ⟨f, fun i => ((mem_Pbox_iff (by linarith)).mp (hf i)).1, ?_, rfl⟩
    intro i
    have hi := ((mem_Pbox_iff (by linarith)).mp (hf i)).2
    unfold wi at hi
    exact ⟨hi.1, by linarith [hi.2]⟩
  · intro f₁ hf₁ f₂ hf₂ heq
    rw [Fintype.mem_piFinset] at hf₁ hf₂
    exact dq_rep_unique hB hQ
      (fun i => ((mem_Pbox_iff (by linarith)).mp (hf₁ i)).1)
      (fun i => ((mem_Pbox_iff (by linarith)).mp (hf₂ i)).1)
      (fun i => ((mem_Pbox_iff (by linarith)).mp (hf₁ i)).2)
      (fun i => ((mem_Pbox_iff (by linarith)).mp (hf₂ i)).2) heq
  · intro a ha
    rw [mem_dset_iff hk (by linarith)] at ha
    obtain ⟨f, hfp, hfb, rfl⟩ := ha
    refine ⟨f, ?_, rfl⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [mem_Pbox_iff (by linarith)]
    unfold wi
    exact ⟨hfp i, (hfb i).1, by linarith [(hfb i).2]⟩

/-- Tail of `dset`: products of `p₂ ⋯ p_k` (for splitting `a = p₁ * a'`). -/
noncomputable def dtail (k : ℕ) (B Q : ℝ) : Finset ℕ :=
  (Fintype.piFinset (fun j : Fin (k - 1) => Pbox B Q ((j : ℕ) + 1))).image
    (fun g => ∏ j : Fin (k - 1), g j)

private lemma prod_fin_split {k : ℕ} (hk : 1 ≤ k) (f : Fin k → ℕ) :
    ∏ i : Fin k, f i = f ⟨0, by omega⟩ * ∏ j : Fin (k - 1), f ⟨(j : ℕ) + 1, by omega⟩ := by
  cases k with
  | zero => omega
  | succ m =>
    rw [Fin.prod_univ_succ]
    rfl

lemma dset_eq_image_mul {k : ℕ} (hk : 1 ≤ k) {B Q : ℝ} (hB : 2 ≤ B) (hQ : 10 ≤ Q) :
    dset k B Q = (Pbox B Q 0 ×ˢ dtail k B Q).image (fun pa => pa.1 * pa.2) ∧
    Set.InjOn (fun pa : ℕ × ℕ => pa.1 * pa.2) ((Pbox B Q 0 ×ˢ dtail k B Q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  constructor
  · ext a
    simp only [mem_dset_iff hk (by linarith), Finset.mem_image, Finset.mem_product, Prod.exists, dtail]
    constructor
    · rintro ⟨f, hfp, hfb, rfl⟩
      let i0 : Fin k := ⟨0, by omega⟩
      let g : Fin (k - 1) → ℕ := fun j => f ⟨(j : ℕ) + 1, by omega⟩
      refine ⟨f i0, ∏ j : Fin (k - 1), g j, ⟨?_, g, ?_, rfl⟩, ?_⟩
      · rw [mem_Pbox_iff (by linarith)]; unfold wi
        have h0 := hfb i0; simp only [i0] at h0 ⊢; exact ⟨hfp i0, h0.1, by linarith [h0.2]⟩
      · rw [Fintype.mem_piFinset]; intro j
        rw [mem_Pbox_iff (by linarith)]; unfold wi
        have hj := hfb ⟨(j : ℕ) + 1, by omega⟩
        exact ⟨hfp _, hj.1, by linarith [hj.2]⟩
      · exact (prod_fin_split hk f).symm
    · rintro ⟨p1, a', ⟨hp1, g, hg, rfl⟩, rfl⟩
      rw [Fintype.mem_piFinset] at hg
      let f : Fin k → ℕ := fun i =>
        if h0 : (i : ℕ) = 0 then p1 else g ⟨(i : ℕ) - 1, by omega⟩
      refine ⟨f, ?_, ?_, ?_⟩
      · intro i; dsimp only [f]; split_ifs with h0
        · exact ((mem_Pbox_iff (by linarith)).mp hp1).1
        · exact ((mem_Pbox_iff (by linarith)).mp (hg _)).1
      · intro i; dsimp only [f]; split_ifs with h0
        · have hb := ((mem_Pbox_iff (by linarith)).mp hp1).2
          unfold wi at hb; rw [h0]; exact ⟨hb.1, by linarith [hb.2]⟩
        · have hb := ((mem_Pbox_iff (by linarith)).mp (hg ⟨(i : ℕ) - 1, by omega⟩)).2
          unfold wi at hb
          have hsub : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
          rw [hsub] at hb; exact ⟨hb.1, by linarith [hb.2]⟩
      · rw [prod_fin_split hk f]
        have h0 : f ⟨0, by omega⟩ = p1 := by simp [f]
        have hrest : ∏ j : Fin (k - 1), f ⟨(j : ℕ) + 1, by omega⟩ = ∏ j : Fin (k - 1), g j :=
          Finset.prod_congr rfl fun j _ => by simp [f]
        rw [h0, hrest]
  · intro ⟨p₁, a₁⟩ h1 ⟨p₂, a₂⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product, dtail, Finset.mem_image,
      Fintype.mem_piFinset] at h1 h2
    obtain ⟨hp1, g1, hg1, rfl⟩ := h1
    obtain ⟨hp2, g2, hg2, rfl⟩ := h2
    let f1 : Fin k → ℕ := fun i => if h0 : (i : ℕ) = 0 then p₁ else g1 ⟨(i : ℕ) - 1, by omega⟩
    let f2 : Fin k → ℕ := fun i => if h0 : (i : ℕ) = 0 then p₂ else g2 ⟨(i : ℕ) - 1, by omega⟩
    have hprod1 : ∏ i : Fin k, f1 i = p₁ * ∏ j : Fin (k - 1), g1 j := by
      rw [prod_fin_split hk f1]
      have h0 : f1 ⟨0, by omega⟩ = p₁ := by simp [f1]
      have hr : ∏ j : Fin (k - 1), f1 ⟨(j : ℕ) + 1, by omega⟩ = ∏ j : Fin (k - 1), g1 j :=
        Finset.prod_congr rfl fun j _ => by simp [f1]
      rw [h0, hr]
    have hprod2 : ∏ i : Fin k, f2 i = p₂ * ∏ j : Fin (k - 1), g2 j := by
      rw [prod_fin_split hk f2]
      have h0 : f2 ⟨0, by omega⟩ = p₂ := by simp [f2]
      have hr : ∏ j : Fin (k - 1), f2 ⟨(j : ℕ) + 1, by omega⟩ = ∏ j : Fin (k - 1), g2 j :=
        Finset.prod_congr rfl fun j _ => by simp [f2]
      rw [h0, hr]
    have hf1p : ∀ i : Fin k, Nat.Prime (f1 i) := fun i => by
      change Nat.Prime (if h0 : (i : ℕ) = 0 then p₁ else g1 ⟨(i : ℕ) - 1, by omega⟩)
      split_ifs
      · exact ((mem_Pbox_iff (by linarith)).mp hp1).1
      · exact ((mem_Pbox_iff (by linarith)).mp (hg1 _)).1
    have hf2p : ∀ i : Fin k, Nat.Prime (f2 i) := fun i => by
      change Nat.Prime (if h0 : (i : ℕ) = 0 then p₂ else g2 ⟨(i : ℕ) - 1, by omega⟩)
      split_ifs
      · exact ((mem_Pbox_iff (by linarith)).mp hp2).1
      · exact ((mem_Pbox_iff (by linarith)).mp (hg2 _)).1
    have hf1b : ∀ i : Fin k, wi B Q (i : ℕ) < (f1 i : ℝ) ∧ (f1 i : ℝ) ≤ 2 * wi B Q (i : ℕ) := fun i => by
      change wi B Q (i : ℕ) < ((if h0 : (i : ℕ) = 0 then p₁ else g1 ⟨(i : ℕ) - 1, by omega⟩ : ℕ) : ℝ) ∧
        ((if h0 : (i : ℕ) = 0 then p₁ else g1 ⟨(i : ℕ) - 1, by omega⟩ : ℕ) : ℝ) ≤ 2 * wi B Q (i : ℕ)
      split_ifs with h0
      · rw [h0]; exact ((mem_Pbox_iff (by linarith)).mp hp1).2
      · have h := ((mem_Pbox_iff (by linarith)).mp (hg1 ⟨(i : ℕ) - 1, by omega⟩)).2
        rwa [show (i : ℕ) - 1 + 1 = (i : ℕ) by omega] at h
    have hf2b : ∀ i : Fin k, wi B Q (i : ℕ) < (f2 i : ℝ) ∧ (f2 i : ℝ) ≤ 2 * wi B Q (i : ℕ) := fun i => by
      change wi B Q (i : ℕ) < ((if h0 : (i : ℕ) = 0 then p₂ else g2 ⟨(i : ℕ) - 1, by omega⟩ : ℕ) : ℝ) ∧
        ((if h0 : (i : ℕ) = 0 then p₂ else g2 ⟨(i : ℕ) - 1, by omega⟩ : ℕ) : ℝ) ≤ 2 * wi B Q (i : ℕ)
      split_ifs with h0
      · rw [h0]; exact ((mem_Pbox_iff (by linarith)).mp hp2).2
      · have h := ((mem_Pbox_iff (by linarith)).mp (hg2 ⟨(i : ℕ) - 1, by omega⟩)).2
        rwa [show (i : ℕ) - 1 + 1 = (i : ℕ) by omega] at h
    have hfeq : f1 = f2 := dq_rep_unique hB hQ hf1p hf2p hf1b hf2b (by rw [hprod1, hprod2]; exact heq)
    have hp_eq : p₁ = p₂ := by
      have := congrFun hfeq ⟨0, by omega⟩; simpa [f1, f2] using this
    have hg_eq : g1 = g2 := by
      funext j
      have := congrFun hfeq ⟨(j : ℕ) + 1, by omega⟩
      simpa [f1, f2] using this
    exact Prod.ext hp_eq (by rw [hg_eq])

lemma dset_prime_props {k : ℕ} (hk : 1 ≤ k) {B Q : ℝ} (hB : 2 ≤ B) (hQ : 10 ≤ Q)
    {a : ℕ} (ha : a ∈ dset k B Q) :
    Squarefree a ∧ a.primeFactors.card = k ∧ 1 ≤ a ∧
      (∀ p ∈ a.primeFactors, wi B Q 0 < (p : ℝ) ∧ (p : ℝ) ≤ 2 * wi B Q (k - 1)) := by
  rw [mem_dset_iff hk (by linarith)] at ha
  obtain ⟨f, hfp, hfb, rfl⟩ := ha
  have hfb' : ∀ i : Fin k, wi B Q (i : ℕ) < (f i : ℝ) ∧ (f i : ℝ) ≤ 2 * wi B Q (i : ℕ) := by
    intro i; unfold wi; exact ⟨(hfb i).1, by linarith [(hfb i).2]⟩
  have hsm := dq_strictMono hB hQ hfb'
  have hsq := squarefree_prod_fin_primes hfp hsm.injective
  have hpf := primeFactors_prod_fin_primes hfp
  have hcard : (∏ i : Fin k, f i).primeFactors.card = k := by
    rw [hpf, Finset.card_image_of_injective _ hsm.injective, Finset.card_univ, Fintype.card_fin]
  have hpos : 1 ≤ ∏ i : Fin k, f i :=
    Finset.one_le_prod fun i _ => (hfp i).one_lt.le
  refine ⟨hsq, hcard, hpos, fun p hp => ?_⟩
  rw [hpf] at hp
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  have hLQ : 1 ≤ Real.log Q := by
    have := Real.exp_one_lt_d9
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have hlo : wi B Q 0 ≤ wi B Q (i : ℕ) := by
    unfold wi
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.rpow_le_rpow_of_exponent_le hLQ
    have : (1 : ℝ) ≤ (7 : ℝ) ^ (i : ℕ) := one_le_pow₀ (by norm_num)
    simp only [pow_zero]; nlinarith
  have hhi : wi B Q (i : ℕ) ≤ wi B Q (k - 1) := by
    unfold wi
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.rpow_le_rpow_of_exponent_le hLQ
    have : (7 : ℝ) ^ (i : ℕ) ≤ (7 : ℝ) ^ (k - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  exact ⟨lt_of_le_of_lt hlo (hfb' i).1, le_trans (hfb' i).2 (by linarith)⟩

/-- Asymptotic properties of `D_Q`, `Qset`, `xQ`, and `lamQ` for all sufficiently large `Q`. -/
structure LargeQProps (k : ℕ) (D γ B : ℝ) (N : ℤ) (Q : ℝ) : Prop where
  Q_ge : 100 ≤ Q
  logQ_ge : 4 ≤ Real.log Q
  loglogQ_ge : 1 ≤ Real.log (Real.log Q)
  x_ge : 100 ≤ xQ k B Q
  L_ge : Real.log Q ≤ Real.log (xQ k B Q)
  L_le : Real.log (xQ k B Q) ≤ 2 * Real.log Q
  L_diff : Real.log (xQ k B Q) - Real.log Q ≤
    ((7 : ℝ) ^ k * B + 4 * (k : ℝ) + 4) * Real.log (Real.log Q)
  logL_lo : (1 / 2 : ℝ) * Real.log (Real.log Q) ≤ Real.log (Real.log (xQ k B Q))
  logL_hi : Real.log (Real.log (xQ k B Q)) ≤ 2 * Real.log (Real.log Q)
  fam71 : Fam71 (xQ k B Q) k (lamQ k B Q)
    (B071S (theta2Par k D γ) (zetaPar k D γ) (iotaPar k D γ) (rhoPar k D γ) (CPar k D γ) (EPar k D γ) k)
    (theta2Par k D γ)
  famTII : Family (xQ k B Q) k (lamQ k B Q)
    (B0parS (1 / 11 : ℝ) (CPar k D γ) (EPar k D γ) (zetaPar k D γ) (zetaPar k D γ)
      (iotaPar k D γ) (rhoPar k D γ) k)
    (theta2Par k D γ)
  dset_sub_A71 : dset k B Q ⊆ Aset71 k (lamQ k B Q)
  dset_sub_ATII : dset k B Q ⊆ KcShiftTII.Aset (xQ k B Q) N k (lamQ k B Q)
  cop_N : ∀ a ∈ dset k B Q, Nat.Coprime a N.natAbs
  pf_le_z : ∀ a ∈ dset k B Q, ∀ p ∈ (a * N.natAbs).primeFactors,
    (p : ℝ) ≤ Real.exp ((Real.log (xQ k B Q)) ^ (zetaPar k D γ))
  aqN_lo : ∀ a ∈ dset k B Q, ∀ q ∈ Qset Q,
    4 * (xQ k B Q) ^ (3 / 4 : ℝ) ≤ (a : ℝ) * (q : ℝ) + (N : ℝ)
  aqN_hi : ∀ a ∈ dset k B Q, ∀ q ∈ Qset Q,
    (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ xQ k B Q
  log_aqN_close : ∀ a ∈ dset k B Q, ∀ q ∈ Qset Q,
    |Real.log ((a : ℝ) * (q : ℝ) + (N : ℝ)) - Real.log Q| ≤
      ((7 : ℝ) ^ k * B + 4 * (k : ℝ) + 4) * Real.log (Real.log Q)
  Qset_lo : (1 / 2 : ℝ) * Q / Real.log Q ≤ ((Qset Q).card : ℝ)
  Qset_hi : ((Qset Q).card : ℝ) ≤ 2 * Q / Real.log Q
  piQ_lo : (1 / 2 : ℝ) * Q / Real.log Q ≤ (((Finset.range (⌊Q⌋₊ + 1)).filter Nat.Prime).card : ℝ)
  dset_lo : (1 / (4 * (7 : ℝ) ^ k * B) ^ k) * a0 k B Q / (Real.log (Real.log (xQ k B Q))) ^ k ≤
    ((dset k B Q).card : ℝ)
  dset_hi : ((dset k B Q).card : ℝ) ≤
    (4 : ℝ) ^ k * a0 k B Q / (Real.log (Real.log (xQ k B Q))) ^ k
  Sbound_le : Sbound k (lamQ k B Q) ≤ ((7 : ℝ) ^ k * B + 4) * Real.log (Real.log (xQ k B Q))
  wi0_gt : 6 * Real.log (xQ k B Q) < wi B Q 0
  abN_lt_z : (2 : ℝ) ^ k * a0 k B Q * (N.natAbs : ℝ) <
    Real.exp ((Real.log (xQ k B Q)) ^ (zetaPar k D γ))
  N_le : (N.natAbs : ℝ) ≤ Q / 2

set_option maxHeartbeats 1600000 in
lemma eventually_largeQProps {k : ℕ} (hk : 7 ≤ k) {D γ B : ℝ} (hD : 0 ≤ D) (hγ : 0 < γ)
    (hγk : γ < ((k : ℝ) - 6) / 4 - D) (hB : B1Dyadic k D γ ≤ B)
    {N : ℤ} (hN : N ≠ 0) :
    ∀ᶠ Q : ℝ in atTop, LargeQProps k D γ B N Q := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hB36 : 36 ≤ B := le_trans (B1Dyadic_ge_36 k D γ) hB
  have hB2 : 2 ≤ B := by linarith
  have hP := paramHypS_dyadic hk hD hγ hγk
  have hB0_le : B071S (theta2Par k D γ) (zetaPar k D γ) (iotaPar k D γ)
      (rhoPar k D γ) (CPar k D γ) (EPar k D γ) k ≤ B := le_trans (le_max_right _ _) hB
  have hB0S_le : B0parS (1 / 11 : ℝ) (CPar k D γ) (EPar k D γ) (zetaPar k D γ) (zetaPar k D γ)
      (iotaPar k D γ) (rhoPar k D γ) k ≤ B :=
    le_trans (KcShiftSharp.Wrap.B0S_le le_rfl) hB0_le
  set θ₂ := theta2Par k D γ
  set ζ := zetaPar k D γ
  have hθ₂0 : 0 < θ₂ := hP.1
  have hζ0 : 0 < ζ := lt_trans hθ₂0 hP.2.2.1
  have hEexp : 0 < ((7 : ℝ) ^ k - 1) * B / 6 := by
    have : (1 : ℝ) < (7 : ℝ) ^ k := one_lt_pow₀ (by norm_num) (by omega)
    positivity
  set M_c : ℝ := (7 : ℝ) ^ k * B + 4 * (k : ℝ) + 4
  have hMc_pos : 0 < M_c := by positivity
  obtain ⟨Ydy, _, hdy⟩ := pi_dyadic_bounds
  obtain ⟨Ypi, _, hpi⟩ := pi_bounds
  -- Key eventual bounds as Q → ∞
  have ev_Q : ∀ᶠ Q : ℝ in atTop,
      max (max 1000 (max Ydy Ypi)) (2 * (N.natAbs : ℝ) + 100) ≤ Q :=
    eventually_ge_atTop _
  have ev_logQ : ∀ᶠ Q : ℝ in atTop,
      max (max 100 (Real.exp 10)) (max Ydy ((N.natAbs : ℝ) + 10)) ≤ Real.log Q :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have ev_loglogQ : ∀ᶠ Q : ℝ in atTop,
      max 10 (Real.log (3 * (4 : ℝ) ^ k) + 10) ≤ Real.log (Real.log Q) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop _)
  -- M_c * log(log Q) ≤ log Q / 2 AND (log(log Q) / log Q) * (7^k * B) ≤ log(3/2)
  have ev_ll_div : ∀ᶠ Q : ℝ in atTop,
      M_c * Real.log (Real.log Q) ≤ (1 / (4 * (7 : ℝ) ^ k * B + 4)) * Real.log Q := by
    have ho := (isLittleO_log_rpow_rpow_atTop 1 one_pos).bound
      (show (0 : ℝ) < 1 / (M_c * (4 * (7 : ℝ) ^ k * B + 4)) by positivity)
    filter_upwards [Real.tendsto_log_atTop.eventually ho, ev_logQ] with Q hQ hLQ
    have hLQ1 : 1 ≤ Real.log Q := by
      have h100 : (100 : ℝ) ≤ Real.log Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLQ
      linarith
    simp only [Real.norm_eq_abs, Real.rpow_one,
      abs_of_nonneg (Real.log_nonneg hLQ1), abs_of_nonneg (by linarith : 0 ≤ Real.log Q)] at hQ
    have hmul := mul_le_mul_of_nonneg_left hQ hMc_pos.le
    calc M_c * Real.log (Real.log Q)
        ≤ M_c * (1 / (M_c * (4 * (7 : ℝ) ^ k * B + 4)) * Real.log Q) := hmul
      _ = (1 / (4 * (7 : ℝ) ^ k * B + 4)) * Real.log Q := by field_simp [hMc_pos.ne']
  -- lamQ k ≤ L ^ θ₂
  have ev_lamk : ∀ᶠ Q : ℝ in atTop,
      (7 : ℝ) ^ k * B * (2 * Real.log (Real.log Q)) ≤ (Real.log Q) ^ θ₂ := by
    have ho := (isLittleO_log_rpow_rpow_atTop 1 hθ₂0).bound
      (show (0 : ℝ) < 1 / (2 * (7 : ℝ) ^ k * B) by positivity)
    filter_upwards [Real.tendsto_log_atTop.eventually ho, ev_logQ] with Q hQ hLQ
    have hLQ1 : 1 ≤ Real.log Q := by
      have h100 : (100 : ℝ) ≤ Real.log Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLQ
      linarith
    simp only [Real.norm_eq_abs, Real.rpow_one,
      abs_of_nonneg (Real.log_nonneg hLQ1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log Q) θ₂)] at hQ
    have hpos : 0 < 2 * (7 : ℝ) ^ k * B := by positivity
    have hmul := mul_le_mul_of_nonneg_left hQ hpos.le
    calc (7 : ℝ) ^ k * B * (2 * Real.log (Real.log Q))
        = (2 * (7 : ℝ) ^ k * B) * Real.log (Real.log Q) := by ring
      _ ≤ (2 * (7 : ℝ) ^ k * B) * (1 / (2 * (7 : ℝ) ^ k * B) * (Real.log Q) ^ θ₂) := hmul
      _ = (Real.log Q) ^ θ₂ := by field_simp [hpos.ne']
  -- (4 * 4^k * (N.natAbs + 1)) * (log Q)^(7^k * B) ≤ exp((log Q)^ζ)
  have ev_z : ∀ᶠ Q : ℝ in atTop,
      Real.log (4 * (4 : ℝ) ^ k * ((N.natAbs : ℝ) + 1)) + (7 : ℝ) ^ k * B * Real.log (Real.log Q) ≤
        (Real.log Q) ^ ζ := by
    have ho := (isLittleO_log_rpow_rpow_atTop 1 hζ0).bound
      (show (0 : ℝ) < 1 / (2 * (7 : ℝ) ^ k * B) by positivity)
    have hlim2 : ∀ᶠ Q : ℝ in atTop,
        Real.log (4 * (4 : ℝ) ^ k * ((N.natAbs : ℝ) + 1)) ≤ (1 / 2 : ℝ) * (Real.log Q) ^ ζ := by
      have ht : Tendsto (fun Q : ℝ => (Real.log Q) ^ ζ) atTop atTop :=
        (tendsto_rpow_atTop hζ0).comp Real.tendsto_log_atTop
      exact ht.eventually (eventually_ge_atTop (2 * Real.log (4 * (4 : ℝ) ^ k * ((N.natAbs : ℝ) + 1))))
        |>.mono fun Q hQ => by linarith
    filter_upwards [Real.tendsto_log_atTop.eventually ho, hlim2, ev_logQ] with Q hQ h2 hLQ
    have hLQ1 : 1 ≤ Real.log Q := by
      have h100 : (100 : ℝ) ≤ Real.log Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLQ
      linarith
    simp only [Real.norm_eq_abs, Real.rpow_one,
      abs_of_nonneg (Real.log_nonneg hLQ1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log Q) ζ)] at hQ
    have hpos : 0 < 2 * (7 : ℝ) ^ k * B := by positivity
    have hmul := mul_le_mul_of_nonneg_left hQ hpos.le
    have h1 : (7 : ℝ) ^ k * B * Real.log (Real.log Q) ≤ (1 / 2 : ℝ) * (Real.log Q) ^ ζ := by
      calc (7 : ℝ) ^ k * B * Real.log (Real.log Q)
          = (1 / 2 : ℝ) * ((2 * (7 : ℝ) ^ k * B) * Real.log (Real.log Q)) := by ring
        _ ≤ (1 / 2 : ℝ) * ((2 * (7 : ℝ) ^ k * B) * (1 / (2 * (7 : ℝ) ^ k * B) * (Real.log Q) ^ ζ)) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ = (1 / 2 : ℝ) * (Real.log Q) ^ ζ := by field_simp [hpos.ne']
    linarith
  -- 4 * xQ^(3/4) ≤ a0 * Q / 2  (i.e. 8 * (3 * 2^k * a0)^(3/4) ≤ a0 * Q^(1/4))
  have ev_x34 : ∀ᶠ Q : ℝ in atTop,
      4 * (3 * (4 : ℝ) ^ k * (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6)) ^ (3 / 4 : ℝ) ≤
        (1 / 2 : ℝ) * Q ^ (1 / 4 : ℝ) := by
    have ho := (isLittleO_log_rpow_rpow_atTop ((((7 : ℝ) ^ k - 1) * B / 6) * (3 / 4 : ℝ))
      (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (show (0 : ℝ) < 1 / (8 * (3 * (4 : ℝ) ^ k) ^ (3 / 4 : ℝ)) by positivity)
    filter_upwards [ho, ev_Q] with Q hQ h1000
    have hQ1 : 1 ≤ Q := by
      have h1 : (1000 : ℝ) ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h1000
      linarith
    have hLQ0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1
    simp only [Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hLQ0 _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Q) _)] at hQ
    have hfac : 0 < 4 * (3 * (4 : ℝ) ^ k) ^ (3 / 4 : ℝ) := by positivity
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hLQ0 _), ← Real.rpow_mul hLQ0]
    have hmul := mul_le_mul_of_nonneg_left hQ hfac.le
    calc 4 * ((3 * (4 : ℝ) ^ k) ^ (3 / 4 : ℝ) *
            (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6 * (3 / 4 : ℝ)))
        = (4 * (3 * (4 : ℝ) ^ k) ^ (3 / 4 : ℝ)) *
            (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6 * (3 / 4 : ℝ)) := by ring
      _ ≤ (4 * (3 * (4 : ℝ) ^ k) ^ (3 / 4 : ℝ)) *
            (1 / (8 * (3 * (4 : ℝ) ^ k) ^ (3 / 4 : ℝ)) * Q ^ (1 / 4 : ℝ)) := hmul
      _ = (1 / 2 : ℝ) * Q ^ (1 / 4 : ℝ) := by field_simp [hfac.ne']; ring
  filter_upwards [ev_Q, ev_logQ, ev_loglogQ, ev_ll_div, ev_lamk, ev_z, ev_x34]
    with Q hQ hLQ hLLQ hll hlamk hz hx34
  have hQ1000 : 1000 ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hQ
  have hQYdy : Ydy ≤ Q := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hQ
  have hQYpi : Ypi ≤ Q := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hQ
  have hQN2 : 2 * (N.natAbs : ℝ) + 100 ≤ Q := le_trans (le_max_right _ _) hQ
  have hQN : (N.natAbs : ℝ) + 100 ≤ Q := by
    have : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _; linarith only [hQN2, this]
  have hLQ100 : 100 ≤ Real.log Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLQ
  have hLQYdy : Ydy ≤ Real.log Q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLQ
  have hLQN : (N.natAbs : ℝ) + 10 ≤ Real.log Q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLQ
  have hLLQ10 : 10 ≤ Real.log (Real.log Q) := le_trans (le_max_left _ _) hLLQ
  have hLLQ_c : Real.log (3 * (4 : ℝ) ^ k) + 10 ≤ Real.log (Real.log Q) := le_trans (le_max_right _ _) hLLQ
  have hQ0 : 0 < Q := by linarith
  have hLQ0 : 0 < Real.log Q := by linarith
  have ha0_ge2 : 2 ≤ a0 k B Q := by
    unfold a0
    have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk1
    have h2 : (1 : ℝ) ≤ (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6) :=
      Real.one_le_rpow (by linarith) hEexp.le
    nlinarith only [h1, h2]
  have ha0_ge1 : 1 ≤ a0 k B Q := by linarith only [ha0_ge2]
  have ha0_pos : 0 < a0 k B Q := by linarith
  have hx_geQ : Q ≤ xQ k B Q := by
    unfold xQ
    have : (1 : ℝ) ≤ 3 * (2 : ℝ) ^ k * a0 k B Q := by
      have h21 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith only [h21, ha0_ge1]
    nlinarith only [this, hQ0]
  have hx0 : 0 < xQ k B Q := by linarith
  set x := xQ k B Q
  set L := Real.log x
  have hL_ge : Real.log Q ≤ L := Real.log_le_log hQ0 hx_geQ
  have hL_eq : L = Real.log (3 * (4 : ℝ) ^ k) +
      (((7 : ℝ) ^ k - 1) * B / 6) * Real.log (Real.log Q) + Real.log Q := by
    dsimp only [L, x]; unfold xQ a0
    have hrew : 3 * (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6)) * Q =
        (3 * (4 : ℝ) ^ k) * (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6) * Q := by
      rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num]; ring
    rw [hrew, Real.log_mul (by positivity) hQ0.ne',
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hLQ0 _).ne', Real.log_rpow hLQ0]
  have hL_diff : L - Real.log Q ≤ M_c * Real.log (Real.log Q) := by
    rw [hL_eq]
    have h7 : ((7 : ℝ) ^ k - 1) * B / 6 ≤ (7 : ℝ) ^ k * B := by
      have h70 : 0 ≤ (7 : ℝ) ^ k * B := by positivity
      linarith
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    dsimp only [M_c]
    nlinarith only [hLLQ_c, hLLQ10, h7, hk0]
  have hL_le2 : L ≤ 2 * Real.log Q := by
    have h1 : (1 / (4 * (7 : ℝ) ^ k * B + 4)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h71 : (1 : ℝ) ≤ (7 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith only [h71, hB2]
    have h2 : M_c * Real.log (Real.log Q) ≤ Real.log Q :=
      le_trans hll (mul_le_mul_of_nonneg_right h1 hLQ0.le |> fun h => by linarith)
    linarith
  have hlogL_lo : (1 / 2 : ℝ) * Real.log (Real.log Q) ≤ Real.log L := by
    have := Real.log_le_log hLQ0 hL_ge; linarith
  have hlogL_hi : Real.log L ≤ 2 * Real.log (Real.log Q) := by
    have h1 : Real.log L ≤ Real.log (2 * Real.log Q) := Real.log_le_log (by linarith) hL_le2
    rw [Real.log_mul (by norm_num) hLQ0.ne'] at h1
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    linarith
  -- Ratio bound: (L / log Q) ^ (7^i * B) < 2 for all i < k
  have hrat_lt2 : ∀ i : ℕ, i < k → L ^ ((7 : ℝ) ^ i * B) < 2 * (Real.log Q) ^ ((7 : ℝ) ^ i * B) := by
    intro i hi
    have h7i : (7 : ℝ) ^ i ≤ (7 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hi.le
    have h1 : L / Real.log Q ≤ 1 + 1 / (4 * (7 : ℝ) ^ k * B + 4) := by
      rw [div_le_iff₀ hLQ0]
      have : L - Real.log Q ≤ (1 / (4 * (7 : ℝ) ^ k * B + 4)) * Real.log Q := le_trans hL_diff hll
      linarith
    have hlog_rat : Real.log (L / Real.log Q) ≤ 1 / (4 * (7 : ℝ) ^ k * B + 4) := by
      have hpos : 0 < L / Real.log Q := div_pos (by linarith) hLQ0
      have hle := Real.log_le_sub_one_of_pos hpos
      linarith
    have hexp_le : ((7 : ℝ) ^ i * B) * Real.log (L / Real.log Q) ≤ 1 / 4 := by
      have hnn : 0 ≤ (7 : ℝ) ^ i * B := by positivity
      have h1' : ((7 : ℝ) ^ i * B) * Real.log (L / Real.log Q) ≤
          ((7 : ℝ) ^ i * B) * (1 / (4 * (7 : ℝ) ^ k * B + 4)) :=
        mul_le_mul_of_nonneg_left hlog_rat hnn
      have h2' : ((7 : ℝ) ^ i * B) / (4 * (7 : ℝ) ^ k * B + 4) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [h7i, hB2]
      linarith [show ((7 : ℝ) ^ i * B) * (1 / (4 * (7 : ℝ) ^ k * B + 4)) =
        ((7 : ℝ) ^ i * B) / (4 * (7 : ℝ) ^ k * B + 4) by ring]
    have hpow_lt : (L / Real.log Q) ^ ((7 : ℝ) ^ i * B) < 2 := by
      rw [Real.rpow_def_of_pos (div_pos (by linarith) hLQ0), mul_comm]
      calc Real.exp (((7 : ℝ) ^ i * B) * Real.log (L / Real.log Q))
          ≤ Real.exp (1 / 4 : ℝ) := Real.exp_le_exp.mpr hexp_le
        _ < 2 := by
            have h14 : Real.exp (1 / 4 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
            have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
              rw [← Real.exp_add]; norm_num
            have he1 : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
            have he2 : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith only [hsq, he1, Real.exp_pos (1 / 2 : ℝ)]
            linarith
    rw [Real.div_rpow (by linarith) hLQ0.le, div_lt_iff₀ (Real.rpow_pos_of_pos hLQ0 _)] at hpow_lt
    exact hpow_lt
  have hfam_base : ∀ Breq : ℝ, Breq ≤ B →
      Breq * Real.log L ≤ lamQ k B Q 1 ∧ lamQ k B Q k ≤ L ^ θ₂ ∧
      (∀ i : ℕ, 1 ≤ i → i < k → 7 * lamQ k B Q i ≤ lamQ k B Q (i + 1)) := by
    intro Breq hBreq
    refine ⟨?_, ?_, ?_⟩
    · unfold lamQ; simp only [Nat.sub_self, pow_zero, one_mul]
      exact mul_le_mul_of_nonneg_right hBreq (by linarith)
    · unfold lamQ
      have h7 : (7 : ℝ) ^ (k - 1) ≤ (7 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      have hpowL : (Real.log Q) ^ θ₂ ≤ L ^ θ₂ := Real.rpow_le_rpow hLQ0.le hL_ge hθ₂0.le
      have h1 : (7 : ℝ) ^ (k - 1) * B * Real.log L ≤ (7 : ℝ) ^ k * B * (2 * Real.log (Real.log Q)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h7 (by linarith)) hlogL_hi (by linarith) (by positivity)
      exact le_trans h1 (le_trans hlamk hpowL)
    · intro i hi1 hik
      unfold lamQ
      have hsub : i + 1 - 1 = i := by omega
      have hsub2 : i = (i - 1) + 1 := by omega
      rw [hsub]
      conv_rhs => rw [hsub2, pow_succ]
      linarith
  have hfam71 : Fam71 x k (lamQ k B Q)
      (B071S (theta2Par k D γ) (zetaPar k D γ) (iotaPar k D γ) (rhoPar k D γ) (CPar k D γ) (EPar k D γ) k)
      θ₂ := hfam_base _ hB0_le
  have hfamTII : Family x k (lamQ k B Q)
      (B0parS (1 / 11 : ℝ) (CPar k D γ) (EPar k D γ) (zetaPar k D γ) (zetaPar k D γ)
        (iotaPar k D γ) (rhoPar k D γ) k) θ₂ := hfam_base _ hB0S_le
  -- Containment of Pbox i in markSet71 / markSet
  have hwi_in : ∀ i : Fin k, ∀ p : ℕ, p ∈ Pbox B Q (i : ℕ) →
      Real.exp (lamQ k B Q ((i : ℕ) + 1)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * lamQ k B Q ((i : ℕ) + 1)) := by
    intro i p hp
    have hpb := ((mem_Pbox_iff (by linarith)).mp hp).2
    have hexp1 : Real.exp (lamQ k B Q ((i : ℕ) + 1)) = L ^ ((7 : ℝ) ^ (i : ℕ) * B) := by
      unfold lamQ; rw [Nat.add_sub_cancel, Real.rpow_def_of_pos (by linarith)]; congr 1; ring
    have hexp2 : Real.exp (2 * lamQ k B Q ((i : ℕ) + 1)) =
        L ^ ((7 : ℝ) ^ (i : ℕ) * B) * L ^ ((7 : ℝ) ^ (i : ℕ) * B) := by
      rw [two_mul, Real.exp_add, hexp1]
    rw [hexp1, hexp2]
    have hlt := hrat_lt2 (i : ℕ) i.isLt
    unfold wi at hpb
    refine ⟨lt_trans hlt hpb.1, ?_⟩
    have hLQ_pow : (Real.log Q) ^ ((7 : ℝ) ^ (i : ℕ) * B) ≤ L ^ ((7 : ℝ) ^ (i : ℕ) * B) :=
      Real.rpow_le_rpow hLQ0.le hL_ge (by positivity)
    have h4_le : (4 : ℝ) ≤ L ^ ((7 : ℝ) ^ (i : ℕ) * B) := by
      have h1 : (1 : ℝ) ≤ (7 : ℝ) ^ (i : ℕ) * B := by
        have h71 : (1 : ℝ) ≤ (7 : ℝ) ^ (i : ℕ) := one_le_pow₀ (by norm_num)
        nlinarith only [h71, hB2]
      calc (4 : ℝ) ≤ L ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
        _ ≤ L ^ ((7 : ℝ) ^ (i : ℕ) * B) := Real.rpow_le_rpow_of_exponent_le (by linarith) h1
    nlinarith only [hpb.2, hLQ_pow, h4_le]
  have hcop_N : ∀ a ∈ dset k B Q, Nat.Coprime a N.natAbs := by
    intro a ha
    have hpr := dset_prime_props hk1 hB2 (by linarith) ha
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpa : p ∣ a := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpN : p ∣ N.natAbs := hpd.trans (Nat.gcd_dvd_right _ _)
    have hp_mem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, by omega⟩
    have hgt := (hpr.2.2.2 p hp_mem).1
    have hleN : (p : ℝ) ≤ (N.natAbs : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hN) hpN
    have hwi0 : (N.natAbs : ℝ) < wi B Q 0 := by
      unfold wi; simp only [pow_zero, one_mul]
      have : Real.log Q ≤ (Real.log Q) ^ B := by
        calc Real.log Q = (Real.log Q) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (Real.log Q) ^ B := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      linarith
    linarith
  have hdset_sub_A71 : dset k B Q ⊆ Aset71 k (lamQ k B Q) := by
    intro a ha
    have hpr := dset_prime_props hk1 hB2 (by linarith) ha
    rw [mem_dset_iff hk1 (by linarith)] at ha
    obtain ⟨f, hfp, hfb, rfl⟩ := ha
    have hfb' : ∀ i : Fin k, f i ∈ Pbox B Q (i : ℕ) := by
      intro i; rw [mem_Pbox_iff (by linarith)]; unfold wi
      exact ⟨hfp i, (hfb i).1, by linarith [(hfb i).2]⟩
    have hsm := dq_strictMono hB2 (by linarith) (fun i => ((mem_Pbox_iff (by linarith)).mp (hfb' i)).2)
    have hpf := primeFactors_prod_fin_primes hfp
    have hle_sum : ((∏ i : Fin k, f i : ℕ) : ℝ) ≤ Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lamQ k B Q i) := by
      rw [Nat.cast_prod, Finset.mul_sum, Real.exp_sum]
      have hrew : ∏ i ∈ Finset.Icc 1 k, Real.exp (2 * lamQ k B Q i) =
          ∏ i : Fin k, Real.exp (2 * lamQ k B Q ((i : ℕ) + 1)) := by
        refine Finset.prod_bij (fun i hi => ⟨i - 1, by rw [Finset.mem_Icc] at hi; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ h => by
            rw [Finset.mem_Icc] at hi₁ hi₂
            have := congrArg Fin.val h; dsimp only at this; omega)
          (fun j _ => ⟨(j : ℕ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by simp)⟩)
          (fun i hi => by
            rw [Finset.mem_Icc] at hi
            change Real.exp (2 * lamQ k B Q i) = Real.exp (2 * lamQ k B Q (i - 1 + 1))
            rw [show i - 1 + 1 = i by omega])
      rw [hrew]
      exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => (hwi_in i (f i) (hfb' i)).2
    unfold Aset71
    rw [Finset.mem_filter, Finset.mem_Icc]
    unfold InA71
    refine ⟨⟨hpr.2.2.1, Nat.le_ceil _ |> fun h => by exact_mod_cast le_trans hle_sum h⟩,
      hpr.1, hpr.2.1, fun i => ?_⟩
    have hlogL0 : 0 < Real.log L := by linarith only [hlogL_lo, hLLQ10]
    have hfilt : (∏ j : Fin k, f j).primeFactors.filter (fun ℓ => ℓ ∈ markSet71 k (lamQ k B Q) i) =
        {f i} := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_singleton, hpf, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, hmj⟩
        have h1 := (Finset.mem_filter.mp hmj).2.2
        have h2 := hwi_in j (f j) (hfb' j)
        have hij : j = i := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have h7 : 2 * lamQ k B Q ((j : ℕ) + 1) < lamQ k B Q ((i : ℕ) + 1) := by
              unfold lamQ; rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
              have h7j : (7 : ℝ) ^ (j : ℕ) * 7 ≤ (7 : ℝ) ^ (i : ℕ) := by
                rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hlt
              have h7j0 : (0 : ℝ) < (7 : ℝ) ^ (j : ℕ) := by positivity
              have hpos : 0 < B * Real.log L := mul_pos (by linarith only [hB2]) hlogL0
              nlinarith only [h7j, h7j0, hpos]
            have := Real.exp_lt_exp.mpr h7; linarith [h1.1, h2.2]
          · have h7 : 2 * lamQ k B Q ((i : ℕ) + 1) < lamQ k B Q ((j : ℕ) + 1) := by
              unfold lamQ; rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
              have h7i : (7 : ℝ) ^ (i : ℕ) * 7 ≤ (7 : ℝ) ^ (j : ℕ) := by
                rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hlt
              have h7i0 : (0 : ℝ) < (7 : ℝ) ^ (i : ℕ) := by positivity
              have hpos : 0 < B * Real.log L := mul_pos (by linarith only [hB2]) hlogL0
              nlinarith only [h7i, h7i0, hpos]
            have := Real.exp_lt_exp.mpr h7; linarith [h1.2, h2.1]
        subst hij; rfl
      · rintro rfl
        refine ⟨⟨i, rfl⟩, ?_⟩
        unfold markSet71
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hi := hwi_in i (f i) (hfb' i)
        have hle_k : lamQ k B Q ((i : ℕ) + 1) ≤ lamQ k B Q k := by
          unfold lamQ; rw [Nat.add_sub_cancel]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by linarith only [hB2]))
            hlogL0.le
        have hle_top : (f i : ℝ) ≤ Real.exp (2 * lamQ k B Q k) :=
          le_trans hi.2 (Real.exp_le_exp.mpr (by linarith only [hle_k]))
        exact ⟨⟨(hfp i).one_lt.le, Nat.le_ceil _ |> fun h => by exact_mod_cast le_trans hle_top h⟩,
          hfp i, hi⟩
    rw [hfilt, Finset.card_singleton]
  have hdset_sub_ATII : dset k B Q ⊆ KcShiftTII.Aset x N k (lamQ k B Q) := by
    intro a ha
    have h71 := hdset_sub_A71 ha
    have hpr := dset_prime_props hk1 hB2 (by linarith) ha
    have ha_hi := (dq_bounds hk1 (by linarith) ((mem_dset_iff hk1 (by linarith)).mp ha)).2
    have ha_le_5x : (a : ℝ) ≤ 5 * x := by
      have h1 : (2 : ℝ) ^ k * a0 k B Q ≤ x := by
        dsimp only [x]; unfold xQ
        have hpos : 0 < (2 : ℝ) ^ k * a0 k B Q := by positivity
        nlinarith only [hpos, hQ1000]
      linarith only [ha_hi, h1, hx0]
    have ha_le_fl : a ≤ Nat.floor (5 * x) + N.natAbs :=
      le_trans (Nat.le_floor ha_le_5x) (Nat.le_add_right _ _)
    have h71_in : InA71 k (lamQ k B Q) a := (Finset.mem_filter.mp h71).2
    unfold KcShiftTII.Aset
    rw [Finset.mem_filter, Finset.mem_Icc]
    unfold KcShiftTII.InA
    refine ⟨⟨hpr.2.2.1, ha_le_fl⟩, hpr.1, hpr.2.1, fun i => ?_⟩
    have hlogL0 : 0 < Real.log L := by linarith only [hlogL_lo, hLLQ10]
    have hfilt : a.primeFactors.filter (fun ℓ => ℓ ∈ KcShiftTII.markSet x N k (lamQ k B Q) i) =
        a.primeFactors.filter (fun ℓ => ℓ ∈ markSet71 k (lamQ k B Q) i) := by
      ext ℓ
      simp only [Finset.mem_filter, KcShiftTII.markSet, markSet71, Finset.mem_Icc]
      constructor
      · rintro ⟨hℓa, ⟨h1, _⟩, h3, h4⟩
        have hle_k : lamQ k B Q ((i : ℕ) + 1) ≤ lamQ k B Q k := by
          unfold lamQ; rw [Nat.add_sub_cancel]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by linarith only [hB2]))
            hlogL0.le
        have hle_top : (ℓ : ℝ) ≤ Real.exp (2 * lamQ k B Q k) :=
          le_trans h4.2 (Real.exp_le_exp.mpr (by linarith only [hle_k]))
        exact ⟨hℓa, ⟨h1, Nat.le_ceil _ |> fun h => by exact_mod_cast le_trans hle_top h⟩, h3, h4⟩
      · rintro ⟨hℓa, ⟨h1, _⟩, h3, h4⟩
        have hℓa_le : ℓ ≤ a := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hℓa)
        exact ⟨hℓa, ⟨h1, le_trans hℓa_le ha_le_fl⟩, h3, h4⟩
    rw [hfilt]
    exact h71_in.2.2 i
  have habN_lt_z : (2 : ℝ) ^ k * a0 k B Q * (N.natAbs : ℝ) < Real.exp (L ^ ζ) := by
    have h1 : (2 : ℝ) ^ k * a0 k B Q * (N.natAbs : ℝ) <
        4 * (4 : ℝ) ^ k * ((N.natAbs : ℝ) + 1) * (Real.log Q) ^ ((7 : ℝ) ^ k * B) := by
      unfold a0
      rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num]
      have hpow : (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6) ≤ (Real.log Q) ^ ((7 : ℝ) ^ k * B) := by
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        have h7p : 0 ≤ (7 : ℝ) ^ k * B := by positivity
        linarith
      have hpos : 0 < (2 : ℝ) ^ k * (2 : ℝ) ^ k := by positivity
      have hN0 : 0 ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k * (N.natAbs : ℝ) by positivity)
      have hLQp1 : (1 : ℝ) ≤ (Real.log Q) ^ ((7 : ℝ) ^ k * B) :=
        Real.one_le_rpow (by linarith only [hLQ100]) (by positivity)
      calc (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6)) * (N.natAbs : ℝ)
          = ((2 : ℝ) ^ k * (2 : ℝ) ^ k * (N.natAbs : ℝ)) * (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6) := by ring
        _ ≤ ((2 : ℝ) ^ k * (2 : ℝ) ^ k * (N.natAbs : ℝ)) * (Real.log Q) ^ ((7 : ℝ) ^ k * B) := hmul
        _ < 4 * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) * ((N.natAbs : ℝ) + 1) * (Real.log Q) ^ ((7 : ℝ) ^ k * B) := by
            have h1 : (2 : ℝ) ^ k * (2 : ℝ) ^ k * (N.natAbs : ℝ) <
                4 * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) * ((N.natAbs : ℝ) + 1) := by nlinarith only [hpos, hN0]
            exact mul_lt_mul_of_pos_right h1 (by linarith only [hLQp1])
    have h2 : 4 * (4 : ℝ) ^ k * ((N.natAbs : ℝ) + 1) * (Real.log Q) ^ ((7 : ℝ) ^ k * B) ≤
        Real.exp (L ^ ζ) := by
      rw [← Real.exp_log (show 0 < 4 * (4 : ℝ) ^ k * ((N.natAbs : ℝ) + 1) *
        (Real.log Q) ^ ((7 : ℝ) ^ k * B) by positivity)]
      apply Real.exp_le_exp.mpr
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hLQ0 _).ne', Real.log_rpow hLQ0]
      exact le_trans hz (Real.rpow_le_rpow hLQ0.le hL_ge hζ0.le)
    linarith
  have hpf_le_z : ∀ a ∈ dset k B Q, ∀ p ∈ (a * N.natAbs).primeFactors,
      (p : ℝ) ≤ Real.exp (L ^ ζ) := by
    intro a ha p hp
    have hpr := dset_prime_props hk1 hB2 (by linarith) ha
    have ha_hi := (dq_bounds hk1 (by linarith) ((mem_dset_iff hk1 (by linarith)).mp ha)).2
    have hpdvd : p ∣ a * N.natAbs := Nat.dvd_of_mem_primeFactors hp
    have hne : a * N.natAbs ≠ 0 := mul_ne_zero (by omega) (Int.natAbs_ne_zero.mpr hN)
    have hp_le : (p : ℝ) ≤ (a : ℝ) * (N.natAbs : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hpdvd
    have hmul : (a : ℝ) * (N.natAbs : ℝ) ≤ (2 : ℝ) ^ k * a0 k B Q * (N.natAbs : ℝ) :=
      mul_le_mul_of_nonneg_right ha_hi (Nat.cast_nonneg _)
    linarith
  have haqN_lo : ∀ a ∈ dset k B Q, ∀ q ∈ Qset Q, 4 * x ^ (3 / 4 : ℝ) ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) := by
    intro a ha q hq
    have ha_lo := (dq_bounds hk1 (by linarith) ((mem_dset_iff hk1 (by linarith)).mp ha)).1
    have hq_lo := ((mem_Qset_iff hQ0.le).mp hq).2.1
    have hN_ge : -((N.natAbs : ℝ)) ≤ (N : ℝ) := by
      have := neg_abs_le (N : ℝ); simpa [Int.cast_abs] using this
    have h4x : 4 * x ^ (3 / 4 : ℝ) ≤ (1 / 2 : ℝ) * (a0 k B Q * Q) := by
      have hx_eq : x = (3 * (4 : ℝ) ^ k * (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6)) * Q := by
        dsimp only [x]; unfold xQ a0
        rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num]; ring
      rw [hx_eq, Real.mul_rpow (by positivity) hQ0.le]
      have hQsplit : Q ^ (1 / 4 : ℝ) * Q ^ (3 / 4 : ℝ) = Q := by
        rw [← Real.rpow_add hQ0]; norm_num
      have hmul := mul_le_mul_of_nonneg_right hx34 (Real.rpow_nonneg hQ0.le (3 / 4 : ℝ))
      have h1 : 4 * (3 * (4 : ℝ) ^ k * (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6)) ^ (3 / 4 : ℝ) *
          Q ^ (3 / 4 : ℝ) ≤ (1 / 2 : ℝ) * Q := by
        calc _ ≤ (1 / 2 : ℝ) * Q ^ (1 / 4 : ℝ) * Q ^ (3 / 4 : ℝ) := hmul
          _ = (1 / 2 : ℝ) * (Q ^ (1 / 4 : ℝ) * Q ^ (3 / 4 : ℝ)) := by ring
          _ = (1 / 2 : ℝ) * Q := by rw [hQsplit]
      nlinarith only [h1, ha0_ge1, hQ0]
    have haq_gt : a0 k B Q * Q < (a : ℝ) * (q : ℝ) :=
      mul_lt_mul'' ha_lo hq_lo ha0_pos.le hQ0.le
    have hN_small : (N.natAbs : ℝ) ≤ (1 / 2 : ℝ) * (a0 k B Q * Q) := by nlinarith only [hQN, hQ1000, ha0_ge2]
    linarith
  have haqN_hi : ∀ a ∈ dset k B Q, ∀ q ∈ Qset Q, (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ x := by
    intro a ha q hq
    have ha_hi := (dq_bounds hk1 (by linarith) ((mem_dset_iff hk1 (by linarith)).mp ha)).2
    have hq_hi := ((mem_Qset_iff hQ0.le).mp hq).2.2
    have hN_le : (N : ℝ) ≤ (N.natAbs : ℝ) := by
      have := le_abs_self (N : ℝ); simpa [Int.cast_abs] using this
    have hmul : (a : ℝ) * (q : ℝ) ≤ 2 * (2 : ℝ) ^ k * a0 k B Q * Q := by
      have := mul_le_mul ha_hi hq_hi (Nat.cast_nonneg _) (by positivity)
      linarith
    have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have h2ka0 : (1 : ℝ) ≤ (2 : ℝ) ^ k * a0 k B Q := by nlinarith only [h2k, ha0_ge1]
    have hNx : (N.natAbs : ℝ) ≤ (2 : ℝ) ^ k * a0 k B Q * Q := by nlinarith only [hQN, hQ1000, h2ka0]
    dsimp only [x]; unfold xQ; linarith
  have hlog_aqN : ∀ a ∈ dset k B Q, ∀ q ∈ Qset Q,
      |Real.log ((a : ℝ) * (q : ℝ) + (N : ℝ)) - Real.log Q| ≤ M_c * Real.log (Real.log Q) := by
    intro a ha q hq
    have hhi := haqN_hi a ha q hq
    have ha_lo := (dq_bounds hk1 (by linarith) ((mem_dset_iff hk1 (by linarith)).mp ha)).1
    have hq_lo := ((mem_Qset_iff hQ0.le).mp hq).2.1
    have hN_ge : -((N.natAbs : ℝ)) ≤ (N : ℝ) := by
      have := neg_abs_le (N : ℝ); simpa [Int.cast_abs] using this
    have hlo : Q / 2 ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) := by
      have haq : a0 k B Q * Q < (a : ℝ) * (q : ℝ) := mul_lt_mul'' ha_lo hq_lo ha0_pos.le hQ0.le
      nlinarith only [haq, hN_ge, hQN, hQ1000, ha0_ge2]
    have hlog_hi : Real.log ((a : ℝ) * (q : ℝ) + (N : ℝ)) ≤ L :=
      Real.log_le_log (by linarith) hhi
    have hlog_lo : Real.log Q - 1 ≤ Real.log ((a : ℝ) * (q : ℝ) + (N : ℝ)) := by
      have h1 : Real.log (Q / 2) ≤ Real.log ((a : ℝ) * (q : ℝ) + (N : ℝ)) :=
        Real.log_le_log (by linarith) hlo
      rw [Real.log_div hQ0.ne' (by norm_num)] at h1
      have hl2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith
    have hMc1 : (1 : ℝ) ≤ M_c * Real.log (Real.log Q) := by
      have hMc_ge1 : (1 : ℝ) ≤ M_c := by
        dsimp only [M_c]
        have h1 : 0 ≤ (7 : ℝ) ^ k * B := by positivity
        have h2 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      nlinarith only [hMc_ge1, hLLQ10]
    rw [abs_le]
    constructor <;> linarith [hL_diff, hMc1]
  have hQset_bds := hdy Q hQYdy
  have hpiQ_bds := hpi Q hQYpi
  have hlogL0 : 0 < Real.log L := by linarith only [hlogL_lo, hLLQ10]
  -- Cardinality of dset k B Q
  have hdset_card := dset_card_eq_prod (Q := Q) hk1 hB2 (by linarith only [hQ1000])
  have hdset_bds :
      (1 / (4 * (7 : ℝ) ^ k * B) ^ k) * a0 k B Q / (Real.log L) ^ k ≤ ((dset k B Q).card : ℝ) ∧
      ((dset k B Q).card : ℝ) ≤ (4 : ℝ) ^ k * a0 k B Q / (Real.log L) ^ k := by
    rw [hdset_card, Nat.cast_prod]
    have hbox : ∀ i : Fin k,
        (1 / (4 * (7 : ℝ) ^ k * B)) * wi B Q (i : ℕ) / Real.log L ≤ ((Pbox B Q (i : ℕ)).card : ℝ) ∧
        ((Pbox B Q (i : ℕ)).card : ℝ) ≤ 4 * wi B Q (i : ℕ) / Real.log L := by
      intro i
      have hwi_ge : Ydy ≤ wi B Q (i : ℕ) := by
        unfold wi
        have h1 : (1 : ℝ) ≤ (7 : ℝ) ^ (i : ℕ) * B := by
          have h71 : (1 : ℝ) ≤ (7 : ℝ) ^ (i : ℕ) := one_le_pow₀ (by norm_num)
          nlinarith only [h71, hB2]
        have h2 : Real.log Q ≤ (Real.log Q) ^ ((7 : ℝ) ^ (i : ℕ) * B) := by
          calc Real.log Q = (Real.log Q) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) h1
        linarith
      have hb := hdy (wi B Q (i : ℕ)) hwi_ge
      change (1 / 2 : ℝ) * wi B Q (i : ℕ) / Real.log (wi B Q (i : ℕ)) ≤ ((Pbox B Q (i : ℕ)).card : ℝ) ∧
        ((Pbox B Q (i : ℕ)).card : ℝ) ≤ 2 * wi B Q (i : ℕ) / Real.log (wi B Q (i : ℕ)) at hb
      have hlog_wi : Real.log (wi B Q (i : ℕ)) =
          Real.log 2 + ((7 : ℝ) ^ (i : ℕ) * B) * Real.log (Real.log Q) := by
        unfold wi
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hLQ0 _).ne', Real.log_rpow hLQ0]
      have hl2_0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hl2_1 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      have h7i : (1 : ℝ) ≤ (7 : ℝ) ^ (i : ℕ) := one_le_pow₀ (by norm_num)
      have h7ik : (7 : ℝ) ^ (i : ℕ) * 7 ≤ (7 : ℝ) ^ k := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) i.isLt
      have hlog_wi_lo : (1 / 2 : ℝ) * Real.log L ≤ Real.log (wi B Q (i : ℕ)) := by
        have h7B : (1 : ℝ) ≤ (7 : ℝ) ^ (i : ℕ) * B := by nlinarith only [h7i, hB36]
        rw [hlog_wi]; nlinarith only [hl2_0, h7B, hlogL_hi, hLLQ10]
      have hlog_wi_hi : Real.log (wi B Q (i : ℕ)) ≤ 2 * (7 : ℝ) ^ k * B * Real.log L := by
        have h7k1 : (1 : ℝ) ≤ (7 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have h7iB : 7 * ((7 : ℝ) ^ (i : ℕ) * B) ≤ (7 : ℝ) ^ k * B := by nlinarith only [h7ik, hB36]
        have h7kB : (1 : ℝ) ≤ (7 : ℝ) ^ k * B := by nlinarith only [h7k1, hB36]
        have hterm : ((7 : ℝ) ^ (i : ℕ) * B) * Real.log (Real.log Q) ≤ (7 : ℝ) ^ k * B * Real.log L := by
          have h0 : 0 ≤ (7 : ℝ) ^ (i : ℕ) * B := by positivity
          have h1 : (7 : ℝ) ^ (i : ℕ) * B ≤ (1 / 2 : ℝ) * ((7 : ℝ) ^ k * B) := by linarith only [h7iB, h0]
          have h2 : Real.log (Real.log Q) ≤ 2 * Real.log L := by linarith only [hlogL_lo]
          calc ((7 : ℝ) ^ (i : ℕ) * B) * Real.log (Real.log Q)
              ≤ ((1 / 2 : ℝ) * ((7 : ℝ) ^ k * B)) * (2 * Real.log L) :=
                mul_le_mul h1 h2 (by linarith only [hLLQ10]) (by positivity)
            _ = (7 : ℝ) ^ k * B * Real.log L := by ring
        have hlogL1 : 1 ≤ Real.log L := by linarith only [hlogL_lo, hLLQ10]
        have h1_le : (1 : ℝ) ≤ (7 : ℝ) ^ k * B * Real.log L := by nlinarith only [h7kB, hlogL1]
        rw [hlog_wi]; linarith only [hl2_1, hterm, h1_le]
      have hwi_pos : 0 < wi B Q (i : ℕ) := by unfold wi; positivity
      constructor
      · refine le_trans ?_ hb.1
        rw [div_le_div_iff₀ hlogL0 (by linarith only [hlog_wi_lo, hlogL0])]
        have : (1 / (4 * (7 : ℝ) ^ k * B)) * wi B Q (i : ℕ) * (2 * (7 : ℝ) ^ k * B * Real.log L) =
            (1 / 2 : ℝ) * wi B Q (i : ℕ) * Real.log L := by field_simp; ring
        have hstep := mul_le_mul_of_nonneg_left hlog_wi_hi
          (show 0 ≤ (1 / (4 * (7 : ℝ) ^ k * B)) * wi B Q (i : ℕ) by positivity)
        linarith
      · refine le_trans hb.2 ?_
        rw [div_le_div_iff₀ (by linarith only [hlog_wi_lo, hlogL0]) hlogL0]
        nlinarith only [hwi_pos, hlog_wi_lo]
    have hprod_wi : ∏ i : Fin k, wi B Q (i : ℕ) = a0 k B Q := by
      unfold wi
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← Real.rpow_sum_of_pos hLQ0, ← Finset.sum_mul, sum_seven_pow_fin]
      unfold a0; congr 2; ring
    constructor
    · calc (1 / (4 * (7 : ℝ) ^ k * B) ^ k) * a0 k B Q / (Real.log L) ^ k
          = ∏ i : Fin k, ((1 / (4 * (7 : ℝ) ^ k * B)) * wi B Q (i : ℕ) / Real.log L) := by
            rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
              Finset.prod_const, Finset.card_univ, Fintype.card_fin, hprod_wi, one_div_pow]
        _ ≤ ∏ i : Fin k, ((Pbox B Q (i : ℕ)).card : ℝ) :=
            Finset.prod_le_prod₀ (fun i _ => by unfold wi; positivity) fun i _ => (hbox i).1
    · calc ∏ i : Fin k, ((Pbox B Q (i : ℕ)).card : ℝ)
          ≤ ∏ i : Fin k, (4 * wi B Q (i : ℕ) / Real.log L) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => (hbox i).2
        _ = (4 : ℝ) ^ k * a0 k B Q / (Real.log L) ^ k := by
            rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
              Finset.prod_const, Finset.card_univ, Fintype.card_fin, hprod_wi]
  have hSbound : Sbound k (lamQ k B Q) ≤ ((7 : ℝ) ^ k * B + 4) * Real.log L := by
    unfold Sbound lamQ
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_seven_pow_Icc]
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        have he1 : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
        nlinarith only [hsq, he1, Real.exp_pos (1 / 2 : ℝ)]
      exact (Real.le_log_iff_exp_le (by norm_num)).mpr this
    have h1 : (((7 : ℝ) ^ k - 1) / 6 * B * Real.log L) / Real.log 2 ≤
        ((7 : ℝ) ^ k * B) * Real.log L := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      have hpos : 0 ≤ (7 : ℝ) ^ k * B * Real.log L := by positivity
      have hbl : 0 ≤ B * Real.log L := by positivity
      have hhalf : ((7 : ℝ) ^ k - 1) / 6 * B * Real.log L ≤ (1 / 2 : ℝ) * ((7 : ℝ) ^ k * B * Real.log L) := by
        linarith only [hpos, hbl]
      nlinarith only [hl2, hhalf, hpos]
    linarith
  have hwi0_gt : 6 * L < wi B Q 0 := by
    unfold wi; simp only [pow_zero, one_mul]
    have h2 : (Real.log Q) ^ (2 : ℝ) ≤ (Real.log Q) ^ B :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_two] at h2
    nlinarith only [h2, hLQ100, hL_le2]
  exact ⟨by linarith, by linarith, by linarith, by linarith, hL_ge, hL_le2, hL_diff,
    hlogL_lo, hlogL_hi, hfam71, hfamTII, hdset_sub_A71, hdset_sub_ATII, hcop_N,
    hpf_le_z, haqN_lo, haqN_hi, hlog_aqN, hQset_bds.1, hQset_bds.2, hpiQ_bds.1,
    hdset_bds.1, hdset_bds.2, hSbound, hwi0_gt, habN_lt_z, by linarith only [hQN2]⟩

end KcShiftSec10
