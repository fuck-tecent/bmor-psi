import Mathlib
import Conjectures.Goldbach.KcShiftLem72MultiplierMass

/-!
# Multiplier set and weighted-to-unweighted cutoff helpers

Self-contained elementary helpers (`mset_eq_Aset`, `sum_seven_pow_Icc`, `Sa_ge_one`,
`cnt_lo_card_le`, `Rw_between_cnt_hi`, and two polylog limit lemmas) so the main assembly
does not depend on the fixed-shift `PerronS` / `Cor73Sharp` modules.
-/

namespace KcShiftUnif.Cutoff

open Finset Filter

lemma prod_primeFactors_of_sqfree {a : ℕ} (ha : a ≠ 0) (hsq : Squarefree a) :
    ∏ p ∈ a.primeFactors, p = a := by
  have h1 := Nat.prod_primeFactors_pow_factorization ha
  conv_rhs => rw [h1]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hle := (Nat.squarefree_iff_factorization_le_one ha).mp hsq p
  have hpos : 0 < a.factorization p := Nat.Prime.factorization_pos_of_dvd
    (Nat.prime_of_mem_primeFactors hp) ha (Nat.dvd_of_mem_primeFactors hp)
  have heq : a.factorization p = 1 := by omega
  rw [heq, pow_one]

lemma squarefree_prod_primes {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (hp : ∀ i ∈ s, (f i).Prime) (hinj : Set.InjOn f (s : Set ι)) :
    Squarefree (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hpa : (f a).Prime := hp a (Finset.mem_insert_self a s)
    have hps : ∀ i ∈ s, (f i).Prime := fun i hi => hp i (Finset.mem_insert_of_mem hi)
    have hinjs : Set.InjOn f (s : Set ι) :=
      hinj.mono (fun _ hx => Finset.mem_insert_of_mem hx)
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) := by
      refine Nat.Coprime.prod_right fun i hi => ?_
      have hne : f a ≠ f i := fun h =>
        ha (hinj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) h ▸ hi)
      exact (Nat.coprime_primes hpa (hps i hi)).mpr hne
    exact (Nat.squarefree_mul hcop).mpr ⟨hpa.squarefree, ih hps hinjs⟩

lemma sum_seven_pow_Icc (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, (7 : ℝ) ^ (i - 1) = ((7 : ℝ) ^ k - 1) / 6 := by
  have h1 : ∑ i ∈ Finset.Icc 1 k, (7 : ℝ) ^ (i - 1) = ∑ j ∈ Finset.range k, (7 : ℝ) ^ j := by
    refine Finset.sum_nbij (fun i => i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ h
      dsimp only at h
      rw [Finset.mem_coe, Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        Nat.add_sub_cancel j 1⟩
    · intro i _
      rfl
  rw [h1, geom_sum_eq (by norm_num)]
  ring

theorem mset_eq_Aset {k : ℕ} (hk : 1 ≤ k) {B x : ℝ} (hB : 2 ≤ B) (hx : Real.exp 2 ≤ x) :
    let L := Real.log x
    let lam := fun i : ℕ => (7 : ℝ) ^ (i - 1) * B * Real.log L
    let P := fun i : Fin k => (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter
      (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)))
    let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
      ∀ i : Fin k, (a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1
    let Aset := (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter inA
    let mult := fun a : ℕ => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧
      (∀ i : Fin k, L ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧
        (f i : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i
    let mset := @Finset.filter ℕ mult (Classical.decPred mult)
      (Finset.range (Nat.ceil (L ^ (((7 : ℝ) ^ k - 1) * B / 3)) + 1))
    Aset = mset := by
  classical
  intro L lam P inA Aset mult mset
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  have hL2 : 2 ≤ L := by
    rw [show L = Real.log x from rfl, Real.le_log_iff_exp_le hxpos]
    exact hx
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hexp_lo : ∀ i : Fin k, Real.exp (lam ((i : ℕ) + 1)) = L ^ ((7 : ℝ) ^ (i : ℕ) * B) := by
    intro i
    simp only [lam, Nat.add_sub_cancel]
    rw [Real.rpow_def_of_pos hL0]
    congr 1; ring
  have hexp_hi : ∀ i : Fin k,
      Real.exp (2 * lam ((i : ℕ) + 1)) = L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) := by
    intro i
    simp only [lam, Nat.add_sub_cancel]
    rw [Real.rpow_def_of_pos hL0]
    congr 1; ring
  have hsum_lam : 2 * ∑ i ∈ Finset.Icc 1 k, lam i = (((7 : ℝ) ^ k - 1) * B / 3) * Real.log L := by
    have hfactor : ∑ i ∈ Finset.Icc 1 k, lam i =
        (∑ i ∈ Finset.Icc 1 k, (7 : ℝ) ^ (i - 1)) * (B * Real.log L) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [lam]; ring
    rw [hfactor, sum_seven_pow_Icc]
    ring
  have hexp_sum :
      Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) = L ^ (((7 : ℝ) ^ k - 1) * B / 3) := by
    rw [hsum_lam, Real.rpow_def_of_pos hL0]
    congr 1; ring
  have hlam_le_k : ∀ i : Fin k, lam ((i : ℕ) + 1) ≤ lam k := by
    intro i
    simp only [lam, Nat.add_sub_cancel]
    have hpow : (7 : ℝ) ^ (i : ℕ) ≤ (7 : ℝ) ^ (k - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul : (7 : ℝ) ^ (i : ℕ) * B ≤ (7 : ℝ) ^ (k - 1) * B :=
      mul_le_mul_of_nonneg_right hpow (by linarith)
    exact mul_le_mul_of_nonneg_right hmul hlogL0
  have hmemP : ∀ (i : Fin k) (ℓ : ℕ), ℓ ∈ P i ↔
      Nat.Prime ℓ ∧ L ^ ((7 : ℝ) ^ (i : ℕ) * B) < (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) := by
    intro i ℓ
    simp only [P, Finset.mem_filter, Finset.mem_Icc, hexp_lo i, hexp_hi i]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h
      refine ⟨⟨h.1.one_le, ?_⟩, h⟩
      have h1 : (ℓ : ℝ) ≤ Real.exp (2 * lam k) := by
        calc (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) := h.2.2
          _ = Real.exp (2 * lam ((i : ℕ) + 1)) := (hexp_hi i).symm
          _ ≤ Real.exp (2 * lam k) := Real.exp_le_exp.mpr (by linarith [hlam_le_k i])
      exact_mod_cast h1.trans (Nat.le_ceil _)
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have hi := (hmemP i p).mp hpi
    have hj := (hmemP j p).mp hpj
    have hgap : ∀ a b : ℕ, a < b → 2 * (7 : ℝ) ^ a * B ≤ (7 : ℝ) ^ b * B := by
      intro a b hab
      have hp : (7 : ℝ) ^ (a + 1) ≤ (7 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) hab
      rw [pow_succ] at hp
      have : (0 : ℝ) < (7 : ℝ) ^ a := by positivity
      nlinarith
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ (j : ℕ)) with hlt | hlt
    · have := Real.rpow_le_rpow_of_exponent_le hL1 (hgap _ _ hlt)
      linarith [hi.2.2, hj.2.1]
    · have := Real.rpow_le_rpow_of_exponent_le hL1 (hgap _ _ hlt)
      linarith [hj.2.2, hi.2.1]
  ext a
  simp only [Aset, mset, inA, mult, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range,
    hexp_sum]
  constructor
  · rintro ⟨⟨ha1, hale⟩, hsq, hcard, huniq⟩
    refine ⟨Nat.lt_succ_of_le hale, ?_⟩
    have hex : ∀ i : Fin k, ∃ p : ℕ, a.primeFactors.filter (fun ℓ => ℓ ∈ P i) = {p} :=
      fun i => Finset.card_eq_one.mp (huniq i)
    choose f hf using hex
    have hfin : ∀ i : Fin k, f i ∈ a.primeFactors ∧ f i ∈ P i := by
      intro i
      have hm : f i ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i) := by
        rw [hf i]; exact Finset.mem_singleton_self _
      exact Finset.mem_filter.mp hm
    have hinj : Function.Injective f := KcLem72Hunt.pi_injective P hdisj f (fun i => (hfin i).2)
    have hsub : Finset.univ.image f ⊆ a.primeFactors := by
      intro p hp
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
      exact (hfin i).1
    have hcard_eq : a.primeFactors.card ≤ (Finset.univ.image f).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard]
    have himg : Finset.univ.image f = a.primeFactors :=
      Finset.eq_of_subset_of_card_le hsub hcard_eq
    have haeq : a = ∏ i : Fin k, f i := by
      rw [← prod_primeFactors_of_sqfree (by omega) hsq, ← himg,
        Finset.prod_image (fun i _ j _ h => hinj h)]
    exact ⟨f, fun i => ((hmemP i (f i)).mp (hfin i).2).1,
      fun i => ((hmemP i (f i)).mp (hfin i).2).2, haeq⟩
  · rintro ⟨halt, f, hfp, hfI, rfl⟩
    have hfP : ∀ i : Fin k, f i ∈ P i := fun i => (hmemP i (f i)).mpr ⟨hfp i, hfI i⟩
    have hinj : Function.Injective f := KcLem72Hunt.pi_injective P hdisj f hfP
    have hpf : (∏ i : Fin k, f i).primeFactors = Finset.univ.image f :=
      KcLem72Hunt.primeFactors_prod_fin f hinj hfp
    refine ⟨⟨?_, Nat.lt_succ_iff.mp halt⟩, ?_, ?_, ?_⟩
    · exact Finset.one_le_prod fun i _ => (hfp i).one_le
    · exact squarefree_prod_primes Finset.univ f (fun i _ => hfp i) (hinj.injOn)
    · rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro i
      have hfeq : (∏ j : Fin k, f j).primeFactors.filter (fun ℓ => ℓ ∈ P i) = {f i} := by
        rw [hpf]
        ext p
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨j, rfl⟩, hpi⟩
          by_contra hne
          have hji : j ≠ i := fun h => hne (by rw [h])
          exact Finset.disjoint_left.mp (hdisj j i hji) (hfP j) hpi
        · rintro rfl
          exact ⟨⟨i, rfl⟩, hfP i⟩
      rw [hfeq, Finset.card_singleton]

lemma rpow_neg_mul_log_sq_tendsto {α : ℝ} (hα : 0 < α) :
    Tendsto (fun L : ℝ => (Real.log L) ^ 2 * L ^ (-α)) atTop (nhds 0) := by
  have h1 : Tendsto (fun L : ℝ => Real.log L / L ^ (α / 2)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < α / 2 by linarith)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun L : ℝ => (Real.log L / L ^ (α / 2)) ^ 2) atTop (nhds (0 ^ 2)) :=
    h1.pow 2
  rw [zero_pow (by norm_num)] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [div_pow, ← Real.rpow_natCast (L ^ (α / 2)) 2, ← Real.rpow_mul hL.le,
    show α / 2 * ((2 : ℕ) : ℝ) = α by push_cast; ring, div_eq_mul_inv,
    ← Real.rpow_neg hL.le]

lemma log_rpow_div_self_tendsto (C : ℝ) :
    Tendsto (fun x : ℝ => (Real.log x) ^ C / x) atTop (nhds 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop C one_pos).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  rw [Real.rpow_one]

lemma Sa_ge_one (N : ℤ) (a : ℕ) :
    (1 : ℝ) ≤ (2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)) *
      (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
  have hT := KcLem72Hunt.twin_convergence.2
  unfold KcLem72Hunt.twin at hT
  have hpf_ge1 : ∀ n : ℕ, (1 : ℝ) ≤ ∏ p ∈ n.primeFactors,
      (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
    intro n
    apply Finset.one_le_prod₀
    intro p _
    split_ifs with h
    · have hh : 2 < (p : ℝ) := by exact_mod_cast h
      rw [le_div_iff₀ (by linarith)]
      linarith
    · exact le_rfl
  have hS1 : (1 : ℝ) ≤ 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
    have hm := mul_le_mul hT (hpf_ge1 N.natAbs) (by norm_num) (by linarith)
    linarith
  have ha1 := hpf_ge1 a
  nlinarith

lemma cnt_lo_card_le {x u₀ : ℝ} {N : ℤ} {a : ℕ} (ha : 1 ≤ a) (hu₀ : 0 ≤ u₀) :
    (((@Finset.filter ℕ
      (fun p : ℕ => (p : ℝ) < u₀) (Classical.decPred _)
      (@Finset.filter ℕ
        (fun p : ℕ => Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        (Classical.decPred _) (Finset.range (Nat.floor x + 1)))).card) : ℝ) ≤
      (u₀ + (N.natAbs : ℝ)) / (a : ℝ) + 1 := by
  classical
  let S := @Finset.filter ℕ
    (fun p : ℕ => (p : ℝ) < u₀) (Classical.decPred _)
    (@Finset.filter ℕ
      (fun p : ℕ => Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
      (Classical.decPred _) (Finset.range (Nat.floor x + 1)))
  let Q := Finset.range (Nat.floor ((u₀ + (N.natAbs : ℝ)) / (a : ℝ)) + 1)
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hsub : S ⊆ Q.image (fun q : ℕ => ((a : ℤ) * (q : ℤ) + N).toNat) := by
    intro p hp
    simp only [S, mem_filter] at hp
    obtain ⟨⟨_, _, q, _, hEq⟩, hplt⟩ := hp
    rw [mem_image]
    refine ⟨q, ?_, ?_⟩
    · rw [mem_range]
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      rw [le_div_iff₀ ha0]
      have hEqR : (p : ℝ) - (N : ℝ) = (a : ℝ) * (q : ℝ) := by exact_mod_cast hEq
      have hNle : -(N : ℝ) ≤ (N.natAbs : ℝ) := by
        have habs : |(N : ℝ)| = (N.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
        rw [← habs]; exact neg_le_abs _
      linarith [hplt]
    · have hpZ : (a : ℤ) * (q : ℤ) + N = (p : ℤ) := by omega
      rw [hpZ]; exact Int.toNat_natCast p
  have hcard : S.card ≤ Q.card := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at hcard
  have hcardR : (S.card : ℝ) ≤ (Nat.floor ((u₀ + (N.natAbs : ℝ)) / (a : ℝ)) : ℝ) + 1 := by
    exact_mod_cast hcard
  have hfl : (Nat.floor ((u₀ + (N.natAbs : ℝ)) / (a : ℝ)) : ℝ) ≤ (u₀ + (N.natAbs : ℝ)) / (a : ℝ) :=
    Nat.floor_le (by positivity)
  linarith

lemma Rw_between_cnt_hi {x u₀ M δ_log : ℝ} {N : ℤ} {a : ℕ}
    (hx : Real.exp 4 ≤ x) (ha1 : 1 ≤ a) (haM : (a : ℝ) ≤ (Real.log x) ^ M)
    (hM0 : 0 ≤ M) (hu₀_eq : u₀ = x / (Real.log x) ^ 3)
    (hN_small : (N.natAbs : ℝ) ≤ u₀ / 2)
    (hL_large : 2 ≤ Real.log x ∧ 1 ≤ Real.log (Real.log x) ∧ Real.log 2 ≤ Real.log (Real.log x))
    (hδ_eq : δ_log = (M + 8) * Real.log (Real.log x) / Real.log x)
    (hδ_half : δ_log ≤ 1 / 2) :
    let L := Real.log x
    let cnt_hi := @Finset.filter ℕ
      (fun p : ℕ => u₀ ≤ (p : ℝ)) (Classical.decPred _)
      (@Finset.filter ℕ
        (fun p : ℕ => Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        (Classical.decPred _) (Finset.range (Nat.floor x + 1)))
    let Rw_hi := ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
      ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
        if (Nat.Prime p ∧ Nat.Prime q ∧ u₀ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧
            (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        then Real.log (p : ℝ) * Real.log (q : ℝ) else 0
    (1 - δ_log) * L ^ 2 * (cnt_hi.card : ℝ) ≤ Rw_hi ∧
      Rw_hi ≤ (1 + δ_log) * L ^ 2 * (cnt_hi.card : ℝ) := by
  classical
  intro L cnt_hi Rw_hi
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hx
  have hL4 : 4 ≤ L := by
    rw [show L = Real.log x from rfl, Real.le_log_iff_exp_le hx0]; exact hx
  have hL0 : 0 < L := by linarith
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hu₀_pos : 0 < u₀ := by rw [hu₀_eq]; positivity
  have hsub_rng : cnt_hi ⊆ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1) := by
    intro p hp
    simp only [cnt_hi, mem_filter] at hp
    have h1 := hp.1.1
    rw [mem_range] at h1 ⊢
    have hfl : Nat.floor x ≤ Nat.floor (x + (N.natAbs : ℝ)) :=
      Nat.floor_mono (by linarith [Nat.cast_nonneg (α := ℝ) N.natAbs])
    omega
  have hRw_eq : Rw_hi = ∑ p ∈ cnt_hi,
      ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
        if (Nat.Prime p ∧ Nat.Prime q ∧ u₀ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧
            (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        then Real.log (p : ℝ) * Real.log (q : ℝ) else 0 := by
    dsimp only [Rw_hi]
    symm
    refine Finset.sum_subset hsub_rng ?_
    intro p _ hp_not
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [ite_eq_right]
    intro hcond
    apply hp_not
    simp only [cnt_hi, mem_filter, mem_range]
    exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hcond.2.2.2.1), hcond.1, ⟨q, hcond.2.1, hcond.2.2.2.2⟩⟩,
      hcond.2.2.1⟩
  have hterm_bounds : ∀ p ∈ cnt_hi,
      (1 - δ_log) * L ^ 2 ≤
        (∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
          if (Nat.Prime p ∧ Nat.Prime q ∧ u₀ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧
              (p : ℤ) - N = (a : ℤ) * (q : ℤ))
          then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) ∧
      (∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
          if (Nat.Prime p ∧ Nat.Prime q ∧ u₀ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧
              (p : ℤ) - N = (a : ℤ) * (q : ℤ))
          then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) ≤
        (1 + δ_log) * L ^ 2 := by
    intro p hp
    simp only [cnt_hi, mem_filter] at hp
    obtain ⟨⟨hp_rng, hpP, q₀, hq₀P, hEq⟩, hp_lo⟩ := hp
    have hp_hi : (p : ℝ) ≤ x :=
      (Nat.le_floor_iff hx0.le).mp (Nat.lt_succ_iff.mp (mem_range.mp hp_rng))
    have hq₀_mem : q₀ ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1) := by
      rw [mem_range]
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      have hEqR : (p : ℝ) - (N : ℝ) = (a : ℝ) * (q₀ : ℝ) := by exact_mod_cast hEq
      have hNle : -(N : ℝ) ≤ (N.natAbs : ℝ) := by
        have habs : |(N : ℝ)| = (N.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
        rw [← habs]; exact neg_le_abs _
      have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      have hq0nn : (0 : ℝ) ≤ (q₀ : ℝ) := Nat.cast_nonneg _
      nlinarith only [hEqR, hNle, hp_hi, ha1R, hq0nn]
    have hsum_single : (∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
        if (Nat.Prime p ∧ Nat.Prime q ∧ u₀ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧
            (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) =
        Real.log (p : ℝ) * Real.log (q₀ : ℝ) := by
      rw [Finset.sum_eq_single q₀]
      · rw [ite_eq_left ⟨hpP, hq₀P, hp_lo, hp_hi, hEq⟩]
      · intro q _ hqne
        rw [ite_eq_right]
        intro hc
        have heq_a : (a : ℤ) * (q : ℤ) = (a : ℤ) * (q₀ : ℤ) := hc.2.2.2.2.symm.trans hEq
        have hqq : q = q₀ := by
          have := mul_left_cancel₀ (show (a : ℤ) ≠ 0 by exact_mod_cast (by omega : a ≠ 0)) heq_a
          exact_mod_cast this
        exact hqne hqq
      · intro hnot; exact absurd hq₀_mem hnot
    rw [hsum_single]
    have hp_pos : 0 < (p : ℝ) := lt_of_lt_of_le hu₀_pos hp_lo
    have hlogp_hi : Real.log (p : ℝ) ≤ L := Real.log_le_log hp_pos hp_hi
    have hlogp_lo : L - 3 * Real.log L ≤ Real.log (p : ℝ) := by
      have h1 : Real.log u₀ ≤ Real.log (p : ℝ) := Real.log_le_log hu₀_pos hp_lo
      have h2 : Real.log u₀ = L - 3 * Real.log L := by
        rw [hu₀_eq, Real.log_div hx0.ne' (by positivity), Real.log_pow]
        push_cast; rfl
      linarith
    have hq₀_pos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀P.pos
    have hEqR : (p : ℝ) - (N : ℝ) = (a : ℝ) * (q₀ : ℝ) := by exact_mod_cast hEq
    have hN_hi : (N : ℝ) ≤ (N.natAbs : ℝ) := by
      have habs : |(N : ℝ)| = (N.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [← habs]; exact le_abs_self _
    have hN_lo : -(N : ℝ) ≤ (N.natAbs : ℝ) := by
      have habs : |(N : ℝ)| = (N.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [← habs]; exact neg_le_abs _
    have hq₀_hi : (q₀ : ℝ) ≤ 2 * x := by
      have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      have hq0nn : (0 : ℝ) ≤ (q₀ : ℝ) := Nat.cast_nonneg _
      have hu₀_le_x : u₀ ≤ x := by
        rw [hu₀_eq]
        have hL3 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ (by linarith only [hL4])
        exact div_le_self hx0.le hL3
      nlinarith only [hEqR, hN_lo, hp_hi, ha1R, hq0nn, hN_small, hu₀_le_x]
    have hq₀_lo : x / (2 * L ^ (M + 3)) ≤ (q₀ : ℝ) := by
      have hpN : u₀ / 2 ≤ (a : ℝ) * (q₀ : ℝ) := by linarith only [hEqR, hN_hi, hN_small, hp_lo]
      have hLM3 : L ^ (M + 3) = L ^ M * L ^ (3 : ℕ) := by
        rw [Real.rpow_add hL0, Real.rpow_ofNat]
      have hdiv : u₀ / (2 * (a : ℝ)) ≤ (q₀ : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [hpN]
      have hcmp : x / (2 * L ^ (M + 3)) ≤ u₀ / (2 * (a : ℝ)) := by
        rw [hu₀_eq, div_div, hLM3]
        have hEq1 : 2 * (L ^ M * L ^ (3 : ℕ)) = L ^ (3 : ℕ) * (2 * L ^ M) := by ring
        rw [hEq1]
        exact div_le_div_of_nonneg_left hx0.le (by positivity)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haM (by norm_num)) (by positivity))
      linarith only [hdiv, hcmp]
    have hlogq_hi : Real.log (q₀ : ℝ) ≤ L + Real.log 2 := by
      have h1 : Real.log (q₀ : ℝ) ≤ Real.log (2 * x) := Real.log_le_log hq₀_pos hq₀_hi
      rw [Real.log_mul (by norm_num) hx0.ne'] at h1
      linarith
    have hlogq_lo : L - (M + 4) * Real.log L ≤ Real.log (q₀ : ℝ) := by
      have h1 : Real.log (x / (2 * L ^ (M + 3))) ≤ Real.log (q₀ : ℝ) :=
        Real.log_le_log (by positivity) hq₀_lo
      rw [Real.log_div hx0.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_rpow hL0] at h1
      linarith [hL_large.2.2]
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_le)
    have hlogq_nn : 0 ≤ Real.log (q₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hq₀P.one_le)
    have hδL : δ_log * L = (M + 8) * Real.log L := by
      rw [hδ_eq, div_mul_cancel₀ _ hL0.ne']
    have hL_ge_log : 0 ≤ L - 3 * Real.log L := by
      have : (M + 8) * Real.log L ≤ L / 2 := by nlinarith only [hδL, hδ_half, hL0]
      nlinarith only [this, hM0, hL_large.2.1, hL0]
    have hL_ge_logq : 0 ≤ L - (M + 4) * Real.log L := by
      have : (M + 8) * Real.log L ≤ L / 2 := by nlinarith only [hδL, hδ_half, hL0]
      nlinarith only [this, hM0, hL_large.2.1, hL0]
    constructor
    · have hmul := mul_le_mul hlogp_lo hlogq_lo hL_ge_logq hlogp_nn
      have hpos_prod : 0 ≤ 3 * (M + 4) * (Real.log L) ^ 2 := by positivity
      have hdiff : (L - 3 * Real.log L) * (L - (M + 4) * Real.log L) =
          L ^ 2 - (M + 7) * L * Real.log L + 3 * (M + 4) * (Real.log L) ^ 2 := by ring
      have htarget : (1 - δ_log) * L ^ 2 = L ^ 2 - (M + 8) * L * Real.log L := by
        have : δ_log * L ^ 2 = (δ_log * L) * L := by ring
        rw [sub_mul, one_mul, this, hδL]; ring
      nlinarith only [hmul, hpos_prod, hdiff, htarget, hL0, hL_large.2.1]
    · have hmul := mul_le_mul hlogp_hi hlogq_hi hlogq_nn hL0.le
      have htarget : (1 + δ_log) * L ^ 2 = L ^ 2 + (M + 8) * L * Real.log L := by
        have : δ_log * L ^ 2 = (δ_log * L) * L := by ring
        rw [add_mul, one_mul, this, hδL]; ring
      have hlogL1' : 1 ≤ Real.log L := hL_large.2.1
      have hlog2L' : Real.log 2 ≤ Real.log L := hL_large.2.2
      have hM_mul : 0 ≤ M * (L * Real.log L) := by positivity
      have hLlogL : L * Real.log 2 ≤ L * Real.log L := mul_le_mul_of_nonneg_left hlog2L' hL0.le
      have hLlogL_nn : 0 ≤ L * Real.log L := by positivity
      linarith only [hmul, htarget, hM_mul, hLlogL, hLlogL_nn,
        show L * (L + Real.log 2) = L ^ 2 + L * Real.log 2 by ring,
        show (M + 8) * L * Real.log L = M * (L * Real.log L) + 8 * (L * Real.log L) by ring]
  rw [hRw_eq]
  constructor
  · calc (1 - δ_log) * L ^ 2 * (cnt_hi.card : ℝ)
        = ∑ _p ∈ cnt_hi, (1 - δ_log) * L ^ 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun p hp => (hterm_bounds p hp).1
  · calc _ ≤ ∑ _p ∈ cnt_hi, (1 + δ_log) * L ^ 2 := Finset.sum_le_sum fun p hp => (hterm_bounds p hp).2
      _ = (1 + δ_log) * L ^ 2 * (cnt_hi.card : ℝ) := by simp [mul_comm]

end KcShiftUnif.Cutoff
