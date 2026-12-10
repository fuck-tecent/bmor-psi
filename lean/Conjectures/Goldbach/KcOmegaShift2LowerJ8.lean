import Mathlib
import Conjectures.Goldbach.KcShiftLem72MultiplierMass
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Cor73Sharp

/-!
# Lower bound for primes `p ≤ x` with `p + 2` a product of `j ≥ 8` distinct primes

Formalizes Corollary 1.2 (the `In particular` lower bound for `b = -2`, `j ≥ 8`) of
Karalis--Cleveland (omega paper v4): using `KcShiftSharp.cor73Sharp` with `k = j - 1 ≥ 7`
summed over `Q ^ k` pairwise disjoint `3`-spaced shell tuples `f : Fin k → Fin Q` inside
`[B * log L, L ^ θ₂]`, where `Q ≍ log L = log (log x)`.
-/

namespace KcOmegaShift2LowerJ8Proof

open Finset Filter
open scoped BigOperators

private lemma prod_primeFactors_of_sqfree {a : ℕ} (ha : a ≠ 0) (hsq : Squarefree a) :
    ∏ p ∈ a.primeFactors, p = a := by
  have h1 := Nat.prod_primeFactors_pow_factorization ha
  conv_rhs => rw [h1]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hle := (Nat.squarefree_iff_factorization_le_one ha).mp hsq p
  have hpos : 0 < a.factorization p := Nat.Prime.factorization_pos_of_dvd
    (Nat.prime_of_mem_primeFactors hp) ha (Nat.dvd_of_mem_primeFactors hp)
  have heq : a.factorization p = 1 := by omega
  rw [heq, pow_one]

private lemma squarefree_prod_primes {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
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

private lemma lam_mono_of_step {k : ℕ} {lam : ℕ → ℝ}
    (h1 : 0 < lam 1) (hstep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) :
    ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ k → lam i ≤ lam j := by
  intro i j hi hij hj
  induction j generalizing i with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have him : i ≤ m := by omega
      have h1m : 1 ≤ m := by omega
      have hmk : m < k := by omega
      have hpos : 0 < lam m := lt_of_lt_of_le h1 (ih 1 le_rfl h1m (by omega))
      have hs := hstep m h1m hmk
      have hle := ih i hi him (by omega)
      linarith

private lemma lam_gap_of_step {k : ℕ} {lam : ℕ → ℝ}
    (h1 : 0 < lam 1) (hstep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1))
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ k) :
    2 * lam i ≤ lam j := by
  have hpos : 0 < lam i := lt_of_lt_of_le h1 (lam_mono_of_step h1 hstep 1 i le_rfl hi (by omega))
  have hs := hstep i hi (by omega)
  have hm := lam_mono_of_step h1 hstep (i + 1) j (by omega) hij hj
  linarith

private lemma sum_fin_eq_sum_Icc (k : ℕ) (g : ℕ → ℝ) :
    ∑ i : Fin k, g ((i : ℕ) + 1) = ∑ j ∈ Finset.Icc 1 k, g j := by
  refine Finset.sum_nbij (fun i : Fin k => (i : ℕ) + 1) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i₁ _ i₂ _ h
    dsimp only at h
    exact Fin.ext (by omega)
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_Icc] at hj
    exact ⟨⟨j - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp only; omega⟩
  · intro _ _
    rfl

private lemma Aset_eq_image_pi {k : ℕ} (_hk : 1 ≤ k) (lam : ℕ → ℝ)
    (h1 : 0 < lam 1) (hstep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) :
    let P := fun i : Fin k => (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter
      (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)))
    let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
      ∀ i : Fin k, (a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1
    let Aset := (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter inA
    (∀ i j : Fin k, i ≠ j → Disjoint (P i) (P j)) ∧
    Aset = (Fintype.piFinset P).image (fun f => ∏ i : Fin k, f i) := by
  classical
  intro P inA Aset
  have hmemP : ∀ (i : Fin k) (ℓ : ℕ), ℓ ∈ P i ↔
      Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) := by
    intro i ℓ
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h
      refine ⟨⟨h.1.one_le, ?_⟩, h⟩
      have hle : lam ((i : ℕ) + 1) ≤ lam k :=
        lam_mono_of_step h1 hstep ((i : ℕ) + 1) k (by omega) (by omega) le_rfl
      have h1' : (ℓ : ℝ) ≤ Real.exp (2 * lam k) :=
        h.2.2.trans (Real.exp_le_exp.mpr (by linarith))
      exact_mod_cast h1'.trans (Nat.le_ceil _)
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have hi := (hmemP i p).mp hpi
    have hj := (hmemP j p).mp hpj
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ (j : ℕ)) with hlt | hlt
    · have hg := lam_gap_of_step h1 hstep (i := (i : ℕ) + 1) (j := (j : ℕ) + 1)
        (by omega) (by omega) (by omega)
      have he := Real.exp_le_exp.mpr hg
      linarith [hi.2.2, hj.2.1]
    · have hg := lam_gap_of_step h1 hstep (i := (j : ℕ) + 1) (j := (i : ℕ) + 1)
        (by omega) (by omega) (by omega)
      have he := Real.exp_le_exp.mpr hg
      linarith [hj.2.2, hi.2.1]
  refine ⟨hdisj, ?_⟩
  ext a
  simp only [Aset, inA, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
    Fintype.mem_piFinset]
  constructor
  · rintro ⟨⟨ha1, _⟩, hsq, hcard, huniq⟩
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
    have haeq : ∏ i : Fin k, f i = a := by
      rw [← prod_primeFactors_of_sqfree (by omega) hsq, ← himg,
        Finset.prod_image (fun i _ j _ h => hinj h)]
    exact ⟨f, fun i => (hfin i).2, haeq⟩
  · rintro ⟨f, hfP, rfl⟩
    have hfp : ∀ i : Fin k, Nat.Prime (f i) := fun i => ((hmemP i (f i)).mp (hfP i)).1
    have hinj : Function.Injective f := KcLem72Hunt.pi_injective P hdisj f hfP
    have hpf : (∏ i : Fin k, f i).primeFactors = Finset.univ.image f :=
      KcLem72Hunt.primeFactors_prod_fin f hinj hfp
    refine ⟨⟨Finset.one_le_prod fun i _ => (hfp i).one_le, ?_⟩, ?_, ?_, ?_⟩
    · have hb : ((∏ i : Fin k, f i : ℕ) : ℝ) ≤ Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) := by
        rw [Nat.cast_prod]
        calc ∏ i : Fin k, ((f i : ℕ) : ℝ)
            ≤ ∏ i : Fin k, Real.exp (2 * lam ((i : ℕ) + 1)) :=
              Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
                (fun i _ => ((hmemP i (f i)).mp (hfP i)).2.2)
          _ = Real.exp (∑ i : Fin k, 2 * lam ((i : ℕ) + 1)) := (Real.exp_sum _ _).symm
          _ = Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) := by
              rw [← Finset.mul_sum, sum_fin_eq_sum_Icc]
      exact_mod_cast hb.trans (Nat.le_ceil _)
    · exact squarefree_prod_primes Finset.univ f (fun i _ => hfp i) hinj.injOn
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

private lemma mass_lower_bound {k : ℕ} (hk : 1 ≤ k) {D : ℝ} (hD : 0 < D)
    (hband : ∀ y : ℝ, 4 ≤ y → ∀ Pf : Finset ℕ,
      (∀ p : ℕ, p ∈ Pf ↔ Nat.Prime p ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y ^ 2) →
      |(∑ p ∈ Pf, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))) - Real.log 2| ≤ D / Real.log y)
    (lam : ℕ → ℝ) (hlam1 : max 4 (6 * D) ≤ lam 1)
    (hstep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) :
    let Ser := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)
    let Sa := fun (N : ℤ) (a : ℕ) => Ser N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)
    let P := fun i : Fin k => (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter
      (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)))
    let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
      ∀ i : Fin k, (a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1
    let Aset := (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter inA
    (1 / 2 : ℝ) ^ k ≤ ∑ a ∈ Aset, Sa (-2) a / (a : ℝ) := by
  classical
  intro Ser Sa P inA Aset
  have hlam1_4 : 4 ≤ lam 1 := le_trans (le_max_left _ _) hlam1
  have hlam1_6D : 6 * D ≤ lam 1 := le_trans (le_max_right _ _) hlam1
  have hlam1_pos : 0 < lam 1 := by linarith
  obtain ⟨hdisj, hAeq⟩ := Aset_eq_image_pi hk lam hlam1_pos hstep
  have hmemP : ∀ (i : Fin k) (ℓ : ℕ), ℓ ∈ P i ↔
      Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) := by
    intro i ℓ
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h
      refine ⟨⟨h.1.one_le, ?_⟩, h⟩
      have hle : lam ((i : ℕ) + 1) ≤ lam k :=
        lam_mono_of_step hlam1_pos hstep ((i : ℕ) + 1) k (by omega) (by omega) le_rfl
      have h1' : (ℓ : ℝ) ≤ Real.exp (2 * lam k) :=
        h.2.2.trans (Real.exp_le_exp.mpr (by linarith))
      exact_mod_cast h1'.trans (Nat.le_ceil _)
  have hprime : ∀ i, ∀ p ∈ P i, p.Prime := fun i p hp => ((hmemP i p).mp hp).1
  have hpf2 : ∀ a ∈ (Fintype.piFinset P).image (fun f => ∏ i : Fin k, f i),
      ∀ p ∈ a.primeFactors, 2 < p := by
    intro a ha p hp
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
    rw [Fintype.mem_piFinset] at hf
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hpd
    have hfi := (hmemP i (f i)).mp (hf i)
    have heq : p = f i := (Nat.prime_dvd_prime_iff_eq hpp hfi.1).mp hi
    have hli : 4 ≤ lam ((i : ℕ) + 1) :=
      le_trans hlam1_4 (lam_mono_of_step hlam1_pos hstep 1 ((i : ℕ) + 1) le_rfl (by omega) (by omega))
    have hexp4 : (4 : ℝ) ≤ Real.exp (lam ((i : ℕ) + 1)) := by
      have := Real.add_one_le_exp (lam ((i : ℕ) + 1)); linarith
    have : (2 : ℝ) < (p : ℝ) := by rw [heq]; linarith [hfi.2.1]
    exact_mod_cast this
  have hS1 : 1 ≤ Ser (-2) := by
    have hT := KcLem72Hunt.twin_convergence.2
    unfold KcLem72Hunt.twin at hT
    have hfac : 1 ≤ ∏ p ∈ (-2 : ℤ).natAbs.primeFactors,
        (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
      apply Finset.one_le_prod₀
      intro p _
      split_ifs with h
      · have hh : (2 : ℝ) < (p : ℝ) := by exact_mod_cast h
        rw [le_div_iff₀ (by linarith)]; linarith
      · exact le_rfl
    have hm := mul_le_mul hT hfac (by norm_num) (by linarith)
    dsimp [Ser]
    nlinarith
  have hsumeq : ∑ a ∈ Aset, Sa (-2) a / (a : ℝ) =
      Ser (-2) * ∏ i : Fin k, ∑ p ∈ P i, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    have hAeq' : Aset = (Fintype.piFinset P).image (fun f => ∏ i : Fin k, f i) := hAeq
    rw [hAeq']
    have h1 : ∀ a ∈ (Fintype.piFinset P).image (fun f => ∏ i : Fin k, f i),
        Sa (-2) a / (a : ℝ) = Ser (-2) * ((1 / (a : ℝ)) *
          ∏ p ∈ a.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
      intro a ha
      have hc : ∏ p ∈ a.primeFactors, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) =
          ∏ p ∈ a.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
        Finset.prod_congr rfl fun p hp => by simp [hpf2 a ha p hp]
      dsimp [Sa]
      rw [hc]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum,
      KcLem72Hunt.sum_image_prod P hprime hdisj (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2))]
  have hfac_lo : ∀ i : Fin k,
      (1 / 2 : ℝ) ≤ ∑ p ∈ P i, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    intro i
    set y := Real.exp (lam ((i : ℕ) + 1)) with hydef
    have hli_4 : 4 ≤ lam ((i : ℕ) + 1) :=
      le_trans hlam1_4 (lam_mono_of_step hlam1_pos hstep 1 ((i : ℕ) + 1) le_rfl (by omega) (by omega))
    have hli_6D : 6 * D ≤ lam ((i : ℕ) + 1) :=
      le_trans hlam1_6D (lam_mono_of_step hlam1_pos hstep 1 ((i : ℕ) + 1) le_rfl (by omega) (by omega))
    have hy4 : 4 ≤ y := by
      have := Real.add_one_le_exp (lam ((i : ℕ) + 1)); linarith
    have hysq : y ^ 2 = Real.exp (2 * lam ((i : ℕ) + 1)) := by
      rw [hydef, sq, ← Real.exp_add]; congr 1; ring
    have hb := hband y hy4 (P i) (fun p => by rw [hysq, hmemP i p])
    rw [hydef, Real.log_exp] at hb
    have hDle : D / lam ((i : ℕ) + 1) ≤ 1 / 6 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hlog2 := Real.log_two_gt_d9
    have hlo := (abs_le.mp hb).1
    linarith
  have hprod_lo : (1 / 2 : ℝ) ^ k ≤
      ∏ i : Fin k, ∑ p ∈ P i, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    have h := KcLem72Hunt.pow_card_le_prod_real (Finset.univ : Finset (Fin k))
      (fun i => ∑ p ∈ P i, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)))
      (1 / 2) (by norm_num) (fun i _ => hfac_lo i)
    rwa [Finset.card_univ, Fintype.card_fin] at h
  rw [hsumeq]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  nlinarith

private lemma rpow_neg_mul_log_tendsto {α : ℝ} (hα : 0 < α) :
    Tendsto (fun L : ℝ => Real.log L * L ^ (-α)) atTop (nhds 0) := by
  have h := (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [div_eq_mul_inv, ← Real.rpow_neg hL.le]

end KcOmegaShift2LowerJ8Proof

set_option maxHeartbeats 1200000 in
open Filter in
theorem Conjectures.Goldbach.KcOmegaShift2LowerJ8 : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    ∀ j : ℕ, 8 ≤ j → ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      c * (x:ℝ) * (Real.log (Real.log (x:ℝ)))^(j-1) / (Real.log (x:ℝ))^2 ≤
        (((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ Squarefree (p+2) ∧ (p+2).primeFactors.card = j)).card : ℝ)) := by
  classical
  intro _C₂ j hj
  let k : ℕ := j - 1
  have hk7 : 7 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have hjk : k + 1 = j := by omega
  let θ₂ : ℝ := 1 / 1000
  let ζ : ℝ := 999 / 1000
  let ι : ℝ := 98 / 100
  let ϱ : ℝ := 99 / 100
  let Cpar : ℝ := 1 / 100
  let Epar : ℝ := 53 / 10
  let B₀ : ℝ := KcShiftSharp.B071S θ₂ ζ ι ϱ Cpar Epar k
  let B : ℝ := max 2 B₀
  have hB2 : 2 ≤ B := le_max_left 2 B₀
  have hB₀B : B₀ ≤ B := le_max_right 2 B₀
  have hθ₂0 : 0 < θ₂ := by dsimp [θ₂]; norm_num
  have hθ₂h : θ₂ < 1 / 2 := by dsimp [θ₂]; norm_num
  have hθ₂ζ : θ₂ < ζ := by dsimp [θ₂, ζ]; norm_num
  have hζ1 : ζ < 1 := by dsimp [ζ]; norm_num
  have hι0 : 0 < ι := by dsimp [ι]; norm_num
  have hθιϱ : θ₂ + ι < ϱ := by dsimp [θ₂, ι, ϱ]; norm_num
  have hϱ1 : ϱ < 1 - θ₂ := by dsimp [θ₂, ϱ]; norm_num
  have hCp0 : 0 < Cpar := by dsimp [Cpar]; norm_num
  have hEp0 : 0 < Epar := by dsimp [Epar]; norm_num
  have hF0 : Epar + 4 * Cpar - 2 * ζ > 0 := by dsimp [Epar, Cpar, ζ]; norm_num
  have hk7r : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk7
  have h2F : 2 * (Epar + 4 * Cpar - 2 * ζ) < ι * (k : ℝ) := by
    dsimp [Epar, Cpar, ζ, ι]; nlinarith
  have hFϱ : (Epar + 4 * Cpar - 2 * ζ) + ϱ < ι * (k : ℝ) := by
    dsimp [Epar, Cpar, ζ, ι, ϱ]; nlinarith
  obtain ⟨C₀, hC₀, x₁, _, hCor73⟩ := KcShiftSharp.cor73Sharp
    θ₂ ζ ι ϱ hθ₂0 hθ₂h hθ₂ζ hζ1 hι0 hθιϱ hϱ1 Cpar Epar hCp0 hEp0 hF0 k hk1 h2F hFϱ
    1 one_pos (-2) (by norm_num) (by exact ⟨-1, by norm_num⟩)
  obtain ⟨D, hD, hband⟩ := KcLem72Hunt.band_bound
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let αQ : ℝ := θ₂ / (12 * (k : ℝ) * Real.log 2)
  have hαQ_pos : 0 < αQ := by dsimp [αQ]; positivity
  let c : ℝ := αQ ^ k / (2 : ℝ) ^ (k + 2)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let K_scl : ℝ := (k : ℝ) / Real.log 2 + 3
  have hK_scl_pos : 0 < K_scl := by dsimp [K_scl]; positivity
  -- Asymptotic inequalities in L = log x
  have hev_Blog : ∀ᶠ L : ℝ in Filter.atTop, B * Real.log L ≤ L ^ (θ₂ / 2) := by
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < θ₂ / 2 by positivity)).bound
      (show (0 : ℝ) < 1 / B by positivity)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L hL hL1
    have hL0 : 0 < L := by linarith
    rw [Real.norm_of_nonneg (Real.log_nonneg hL1),
      Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at hL
    have hBpos : 0 < B := by linarith
    have hmul := mul_le_mul_of_nonneg_left hL hBpos.le
    have hcan : B * (1 / B * L ^ (θ₂ / 2)) = L ^ (θ₂ / 2) := by field_simp [hBpos.ne']
    linarith
  have hev_small_exp : ∀ᶠ L : ℝ in Filter.atTop, (2 * (k : ℝ) + 2) * L ^ θ₂ + Real.log 2 < L := by
    have h := (tendsto_rpow_atTop (show (0 : ℝ) < 1 - θ₂ by dsimp [θ₂]; norm_num)).eventually_ge_atTop
      (2 * (2 * (k : ℝ) + 2))
    filter_upwards [h, eventually_ge_atTop (max 1 (4 * Real.log 2))] with L hL hLge
    have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hLge
    have hLlog : 4 * Real.log 2 ≤ L := le_trans (le_max_right _ _) hLge
    have hL0 : 0 < L := by linarith
    have hprod : L ^ θ₂ * L ^ (1 - θ₂) = L := by
      rw [← Real.rpow_add hL0, show θ₂ + (1 - θ₂) = 1 by ring, Real.rpow_one]
    have hmul : L ^ θ₂ * (2 * (2 * (k : ℝ) + 2)) ≤ L := by
      calc L ^ θ₂ * (2 * (2 * (k : ℝ) + 2)) ≤ L ^ θ₂ * L ^ (1 - θ₂) :=
            mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg hL0.le _)
        _ = L := hprod
    linarith
  have hev_err1 : ∀ᶠ L : ℝ in Filter.atTop,
      C₀ * (K_scl * (Real.log L * L ^ (-(159 / 1000 : ℝ)))) ≤ 1 / (2 : ℝ) ^ (k + 3) := by
    have ht := (KcOmegaShift2LowerJ8Proof.rpow_neg_mul_log_tendsto
      (show (0 : ℝ) < 159 / 1000 by norm_num)).const_mul (C₀ * K_scl)
    rw [mul_zero] at ht
    have hlt := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 : ℝ) ^ (k + 3) by positivity))
    filter_upwards [hlt] with L hL
    linarith
  have hev_err2 : ∀ᶠ L : ℝ in Filter.atTop, C₀ * L ^ (-(1 : ℝ)) ≤ 1 / (2 : ℝ) ^ (k + 3) := by
    have ht : Filter.Tendsto (fun L : ℝ => C₀ * L ^ (-(1 : ℝ))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun L : ℝ => L ^ (-(1 : ℝ))) Filter.atTop (nhds 0) :=
        tendsto_rpow_neg_atTop one_pos
      simpa using h1.const_mul C₀
    have hlt := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 : ℝ) ^ (k + 3) by positivity))
    filter_upwards [hlt] with L hL
    linarith
  have hM_thresh : ∀ᶠ L : ℝ in Filter.atTop,
      Real.exp (max (max 4 (6 * D)) (24 * (k : ℝ) * Real.log 2 / θ₂)) ≤ L :=
    eventually_ge_atTop _
  have hev_L : ∀ᶠ L : ℝ in Filter.atTop,
      Real.exp (max (max 4 (6 * D)) (24 * (k : ℝ) * Real.log 2 / θ₂)) ≤ L ∧
      B * Real.log L ≤ L ^ (θ₂ / 2) ∧
      (2 * (k : ℝ) + 2) * L ^ θ₂ + Real.log 2 < L ∧
      C₀ * (K_scl * (Real.log L * L ^ (-(159 / 1000 : ℝ)))) ≤ 1 / (2 : ℝ) ^ (k + 3) ∧
      C₀ * L ^ (-(1 : ℝ)) ≤ 1 / (2 : ℝ) ^ (k + 3) :=
    hM_thresh.and (hev_Blog.and (hev_small_exp.and (hev_err1.and hev_err2)))
  have hev_Lx : ∀ᶠ X : ℝ in Filter.atTop,
      Real.exp (max (max 4 (6 * D)) (24 * (k : ℝ) * Real.log 2 / θ₂)) ≤ Real.log X ∧
      B * Real.log (Real.log X) ≤ (Real.log X) ^ (θ₂ / 2) ∧
      (2 * (k : ℝ) + 2) * (Real.log X) ^ θ₂ + Real.log 2 < Real.log X ∧
      C₀ * (K_scl * (Real.log (Real.log X) * (Real.log X) ^ (-(159 / 1000 : ℝ)))) ≤
        1 / (2 : ℝ) ^ (k + 3) ∧
      C₀ * (Real.log X) ^ (-(1 : ℝ)) ≤ 1 / (2 : ℝ) ^ (k + 3) :=
    Real.tendsto_log_atTop.eventually hev_L
  obtain ⟨x₂, hx₂⟩ := Filter.eventually_atTop.mp hev_Lx
  let x₀ : ℕ := Nat.ceil (max (max 16 x₁) x₂)
  refine ⟨c, hc_pos, x₀, ?_⟩
  intro x hx
  set X : ℝ := (x : ℝ)
  have hx_real : max (max 16 x₁) x₂ ≤ X := by
    have h1 : (x₀ : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    exact (Nat.le_ceil _).trans h1
  have hX16 : 16 ≤ X := le_trans (le_max_left 16 x₁) (le_trans (le_max_left _ _) hx_real)
  have hXx₁ : x₁ ≤ X := le_trans (le_max_right 16 x₁) (le_trans (le_max_left _ _) hx_real)
  have hXx₂ : x₂ ≤ X := le_trans (le_max_right _ _) hx_real
  obtain ⟨hL_big, hBlog, hsmall_exp, herr1, herr2⟩ := hx₂ X hXx₂
  have hXpos : 0 < X := by linarith
  set L : ℝ := Real.log X
  have hL_ge4 : 4 ≤ L := by
    have h1 : (4 : ℝ) ≤ max (max 4 (6 * D)) (24 * (k : ℝ) * Real.log 2 / θ₂) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 := Real.add_one_le_exp (max (max 4 (6 * D)) (24 * (k : ℝ) * Real.log 2 / θ₂))
    linarith
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogL_big : max (max 4 (6 * D)) (24 * (k : ℝ) * Real.log 2 / θ₂) ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]; exact hL_big
  have hlogL4 : 4 ≤ Real.log L :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogL_big
  have hlogL6D : 6 * D ≤ Real.log L :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogL_big
  have hlogL_Q : 24 * (k : ℝ) * Real.log 2 / θ₂ ≤ Real.log L :=
    le_trans (le_max_right _ _) hlogL_big
  have hlogL_pos : 0 < Real.log L := by linarith
  -- Define geometric shells e(m) = 2^m * B * log L and block parameter Q
  let e : ℕ → ℝ := fun m => (2 : ℝ) ^ m * B * Real.log L
  let M : ℕ := Nat.floor (θ₂ / (2 * Real.log 2) * Real.log L)
  let Q : ℕ := M / (3 * k)
  have hQ_lb : αQ * Real.log L ≤ (Q : ℝ) := by
    have hM_ge : θ₂ / (2 * Real.log 2) * Real.log L - 1 ≤ (M : ℝ) := by
      have := Nat.lt_floor_add_one (θ₂ / (2 * Real.log 2) * Real.log L)
      linarith
    have h3k_pos : (0 : ℝ) < 3 * (k : ℝ) := by positivity
    have hQ_ge : (M : ℝ) / (3 * (k : ℝ)) - 1 ≤ (Q : ℝ) := by
      have hdiv : M < (Q + 1) * (3 * k) := by
        dsimp [Q]
        have hpos : 0 < 3 * k := by omega
        have := Nat.div_add_mod M (3 * k)
        have := Nat.mod_lt M hpos
        nlinarith
      have hdivR : (M : ℝ) < ((Q : ℝ) + 1) * (3 * (k : ℝ)) := by exact_mod_cast hdiv
      have h1 : (M : ℝ) / (3 * (k : ℝ)) < (Q : ℝ) + 1 := (div_lt_iff₀ h3k_pos).mpr hdivR
      linarith
    have h2_le : 2 ≤ αQ * Real.log L := by
      have hmul := mul_le_mul_of_nonneg_left hlogL_Q hαQ_pos.le
      have hcan : αQ * (24 * (k : ℝ) * Real.log 2 / θ₂) = 2 := by
        dsimp [αQ]; field_simp [hθ₂0.ne', hlog2_pos.ne']; ring
      linarith
    have h1_le2 : 1 / (3 * (k : ℝ)) ≤ 1 := by
      rw [div_le_one h3k_pos]; linarith
    have halg : (θ₂ / (2 * Real.log 2) * Real.log L) / (3 * (k : ℝ)) =
        2 * (αQ * Real.log L) := by
      dsimp [αQ]; field_simp [hlog2_pos.ne']; ring
    have hstep1 : (θ₂ / (2 * Real.log 2) * Real.log L - 1) / (3 * (k : ℝ)) ≤
        (M : ℝ) / (3 * (k : ℝ)) :=
      div_le_div_of_nonneg_right hM_ge h3k_pos.le
    have hstep2 : (θ₂ / (2 * Real.log 2) * Real.log L - 1) / (3 * (k : ℝ)) =
        2 * (αQ * Real.log L) - 1 / (3 * (k : ℝ)) := by
      rw [sub_div, halg]
    linarith
  have heM_le : e M ≤ L ^ θ₂ := by
    have hM_le : (M : ℝ) ≤ θ₂ / (2 * Real.log 2) * Real.log L :=
      Nat.floor_le (by positivity)
    have h2M : (2 : ℝ) ^ M ≤ L ^ (θ₂ / 2) := by
      have hrew : (2 : ℝ) ^ M = Real.exp ((M : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      have hLrew : L ^ (θ₂ / 2) = Real.exp (Real.log L * (θ₂ / 2)) :=
        Real.rpow_def_of_pos hL0 _
      rw [hrew, hLrew]
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_right hM_le hlog2_pos.le
      have hcan : θ₂ / (2 * Real.log 2) * Real.log L * Real.log 2 = Real.log L * (θ₂ / 2) := by
        field_simp [hlog2_pos.ne']
      linarith
    have hBpos : 0 ≤ B * Real.log L := by positivity
    calc e M = (2 : ℝ) ^ M * (B * Real.log L) := by dsimp [e]; ring
      _ ≤ L ^ (θ₂ / 2) * L ^ (θ₂ / 2) :=
          mul_le_mul h2M hBlog hBpos (Real.rpow_nonneg hL0.le _)
      _ = L ^ θ₂ := by rw [← Real.rpow_add hL0]; congr 1; ring
  have he_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → e m₁ ≤ e m₂ := by
    intro m₁ m₂ hm
    dsimp [e]
    have hp : (2 : ℝ) ^ m₁ ≤ (2 : ℝ) ^ m₂ := pow_le_pow_right₀ (by norm_num) hm
    have hBpos : 0 ≤ B * Real.log L := by positivity
    nlinarith
  have he_shell_disj : ∀ {m₁ m₂ : ℕ} {p : ℝ},
      Real.exp (e m₁) < p → p ≤ Real.exp (2 * e m₁) →
      Real.exp (e m₂) < p → p ≤ Real.exp (2 * e m₂) → m₁ = m₂ := by
    intro m₁ m₂ p h1lo h1hi h2lo h2hi
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : 2 * e m₁ ≤ e m₂ := by
        have hstep : 2 * e m₁ = e (m₁ + 1) := by dsimp [e]; rw [pow_succ]; ring
        rw [hstep]; exact he_mono hlt
      have hexp := Real.exp_le_exp.mpr hle
      linarith
    · have hle : 2 * e m₂ ≤ e m₁ := by
        have hstep : 2 * e m₂ = e (m₂ + 1) := by dsimp [e]; rw [pow_succ]; ring
        rw [hstep]; exact he_mono hlt
      have hexp := Real.exp_le_exp.mpr hle
      linarith
  -- Schedule lamOf f for each tuple f : Fin k → Fin Q
  let lamOf : (Fin k → Fin Q) → ℕ → ℝ := fun f r =>
    if h : 1 ≤ r ∧ r ≤ k then e (3 * (r - 1) * Q + 3 * (f ⟨r - 1, by omega⟩ : ℕ)) else 0
  have hlamOf_val : ∀ (f : Fin k → Fin Q) (i : Fin k),
      lamOf f ((i : ℕ) + 1) = e (3 * (i : ℕ) * Q + 3 * (f i : ℕ)) := by
    intro f i
    have hcond : 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ k := ⟨by omega, by omega⟩
    simp [lamOf, hcond]
  have hlamOf_adm : ∀ f : Fin k → Fin Q,
      B₀ * Real.log L ≤ lamOf f 1 ∧ lamOf f k ≤ L ^ θ₂ ∧
      (∀ i : ℕ, 1 ≤ i → i < k → 7 * lamOf f i ≤ lamOf f (i + 1)) ∧
      max 4 (6 * D) ≤ lamOf f 1 ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ k → lamOf f i ≤ L ^ θ₂) := by
    intro f
    have h1eq : lamOf f 1 = e (3 * (f ⟨0, by omega⟩ : ℕ)) := by
      have h := hlamOf_val f ⟨0, by omega⟩
      simpa using h
    have he0_le : e 0 ≤ lamOf f 1 := by
      rw [h1eq]; exact he_mono (Nat.zero_le _)
    have he0_val : e 0 = B * Real.log L := by dsimp [e]; simp
    have hB0_le : B₀ * Real.log L ≤ lamOf f 1 := by
      calc B₀ * Real.log L ≤ B * Real.log L := mul_le_mul_of_nonneg_right hB₀B hlogL_pos.le
        _ = e 0 := he0_val.symm
        _ ≤ lamOf f 1 := he0_le
    have hmax_le : max 4 (6 * D) ≤ lamOf f 1 := by
      have h1 : max 4 (6 * D) ≤ Real.log L := max_le hlogL4 hlogL6D
      have h2 : Real.log L ≤ B * Real.log L := by nlinarith
      linarith
    have hle_Lθ : ∀ i : ℕ, 1 ≤ i → i ≤ k → lamOf f i ≤ L ^ θ₂ := by
      intro i hi1 hik
      have hval := hlamOf_val f ⟨i - 1, by omega⟩
      have hi_eq : (⟨i - 1, by omega⟩ : Fin k).1 + 1 = i := by simp; omega
      rw [hi_eq] at hval
      rw [hval]
      have hidx_le : 3 * (i - 1) * Q + 3 * (f ⟨i - 1, by omega⟩ : ℕ) ≤ M := by
        have hfi : (f ⟨i - 1, by omega⟩ : ℕ) + 1 ≤ Q := (f ⟨i - 1, by omega⟩).isLt
        have h3kQ : 3 * k * Q ≤ M := by
          dsimp [Q]; exact Nat.mul_div_le M (3 * k)
        have hstep : 3 * (i - 1) * Q + 3 * (f ⟨i - 1, by omega⟩ : ℕ) ≤ 3 * i * Q := by
          have : 3 * (i - 1) * Q + 3 * Q = 3 * i * Q := by
            have : (i - 1) + 1 = i := by omega
            calc 3 * (i - 1) * Q + 3 * Q = 3 * ((i - 1) + 1) * Q := by ring
              _ = 3 * i * Q := by rw [this]
          omega
        have hiQ : 3 * i * Q ≤ 3 * k * Q :=
          Nat.mul_le_mul_right Q (Nat.mul_le_mul_left 3 hik)
        omega
      exact (he_mono hidx_le).trans heM_le
    have hstep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lamOf f i ≤ lamOf f (i + 1) := by
      intro i hi1 hik
      have hval1 := hlamOf_val f ⟨i - 1, by omega⟩
      have hi_eq : (⟨i - 1, by omega⟩ : Fin k).1 + 1 = i := by simp; omega
      rw [hi_eq] at hval1
      have hval2 := hlamOf_val f ⟨i, by omega⟩
      dsimp only at hval1 hval2
      rw [hval1, hval2]
      have hfi : (f ⟨i - 1, by omega⟩ : ℕ) + 1 ≤ Q := (f ⟨i - 1, by omega⟩).isLt
      have hgap : (3 * (i - 1) * Q + 3 * (f ⟨i - 1, by omega⟩ : ℕ)) + 3 ≤
          3 * i * Q + 3 * (f ⟨i, by omega⟩ : ℕ) := by
        have : 3 * (i - 1) * Q + 3 * Q = 3 * i * Q := by
          have : (i - 1) + 1 = i := by omega
          calc 3 * (i - 1) * Q + 3 * Q = 3 * ((i - 1) + 1) * Q := by ring
            _ = 3 * i * Q := by rw [this]
        omega
      have h8 : 8 * e (3 * (i - 1) * Q + 3 * (f ⟨i - 1, by omega⟩ : ℕ)) =
          e ((3 * (i - 1) * Q + 3 * (f ⟨i - 1, by omega⟩ : ℕ)) + 3) := by
        dsimp [e]; rw [pow_add]; ring
      have hepos : 0 ≤ e (3 * (i - 1) * Q + 3 * (f ⟨i - 1, by omega⟩ : ℕ)) := by
        dsimp [e]; positivity
      linarith [he_mono hgap]
    exact ⟨hB0_le, hle_Lθ k hk1 le_rfl, hstep, hmax_le, hle_Lθ⟩
  -- Define AsetOf f matching Cor73Sharp's Aset
  let POf : (Fin k → Fin Q) → Fin k → Finset ℕ := fun f i =>
    (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lamOf f k)))).filter
      (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lamOf f ((i : ℕ) + 1)) < (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ Real.exp (2 * lamOf f ((i : ℕ) + 1)))
  let AsetOf : (Fin k → Fin Q) → Finset ℕ := fun f =>
    (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lamOf f i)))).filter
      (fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
        ∀ i : Fin k, (a.primeFactors.filter (fun ℓ => ℓ ∈ POf f i)).card = 1)
  -- Pairwise disjointness of AsetOf f
  have hAset_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k → Fin Q))) AsetOf := by
    intro f₁ _ f₂ _ hne
    change Disjoint (AsetOf f₁) (AsetOf f₂)
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    apply hne
    have hadm₁ := hlamOf_adm f₁
    have hadm₂ := hlamOf_adm f₂
    have hlam₁_pos : 0 < lamOf f₁ 1 := by
      have : (4 : ℝ) ≤ max 4 (6 * D) := le_max_left _ _; linarith [hadm₁.2.2.2.1]
    have hlam₂_pos : 0 < lamOf f₂ 1 := by
      have : (4 : ℝ) ≤ max 4 (6 * D) := le_max_left _ _; linarith [hadm₂.2.2.2.1]
    obtain ⟨hdisj₂, hAeq₂⟩ := KcOmegaShift2LowerJ8Proof.Aset_eq_image_pi hk1 (lamOf f₂)
      hlam₂_pos hadm₂.2.2.1
    have ha₂' : a ∈ (Fintype.piFinset (POf f₂)).image (fun g => ∏ i : Fin k, g i) := by
      rw [← hAeq₂]; exact ha₂
    obtain ⟨g₂, hg₂_pi, hga₂⟩ := Finset.mem_image.mp ha₂'
    have hg₂P : ∀ i : Fin k, g₂ i ∈ POf f₂ i := Fintype.mem_piFinset.mp hg₂_pi
    have hg₂_prime : ∀ i : Fin k, (g₂ i).Prime := fun i => (Finset.mem_filter.mp (hg₂P i)).2.1
    have hg₂_inj : Function.Injective g₂ := KcLem72Hunt.pi_injective (POf f₂) hdisj₂ g₂ hg₂P
    have hpf₂ : a.primeFactors = Finset.univ.image g₂ := by
      rw [← hga₂]; exact KcLem72Hunt.primeFactors_prod_fin g₂ hg₂_inj hg₂_prime
    funext i
    have hcard₁ := (Finset.mem_filter.mp ha₁).2.2.2 i
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard₁
    have hp_mem : p ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ POf f₁ i) := by
      rw [hp_eq]; exact Finset.mem_singleton_self p
    obtain ⟨hp_pf, hp_P1⟩ := Finset.mem_filter.mp hp_mem
    rw [hpf₂] at hp_pf
    obtain ⟨i', -, hp_g2⟩ := Finset.mem_image.mp hp_pf
    have hp_P2 : p ∈ POf f₂ i' := by rw [← hp_g2]; exact hg₂P i'
    have h1I := (Finset.mem_filter.mp hp_P1).2.2
    have h2I := (Finset.mem_filter.mp hp_P2).2.2
    rw [hlamOf_val f₁ i] at h1I
    rw [hlamOf_val f₂ i'] at h2I
    have hidx_eq := he_shell_disj h1I.1 h1I.2 h2I.1 h2I.2
    have hf1_lt : (f₁ i : ℕ) < Q := (f₁ i).isLt
    have hf2_lt : (f₂ i' : ℕ) < Q := (f₂ i').isLt
    have hdiv_eq : (i : ℕ) * Q + (f₁ i : ℕ) = (i' : ℕ) * Q + (f₂ i' : ℕ) := by
      have h3 : 3 * ((i : ℕ) * Q + (f₁ i : ℕ)) = 3 * ((i' : ℕ) * Q + (f₂ i' : ℕ)) := by linarith
      omega
    have hi_eq : (i : ℕ) = (i' : ℕ) := by
      by_contra hne_i
      rcases lt_or_gt_of_ne hne_i with hlt | hlt
      · have : ((i : ℕ) + 1) * Q ≤ (i' : ℕ) * Q := Nat.mul_le_mul_right Q hlt
        nlinarith
      · have : ((i' : ℕ) + 1) * Q ≤ (i : ℕ) * Q := Nat.mul_le_mul_right Q hlt
        nlinarith
    have hf_val : (f₁ i : ℕ) = (f₂ i' : ℕ) := by rw [hi_eq] at hdiv_eq; omega
    have hi_fin : i = i' := Fin.ext hi_eq
    rw [← hi_fin] at hf_val
    exact Fin.ext hf_val
  -- Lower bound for each tuple f via Cor73Sharp + mass_lower_bound
  let Rw : ℕ → ℝ := fun a =>
    ∑ p ∈ Finset.range (Nat.floor (X + ((-2 : ℤ).natAbs : ℝ)) + 1),
      ∑ q ∈ Finset.range (Nat.floor (X + ((-2 : ℤ).natAbs : ℝ)) + 1),
        if (Nat.Prime p ∧ Nat.Prime q ∧ X / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ X ∧
            (p : ℤ) - (-2 : ℤ) = (a : ℤ) * (q : ℤ))
        then Real.log (p : ℝ) * Real.log (q : ℝ) else 0
  have htuple_lb : ∀ f : Fin k → Fin Q, X / (2 : ℝ) ^ (k + 2) ≤ ∑ a ∈ AsetOf f, Rw a := by
    intro f
    obtain ⟨hlam1, hlamk, hstep, hmax4, hle_Lθ⟩ := hlamOf_adm f
    have hcor := (hCor73 X hXx₁ (lamOf f) hlam1 hlamk hstep).2
      (X / 2) X (by linarith) (by linarith) le_rfl
    have hmass := KcOmegaShift2LowerJ8Proof.mass_lower_bound hk1 hD hband (lamOf f) hmax4 hstep
    dsimp only at hcor hmass
    have hexp_eq : (5 / 2 : ℝ) - Cpar - Epar / 2 = -(4 / 25 : ℝ) := by
      dsimp [Cpar, Epar]; norm_num
    rw [hexp_eq] at hcor
    have hLθ_ge1 : (1 : ℝ) ≤ L ^ θ₂ := Real.one_le_rpow hL1 hθ₂0.le
    have hScl_le : ((∑ i ∈ Finset.Icc 1 k, lamOf f i) / Real.log 2 + 3) ≤ K_scl * L ^ θ₂ := by
      have hsum_le : ∑ i ∈ Finset.Icc 1 k, lamOf f i ≤ (k : ℝ) * L ^ θ₂ := by
        calc ∑ i ∈ Finset.Icc 1 k, lamOf f i
            ≤ ∑ _i ∈ Finset.Icc 1 k, L ^ θ₂ :=
              Finset.sum_le_sum fun i hi => hle_Lθ i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
          _ = (k : ℝ) * L ^ θ₂ := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have hdiv : (∑ i ∈ Finset.Icc 1 k, lamOf f i) / Real.log 2 ≤ ((k : ℝ) / Real.log 2) * L ^ θ₂ := by
        rw [mul_comm, ← mul_div_assoc, mul_comm]
        exact div_le_div_of_nonneg_right hsum_le hlog2_pos.le
      dsimp [K_scl]
      nlinarith
    have hrpow_comb : L ^ θ₂ * L ^ (-(4 / 25 : ℝ)) = L ^ (-(159 / 1000 : ℝ)) := by
      rw [← Real.rpow_add hL0]; congr 1; dsimp [θ₂]; norm_num
    have herr_le : C₀ * (((∑ i ∈ Finset.Icc 1 k, lamOf f i) / Real.log 2 + 3) * X *
          L ^ (-(4 / 25 : ℝ)) * Real.log L + X * L ^ (-(1 : ℝ))) ≤ X / (2 : ℝ) ^ (k + 2) := by
      have hterm1 : ((∑ i ∈ Finset.Icc 1 k, lamOf f i) / Real.log 2 + 3) * X *
          L ^ (-(4 / 25 : ℝ)) * Real.log L ≤
          X * (K_scl * (Real.log L * L ^ (-(159 / 1000 : ℝ)))) := by
        have hnn : 0 ≤ X * L ^ (-(4 / 25 : ℝ)) * Real.log L := by positivity
        calc ((∑ i ∈ Finset.Icc 1 k, lamOf f i) / Real.log 2 + 3) * X * L ^ (-(4 / 25 : ℝ)) * Real.log L
            = ((∑ i ∈ Finset.Icc 1 k, lamOf f i) / Real.log 2 + 3) *
                (X * L ^ (-(4 / 25 : ℝ)) * Real.log L) := by ring
          _ ≤ (K_scl * L ^ θ₂) * (X * L ^ (-(4 / 25 : ℝ)) * Real.log L) :=
              mul_le_mul_of_nonneg_right hScl_le hnn
          _ = X * (K_scl * (Real.log L * (L ^ θ₂ * L ^ (-(4 / 25 : ℝ))))) := by ring
          _ = X * (K_scl * (Real.log L * L ^ (-(159 / 1000 : ℝ)))) := by rw [hrpow_comb]
      have h1 : C₀ * (((∑ i ∈ Finset.Icc 1 k, lamOf f i) / Real.log 2 + 3) * X *
            L ^ (-(4 / 25 : ℝ)) * Real.log L + X * L ^ (-(1 : ℝ))) ≤
          X * (C₀ * (K_scl * (Real.log L * L ^ (-(159 / 1000 : ℝ)))) + C₀ * L ^ (-(1 : ℝ))) := by
        have hsum := add_le_add_right hterm1 (X * L ^ (-(1 : ℝ)))
        have hmul := mul_le_mul_of_nonneg_left hsum hC₀.le
        linarith
      have h2 : C₀ * (K_scl * (Real.log L * L ^ (-(159 / 1000 : ℝ)))) + C₀ * L ^ (-(1 : ℝ)) ≤
          1 / (2 : ℝ) ^ (k + 2) := by
        have hpow : (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) := by rw [pow_succ]; ring
        have : 1 / (2 : ℝ) ^ (k + 3) + 1 / (2 : ℝ) ^ (k + 3) = 1 / (2 : ℝ) ^ (k + 2) := by
          rw [hpow]; ring
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hXpos.le
      have h4 : X * (1 / (2 : ℝ) ^ (k + 2)) = X / (2 : ℝ) ^ (k + 2) := by ring
      linarith
    have hmain_ge : X / (2 : ℝ) ^ (k + 1) ≤ (X - X / 2) *
        ∑ a ∈ AsetOf f,
          (2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
            (∏ p ∈ (-2 : ℤ).natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) *
            (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)) / (a : ℝ) := by
      have hhalf : X - X / 2 = X / 2 := by ring
      rw [hhalf]
      have hmul := mul_le_mul_of_nonneg_left hmass (show (0 : ℝ) ≤ X / 2 by linarith)
      have hpow : X / 2 * (1 / 2 : ℝ) ^ k = X / (2 : ℝ) ^ (k + 1) := by
        rw [one_div_pow, pow_succ]; ring
      linarith
    have hlo : -(C₀ * (((∑ i ∈ Finset.Icc 1 k, lamOf f i) / Real.log 2 + 3) * X *
          L ^ (-(4 / 25 : ℝ)) * Real.log L + X * L ^ (-(1 : ℝ)))) ≤
        (∑ a ∈ AsetOf f, Rw a) - (X - X / 2) *
          ∑ a ∈ AsetOf f,
            (2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
              (∏ p ∈ (-2 : ℤ).natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) *
              (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)) / (a : ℝ) :=
      (abs_le.mp hcor).1
    have h2gap : X / (2 : ℝ) ^ (k + 1) - X / (2 : ℝ) ^ (k + 2) = X / (2 : ℝ) ^ (k + 2) := by
      have hpow : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      rw [hpow]; ring
    linarith
  -- Sum over all f : Fin k → Fin Q
  let U : Finset ℕ := Finset.univ.biUnion AsetOf
  have hU_lb : (Q : ℝ) ^ k * (X / (2 : ℝ) ^ (k + 2)) ≤ ∑ a ∈ U, Rw a := by
    have hbi : ∑ a ∈ U, Rw a = ∑ f : Fin k → Fin Q, ∑ a ∈ AsetOf f, Rw a :=
      Finset.sum_biUnion hAset_disj
    rw [hbi]
    calc (Q : ℝ) ^ k * (X / (2 : ℝ) ^ (k + 2))
        = ∑ _f : Fin k → Fin Q, (X / (2 : ℝ) ^ (k + 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      _ ≤ ∑ f : Fin k → Fin Q, ∑ a ∈ AsetOf f, Rw a :=
          Finset.sum_le_sum fun f _ => htuple_lb f
  -- Properties of any a ∈ U: size bound, prime factors bound, squarefree, card = k
  have hU_props : ∀ a ∈ U, Squarefree a ∧ a.primeFactors.card = k ∧ 2 ≤ a ∧
      (a : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) ∧
      ∀ r ∈ a.primeFactors, (r : ℝ) ≤ Real.exp (2 * L ^ θ₂) := by
    intro a haU
    obtain ⟨f, -, haf⟩ := Finset.mem_biUnion.mp haU
    obtain ⟨hlam1, hlamk, hstep, hmax4, hle_Lθ⟩ := hlamOf_adm f
    have hlam1_pos : 0 < lamOf f 1 := by
      have : (4 : ℝ) ≤ max 4 (6 * D) := le_max_left _ _; linarith
    obtain ⟨hdisj, hAeq⟩ := KcOmegaShift2LowerJ8Proof.Aset_eq_image_pi hk1 (lamOf f)
      hlam1_pos hstep
    have ha' : a ∈ (Fintype.piFinset (POf f)).image (fun g => ∏ i : Fin k, g i) := by
      rw [← hAeq]; exact haf
    obtain ⟨g, hg_pi, hga⟩ := Finset.mem_image.mp ha'
    have hgP : ∀ i : Fin k, g i ∈ POf f i := Fintype.mem_piFinset.mp hg_pi
    have hg_prime : ∀ i : Fin k, (g i).Prime := fun i => (Finset.mem_filter.mp (hgP i)).2.1
    have hg_inj : Function.Injective g := KcLem72Hunt.pi_injective (POf f) hdisj g hgP
    have hpf : a.primeFactors = Finset.univ.image g := by
      rw [← hga]; exact KcLem72Hunt.primeFactors_prod_fin g hg_inj hg_prime
    have hmem_f := Finset.mem_filter.mp haf
    refine ⟨hmem_f.2.1, hmem_f.2.2.1, ?_, ?_, ?_⟩
    · rw [← hga]
      have hge2 : (2 : ℕ) ^ k ≤ ∏ i : Fin k, g i := by
        calc (2 : ℕ) ^ k = ∏ _i : Fin k, 2 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ ∏ i : Fin k, g i := Finset.prod_le_prod fun i _ => (hg_prime i).two_le
      have h2k : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
      omega
    · rw [← hga, Nat.cast_prod]
      calc ∏ i : Fin k, ((g i : ℕ) : ℝ)
          ≤ ∏ _i : Fin k, Real.exp (2 * L ^ θ₂) := by
            refine Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => ?_
            have hhi := (Finset.mem_filter.mp (hgP i)).2.2.2
            exact hhi.trans (Real.exp_le_exp.mpr (by linarith [hle_Lθ ((i : ℕ) + 1) (by omega) (by omega)]))
        _ = (Real.exp (2 * L ^ θ₂)) ^ k := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = Real.exp (2 * (k : ℝ) * L ^ θ₂) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    · intro r hr
      rw [hpf] at hr
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr
      have hhi := (Finset.mem_filter.mp (hgP i)).2.2.2
      exact hhi.trans (Real.exp_le_exp.mpr (by linarith [hle_Lθ ((i : ℕ) + 1) (by omega) (by omega)]))
  -- For any valid triple (a, p, q) with a ∈ U, q > exp(2 * L^θ₂) and p ∈ S_target
  have hq_gt : ∀ {a p q : ℕ}, a ∈ U → X / 2 ≤ (p : ℝ) → (p : ℤ) - (-2 : ℤ) = (a : ℤ) * (q : ℤ) →
      Real.exp (2 * L ^ θ₂) < (q : ℝ) := by
    intro a p q haU hp_lo heq
    have ha_le := (hU_props a haU).2.2.2.1
    have hprod_lt : Real.exp (2 * (k : ℝ) * L ^ θ₂) * Real.exp (2 * L ^ θ₂) < X / 2 := by
      rw [← Real.exp_add]
      have hX2 : X / 2 = Real.exp (L - Real.log 2) := by
        rw [Real.exp_sub, Real.exp_log hXpos, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [hX2]
      apply Real.exp_lt_exp.mpr
      linarith
    have hpaq : (p : ℝ) + 2 = (a : ℝ) * (q : ℝ) := by
      have : (p : ℤ) + 2 = (a : ℤ) * (q : ℤ) := by linarith
      exact_mod_cast this
    have ha_pos : (0 : ℝ) < (a : ℝ) := by
      have := (hU_props a haU).2.2.1; exact_mod_cast (show 0 < a by omega)
    by_contra hle
    push Not at hle
    have hmul : (a : ℝ) * (q : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) * Real.exp (2 * L ^ θ₂) :=
      mul_le_mul ha_le hle (Nat.cast_nonneg _) (Real.exp_pos _).le
    linarith
  -- Upper bound ∑ a ∈ U, Rw a ≤ S_target.card * L ^ 2
  let S_target : Finset ℕ := (Finset.range (x + 1)).filter
    (fun p => Nat.Prime p ∧ Squarefree (p + 2) ∧ (p + 2).primeFactors.card = j)
  let Rng : Finset ℕ := Finset.range (Nat.floor (X + ((-2 : ℤ).natAbs : ℝ)) + 1)
  have hS_sub : S_target ⊆ Rng := by
    intro p hp
    have hpx : p < x + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    refine Finset.mem_range.mpr ?_
    have hfloor : x ≤ Nat.floor (X + ((-2 : ℤ).natAbs : ℝ)) := by
      apply Nat.le_floor
      have : (0 : ℝ) ≤ ((-2 : ℤ).natAbs : ℝ) := Nat.cast_nonneg _
      linarith
    omega
  have hU_ub : ∑ a ∈ U, Rw a ≤ (S_target.card : ℝ) * L ^ 2 := by
    let cond : ℕ → ℕ × ℕ → Prop := fun p aq =>
      Nat.Prime p ∧ Nat.Prime aq.2 ∧ X / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ X ∧
        (p : ℤ) - (-2 : ℤ) = (aq.1 : ℤ) * (aq.2 : ℤ)
    have hswap : ∑ a ∈ U, Rw a = ∑ p ∈ Rng,
        ∑ aq ∈ (U ×ˢ Rng).filter (cond p), Real.log (p : ℝ) * Real.log (aq.2 : ℝ) := by
      dsimp [Rw]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_product']
      rw [Finset.sum_filter]
      rfl
    rw [hswap]
    have hzero_out : ∀ p ∈ Rng, p ∉ S_target →
        ∑ aq ∈ (U ×ˢ Rng).filter (cond p), Real.log (p : ℝ) * Real.log (aq.2 : ℝ) = 0 := by
      intro p _ hp_not
      refine Finset.sum_eq_zero fun aq haq => ?_
      exfalso
      apply hp_not
      obtain ⟨haq_prod, hp_prime, hq_prime, hp_lo, hp_hi, heq⟩ := Finset.mem_filter.mp haq
      obtain ⟨haU, -⟩ := Finset.mem_product.mp haq_prod
      obtain ⟨ha_sq, ha_card, ha_ge2, _, ha_pf_le⟩ := hU_props aq.1 haU
      have hq_big := hq_gt haU hp_lo heq
      have hnot_mem : aq.2 ∉ aq.1.primeFactors := by
        intro hmem
        have hle := ha_pf_le aq.2 hmem
        linarith
      have hnot_dvd : ¬ (aq.2 ∣ aq.1) := by
        intro hdvd
        exact hnot_mem (Nat.mem_primeFactors.mpr ⟨hq_prime, hdvd, by omega⟩)
      have hcop : Nat.Coprime aq.1 aq.2 :=
        ((Nat.Prime.coprime_iff_not_dvd hq_prime).mpr hnot_dvd).symm
      have hp2_eq : p + 2 = aq.1 * aq.2 := by
        have : (p : ℤ) + 2 = (aq.1 : ℤ) * (aq.2 : ℤ) := by linarith
        exact_mod_cast this
      have hp2_sq : Squarefree (p + 2) := by
        rw [hp2_eq]; exact (Nat.squarefree_mul hcop).mpr ⟨ha_sq, hq_prime.squarefree⟩
      have hp2_card : (p + 2).primeFactors.card = j := by
        rw [hp2_eq, Nat.Coprime.primeFactors_mul hcop, hq_prime.primeFactors,
          Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnot_mem),
          Finset.card_singleton, ha_card, hjk]
      have hp_le_x : p ≤ x := by
        have hp_hi' : (p : ℝ) ≤ (x : ℝ) := hp_hi
        exact_mod_cast hp_hi'
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_prime, hp2_sq, hp2_card⟩
    have hinner_le : ∀ p ∈ S_target,
        ∑ aq ∈ (U ×ˢ Rng).filter (cond p), Real.log (p : ℝ) * Real.log (aq.2 : ℝ) ≤ L ^ 2 := by
      intro p _
      have hcard1 : ((U ×ˢ Rng).filter (cond p)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro aq₁ h₁ aq₂ h₂
        obtain ⟨hp₁, -, hq₁_pr, hp₁_lo, -, heq₁⟩ := Finset.mem_filter.mp h₁
        obtain ⟨hp₂, -, hq₂_pr, hp₂_lo, -, heq₂⟩ := Finset.mem_filter.mp h₂
        have ha₁U : aq₁.1 ∈ U := (Finset.mem_product.mp hp₁).1
        have ha₂U : aq₂.1 ∈ U := (Finset.mem_product.mp hp₂).1
        have ha₂_ge2 := (hU_props aq₂.1 ha₂U).2.2.1
        have ha₂_pf := (hU_props aq₂.1 ha₂U).2.2.2.2
        have hq₁_big := hq_gt ha₁U hp₁_lo heq₁
        have hmul_eq : aq₁.1 * aq₁.2 = aq₂.1 * aq₂.2 := by
          have : (aq₁.1 : ℤ) * (aq₁.2 : ℤ) = (aq₂.1 : ℤ) * (aq₂.2 : ℤ) := by linarith
          exact_mod_cast this
        have hdvd : aq₁.2 ∣ aq₂.1 * aq₂.2 := ⟨aq₁.1, by linarith⟩
        have hq_eq : aq₁.2 = aq₂.2 := by
          rcases (hq₁_pr.dvd_mul).mp hdvd with hda | hdq
          · exfalso
            have hmem : aq₁.2 ∈ aq₂.1.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hq₁_pr, hda, by omega⟩
            linarith [ha₂_pf aq₁.2 hmem]
          · exact (Nat.prime_dvd_prime_iff_eq hq₁_pr hq₂_pr).mp hdq
        have ha_eq : aq₁.1 = aq₂.1 := by
          rw [hq_eq] at hmul_eq
          exact Nat.eq_of_mul_eq_mul_right hq₂_pr.pos hmul_eq
        exact Prod.ext ha_eq hq_eq
      have hterm_le : ∀ aq ∈ (U ×ˢ Rng).filter (cond p),
          Real.log (p : ℝ) * Real.log (aq.2 : ℝ) ≤ L ^ 2 := by
        intro aq haq
        obtain ⟨hprod, hp_pr, hq_pr, _, hp_hi, heq⟩ := Finset.mem_filter.mp haq
        have haU : aq.1 ∈ U := (Finset.mem_product.mp hprod).1
        have ha_ge2 : 2 ≤ aq.1 := (hU_props aq.1 haU).2.2.1
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
        have hq_pos : (0 : ℝ) < (aq.2 : ℝ) := by exact_mod_cast hq_pr.pos
        have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_le)
        have hlogq_nn : 0 ≤ Real.log (aq.2 : ℝ) := Real.log_nonneg (by exact_mod_cast hq_pr.one_le)
        have hlogp_le : Real.log (p : ℝ) ≤ L := Real.log_le_log hp_pos hp_hi
        have hq_le_X : (aq.2 : ℝ) ≤ X := by
          have haq_eq : (p : ℝ) + 2 = (aq.1 : ℝ) * (aq.2 : ℝ) := by
            have : (p : ℤ) + 2 = (aq.1 : ℤ) * (aq.2 : ℤ) := by linarith
            exact_mod_cast this
          have ha2r : (2 : ℝ) ≤ (aq.1 : ℝ) := by exact_mod_cast ha_ge2
          nlinarith
        have hlogq_le : Real.log (aq.2 : ℝ) ≤ L := Real.log_le_log hq_pos hq_le_X
        have : Real.log (p : ℝ) * Real.log (aq.2 : ℝ) ≤ L * L :=
          mul_le_mul hlogp_le hlogq_le hlogq_nn hL0.le
        linarith [sq L]
      calc ∑ aq ∈ (U ×ˢ Rng).filter (cond p), Real.log (p : ℝ) * Real.log (aq.2 : ℝ)
          ≤ ∑ _aq ∈ (U ×ˢ Rng).filter (cond p), L ^ 2 := Finset.sum_le_sum hterm_le
        _ = (((U ×ˢ Rng).filter (cond p)).card : ℝ) * L ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * L ^ 2 := by
            have h1r : (((U ×ˢ Rng).filter (cond p)).card : ℝ) ≤ 1 := by exact_mod_cast hcard1
            exact mul_le_mul_of_nonneg_right h1r (sq_nonneg L)
        _ = L ^ 2 := one_mul _
    calc ∑ p ∈ Rng, ∑ aq ∈ (U ×ˢ Rng).filter (cond p), Real.log (p : ℝ) * Real.log (aq.2 : ℝ)
        = ∑ p ∈ S_target, ∑ aq ∈ (U ×ˢ Rng).filter (cond p), Real.log (p : ℝ) * Real.log (aq.2 : ℝ) :=
          (Finset.sum_subset hS_sub hzero_out).symm
      _ ≤ ∑ _p ∈ S_target, L ^ 2 := Finset.sum_le_sum hinner_le
      _ = (S_target.card : ℝ) * L ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Combine lower and upper bounds
  have hpow_Q : (αQ * Real.log L) ^ k ≤ (Q : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) hQ_lb k
  have hcomb : c * X * (Real.log L) ^ k ≤ (S_target.card : ℝ) * L ^ 2 := by
    have h1 : c * X * (Real.log L) ^ k = (αQ * Real.log L) ^ k * (X / (2 : ℝ) ^ (k + 2)) := by
      dsimp [c]; rw [mul_pow]; ring
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_right hpow_Q (show (0 : ℝ) ≤ X / (2 : ℝ) ^ (k + 2) by positivity)
    exact h2.trans (hU_lb.trans hU_ub)
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL0
  have hfin : c * X * (Real.log L) ^ k / L ^ 2 ≤ (S_target.card : ℝ) :=
    (div_le_iff₀ hL2_pos).mpr hcomb
  exact hfin

