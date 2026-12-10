import Mathlib
import Conjectures.Goldbach.KcShiftThm111LargeShiftV2.Defs

namespace KcT111

lemma fm_prod_primeFactors_of_sqfree {a : ℕ} (ha : a ≠ 0) (hsq : Squarefree a) :
    ∏ p ∈ a.primeFactors, p = a := by
  have h1 := Nat.prod_primeFactors_pow_factorization ha
  conv_rhs => rw [h1]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hle := (Nat.squarefree_iff_factorization_le_one ha).mp hsq p
  have hpos : 0 < a.factorization p := Nat.Prime.factorization_pos_of_dvd
    (Nat.prime_of_mem_primeFactors hp) ha (Nat.dvd_of_mem_primeFactors hp)
  have heq : a.factorization p = 1 := by omega
  rw [heq, pow_one]

lemma fm_squarefree_prod_primes {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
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

lemma fm_sum_seven_pow_Icc (k : ℕ) :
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
      exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), Nat.add_sub_cancel j 1⟩
    · intro i _
      rfl
  rw [h1, geom_sum_eq (by norm_num)]
  ring

lemma fm_pi_injective {k : ℕ} (Pf : Fin k → Finset ℕ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Pf i) (Pf j)) (f : Fin k → ℕ)
    (hf : ∀ i, f i ∈ Pf i) : Function.Injective f := by
  intro i j hij
  by_contra hne
  have h1 := hf i
  have h2 := hf j
  rw [hij] at h1
  exact Finset.disjoint_left.mp (hdisj i j hne) h1 h2

lemma fm_primeFactors_prod_fin {k : ℕ} (f : Fin k → ℕ) (hinj : Function.Injective f)
    (hp : ∀ i, (f i).Prime) : (∏ i, f i).primeFactors = Finset.univ.image f := by
  classical
  have h1 : ∏ i, f i = ∏ p ∈ Finset.univ.image f, p := by
    rw [Finset.prod_image (fun a _ b _ h => hinj h)]
  rw [h1, Nat.primeFactors_prod]
  intro p hpm
  rw [Finset.mem_image] at hpm
  obtain ⟨i, -, rfl⟩ := hpm
  exact hp i

theorem mem_Aset_iff {k : ℕ} (hk : 1 ≤ k) {B x : ℝ} (hB : 2 ≤ B) (hx : Real.exp 2 ≤ x)
    (N : ℤ) (hN : N ≠ 0) (a : ℕ) :
    a ∈ KcShiftReg.Aset71R N k (lam B x) ↔
      ((a ∈ Finset.range (Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3)) + 1) ∧
          mult k B x a) ∧ Nat.Coprime a N.natAbs) := by
  classical
  set L := Real.log x with hLdef
  set P := KcShiftReg.markSet71R N k (lam B x) with hPdef
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  have hL2 : 2 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hxpos]
    exact hx
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hexp_lo : ∀ i : Fin k, Real.exp (lam B x ((i : ℕ) + 1)) = L ^ ((7 : ℝ) ^ (i : ℕ) * B) := by
    intro i
    simp only [lam, Nat.add_sub_cancel]
    rw [Real.rpow_def_of_pos hL0]
    congr 1; ring
  have hexp_hi : ∀ i : Fin k, Real.exp (2 * lam B x ((i : ℕ) + 1)) =
      L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) := by
    intro i
    simp only [lam, Nat.add_sub_cancel]
    rw [Real.rpow_def_of_pos hL0]
    congr 1; ring
  have hsum_lam : 2 * ∑ i ∈ Finset.Icc 1 k, lam B x i =
      (((7 : ℝ) ^ k - 1) * B / 3) * Real.log L := by
    have hfactor : ∑ i ∈ Finset.Icc 1 k, lam B x i =
        (∑ i ∈ Finset.Icc 1 k, (7 : ℝ) ^ (i - 1)) * (B * Real.log L) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [lam]; ring
    rw [hfactor, fm_sum_seven_pow_Icc]
    ring
  have hexp_sum : Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam B x i) =
      L ^ (((7 : ℝ) ^ k - 1) * B / 3) := by
    rw [hsum_lam, Real.rpow_def_of_pos hL0]
    congr 1; ring
  have hlam_le_k : ∀ i : Fin k, lam B x ((i : ℕ) + 1) ≤ lam B x k := by
    intro i
    simp only [lam, Nat.add_sub_cancel]
    have hpow : (7 : ℝ) ^ (i : ℕ) ≤ (7 : ℝ) ^ (k - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul : (7 : ℝ) ^ (i : ℕ) * B ≤ (7 : ℝ) ^ (k - 1) * B :=
      mul_le_mul_of_nonneg_right hpow (by linarith)
    exact mul_le_mul_of_nonneg_right hmul hlogL0
  have hmemP : ∀ (i : Fin k) (ℓ : ℕ), ℓ ∈ P i ↔
      (Nat.Prime ℓ ∧ L ^ ((7 : ℝ) ^ (i : ℕ) * B) < (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ ¬ (ℓ ∣ N.natAbs) := by
    intro i ℓ
    simp only [hPdef, KcShiftReg.markSet71R, Finset.mem_filter, Finset.mem_Icc, hexp_lo i,
      hexp_hi i]
    constructor
    · rintro ⟨-, h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨h, h4⟩
      refine ⟨⟨h.1.one_le, ?_⟩, h.1, h.2.1, h.2.2, h4⟩
      have h1 : (ℓ : ℝ) ≤ Real.exp (2 * lam B x k) := by
        calc (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) := h.2.2
          _ = Real.exp (2 * lam B x ((i : ℕ) + 1)) := (hexp_hi i).symm
          _ ≤ Real.exp (2 * lam B x k) := Real.exp_le_exp.mpr (by linarith [hlam_le_k i])
      exact_mod_cast h1.trans (Nat.le_ceil _)
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have hi := ((hmemP i p).mp hpi).1
    have hj := ((hmemP j p).mp hpj).1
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
  simp only [KcShiftReg.Aset71R, KcShiftReg.InA71R, Finset.mem_filter, Finset.mem_Icc,
    Finset.mem_range, hexp_sum, mult, ← hPdef]
  constructor
  · rintro ⟨⟨ha1, hale⟩, hsq, hcard, huniq⟩
    have hex : ∀ i : Fin k, ∃ p : ℕ, a.primeFactors.filter (fun ℓ => ℓ ∈ P i) = {p} :=
      fun i => Finset.card_eq_one.mp (huniq i)
    choose f hf using hex
    have hfin : ∀ i : Fin k, f i ∈ a.primeFactors ∧ f i ∈ P i := by
      intro i
      have hm : f i ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i) := by
        rw [hf i]; exact Finset.mem_singleton_self _
      exact Finset.mem_filter.mp hm
    have hinj : Function.Injective f := fm_pi_injective P hdisj f (fun i => (hfin i).2)
    have hsub : Finset.univ.image f ⊆ a.primeFactors := by
      intro p hp
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
      exact (hfin i).1
    have hcard_eq : a.primeFactors.card ≤ (Finset.univ.image f).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard]
    have himg : Finset.univ.image f = a.primeFactors :=
      Finset.eq_of_subset_of_card_le hsub hcard_eq
    have haeq : a = ∏ i : Fin k, f i := by
      rw [← fm_prod_primeFactors_of_sqfree (by omega) hsq, ← himg,
        Finset.prod_image (fun i _ j _ h => hinj h)]
    refine ⟨⟨Nat.lt_succ_of_le hale, f, fun i => ((hmemP i (f i)).mp (hfin i).2).1.1,
      fun i => ((hmemP i (f i)).mp (hfin i).2).1.2, haeq⟩, ?_⟩
    rw [haeq]
    refine Nat.Coprime.prod_left fun i _ => ?_
    exact ((hmemP i (f i)).mp (hfin i).2).1.1.coprime_iff_not_dvd.mpr
      ((hmemP i (f i)).mp (hfin i).2).2
  · rintro ⟨⟨halt, f, hfp, hfI, rfl⟩, hcop⟩
    have hfP : ∀ i : Fin k, f i ∈ P i := by
      intro i
      refine (hmemP i (f i)).mpr ⟨⟨hfp i, hfI i⟩, ?_⟩
      have hc : Nat.Coprime (f i) N.natAbs :=
        Nat.Coprime.coprime_dvd_left (Finset.dvd_prod_of_mem f (Finset.mem_univ i)) hcop
      exact (hfp i).coprime_iff_not_dvd.mp hc
    have hinj : Function.Injective f := fm_pi_injective P hdisj f hfP
    have hpf : (∏ i : Fin k, f i).primeFactors = Finset.univ.image f :=
      fm_primeFactors_prod_fin f hinj hfp
    refine ⟨⟨?_, Nat.lt_succ_iff.mp halt⟩, ?_, ?_, ?_⟩
    · exact Finset.one_le_prod fun i _ => (hfp i).one_le
    · exact fm_squarefree_prod_primes Finset.univ f (fun i _ => hfp i) (hinj.injOn)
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

end KcT111
