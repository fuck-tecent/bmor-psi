import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Lem36
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.L93Core
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Assemble
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Wrap.ExciseS
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.RegDefs
import Conjectures.Goldbach.KcShiftCor127BilinearPrefixSupremum.Defs

/-!
# Block 2 (`L93Sabs127Stmt`): Lemma 9.3 dyadic covering and `SabsPrim127`

Proves `KcShiftCor127.lem93Shift127 : KcShiftCor127.L93Sabs127Stmt` in the full
Corollary 12.7 regime (`0 < δ ≤ 1/2`, `0 < ε₁ ≤ δ`, `|N| ≤ x^(3/5)`, `ζβ ∈ {0, ζ}`),
with zero `|N|` loss in `SabsPrim127`.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShiftCor127

open Complex KcShiftTII KcShiftTII.C2Red KcShiftTII.C2Red.L93 KcShiftSharp KcShiftReg
  KcThm26.MinRed

open Classical

/-! ## Section 1: Absolute primitive sum and basic `markSetR` / `AYR` / `VmassR` helpers -/

private def SabsPrim127 (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ)
    (A₀ ζ : ℝ) (h : ℕ → ℂ) (a b c₂ d₂ Y : ℕ) (α β : ℕ → ℂ) : ℝ :=
  let I₁ := (Finset.Ioc a b).filter (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧
    Nat.Coprime m N.natAbs)
  let I₂ := Finset.Ioc c₂ d₂
  ∑ a' ∈ AYR x N k lam Y, ∑ b' ∈ AYR x N k lam Y,
    ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      if Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧
          Nat.Coprime m s ∧ Nat.Coprime r n then
        ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
          α m * star (α r) * β n * star (β s) *
          Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
      else 0

private lemma mem_markSetR127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {i : Fin k} {ℓ : ℕ} :
    ℓ ∈ markSetR x N k lam i ↔
      (1 ≤ ℓ ∧ ℓ ≤ Nat.floor (5 * x) + N.natAbs) ∧ Nat.Prime ℓ ∧
        Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧
        ¬ (ℓ ∣ N.natAbs) := by
  unfold markSetR
  rw [Finset.mem_filter, Finset.mem_Icc]

private lemma AYR_subset_AY127' {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} {Y : ℕ}
    (hF : Family x k lam B₀ θ₂) (hB0 : 0 < B₀) (hL1 : 1 < Real.log x) (hY : 1 ≤ Y) :
    AYR x N k lam Y ⊆ AY x N k lam Y := by
  intro a ha
  obtain ⟨haI, haR⟩ := Finset.mem_filter.mp ha
  have ha1 : 1 ≤ a := le_trans hY (Finset.mem_Icc.mp haI).1
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet x N k lam i) (markSet x N k lam j) :=
    fun i j hij => HA.markSet_disjoint hF hB0 hL1 hij
  exact Finset.mem_filter.mpr ⟨haI, ((inAR_iff_inA_coprime hdisj ha1).mp haR).1⟩

private lemma inAR_prod127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetR x N k lam i) (markSetR x N k lam j))
    {a : ℕ} (hA : InAR x N k lam a) :
    ∃ f : Fin k → ℕ, (∀ i, f i ∈ markSetR x N k lam i) ∧ a = ∏ i, f i := by
  obtain ⟨hsq, hcard, hone⟩ := hA
  have hex : ∀ i : Fin k, ∃ y, a.primeFactors.filter (fun ℓ => ℓ ∈ markSetR x N k lam i) = {y} :=
    fun i => Finset.card_eq_one.mp (by convert hone i)
  choose f hf using hex
  have hfmem : ∀ i, f i ∈ a.primeFactors ∧ f i ∈ markSetR x N k lam i := by
    intro i
    have : f i ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ markSetR x N k lam i) := by
      rw [hf i]; exact Finset.mem_singleton_self _
    exact Finset.mem_filter.mp this
  have hinj : Function.Injective f := by
    intro i j hfij
    by_contra hne
    have hd := hdisj i j hne
    have hi := (hfmem i).2
    rw [hfij] at hi
    exact Finset.disjoint_left.mp hd hi (hfmem j).2
  have hsub : Finset.univ.image f ⊆ a.primeFactors := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact (hfmem i).1
  have hcardim : (Finset.univ.image f).card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have heq : Finset.univ.image f = a.primeFactors :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcardim, hcard])
  refine ⟨f, fun i => (hfmem i).2, ?_⟩
  rw [← Nat.prod_primeFactors_of_squarefree hsq, ← heq, Finset.prod_image]
  intro y _ z _ hyz
  exact hinj hyz

private lemma markSet_sum_inv_ge_24_127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB0 : 4 ≤ B₀) (hL20 : Real.exp 20 ≤ Real.log x)
    (hL30 : 30 ≤ Real.log x) (hk5 : Real.exp (2 * lam k) ≤ 5 * x) :
    ∀ i : Fin k, (1 : ℝ) / 24 ≤ ∑ ℓ ∈ markSet x N k lam i, (1 : ℝ) / (ℓ : ℝ) := by
  have hLpos : 0 < Real.log x := by linarith
  have hL1 : 1 < Real.log x := by linarith
  have hB0pos : 0 < B₀ := by linarith
  have hlogL : 20 ≤ Real.log (Real.log x) := by
    rw [Real.le_log_iff_exp_le hLpos]; exact hL20
  have h40 : 40 ≤ lam 1 :=
    calc (40 : ℝ) = 4 * 10 := by norm_num
      _ ≤ B₀ * Real.log (Real.log x) := by nlinarith
      _ ≤ lam 1 := hF.1
  intro i
  set T : ℝ := lam ((i : ℕ) + 1) with hTdef
  have hT1 : lam 1 ≤ T := HA.lam_one_le hF hB0pos hL1 _ (by omega) (by omega)
  have hTk : T ≤ lam k := HA.lam_mono hF hB0pos hL1 _ _ (by omega) (by omega) le_rfl
  have hge := KcThm26.MinRed.sum_inv_primes_exp_interval_ge (le_trans h40 hT1)
  refine le_trans hge (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hgt⟩
  have hp_le_exp : (p : ℝ) ≤ Real.exp (2 * T) :=
    le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI).2) (Nat.floor_le (by positivity))
  have hp5 : (p : ℝ) ≤ 5 * x :=
    le_trans hp_le_exp (le_trans (Real.exp_le_exp.mpr (by linarith)) hk5)
  refine HA.mem_markSet.mpr ⟨⟨(Finset.mem_Icc.mp hI).1, ?_⟩, hpr, hgt, hp_le_exp⟩
  have : p ≤ Nat.floor (5 * x) := Nat.le_floor hp5
  omega

/-! ## Section 2: Lemma 9.3 dyadic covering core for `markSetR` -/

private lemma prodCardR_eq_prod_biUnion127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {m : ℕ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetR x N k lam i) (markSetR x N k lam j))
    (S : Fin k → Finset ℕ) (hS : ∀ i, S i ∈ (markSetR x N k lam i).powersetCard m) :
    (∏ i, ∏ p ∈ S i, p) = ∏ p ∈ Finset.univ.biUnion S, p ∧
      (Finset.univ.biUnion S).card = k * m ∧
      ∀ p ∈ Finset.univ.biUnion S, ∃ i, p ∈ markSetR x N k lam i := by
  have hsub : ∀ i, S i ⊆ markSetR x N k lam i := fun i => (Finset.mem_powersetCard.mp (hS i)).1
  have hpd : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint S := by
    intro i _ j _ hij
    exact Finset.disjoint_of_subset_left (hsub i)
      (Finset.disjoint_of_subset_right (hsub j) (hdisj i j hij))
  refine ⟨(Finset.prod_biUnion hpd).symm, ?_, ?_⟩
  · rw [Finset.card_biUnion hpd]
    simp only [fun i => (Finset.mem_powersetCard.mp (hS i)).2, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro p hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    exact ⟨i, hsub i hi⟩

private lemma prodCardR_props127 {x : ℝ} {N : ℤ} {k m c : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetR x N k lam i) (markSetR x N k lam j))
    (hk : 1 ≤ k) (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1)) :
    isProdCardR x N k lam m c →
      Squarefree c ∧ Nat.Coprime c N.natAbs ∧ c.primeFactors.card = k * m ∧
      (∀ p : ℕ, p.Prime → p ∣ c → ∃ i, p ∈ markSetR x N k lam i) ∧
      Real.exp ((m : ℝ) * lam 1) ≤ (c : ℝ) := by
  rintro ⟨S, hS, rfl⟩
  obtain ⟨heq, hcard, hmem⟩ := prodCardR_eq_prod_biUnion127 hdisj S hS
  set U := Finset.univ.biUnion S with hU
  have hprime : ∀ p ∈ U, p.Prime := fun p hp => by
    obtain ⟨i, hi⟩ := hmem p hp; exact (mem_markSetR127.mp hi).2.1
  obtain ⟨hsq, hpf⟩ := squarefree_prod_distinct_primes U id hprime (Set.injOn_id _)
  simp only [id, Finset.image_id] at hsq hpf
  rw [heq]
  refine ⟨hsq, ?_, ?_, ?_, ?_⟩
  · refine Nat.Coprime.prod_left fun p hp => ?_
    obtain ⟨i, hi⟩ := hmem p hp
    have h := mem_markSetR127.mp hi
    exact h.2.1.coprime_iff_not_dvd.mpr h.2.2.2.2
  · rw [hpf, hcard]
  · intro p hp hpd
    have hne : (∏ p ∈ U, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hprime q hq).ne_zero
    have : p ∈ (∏ p ∈ U, p).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hne⟩
    rw [hpf] at this
    exact hmem p this
  · have hlow : ∀ p ∈ U, Real.exp (lam 1) ≤ (p : ℝ) := by
      intro p hp
      obtain ⟨i, hi⟩ := hmem p hp
      have h := mem_markSetR127.mp hi
      exact le_trans (Real.exp_le_exp.mpr (hle i)) h.2.2.1.le
    rw [Nat.cast_prod]
    calc Real.exp ((m : ℝ) * lam 1) ≤ Real.exp (((k * m : ℕ) : ℝ) * lam 1) := by
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_right _ hlam.le
          exact_mod_cast Nat.le_mul_of_pos_left m hk
      _ = ∏ _p ∈ U, Real.exp (lam 1) := by
          rw [Finset.prod_const, hcard, ← Real.exp_nat_mul]
      _ ≤ ∏ p ∈ U, (p : ℝ) := prod_le_prod_nonneg (fun _ _ => (Real.exp_pos _).le) hlow

private lemma prodCardR_le_of_AYR127 {x : ℝ} {N : ℤ} {k m d Y : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetR x N k lam i) (markSetR x N k lam j))
    (hA : (AYR x N k lam Y).Nonempty)
    (hd : isProdCardR x N k lam m d) :
    d ≤ (4 * Y) ^ (2 * m) := by
  obtain ⟨a₀, ha₀⟩ := hA
  unfold AYR at ha₀
  obtain ⟨ha₀I, ha₀A⟩ := Finset.mem_filter.mp ha₀
  obtain ⟨f, hf, ha₀eq⟩ := inAR_prod127 hdisj ha₀A
  obtain ⟨S, hS, rfl⟩ := hd
  have hstep : ∀ i, ∏ p ∈ S i, p ≤ (f i ^ 2) ^ m := by
    intro i
    have hcard := (Finset.mem_powersetCard.mp (hS i)).2
    rw [← hcard]
    refine Finset.prod_le_pow_card _ _ _ fun p hp => ?_
    have hpi := mem_markSetR127.mp ((Finset.mem_powersetCard.mp (hS i)).1 hp)
    have hfi := mem_markSetR127.mp (hf i)
    have h1 : (p : ℝ) < ((f i ^ 2 : ℕ) : ℝ) := by
      calc (p : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) := hpi.2.2.2.1
        _ = Real.exp (lam ((i : ℕ) + 1)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ < ((f i : ℕ) : ℝ) ^ 2 :=
            pow_lt_pow_left₀ hfi.2.2.1 (Real.exp_pos _).le (by norm_num)
        _ = ((f i ^ 2 : ℕ) : ℝ) := by push_cast; ring
    exact_mod_cast h1.le
  calc ∏ i, ∏ p ∈ S i, p ≤ ∏ i, (f i ^ 2) ^ m := Finset.prod_le_prod fun i _ => hstep i
    _ = a₀ ^ (2 * m) := by
          rw [ha₀eq, ← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ => by rw [pow_mul]
    _ ≤ (4 * Y) ^ (2 * m) := Nat.pow_le_pow_left (Finset.mem_Icc.mp ha₀I).2 _

private lemma activeProdR_mul_prodCardR127 {x : ℝ} {N : ℤ} {k J b d : ℕ} {lam : ℕ → ℝ} :
    (∃ f : Fin k → ℕ, (∀ i, f i ∈ markSetR x N k lam i) ∧ b = ∏ i, f i) →
      isProdCardR x N k lam J d → Nat.Coprime b d →
      isProdCardR x N k lam (J + 1) (b * d) := by
  intro ⟨f, hf, hb_eq⟩ ⟨S, hS, hd_eq⟩ hcop
  have hfp : ∀ i, (f i).Prime := fun i => (mem_markSetR127.mp (hf i)).2.1
  have hnot : ∀ i, f i ∉ S i := by
    intro i hmem
    have h1 : f i ∣ b := by rw [hb_eq]; exact Finset.dvd_prod_of_mem f (Finset.mem_univ i)
    have h2 : f i ∣ d := by
      rw [hd_eq]
      exact dvd_trans (Finset.dvd_prod_of_mem id hmem)
        (Finset.dvd_prod_of_mem (fun i => ∏ p ∈ S i, p) (Finset.mem_univ i))
    exact (hfp i).not_dvd_one (hcop ▸ Nat.dvd_gcd h1 h2)
  refine ⟨fun i => insert (f i) (S i), fun i => ?_, ?_⟩
  · rcases Finset.mem_powersetCard.mp (hS i) with ⟨hSP, hScard⟩
    refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset (hf i) hSP, ?_⟩
    rw [Finset.card_insert_of_notMem (hnot i), hScard]
  · rw [hb_eq, hd_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_insert (hnot i)]

private lemma prodCardR_div_activeProdR127 {x : ℝ} {N : ℤ} {k J c b : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetR x N k lam i) (markSetR x N k lam j))
    (hk : 1 ≤ k) (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1)) :
    isProdCardR x N k lam (J + 1) c →
      (∃ f : Fin k → ℕ, (∀ i, f i ∈ markSetR x N k lam i) ∧ b = ∏ i, f i) → b ∣ c →
      isProdCardR x N k lam J (c / b) ∧ Nat.Coprime b (c / b) := by
  intro hc ⟨f, hf, hb_eq⟩ hbc
  obtain ⟨hsq_c, _, _, _, _⟩ := prodCardR_props127 hdisj hk hlam hle hc
  rcases hc with ⟨S, hS, hc_eq⟩
  have hcop : Nat.Coprime b (c / b) := by
    have hmul : b * (c / b) = c := Nat.mul_div_cancel' hbc
    rw [← hmul] at hsq_c
    exact (Nat.squarefree_mul_iff.mp hsq_c).1
  have hfj_mem : ∀ i, f i ∈ S i := by
    intro i
    have hfp : (f i).Prime := (mem_markSetR127.mp (hf i)).2.1
    have hdc : f i ∣ c :=
      dvd_trans (by rw [hb_eq]; exact Finset.dvd_prod_of_mem f (Finset.mem_univ i)) hbc
    rw [hc_eq] at hdc
    rcases prime_dvd_finset_prod hfp hdc with ⟨i', _, hdvd'⟩
    rcases prime_dvd_finset_prod hfp hdvd' with ⟨p, hpS, hp_dvd⟩
    have hpP := (Finset.mem_powersetCard.mp (hS i')).1 hpS
    have hp_pr := (mem_markSetR127.mp hpP).2.1
    have hp_eq : f i = p := (Nat.prime_dvd_prime_iff_eq hfp hp_pr).mp hp_dvd
    have hi_eq : i = i' := by
      by_contra hne
      have hfi' : f i ∈ markSetR x N k lam i' := by rw [hp_eq]; exact hpP
      exact Finset.disjoint_left.mp (hdisj i i' hne) (hf i) hfi'
    subst hi_eq; rw [hp_eq]; exact hpS
  have hprod_eq : b * (∏ i, ∏ p ∈ (S i).erase (f i), p) = c := by
    rw [hb_eq, hc_eq, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => Finset.mul_prod_erase (S i) id (hfj_mem i)
  have hb_pos : 0 < b := by
    rw [hb_eq]; exact Finset.prod_pos fun i _ => (mem_markSetR127.mp (hf i)).2.1.pos
  have hdiv_eq : c / b = ∏ i, ∏ p ∈ (S i).erase (f i), p := by
    rw [← hprod_eq, Nat.mul_div_cancel_left _ hb_pos]
  refine ⟨⟨fun i => (S i).erase (f i), fun i => ?_, hdiv_eq⟩, hcop⟩
  rcases Finset.mem_powersetCard.mp (hS i) with ⟨hSP, hScard⟩
  refine Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hSP, ?_⟩
  rw [Finset.card_erase_of_mem (hfj_mem i), hScard]; omega

private lemma primeList_union_bound127 {x : ℝ} {N : ℤ} {Hb k J Y M_bad : ℕ} {lam : ℕ → ℝ}
    (hH : 4 ≤ Hb) (hHx : (Hb : ℝ) ≤ x) (hk : 1 ≤ k) (hJ : 1 ≤ J) (hM_pos : 1 ≤ M_bad)
    (hM_le : M_bad ≤ 16 * Hb ^ 4)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetR x N k lam i) (markSetR x N k lam j))
    (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1))
    (hVj_lo : ∀ i : Fin k, (1 : ℝ) / 30 ≤ ∑ p ∈ markSetR x N k lam i, (1 : ℝ) / (p : ℝ))
    (hAY_ne : (AYR x N k lam Y).Nonempty) :
    let L := Real.log x
    let V := VmassR x N k lam
    let D_J := (Finset.Icc 1 ((4 * Y) ^ (2 * J))).filter (isProdCardR x N k lam J)
    let W : ℝ := ∑ d ∈ D_J.filter (fun d => Nat.Coprime d M_bad),
      ((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J)
    0 ≤ 1 - W ∧
      1 - W ≤ 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) := by
  intro L V D_J W
  let P := markSetR x N k lam
  let V_j : Fin k → ℝ := fun i => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
  have hVj_pos : ∀ i, 0 < V_j i := fun i => lt_of_lt_of_le (by norm_num) (hVj_lo i)
  let P'_j : Fin k → Finset ℕ := fun i => (P i).filter (fun p => ¬ p ∣ M_bad)
  let w_j : Fin k → ℝ := fun i =>
    ((Nat.factorial J : ℝ) / (V_j i) ^ J) *
      ∑ S ∈ (P'_j i).powersetCard J, ∏ p ∈ S, (1 : ℝ) / (p : ℝ)
  have hsubP : ∀ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P'_j i).powersetCard J) →
      ∀ i, S i ∈ (P i).powersetCard J := by
    intro S hS i
    have h1 := Finset.mem_powersetCard.mp (hS i)
    exact Finset.mem_powersetCard.mpr ⟨h1.1.trans (Finset.filter_subset _ _), h1.2⟩
  have hpf : ∀ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard J) →
      (∏ i, ∏ p ∈ S i, p).primeFactors = Finset.univ.biUnion S := by
    intro S hS
    obtain ⟨heq, _, hmem⟩ := prodCardR_eq_prod_biUnion127 hdisj S hS
    have hpr : ∀ p ∈ Finset.univ.biUnion S, p.Prime := fun p hp => by
      obtain ⟨i, hi⟩ := hmem p hp
      exact (mem_markSetR127.mp hi).2.1
    obtain ⟨_, h⟩ := squarefree_prod_distinct_primes (Finset.univ.biUnion S) id hpr
      (Set.injOn_id _)
    simp only [id, Finset.image_id] at h
    rw [heq]; exact h
  have hsub : ∀ Sa Sb : Fin k → Finset ℕ, (∀ i, Sa i ∈ (P i).powersetCard J) →
      (∀ i, Sb i ∈ (P i).powersetCard J) →
      Finset.univ.biUnion Sa = Finset.univ.biUnion Sb → ∀ i, Sa i ⊆ Sb i := by
    intro Sa Sb ha hb hU i p hp
    have hmem : p ∈ Finset.univ.biUnion Sb := by
      rw [← hU]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩
    obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hmem
    by_cases hij : i = j
    · subst hij; exact hpj
    · exact absurd ((Finset.mem_powersetCard.mp (hb j)).1 hpj)
        (Finset.disjoint_left.mp (hdisj i j hij) ((Finset.mem_powersetCard.mp (ha i)).1 hp))
  have hW_eq_prod : W = ∏ i, w_j i := by
    have hprod_sum :
        ∏ i, w_j i =
          ∑ S ∈ Fintype.piFinset (fun i => (P'_j i).powersetCard J),
            ∏ i, (((Nat.factorial J : ℝ) / (V_j i) ^ J) * ∏ p ∈ S i, (1 : ℝ) / (p : ℝ)) := by
      calc ∏ i, w_j i
          = ∏ i, ∑ T ∈ (P'_j i).powersetCard J,
              (((Nat.factorial J : ℝ) / (V_j i) ^ J) * ∏ p ∈ T, (1 : ℝ) / (p : ℝ)) :=
            Finset.prod_congr rfl fun i _ => by dsimp only [w_j]; rw [Finset.mul_sum]
        _ = _ := Finset.prod_univ_sum _ _
    rw [hprod_sum]
    dsimp only [W]
    symm
    refine Finset.sum_nbij (fun S => ∏ i, ∏ p ∈ S i, p) ?_ ?_ ?_ ?_
    · intro S hS
      have hS_mem : ∀ i, S i ∈ (P'_j i).powersetCard J := Fintype.mem_piFinset.mp hS
      have hisP : isProdCardR x N k lam J (∏ i, ∏ p ∈ S i, p) := ⟨S, hsubP S hS_mem, rfl⟩
      have hge := (prodCardR_props127 hdisj hk hlam hle hisP).2.2.2.2
      have hle' := prodCardR_le_of_AYR127 hdisj hAY_ne hisP
      have hd_pos : 1 ≤ ∏ i, ∏ p ∈ S i, p := by
        have : (1 : ℝ) ≤ ((∏ i, ∏ p ∈ S i, p : ℕ) : ℝ) :=
          le_trans (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg J) hlam.le)) hge
        exact_mod_cast this
      have hcop : Nat.Coprime (∏ i, ∏ p ∈ S i, p) M_bad := by
        refine Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_left fun p hp => ?_
        have hp' := Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS_mem i)).1 hp)
        exact (mem_markSetR127.mp hp'.1).2.1.coprime_iff_not_dvd.mpr hp'.2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hle'⟩, hisP⟩, hcop⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      have h1 := hsubP S₁ (Fintype.mem_piFinset.mp hS₁)
      have h2 := hsubP S₂ (Fintype.mem_piFinset.mp hS₂)
      have hEq' : (∏ i, ∏ p ∈ S₁ i, p) = ∏ i, ∏ p ∈ S₂ i, p := hEq
      have hU : Finset.univ.biUnion S₁ = Finset.univ.biUnion S₂ := by
        rw [← hpf S₁ h1, ← hpf S₂ h2, hEq']
      funext i
      exact Finset.Subset.antisymm (hsub S₁ S₂ h1 h2 hU i) (hsub S₂ S₁ h2 h1 hU.symm i)
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdD, hcop⟩
      rcases (Finset.mem_filter.mp hdD).2 with ⟨S, hS, hd_eq⟩
      refine ⟨S, Fintype.mem_piFinset.mpr fun i => ?_, hd_eq.symm⟩
      rcases Finset.mem_powersetCard.mp (hS i) with ⟨hSP, hScard⟩
      refine Finset.mem_powersetCard.mpr ⟨fun p hp => Finset.mem_filter.mpr ⟨hSP hp, ?_⟩, hScard⟩
      intro hpM
      have hp_pr := (mem_markSetR127.mp (hSP hp)).2.1
      have hp_dvd_d : p ∣ d := by
        rw [hd_eq]
        exact dvd_trans (Finset.dvd_prod_of_mem _ hp) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      exact hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_dvd_d hpM)
    · intro S _
      rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      have hVprod : ∏ i, (V_j i) ^ J = V ^ J := by rw [Finset.prod_pow]; rfl
      have hPprod : (∏ i, ∏ p ∈ S i, (1 : ℝ) / (p : ℝ)) =
          1 / ((∏ i, ∏ p ∈ S i, p : ℕ) : ℝ) := by
        simp_rw [one_div, Finset.prod_inv_distrib, Nat.cast_prod]
      rw [hVprod, hPprod]; ring
  have hM_pf : (M_bad.primeFactors.card : ℝ) ≤ 8 * L + 6 := by
    have h1 := primeFactors_card_le_two_log hM_pos
    have h2 : Real.log (M_bad : ℝ) ≤ Real.log (16 * (Hb : ℝ) ^ 4) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hM_le)
    have hHb0 : (0 : ℝ) < (Hb : ℝ) := by exact_mod_cast (by omega : 0 < Hb)
    have h3' : Real.log (16 * (Hb : ℝ) ^ 4) = Real.log 16 + 4 * Real.log (Hb : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    have hlogH : Real.log (Hb : ℝ) ≤ L := Real.log_le_log hHb0 hHx
    have h3 : Real.log (16 * (Hb : ℝ) ^ 4) ≤ Real.log 16 + 4 * L := by linarith
    have h16 : Real.log 16 ≤ 3 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      push_cast; linarith [Real.log_two_lt_d9]
    linarith only [h1, h2, h3, h16]
  have hw_bounds : ∀ i, 0 ≤ w_j i ∧ w_j i ≤ 1 ∧
      1 - w_j i ≤ 30 * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) := by
    intro i
    have hVj_p := hVj_pos i
    have hM_f : ∀ p ∈ P i, 0 ≤ (1 : ℝ) / (p : ℝ) ∧ (1 : ℝ) / (p : ℝ) ≤ Real.exp (-(lam 1)) := by
      intro p hp
      have hp_in := mem_markSetR127.mp hp
      have hgt : Real.exp (lam 1) < (p : ℝ) :=
        lt_of_le_of_lt (Real.exp_le_exp.mpr (hle i)) hp_in.2.2.1
      refine ⟨by positivity, ?_⟩
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) hgt.le
    obtain ⟨hS0, hS1, hS2⟩ := powersetCard_sum_prod_bounds J
      (Finset.filter_subset (fun p : ℕ => ¬ p ∣ M_bad) (P i))
      (fun p => (1 : ℝ) / (p : ℝ)) (Real.exp_pos _).le hM_f
    set V'_j : ℝ := ∑ p ∈ P'_j i, (1 : ℝ) / (p : ℝ)
    set S_J : ℝ := (Nat.factorial J : ℝ) *
      ∑ T ∈ (P'_j i).powersetCard J, ∏ p ∈ T, (1 : ℝ) / (p : ℝ)
    have hw_eq : w_j i = S_J / (V_j i) ^ J := by dsimp only [w_j, S_J]; ring
    have hV'_le : V'_j ≤ V_j i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    have hV_sub_V' : V_j i - V'_j ≤ (8 * L + 6) * Real.exp (-(lam 1)) := by
      have hsdiff : ∑ p ∈ P i \ P'_j i, (1 : ℝ) / (p : ℝ) + V'_j = V_j i :=
        Finset.sum_sdiff (Finset.filter_subset _ _)
      have hsub_pf : P i \ P'_j i ⊆ M_bad.primeFactors := by
        intro p hp
        rcases Finset.mem_sdiff.mp hp with ⟨hpP, hpnot⟩
        have hp_pr := (mem_markSetR127.mp hpP).2.1
        have hpdvd : p ∣ M_bad := by
          by_contra hnd; exact hpnot (Finset.mem_filter.mpr ⟨hpP, hnd⟩)
        exact Nat.mem_primeFactors.mpr ⟨hp_pr, hpdvd, by omega⟩
      have hsum_le : ∑ p ∈ P i \ P'_j i, (1 : ℝ) / (p : ℝ) ≤
          (8 * L + 6) * Real.exp (-(lam 1)) := by
        calc ∑ p ∈ P i \ P'_j i, (1 : ℝ) / (p : ℝ)
            ≤ ∑ _p ∈ P i \ P'_j i, Real.exp (-(lam 1)) :=
              Finset.sum_le_sum fun p hp => (hM_f p (Finset.mem_sdiff.mp hp).1).2
          _ = ((P i \ P'_j i).card : ℝ) * Real.exp (-(lam 1)) := by simp
          _ ≤ (M_bad.primeFactors.card : ℝ) * Real.exp (-(lam 1)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_pf)
                (Real.exp_pos _).le
          _ ≤ (8 * L + 6) * Real.exp (-(lam 1)) :=
              mul_le_mul_of_nonneg_right hM_pf (Real.exp_pos _).le
      linarith only [hsdiff, hsum_le]
    have hw_nn : 0 ≤ w_j i := by rw [hw_eq]; exact div_nonneg hS0 (pow_nonneg hVj_p.le J)
    have hw_le1 : w_j i ≤ 1 := by
      rw [hw_eq, div_le_one (pow_pos hVj_p J)]
      exact hS1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hV'_le J)
    have hw_sub : 1 - w_j i ≤
        30 * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) := by
      have hpow_split : (V_j i) ^ J = (V_j i) * (V_j i) ^ (J - 1) := by
        have hJeq : J = (J - 1) + 1 := by omega
        conv_lhs => rw [hJeq, pow_succ']
      have hdiv_eq : 1 - w_j i = ((V_j i) ^ J - S_J) / (V_j i) ^ J := by
        rw [hw_eq]; field_simp [(pow_pos hVj_p J).ne']
      have hnum_le : (V_j i) ^ J - S_J ≤
          (((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1))) * (V_j i) ^ (J - 1) := by
        have hstep : (J : ℝ) ^ 2 * Real.exp (-(lam 1)) + (J : ℝ) * (V_j i - V'_j) ≤
            ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) := by
          have h1 := mul_le_mul_of_nonneg_left hV_sub_V' (Nat.cast_nonneg J)
          linarith only [h1]
        exact hS2.trans (mul_le_mul_of_nonneg_right hstep (pow_nonneg hVj_p.le _))
      rw [hdiv_eq]
      have hinv_le : (1 : ℝ) / V_j i ≤ 30 := by
        rw [div_le_iff₀ hVj_p]; linarith [hVj_lo i]
      calc ((V_j i) ^ J - S_J) / (V_j i) ^ J
          = ((V_j i) ^ J - S_J) / (V_j i * (V_j i) ^ (J - 1)) := by rw [hpow_split]
        _ ≤ ((((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1))) * (V_j i) ^ (J - 1)) /
              (V_j i * (V_j i) ^ (J - 1)) :=
            div_le_div_of_nonneg_right hnum_le (mul_nonneg hVj_p.le (pow_nonneg hVj_p.le _))
        _ = (((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1))) * (1 / V_j i) := by
            field_simp [hVj_p.ne', (pow_pos hVj_p (J - 1)).ne']
        _ ≤ (((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1))) * 30 :=
            mul_le_mul_of_nonneg_left hinv_le (mul_nonneg (by
              have hL0 : 0 ≤ L := Real.log_nonneg (by
                have : (4 : ℝ) ≤ (Hb : ℝ) := by exact_mod_cast hH
                linarith)
              positivity) (Real.exp_pos _).le)
        _ = 30 * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) := by ring
    exact ⟨hw_nn, hw_le1, hw_sub⟩
  rw [hW_eq_prod]
  refine ⟨?_, ?_⟩
  · have hprod_le1 : ∏ i, w_j i ≤ 1 := by
      calc ∏ i, w_j i ≤ ∏ _i : Fin k, (1 : ℝ) :=
            prod_le_prod_nonneg (fun i _ => (hw_bounds i).1) (fun i _ => (hw_bounds i).2.1)
        _ = 1 := by simp
    linarith only [hprod_le1]
  · calc 1 - ∏ i, w_j i
        ≤ ∑ i, (1 - w_j i) :=
          one_sub_prod_le_sum Finset.univ w_j fun i _ => ⟨(hw_bounds i).1, (hw_bounds i).2.1⟩
      _ ≤ ∑ _i : Fin k, (30 * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1))) :=
          Finset.sum_le_sum fun i _ => (hw_bounds i).2.2
      _ = 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ### Split single-scale bijection helpers -/

private def bijIsPrim127 (a b m r n s : ℕ) : Prop :=
  Nat.Coprime a b ∧ Nat.Coprime b s ∧ Nat.Coprime a n ∧ Nat.Coprime m s ∧ Nat.Coprime r n

private def bijState127 (x : ℝ) (N : ℤ) (k J M N₀ Y D : ℕ) (lam : ℕ → ℝ) :
    Finset ((ℕ × ℕ) × ℕ) :=
  boxD D Y M N₀ ×ˢ (Finset.Icc 1 (8 * D * Y)).filter (isProdCardR x N k lam (J + 1))

private def bijCod127 (x ζ : ℝ) (N : ℤ) (k J M N₀ M₁ M₂ N₁ N₂ Y D : ℕ) (lam : ℕ → ℝ) :
    Finset (ℕ × (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ))) :=
  let State := bijState127 x N k J M N₀ Y D lam
  let A_Y := AYR x N k lam Y
  let I_M := (Finset.Ioc M₁ M₂).filter
    (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs)
  let I_N := Finset.Ioc N₁ N₂
  let S_fiber := stateSetR x N k lam J D Y M N₀
  (Finset.range N.natAbs ×ˢ (State ×ˢ State)).filter (fun y =>
    let g := y.1; let u := y.2.1; let u' := y.2.2
    let d := Nat.gcd u.2 u'.2
    let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
    u ∈ S_fiber g ∧ u' ∈ S_fiber g ∧
    (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N ∧ (u'.1.1 / u'.2) ∈ I_M ∧ u'.1.2 ∈ I_N ∧
    (u.2 / d) ∈ A_Y ∧ (u'.2 / d) ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv)

private def bijDom127 (x ζ : ℝ) (N : ℤ) (k J M₁ M₂ N₁ N₂ Y D : ℕ) (lam : ℕ → ℝ) :
    Finset (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) :=
  let A_Y := AYR x N k lam Y
  let I_M := (Finset.Ioc M₁ M₂).filter
    (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs)
  let I_N := Finset.Ioc N₁ N₂
  let D_J_D := (Finset.Icc D (2 * D - 1)).filter (isProdCardR x N k lam J)
  (((A_Y ×ˢ A_Y) ×ˢ (I_M ×ˢ I_M)) ×ˢ ((I_N ×ˢ I_N) ×ˢ D_J_D)).filter (fun z =>
    let a := z.1.1.1; let b := z.1.1.2; let m := z.1.2.1; let r := z.1.2.2
    let n := z.2.1.1; let s := z.2.1.2; let d := z.2.2
    bijIsPrim127 a b m r n s ∧ Nat.Coprime d (a * b * n * s) ∧
    N ∣ (b : ℤ) * m * n - (a : ℤ) * r * s)

private def bijFwd127 (N : ℤ) (z : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) :
    ℕ × (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) :=
  let a := z.1.1.1; let b := z.1.1.2; let m := z.1.2.1; let r := z.1.2.2
  let n := z.2.1.1; let s := z.2.1.2; let d := z.2.2
  let c := b * d; let c' := a * d
  let v := (c * m, s); let v' := (c' * r, n)
  let g := ((s : ZMod N.natAbs) * ((v.1 : ZMod N.natAbs)⁻¹)).val
  (g, ((v, c), (v', c')))

private def bijInv127 (y : ℕ × (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ))) :
    ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) :=
  let u := y.2.1; let u' := y.2.2
  let d := Nat.gcd u.2 u'.2
  let b := u.2 / d; let a := u'.2 / d
  let m := u.1.1 / u.2; let r := u'.1.1 / u'.2
  let s := u.1.2; let n := u'.1.2
  (((a, b), (m, r)), ((n, s), d))

private lemma bij_state_sub127 {x : ℝ} {N : ℤ} {k J M N₀ Y D g : ℕ} {lam : ℕ → ℝ} :
    stateSetR x N k lam J D Y M N₀ g ⊆ bijState127 x N k J M N₀ Y D lam := by
  intro u hu
  rcases Finset.mem_biUnion.mp hu with ⟨v, hv, hu_img⟩
  rcases Finset.mem_image.mp hu_img with ⟨c, hc, rfl⟩
  rcases Finset.mem_filter.mp hc with ⟨hc_dvd, hc_le, hc_pc⟩
  have hc_pos : 1 ≤ c :=
    Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hc_dvd).1
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hc_dvd).2)
  exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hv).1,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc_pos, hc_le⟩, hc_pc⟩⟩

private lemma bij_lhs127 {x ζ A₀ : ℝ} {N : ℤ} {k J M N₀ M₁ M₂ N₁ N₂ Y D : ℕ} {lam : ℕ → ℝ}
    {η ψ : ℝ → ℝ} (hw α β : ℕ → ℂ) :
    ((VmassR x N k lam ^ 2 / (D : ℝ) : ℝ) : ℂ) *
      (∑ g ∈ Finset.range N.natAbs, (kappaJR x N k lam J : ℂ) *
        ∑ u ∈ stateSetR x N k lam J D Y M N₀ g, ∑ u' ∈ stateSetR x N k lam J D Y M N₀ g,
          star (fDR x N ζ M₁ M₂ N₁ N₂ (fun m => star (α m)) β u) *
            KTR x N k lam η ψ A₀ hw J D Y u u' *
            fDR x N ζ M₁ M₂ N₁ N₂ (fun m => star (α m)) β u') =
      ∑ y ∈ bijCod127 x ζ N k J M N₀ M₁ M₂ N₁ N₂ Y D lam,
        ((VmassR x N k lam ^ 2 / (D : ℝ) : ℝ) : ℂ) * (kappaJR x N k lam J : ℂ) *
          star (fDR x N ζ M₁ M₂ N₁ N₂ (fun m => star (α m)) β y.2.1) *
          KTR x N k lam η ψ A₀ hw J D Y y.2.1 y.2.2 *
          fDR x N ζ M₁ M₂ N₁ N₂ (fun m => star (α m)) β y.2.2 := by
  set V := VmassR x N k lam
  set κ_J := kappaJR x N k lam J
  set A_Y := AYR x N k lam Y
  set I_M := (Finset.Ioc M₁ M₂).filter
    (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs)
  set I_N := Finset.Ioc N₁ N₂
  set State := bijState127 x N k J M N₀ Y D lam
  set S_fiber := stateSetR x N k lam J D Y M N₀
  set K_T := KTR x N k lam η ψ A₀ hw J D Y
  set f_D := fDR x N ζ M₁ M₂ N₁ N₂ (fun m => star (α m)) β
  dsimp only [bijCod127]
  rw [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_product, ← mul_assoc]
  have h1 : ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g,
      ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) * (star (f_D u) * K_T u u' * f_D u') =
      ∑ u ∈ State, ∑ u' ∈ State,
        if u ∈ S_fiber g ∧ u' ∈ S_fiber g ∧
            (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N ∧ (u'.1.1 / u'.2) ∈ I_M ∧ u'.1.2 ∈ I_N ∧
            (u.2 / Nat.gcd u.2 u'.2) ∈ A_Y ∧ (u'.2 / Nat.gcd u.2 u'.2) ∈ A_Y ∧
            D ≤ Nat.gcd u.2 u'.2 ∧ Nat.gcd u.2 u'.2 < 2 * D ∧
            ((Nat.gcd u.2 u'.2 : ℤ) ∣ (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ))
        then ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) * star (f_D u) * K_T u u' * f_D u' else 0 := by
    have hsub : S_fiber g ⊆ State := bij_state_sub127
    have hsub1 : ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g,
        ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) * (star (f_D u) * K_T u u' * f_D u') =
        ∑ u ∈ State, ∑ u' ∈ State,
          if u ∈ S_fiber g ∧ u' ∈ S_fiber g then
            ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) * star (f_D u) * K_T u u' * f_D u' else 0 := by
      rw [← Finset.sum_subset hsub (fun u _ hu => by
        refine Finset.sum_eq_zero fun u' _ => ?_; simp only [eq_false hu, false_and, ↓reduceIte])]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← Finset.sum_subset hsub (fun u' _ hu' => by simp only [eq_false hu', and_false, ↓reduceIte])]
      refine Finset.sum_congr rfl fun u' hu' => by simp only [eq_true hu, eq_true hu', and_self, ↓reduceIte]; ring
    rw [hsub1]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
    split_ifs with h1 h2 h3
    · rfl
    · have hzero : star (f_D u) * K_T u u' * f_D u' = 0 := by
        by_cases hfu : (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N
        · by_cases hfu' : (u'.1.1 / u'.2) ∈ I_M ∧ u'.1.2 ∈ I_N
          · have hKT0 : K_T u u' = 0 := by
              dsimp only [K_T, KTR]; split_ifs with hKT
              · exfalso; exact h2 ⟨h1.1, h1.2, hfu.1, hfu.2, hfu'.1, hfu'.2, hKT⟩
              · rfl
            rw [hKT0, mul_zero, zero_mul]
          · have hf0 : f_D u' = 0 := by
              dsimp only [f_D, fDR]; dsimp only [I_M, I_N] at hfu'; simp only [hfu', ↓reduceIte]
            rw [hf0, mul_zero]
        · have hf0 : f_D u = 0 := by
            dsimp only [f_D, fDR]; dsimp only [I_M, I_N] at hfu; simp only [hfu, ↓reduceIte]
          rw [hf0, star_zero, zero_mul, zero_mul]
      calc ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) * star (f_D u) * K_T u u' * f_D u'
          = ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) * (star (f_D u) * K_T u u' * f_D u') := by ring
        _ = 0 := by rw [hzero, mul_zero]
    · exfalso; exact h1 ⟨h3.1, h3.2.1⟩
    · rfl
  calc ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) *
          ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g, star (f_D u) * K_T u u' * f_D u'
      = ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g,
          ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) * (star (f_D u) * K_T u u' * f_D u') := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    _ = _ := h1

private lemma bij_rhs127 {x ζ A₀ : ℝ} {N : ℤ} {k J M₁ M₂ N₁ N₂ Y D : ℕ} {lam : ℕ → ℝ}
    {η ψ : ℝ → ℝ} (hw α β : ℕ → ℂ) :
    let V := VmassR x N k lam
    let A_Y := AYR x N k lam Y
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs)
    let I_N := Finset.Ioc N₁ N₂
    let D_J_D := (Finset.Icc D (2 * D - 1)).filter (isProdCardR x N k lam J)
    (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
      if bijIsPrim127 a b m r n s then
        ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
          hw a * star (hw b) * α m * star (α r) * β n * star (β s) *
          Hmin x N ψ A₀ Y ((b : ℤ) * m * n - (a : ℤ) * r * s) a b *
          ∑ d ∈ D_J_D.filter (fun d => Nat.Coprime d (a * b * n * s)),
            ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)
      else 0) =
    ∑ z ∈ bijDom127 x ζ N k J M₁ M₂ N₁ N₂ Y D lam,
      ((η ((z.1.1.1 : ℝ) / (Y : ℝ)) * η ((z.1.1.2 : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
        hw z.1.1.1 * star (hw z.1.1.2) * α z.1.2.1 * star (α z.1.2.2) * β z.2.1.1 * star (β z.2.1.2) *
        Hmin x N ψ A₀ Y ((z.1.1.2 : ℤ) * z.1.2.1 * z.2.1.1 - (z.1.1.1 : ℤ) * z.1.2.2 * z.2.1.2)
          z.1.1.1 z.1.1.2 *
        ((((Nat.factorial J : ℝ) ^ k) / ((z.2.2 : ℝ) * V ^ J) : ℝ) : ℂ) := by
  intro V A_Y I_M I_N D_J_D
  symm
  dsimp only [bijDom127]
  rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_product, Finset.sum_product]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases hpr : bijIsPrim127 a b m r n s
  · simp only [hpr, true_and, ↓reduceIte]
    conv_rhs => rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hcd : Nat.Coprime d (a * b * n * s)
    · simp only [eq_true hcd, true_and, ↓reduceIte]
      by_cases hHd : N ∣ (b : ℤ) * m * n - (a : ℤ) * r * s
      · simp only [hHd, ↓reduceIte]
      · simp only [hHd, ↓reduceIte]
        have hH0 : Hmin x N ψ A₀ Y ((b : ℤ) * m * n - (a : ℤ) * r * s) a b = 0 := by
          unfold Hmin; simp only [hHd, ↓reduceIte]
        rw [hH0, mul_zero, zero_mul]
    · simp only [eq_false hcd, false_and, ↓reduceIte]
  · simp only [hpr, false_and, ↓reduceIte, Finset.sum_const_zero]

private lemma bij_fwd_mem127 {x ζ : ℝ} {N : ℤ} {k J M N₀ M₁ M₂ N₁ N₂ Y D : ℕ} {lam : ℕ → ℝ}
    (hN : N ≠ 0) (hk : 1 ≤ k) (hD : 1 ≤ D)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetR x N k lam i) (markSetR x N k lam j))
    (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1))
    (hM1 : M ≤ M₁) (hM2 : M₂ ≤ 2 * M) (hN01 : N₀ ≤ N₁) (hN2 : N₂ ≤ 2 * N₀) (hY1 : 1 ≤ Y)
    {z : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)}
    (hz' : z ∈ bijDom127 x ζ N k J M₁ M₂ N₁ N₂ Y D lam) :
    bijFwd127 N z ∈ bijCod127 x ζ N k J M N₀ M₁ M₂ N₁ N₂ Y D lam := by
  have : NeZero N.natAbs := ⟨Int.natAbs_ne_zero.mpr hN⟩
  have hAY_prod : ∀ a ∈ AYR x N k lam Y, ∃ f : Fin k → ℕ, (∀ i, f i ∈ markSetR x N k lam i) ∧ a = ∏ i, f i :=
    fun a ha => inAR_prod127 hdisj (Finset.mem_filter.mp ha).2
  have hAY_copH : ∀ a ∈ AYR x N k lam Y, Nat.Coprime a N.natAbs := by
    intro a ha
    obtain ⟨f, hf, rfl⟩ := hAY_prod a ha
    exact Nat.Coprime.prod_left fun i _ =>
      (mem_markSetR127.mp (hf i)).2.1.coprime_iff_not_dvd.mpr (mem_markSetR127.mp (hf i)).2.2.2.2
  dsimp only [bijDom127] at hz'
  rcases Finset.mem_filter.mp hz' with ⟨hzP, hpr, hcop_d, hHdvd⟩
  rcases Finset.mem_product.mp hzP with ⟨hz1, hz2⟩
  rcases Finset.mem_product.mp hz1 with ⟨hab, hmr⟩
  rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
  rcases Finset.mem_product.mp hmr with ⟨hm, hr⟩
  rcases Finset.mem_product.mp hz2 with ⟨hns, hdD⟩
  rcases Finset.mem_product.mp hns with ⟨hn, hs⟩
  rcases Finset.mem_filter.mp hdD with ⟨hdI, hd_pc⟩
  set a := z.1.1.1; set b := z.1.1.2; set m := z.1.2.1; set r := z.1.2.2
  set n := z.2.1.1; set s := z.2.1.2; set d := z.2.2
  set c := b * d; set c' := a * d
  set v : ℕ × ℕ := (c * m, s); set v' : ℕ × ℕ := (c' * r, n)
  set g : ℕ := ((s : ZMod N.natAbs) * ((v.1 : ZMod N.natAbs)⁻¹)).val
  have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
  have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
  have hmI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
  have hrI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1
  have hnI := Finset.mem_Ioc.mp hn
  have hsI := Finset.mem_Ioc.mp hs
  have hd_rng : D ≤ d ∧ d < 2 * D := by have := Finset.mem_Icc.mp hdI; omega
  have ha_copH : Nat.Coprime a N.natAbs := hAY_copH a ha
  have hb_copH : Nat.Coprime b N.natAbs := hAY_copH b hb
  have hd_copH : Nat.Coprime d N.natAbs := (prodCardR_props127 hdisj hk hlam hle hd_pc).2.1
  have hm_copH : Nat.Coprime m N.natAbs := (Finset.mem_filter.mp hm).2.2
  have hr_copH : Nat.Coprime r N.natAbs := (Finset.mem_filter.mp hr).2.2
  have hv1_copH : Nat.Coprime v.1 N.natAbs := (hb_copH.mul_left hd_copH).mul_left hm_copH
  have hv'1_copH : Nat.Coprime v'.1 N.natAbs := (ha_copH.mul_left hd_copH).mul_left hr_copH
  have hcop_da : Nat.Coprime d a :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right a b) n) s) hcop_d
  have hcop_db : Nat.Coprime d b :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left b a) n) s) hcop_d
  have hcop_dn : Nat.Coprime d n :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left n (a * b)) s) hcop_d
  have hcop_ds : Nat.Coprime d s :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_left s (a * b * n)) hcop_d
  have hc_pc : isProdCardR x N k lam (J + 1) c :=
    activeProdR_mul_prodCardR127 (hAY_prod b hb) hd_pc hcop_db.symm
  have hc'_pc : isProdCardR x N k lam (J + 1) c' :=
    activeProdR_mul_prodCardR127 (hAY_prod a ha) hd_pc hcop_da.symm
  have hc_le : c ≤ 8 * D * Y := by
    calc b * d ≤ (4 * Y) * (2 * D) := Nat.mul_le_mul hbI.2 hd_rng.2.le
      _ = 8 * D * Y := by ring
  have hc'_le : c' ≤ 8 * D * Y := by
    calc a * d ≤ (4 * Y) * (2 * D) := Nat.mul_le_mul haI.2 hd_rng.2.le
      _ = 8 * D * Y := by ring
  have hc_pos : 0 < c := Nat.mul_pos (by omega) (by omega)
  have hc'_pos : 0 < c' := Nat.mul_pos (by omega) (by omega)
  have hv_BD : v ∈ boxD D Y M N₀ := by
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      Finset.mem_Icc.mpr ⟨hN01.trans hsI.1.le, hsI.2.trans hN2⟩⟩
    · calc D * Y * M = Y * D * M := by ring
        _ ≤ b * d * m := Nat.mul_le_mul (Nat.mul_le_mul hbI.1 hd_rng.1) (hM1.trans hmI.1.le)
    · calc b * d * m ≤ (4 * Y) * (2 * D) * (2 * M) :=
            Nat.mul_le_mul (Nat.mul_le_mul hbI.2 hd_rng.2.le) (hmI.2.trans hM2)
        _ = 16 * D * Y * M := by ring
  have hv'_BD : v' ∈ boxD D Y M N₀ := by
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      Finset.mem_Icc.mpr ⟨hN01.trans hnI.1.le, hnI.2.trans hN2⟩⟩
    · calc D * Y * M = Y * D * M := by ring
        _ ≤ a * d * r := Nat.mul_le_mul (Nat.mul_le_mul haI.1 hd_rng.1) (hM1.trans hrI.1.le)
    · calc a * d * r ≤ (4 * Y) * (2 * D) * (2 * M) :=
            Nat.mul_le_mul (Nat.mul_le_mul haI.2 hd_rng.2.le) (hrI.2.trans hM2)
        _ = 16 * D * Y * M := by ring
  have hg_lt : g < N.natAbs := ZMod.val_lt _
  have hv_dvdH : N ∣ (s : ℤ) - (g : ℤ) * (v.1 : ℤ) := by
    have hzmod : (((s : ℤ) - (g : ℤ) * (v.1 : ℤ) : ℤ) : ZMod N.natAbs) = 0 := by
      push_cast
      have hval : ((g : ℕ) : ZMod N.natAbs) = (s : ZMod N.natAbs) * ((v.1 : ZMod N.natAbs)⁻¹) :=
        ZMod.natCast_zmod_val _
      rw [hval, mul_assoc, ZMod.inv_mul_of_unit _ (ZMod.isUnit_iff_coprime v.1 N.natAbs |>.mpr hv1_copH),
        mul_one, sub_self]
    exact Int.natAbs_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ N.natAbs).mp hzmod)
  have hv'_dvdH : N ∣ (n : ℤ) - (g : ℤ) * (v'.1 : ℤ) := by
    have hident : (v.1 : ℤ) * ((n : ℤ) - (g : ℤ) * (v'.1 : ℤ)) =
        (d : ℤ) * ((b : ℤ) * m * n - (a : ℤ) * r * s) + (v'.1 : ℤ) * ((s : ℤ) - (g : ℤ) * (v.1 : ℤ)) := by
      dsimp only [v, v', c, c']; push_cast; ring
    have hdvd_prod : N ∣ (v.1 : ℤ) * ((n : ℤ) - (g : ℤ) * (v'.1 : ℤ)) := by
      rw [hident]
      exact dvd_add (dvd_mul_of_dvd_right hHdvd _) (dvd_mul_of_dvd_right hv_dvdH _)
    exact (isCoprime_N_of hv1_copH).symm.dvd_of_dvd_mul_left hdvd_prod
  have hv_fib : inFiber N g v := by
    refine ⟨hv_dvdH, (inFiber_gcd_iff_coprime_s hN hv1_copH hv_dvdH).mpr ?_⟩
    exact (hpr.2.1.mul_left hcop_ds).mul_left hpr.2.2.2.1
  have hv'_fib : inFiber N g v' := by
    refine ⟨hv'_dvdH, (inFiber_gcd_iff_coprime_s hN hv'1_copH hv'_dvdH).mpr ?_⟩
    exact (hpr.2.2.1.mul_left hcop_dn).mul_left hpr.2.2.2.2
  have hu_sf : (v, c) ∈ stateSetR x N k lam J D Y M N₀ g := by
    refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨hv_BD, hv_fib⟩,
      Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right c m, ?_⟩,
        hc_le, hc_pc⟩, rfl⟩⟩
    exact Nat.ne_of_gt (Nat.mul_pos hc_pos (by omega))
  have hu'_sf : (v', c') ∈ stateSetR x N k lam J D Y M N₀ g := by
    refine Finset.mem_biUnion.mpr ⟨v', Finset.mem_filter.mpr ⟨hv'_BD, hv'_fib⟩,
      Finset.mem_image.mpr ⟨c', Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right c' r, ?_⟩,
        hc'_le, hc'_pc⟩, rfl⟩⟩
    exact Nat.ne_of_gt (Nat.mul_pos hc'_pos (by omega))
  have hgcd_cc' : Nat.gcd c c' = d := by
    dsimp only [c, c']
    rw [Nat.gcd_mul_right, hpr.1.symm.gcd_eq_one, one_mul]
  have hdet_eq : (v.1 : ℤ) * (v'.2 : ℤ) - (v.2 : ℤ) * (v'.1 : ℤ) =
      (d : ℤ) * ((b : ℤ) * m * n - (a : ℤ) * r * s) := by
    dsimp only [v, v', c, c']; push_cast; ring
  dsimp only [bijCod127]
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hg_lt,
    Finset.mem_product.mpr ⟨bij_state_sub127 hu_sf, bij_state_sub127 hu'_sf⟩⟩, ?_⟩
  dsimp only [bijFwd127]
  refine ⟨hu_sf, hu'_sf, ?_, hs, ?_, hn, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_div_cancel_left _ hc_pos]; exact hm
  · rw [Nat.mul_div_cancel_left _ hc'_pos]; exact hr
  · rw [hgcd_cc', Nat.mul_div_cancel _ (by omega)]; exact hb
  · rw [hgcd_cc', Nat.mul_div_cancel _ (by omega)]; exact ha
  · rw [hgcd_cc']; exact hd_rng.1
  · rw [hgcd_cc']; exact hd_rng.2
  · rw [hgcd_cc', hdet_eq]; exact dvd_mul_right _ _

private lemma bij_inv_mem127 {x ζ : ℝ} {N : ℤ} {k J M N₀ M₁ M₂ N₁ N₂ Y D : ℕ} {lam : ℕ → ℝ}
    (hN : N ≠ 0) (hk : 1 ≤ k) (hD : 1 ≤ D)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetR x N k lam i) (markSetR x N k lam j))
    (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1)) (hY1 : 1 ≤ Y)
    {y : ℕ × (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ))}
    (hy : y ∈ bijCod127 x ζ N k J M N₀ M₁ M₂ N₁ N₂ Y D lam) :
    bijInv127 y ∈ bijDom127 x ζ N k J M₁ M₂ N₁ N₂ Y D lam := by
  have hAY_prod : ∀ a ∈ AYR x N k lam Y, ∃ f : Fin k → ℕ, (∀ i, f i ∈ markSetR x N k lam i) ∧ a = ∏ i, f i :=
    fun a ha => inAR_prod127 hdisj (Finset.mem_filter.mp ha).2
  dsimp only [bijCod127] at hy
  rcases Finset.mem_filter.mp hy with ⟨_, hu_sf, hu'_sf, hm, hs, hr, hn, hb, ha, hd1, hd2, _⟩
  rcases Finset.mem_biUnion.mp hu_sf with ⟨v₀, hv₀, hu_img⟩
  rcases Finset.mem_image.mp hu_img with ⟨c₀, hc₀, hu_eq⟩
  rcases Finset.mem_biUnion.mp hu'_sf with ⟨v'₀, hv'₀, hu'_img⟩
  rcases Finset.mem_image.mp hu'_img with ⟨c'₀, hc'₀, hu'_eq⟩
  have hv_eq : y.2.1.1 = v₀ := congrArg Prod.fst hu_eq.symm
  have hc_eq : y.2.1.2 = c₀ := congrArg Prod.snd hu_eq.symm
  have hv'_eq : y.2.2.1 = v'₀ := congrArg Prod.fst hu'_eq.symm
  have hc'_eq : y.2.2.2 = c'₀ := congrArg Prod.snd hu'_eq.symm
  set g := y.1; set u := y.2.1; set u' := y.2.2
  set d := Nat.gcd u.2 u'.2
  set b := u.2 / d; set a := u'.2 / d
  set m := u.1.1 / u.2; set r := u'.1.1 / u'.2
  set s := u.1.2; set n := u'.1.2
  have hc_dvd_v1 : u.2 ∣ u.1.1 := by
    rw [hv_eq, hc_eq]; exact (Nat.mem_divisors.mp (Finset.mem_filter.mp hc₀).1).1
  have hc'_dvd_v'1 : u'.2 ∣ u'.1.1 := by
    rw [hv'_eq, hc'_eq]; exact (Nat.mem_divisors.mp (Finset.mem_filter.mp hc'₀).1).1
  have hc_pc : isProdCardR x N k lam (J + 1) u.2 := by
    rw [hc_eq]; exact (Finset.mem_filter.mp hc₀).2.2
  have hc'_pc : isProdCardR x N k lam (J + 1) u'.2 := by
    rw [hc'_eq]; exact (Finset.mem_filter.mp hc'₀).2.2
  have hu_fib : inFiber N g u.1 := by rw [hv_eq]; exact (Finset.mem_filter.mp hv₀).2
  have hu'_fib : inFiber N g u'.1 := by rw [hv'_eq]; exact (Finset.mem_filter.mp hv'₀).2
  have hd_pos : 0 < d := by omega
  have hcop_ab : Nat.Coprime a b := (Nat.coprime_div_gcd_div_gcd hd_pos).symm
  have hb_dvd_c : b ∣ u.2 := ⟨d, (Nat.div_mul_cancel (Nat.gcd_dvd_left u.2 u'.2)).symm⟩
  have ha_dvd_c' : a ∣ u'.2 := ⟨d, (Nat.div_mul_cancel (Nat.gcd_dvd_right u.2 u'.2)).symm⟩
  have hb_pos : 0 < b := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1; omega
  have ha_pos : 0 < a := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1; omega
  have hcb_eq : u.2 / b = d := by
    have h1 : b * d = u.2 := Nat.div_mul_cancel (Nat.gcd_dvd_left u.2 u'.2)
    rw [← h1, Nat.mul_div_cancel_left _ hb_pos]
  have hc'a_eq : u'.2 / a = d := by
    have h1 : a * d = u'.2 := Nat.div_mul_cancel (Nat.gcd_dvd_right u.2 u'.2)
    rw [← h1, Nat.mul_div_cancel_left _ ha_pos]
  obtain ⟨hd_pc, hcop_bd⟩ := prodCardR_div_activeProdR127 hdisj hk hlam hle hc_pc (hAY_prod b hb) hb_dvd_c
  rw [hcb_eq] at hd_pc hcop_bd
  obtain ⟨_, hcop_ad⟩ := prodCardR_div_activeProdR127 hdisj hk hlam hle hc'_pc (hAY_prod a ha) ha_dvd_c'
  rw [hc'a_eq] at hcop_ad
  have hu1_eq : u.1.1 = b * d * m := by
    calc u.1.1 = u.2 * m := (Nat.mul_div_cancel' hc_dvd_v1).symm
      _ = b * d * m := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left u.2 u'.2)]
  have hu'1_eq : u'.1.1 = a * d * r := by
    calc u'.1.1 = u'.2 * r := (Nat.mul_div_cancel' hc'_dvd_v'1).symm
      _ = a * d * r := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right u.2 u'.2)]
  have hu1_copH : Nat.Coprime u.1.1 N.natAbs := by
    rw [← Nat.mul_div_cancel' hc_dvd_v1]
    exact (prodCardR_props127 hdisj hk hlam hle hc_pc).2.1.mul_left (Finset.mem_filter.mp hm).2.2
  have hu'1_copH : Nat.Coprime u'.1.1 N.natAbs := by
    rw [← Nat.mul_div_cancel' hc'_dvd_v'1]
    exact (prodCardR_props127 hdisj hk hlam hle hc'_pc).2.1.mul_left (Finset.mem_filter.mp hr).2.2
  have hcop_u1s : Nat.Coprime (b * d * m) s := by
    rw [← hu1_eq]; exact (inFiber_gcd_iff_coprime_s hN hu1_copH hu_fib.1).mp hu_fib.2
  have hcop_u'1n : Nat.Coprime (a * d * r) n := by
    rw [← hu'1_eq]; exact (inFiber_gcd_iff_coprime_s hN hu'1_copH hu'_fib.1).mp hu'_fib.2
  have hcop_bs : Nat.Coprime b s :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right b d) m) hcop_u1s
  have hcop_ds : Nat.Coprime d s :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left d b) m) hcop_u1s
  have hcop_ms : Nat.Coprime m s :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_left m (b * d)) hcop_u1s
  have hcop_an : Nat.Coprime a n :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right a d) r) hcop_u'1n
  have hcop_dn : Nat.Coprime d n :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left d a) r) hcop_u'1n
  have hcop_rn : Nat.Coprime r n :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_left r (a * d)) hcop_u'1n
  have hHdvd : N ∣ (b : ℤ) * m * n - (a : ℤ) * r * s := by
    have hdet_dvdH : N ∣ (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ) := by
      have hident : (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ) =
          (u.1.1 : ℤ) * ((u'.1.2 : ℤ) - (g : ℤ) * (u'.1.1 : ℤ)) -
          ((u.1.2 : ℤ) - (g : ℤ) * (u.1.1 : ℤ)) * (u'.1.1 : ℤ) := by ring
      rw [hident]
      exact dvd_sub (dvd_mul_of_dvd_right hu'_fib.1 _) (dvd_mul_of_dvd_left hu_fib.1 _)
    have hdet_fac : (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ) =
        (d : ℤ) * ((b : ℤ) * m * n - (a : ℤ) * r * s) := by
      rw [hu1_eq, hu'1_eq]; dsimp only [n, s]; push_cast; ring
    rw [hdet_fac] at hdet_dvdH
    exact (isCoprime_N_of (prodCardR_props127 hdisj hk hlam hle hd_pc).2.1).symm.dvd_of_dvd_mul_left
      hdet_dvdH
  have hd_mem : d ∈ (Finset.Icc D (2 * D - 1)).filter (isProdCardR x N k lam J) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, by omega⟩, hd_pc⟩
  dsimp only [bijDom127, bijInv127]
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨
    Finset.mem_product.mpr ⟨ha, hb⟩, Finset.mem_product.mpr ⟨hm, hr⟩⟩,
    Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hn, hs⟩, hd_mem⟩⟩, ?_⟩
  exact ⟨⟨hcop_ab, hcop_bs, hcop_an, hcop_ms, hcop_rn⟩,
    ((hcop_ad.symm.mul_right hcop_bd.symm).mul_right hcop_dn).mul_right hcop_ds, hHdvd⟩

private lemma bij_inv_fwd127 {x ζ : ℝ} {N : ℤ} {k J M₁ M₂ N₁ N₂ Y D : ℕ} {lam : ℕ → ℝ}
    (hD : 1 ≤ D) (hY1 : 1 ≤ Y)
    {z : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)}
    (hz' : z ∈ bijDom127 x ζ N k J M₁ M₂ N₁ N₂ Y D lam) :
    bijInv127 (bijFwd127 N z) = z := by
  dsimp only [bijDom127] at hz'
  rcases Finset.mem_filter.mp hz' with ⟨hzP, hpr, _, _⟩
  rcases Finset.mem_product.mp hzP with ⟨hz1, hz2⟩
  have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hz1).1).1).1
  have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hz1).1).2).1
  have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hz2).2).1
  have hd_pos : 0 < z.2.2 := by omega
  have hbd_pos : 0 < z.1.1.2 * z.2.2 := Nat.mul_pos (by omega) hd_pos
  have had_pos : 0 < z.1.1.1 * z.2.2 := Nat.mul_pos (by omega) hd_pos
  have hgcd : Nat.gcd (z.1.1.2 * z.2.2) (z.1.1.1 * z.2.2) = z.2.2 := by
    rw [Nat.gcd_mul_right, hpr.1.symm.gcd_eq_one, one_mul]
  dsimp only [bijInv127, bijFwd127]
  rw [hgcd, Nat.mul_div_cancel _ hd_pos, Nat.mul_div_cancel _ hd_pos,
    Nat.mul_div_cancel_left _ hbd_pos, Nat.mul_div_cancel_left _ had_pos]

private lemma bij_fwd_inv127 {x ζ : ℝ} {N : ℤ} {k J M N₀ M₁ M₂ N₁ N₂ Y D : ℕ} {lam : ℕ → ℝ}
    (hN : N ≠ 0) (hk : 1 ≤ k)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetR x N k lam i) (markSetR x N k lam j))
    (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1))
    {y : ℕ × (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ))}
    (hy : y ∈ bijCod127 x ζ N k J M N₀ M₁ M₂ N₁ N₂ Y D lam) :
    bijFwd127 N (bijInv127 y) = y := by
  have : NeZero N.natAbs := ⟨Int.natAbs_ne_zero.mpr hN⟩
  dsimp only [bijCod127] at hy
  rcases Finset.mem_filter.mp hy with ⟨hyP, hu_sf, hu'_sf, hm, _, _, _, _, _, _, _, _⟩
  have hg_lt : y.1 < N.natAbs := Finset.mem_range.mp (Finset.mem_product.mp hyP).1
  rcases Finset.mem_biUnion.mp hu_sf with ⟨v₀, hv₀, hu_img⟩
  rcases Finset.mem_image.mp hu_img with ⟨c₀, hc₀, hu_eq⟩
  rcases Finset.mem_biUnion.mp hu'_sf with ⟨v'₀, hv'₀, hu'_img⟩
  rcases Finset.mem_image.mp hu'_img with ⟨c'₀, hc'₀, hu'_eq⟩
  have hv_eq : y.2.1.1 = v₀ := congrArg Prod.fst hu_eq.symm
  have hc_eq : y.2.1.2 = c₀ := congrArg Prod.snd hu_eq.symm
  have hv'_eq : y.2.2.1 = v'₀ := congrArg Prod.fst hu'_eq.symm
  have hc'_eq : y.2.2.2 = c'₀ := congrArg Prod.snd hu'_eq.symm
  have hc_dvd : y.2.1.2 ∣ y.2.1.1.1 := by
    rw [hv_eq, hc_eq]; exact (Nat.mem_divisors.mp (Finset.mem_filter.mp hc₀).1).1
  have hc'_dvd : y.2.2.2 ∣ y.2.2.1.1 := by
    rw [hv'_eq, hc'_eq]; exact (Nat.mem_divisors.mp (Finset.mem_filter.mp hc'₀).1).1
  have hu_c : (y.2.1.2 / Nat.gcd y.2.1.2 y.2.2.2) * Nat.gcd y.2.1.2 y.2.2.2 = y.2.1.2 :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hu'_c : (y.2.2.2 / Nat.gcd y.2.1.2 y.2.2.2) * Nat.gcd y.2.1.2 y.2.2.2 = y.2.2.2 :=
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hu_v1 : y.2.1.2 * (y.2.1.1.1 / y.2.1.2) = y.2.1.1.1 := Nat.mul_div_cancel' hc_dvd
  have hu'_v1 : y.2.2.2 * (y.2.2.1.1 / y.2.2.2) = y.2.2.1.1 := Nat.mul_div_cancel' hc'_dvd
  have hu1_copH : Nat.Coprime y.2.1.1.1 N.natAbs := by
    rw [← hu_v1]
    have hc_pc : isProdCardR x N k lam (J + 1) y.2.1.2 := by
      rw [hc_eq]; exact (Finset.mem_filter.mp hc₀).2.2
    exact (prodCardR_props127 hdisj hk hlam hle hc_pc).2.1.mul_left (Finset.mem_filter.mp hm).2.2
  have hg_eq : ((y.2.1.1.2 : ZMod N.natAbs) * ((y.2.1.1.1 : ZMod N.natAbs)⁻¹)).val = y.1 := by
    have hu_dvdH : N ∣ (y.2.1.1.2 : ℤ) - (y.1 : ℤ) * (y.2.1.1.1 : ℤ) := by
      rw [hv_eq]; exact (Finset.mem_filter.mp hv₀).2.1
    have hz0 : (((y.2.1.1.2 : ℤ) - (y.1 : ℤ) * (y.2.1.1.1 : ℤ) : ℤ) : ZMod N.natAbs) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ N.natAbs).mpr (Int.natAbs_dvd.mpr hu_dvdH)
    push_cast at hz0
    have hseq : (y.2.1.1.2 : ZMod N.natAbs) = (y.1 : ZMod N.natAbs) * (y.2.1.1.1 : ZMod N.natAbs) :=
      sub_eq_zero.mp hz0
    rw [hseq, mul_assoc, ZMod.mul_inv_of_unit _ (ZMod.isUnit_iff_coprime _ _ |>.mpr hu1_copH),
      mul_one, ZMod.val_natCast_of_lt hg_lt]
  dsimp only [bijFwd127, bijInv127]
  rw [hu_c, hu'_c, hu_v1, hu'_v1, hg_eq]

private lemma bij_term_eq127 {x ζ A₀ : ℝ} {N : ℤ} {k J M₁ M₂ N₁ N₂ Y D : ℕ} {lam : ℕ → ℝ}
    {η ψ : ℝ → ℝ} (hD : 1 ≤ D) (hY1 : 1 ≤ Y) (hV_pos : 0 < VmassR x N k lam)
    (hw α β : ℕ → ℂ)
    {z : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)}
    (hz' : z ∈ bijDom127 x ζ N k J M₁ M₂ N₁ N₂ Y D lam) :
    ((η ((z.1.1.1 : ℝ) / (Y : ℝ)) * η ((z.1.1.2 : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
        hw z.1.1.1 * star (hw z.1.1.2) * α z.1.2.1 * star (α z.1.2.2) * β z.2.1.1 * star (β z.2.1.2) *
        Hmin x N ψ A₀ Y ((z.1.1.2 : ℤ) * z.1.2.1 * z.2.1.1 - (z.1.1.1 : ℤ) * z.1.2.2 * z.2.1.2)
          z.1.1.1 z.1.1.2 *
        ((((Nat.factorial J : ℝ) ^ k) / ((z.2.2 : ℝ) * VmassR x N k lam ^ J) : ℝ) : ℂ) =
      ((VmassR x N k lam ^ 2 / (D : ℝ) : ℝ) : ℂ) * (kappaJR x N k lam J : ℂ) *
        star (fDR x N ζ M₁ M₂ N₁ N₂ (fun m => star (α m)) β (bijFwd127 N z).2.1) *
        KTR x N k lam η ψ A₀ hw J D Y (bijFwd127 N z).2.1 (bijFwd127 N z).2.2 *
        fDR x N ζ M₁ M₂ N₁ N₂ (fun m => star (α m)) β (bijFwd127 N z).2.2 := by
  rcases z with ⟨⟨⟨a, b⟩, ⟨m, r⟩⟩, ⟨⟨n, s⟩, d⟩⟩
  set V := VmassR x N k lam
  set κ_J := kappaJR x N k lam J
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  dsimp only [bijDom127] at hz'
  rcases Finset.mem_filter.mp hz' with ⟨hzP, hpr, _, _⟩
  rcases Finset.mem_product.mp hzP with ⟨hz1, hz2⟩
  rcases Finset.mem_product.mp hz1 with ⟨hab, hmr⟩
  rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
  rcases Finset.mem_product.mp hmr with ⟨hm, hr⟩
  rcases Finset.mem_product.mp hz2 with ⟨hns, hdD⟩
  rcases Finset.mem_product.mp hns with ⟨hn, hs⟩
  rcases Finset.mem_filter.mp hdD with ⟨hdI, _⟩
  have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
  have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
  have hdI' := Finset.mem_Icc.mp hdI
  dsimp only at haI hbI hdI'
  have hd_rng : D ≤ d ∧ d < 2 * D := by omega
  have hd_pos : 0 < d := by omega
  have hbd_pos : 0 < b * d := Nat.mul_pos (by omega) hd_pos
  have had_pos : 0 < a * d := Nat.mul_pos (by omega) hd_pos
  have hgcd : Nat.gcd (b * d) (a * d) = d := by
    rw [Nat.gcd_mul_right, hpr.1.symm.gcd_eq_one, one_mul]
  have hdet : ((b * d * m : ℕ) : ℤ) * (n : ℤ) - (s : ℤ) * ((a * d * r : ℕ) : ℤ) =
      (d : ℤ) * ((b : ℤ) * m * n - (a : ℤ) * r * s) := by push_cast; ring
  have hdet_div : (((b * d * m : ℕ) : ℤ) * (n : ℤ) - (s : ℤ) * ((a * d * r : ℕ) : ℤ)) / (d : ℤ) =
      (b : ℤ) * m * n - (a : ℤ) * r * s := by
    rw [hdet, Int.mul_ediv_cancel_left _ (by omega)]
  dsimp only [bijFwd127, fDR, KTR]
  rw [Nat.mul_div_cancel_left _ hbd_pos, Nat.mul_div_cancel_left _ had_pos,
    hgcd, Nat.mul_div_cancel _ hd_pos, Nat.mul_div_cancel _ hd_pos, hdet_div]
  have hKT_cond : b ∈ AYR x N k lam Y ∧ a ∈ AYR x N k lam Y ∧ D ≤ d ∧ d < 2 * D ∧
      (d : ℤ) ∣ ((b * d * m : ℕ) : ℤ) * (n : ℤ) - (s : ℤ) * ((a * d * r : ℕ) : ℤ) :=
    ⟨hb, ha, hd_rng.1, hd_rng.2, hdet ▸ dvd_mul_right _ _⟩
  have hms_cond : m ∈ (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs) ∧
      s ∈ Finset.Ioc N₁ N₂ := ⟨hm, hs⟩
  have hrn_cond : r ∈ (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs) ∧
      n ∈ Finset.Ioc N₁ N₂ := ⟨hr, hn⟩
  simp only [eq_true hms_cond, eq_true hKT_cond, eq_true hrn_cond, ↓reduceIte]
  have hscalar :
      (V ^ 2 / (D : ℝ)) * κ_J * ((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ))) =
      ((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) := by
    dsimp only [κ_J, kappaJR]
    have hfac : (Nat.factorial (J + 1) : ℝ) ^ k = ((J + 1 : ℝ) ^ k) * ((Nat.factorial J : ℝ) ^ k) := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]; push_cast; rfl
    have hVpow : V ^ (J + 1) = V ^ J * V := pow_succ V J
    have hJ1_ne : ((J + 1 : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by positivity)
    have hV_ne : V ≠ 0 := hV_pos.ne'
    have hVJ_ne : V ^ J ≠ 0 := pow_ne_zero _ hV_ne
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    have hD_ne : (D : ℝ) ≠ 0 := hDpos.ne'
    rw [hfac, hVpow]
    field_simp [hJ1_ne, hV_ne, hVJ_ne, hd_ne, hD_ne]
  have hscalarC :
      ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) *
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) : ℝ) : ℂ) =
      ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hscalar]
  have hrew_r :
      (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
        η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) =
      (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
        (η ((a : ℝ) / (Y : ℝ)) : ℂ) * (η ((b : ℝ) / (Y : ℝ)) : ℂ) := by
    push_cast; ring
  rw [hrew_r, star_mul', star_star]
  have hη : ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) =
      (η ((a : ℝ) / (Y : ℝ)) : ℂ) * (η ((b : ℝ) / (Y : ℝ)) : ℂ) := Complex.ofReal_mul _ _
  rw [hη, ← hscalarC]
  ring

private lemma bijection_pairTR_single_scale127
    {x : ℝ} {N : ℤ} {k J M N₀ M₁ M₂ N₁ N₂ Y D : ℕ} {ζ A₀ : ℝ} {lam : ℕ → ℝ}
    (hN : N ≠ 0) (hk : 1 ≤ k) (hD : 1 ≤ D)
    {η ψ : ℝ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetR x N k lam i) (markSetR x N k lam j))
    (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1))
    (hM1 : M ≤ M₁) (hM2 : M₂ ≤ 2 * M) (hN01 : N₀ ≤ N₁) (hN2 : N₂ ≤ 2 * N₀)
    (hY1 : 1 ≤ Y)
    (hV_pos : 0 < VmassR x N k lam)
    (hw : ℕ → ℂ) (α β : ℕ → ℂ) :
    let V := VmassR x N k lam
    let A_Y := AYR x N k lam Y
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs)
    let I_N := Finset.Ioc N₁ N₂
    let pairT : ℂ :=
      ∑ g ∈ Finset.range N.natAbs, (kappaJR x N k lam J : ℂ) *
        ∑ u ∈ stateSetR x N k lam J D Y M N₀ g, ∑ u' ∈ stateSetR x N k lam J D Y M N₀ g,
          star (fDR x N ζ M₁ M₂ N₁ N₂ (fun m => star (α m)) β u) *
            KTR x N k lam η ψ A₀ hw J D Y u u' *
            fDR x N ζ M₁ M₂ N₁ N₂ (fun m => star (α m)) β u'
    let D_J_D := (Finset.Icc D (2 * D - 1)).filter (isProdCardR x N k lam J)
    ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * pairT =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        if bijIsPrim127 a b m r n s then
          ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
            hw a * star (hw b) * α m * star (α r) * β n * star (β s) *
            Hmin x N ψ A₀ Y ((b : ℤ) * m * n - (a : ℤ) * r * s) a b *
            ∑ d ∈ D_J_D.filter (fun d => Nat.Coprime d (a * b * n * s)),
              ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)
        else 0 := by
  intro V A_Y I_M I_N pairT D_J_D
  rw [bij_lhs127 hw α β, bij_rhs127 hw α β]
  symm
  refine Finset.sum_nbij' (bijFwd127 N) bijInv127 ?_ ?_ ?_ ?_ ?_
  · exact fun z hz => bij_fwd_mem127 hN hk hD hdisj hlam hle hM1 hM2 hN01 hN2 hY1 hz
  · exact fun y hy => bij_inv_mem127 hN hk hD hdisj hlam hle hY1 hy
  · exact fun z hz => bij_inv_fwd127 hD hY1 hz
  · exact fun y hy => bij_fwd_inv127 hN hk hdisj hlam hle hy
  · exact fun z hz => bij_term_eq127 hD hY1 hV_pos hw α β hz

private lemma part_DJ127 {x ι : ℝ} {N : ℤ} {k Y : ℕ} {lam : ℕ → ℝ}
    (hk : 1 ≤ k)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetR x N k lam i) (markSetR x N k lam j))
    (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1))
    (hAY_ne : (AYR x N k lam Y).Nonempty) (M_bad : ℕ) :
    let J := Jpar x ι
    let V := VmassR x N k lam
    let D_J := (Finset.Icc 1 ((4 * Y) ^ (2 * J))).filter (isProdCardR x N k lam J)
    (∑ r ∈ DyadicR x ι lam Y,
      ∑ d ∈ ((Finset.Icc (2 ^ r) (2 * 2 ^ r - 1)).filter (isProdCardR x N k lam J)).filter
        (fun d => Nat.Coprime d M_bad), ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)) =
    ∑ d ∈ D_J.filter (fun d => Nat.Coprime d M_bad),
      ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ) := by
  intro J V D_J
  let piece := fun r : ℕ => ((Finset.Icc (2 ^ r) (2 * 2 ^ r - 1)).filter (isProdCardR x N k lam J)).filter
    (fun d => Nat.Coprime d M_bad)
  have hdisjP : Set.PairwiseDisjoint (DyadicR x ι lam Y : Set ℕ) piece := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun, piece]
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd1).1).1
    have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd2).1).1
    have h2r1 : 1 ≤ 2 ^ r₁ := Nat.one_le_pow r₁ 2 (by norm_num)
    have h2r2 : 1 ≤ 2 ^ r₂ := Nat.one_le_pow r₂ 2 (by norm_num)
    have hlt1 : d < 2 ^ (r₁ + 1) := by rw [pow_succ']; omega
    have hlt2 : d < 2 ^ (r₂ + 1) := by rw [pow_succ']; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (r₁ + 1) ≤ 2 ^ r₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have : 2 ^ (r₂ + 1) ≤ 2 ^ r₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  rw [← Finset.sum_biUnion hdisjP]
  congr 1
  ext d
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, piece,
    DyadicR, D_J]
  constructor
  · rintro ⟨r, _, ⟨⟨hd1, _⟩, hd_pc⟩, hcop⟩
    have hd_le := prodCardR_le_of_AYR127 hdisj hAY_ne hd_pc
    have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    exact ⟨⟨⟨by omega, hd_le⟩, hd_pc⟩, hcop⟩
  · rintro ⟨⟨⟨hd1, hd2⟩, hd_pc⟩, hcop⟩
    have hd_ge := (prodCardR_props127 hdisj hk hlam hle hd_pc).2.2.2.2
    refine ⟨Nat.log 2 d, ⟨Nat.lt_succ_of_le (Nat.log_mono_right hd2), ?_⟩, ⟨⟨?_, ?_⟩, hd_pc⟩, hcop⟩
    · have hlt : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
      have hltr : (d : ℝ) < 2 * ((2 ^ Nat.log 2 d : ℕ) : ℝ) := by
        have : d < 2 * 2 ^ Nat.log 2 d := by rw [← pow_succ']; exact hlt
        exact_mod_cast this
      linarith only [hd_ge, hltr]
    · exact Nat.pow_log_le_self 2 (by omega)
    · have hlt : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
      rw [pow_succ'] at hlt; omega

private lemma sum_pairT_eq127
    {x : ℝ} {N : ℤ} {k M N₀ M₁ M₂ N₁ N₂ Y : ℕ} {ζ ι A₀ : ℝ} {lam : ℕ → ℝ}
    (hN : N ≠ 0) (hk : 1 ≤ k)
    {η ψ : ℝ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetR x N k lam i) (markSetR x N k lam j))
    (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1))
    (hM1 : M ≤ M₁) (hM2 : M₂ ≤ 2 * M) (hN01 : N₀ ≤ N₁) (hN2 : N₂ ≤ 2 * N₀)
    (hY1 : 1 ≤ Y) (hV_pos : 0 < VmassR x N k lam)
    (hw α β : ℕ → ℂ) (hAY_ne : (AYR x N k lam Y).Nonempty) :
    let J := Jpar x ι
    let V := VmassR x N k lam
    let A_Y := AYR x N k lam Y
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs)
    let I_N := Finset.Ioc N₁ N₂
    let D_J := (Finset.Icc 1 ((4 * Y) ^ (2 * J))).filter (isProdCardR x N k lam J)
    (∑ r ∈ DyadicR x ι lam Y, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
      pairTDR x N k lam η ψ A₀ ζ ι hw M N₀ M₁ M₂ N₁ N₂ Y α β (2 ^ r)) =
    ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
      if bijIsPrim127 a b m r n s then
        (((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
          hw a * star (hw b) * α m * star (α r) * β n * star (β s) *
          Hmin x N ψ A₀ Y ((b : ℤ) * m * n - (a : ℤ) * r * s) a b) *
        (∑ d ∈ D_J.filter (fun d => Nat.Coprime d (a * b * n * s)),
          ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ))
      else 0 := by
  intro J V A_Y I_M I_N D_J
  have hstep :
      (∑ r ∈ DyadicR x ι lam Y, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        pairTDR x N k lam η ψ A₀ ζ ι hw M N₀ M₁ M₂ N₁ N₂ Y α β (2 ^ r)) =
      ∑ r ∈ DyadicR x ι lam Y, ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r' ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        if bijIsPrim127 a b m r' n s then
          (((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
            hw a * star (hw b) * α m * star (α r') * β n * star (β s) *
            Hmin x N ψ A₀ Y ((b : ℤ) * m * n - (a : ℤ) * r' * s) a b) *
            ∑ d ∈ ((Finset.Icc (2 ^ r) (2 * 2 ^ r - 1)).filter (isProdCardR x N k lam J)).filter
              (fun d => Nat.Coprime d (a * b * n * s)),
              ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)
        else 0 :=
    Finset.sum_congr rfl fun r _ =>
      bijection_pairTR_single_scale127 hN hk (Nat.one_le_pow r 2 (by norm_num)) hdisj hlam hle
        hM1 hM2 hN01 hN2 hY1 hV_pos hw α β
  rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hpr : bijIsPrim127 a b m r' n s
  · simp only [hpr, ↓reduceIte, ← Finset.mul_sum]
    exact congrArg _ (part_DJ127 hk hdisj hlam hle hAY_ne (a * b * n * s))
  · simp only [hpr, ↓reduceIte, Finset.sum_const_zero]

private def sabsTerm127 (x : ℝ) (N : ℤ) (η ψ : ℝ → ℝ) (A₀ : ℝ) (Y : ℕ)
    (hw α β : ℕ → ℂ) (a b m r n s : ℕ) : ℂ :=
  ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
    hw a * star (hw b) * α m * star (α r) * β n * star (β s) *
    Hmin x N ψ A₀ Y ((b : ℤ) * m * n - (a : ℤ) * r * s) a b

private lemma SminPrimR_eq_bij127 (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ)
    (A₀ ζ : ℝ) (hw : ℕ → ℂ) (M₁ M₂ N₁ N₂ Y : ℕ) (α β : ℕ → ℂ) :
    let A_Y := AYR x N k lam Y
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs)
    let I_N := Finset.Ioc N₁ N₂
    SminPrimR x N k lam η ψ A₀ ζ hw M₁ M₂ N₁ N₂ Y α β =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        if bijIsPrim127 a b m r n s then sabsTerm127 x N η ψ A₀ Y hw α β a b m r n s else 0 := by
  unfold SminPrimR sabsTerm127
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
  dsimp only [bijIsPrim127]
  by_cases h : Nat.Coprime a b ∧ Nat.Coprime b s ∧ Nat.Coprime a n ∧ Nat.Coprime m s ∧ Nat.Coprime r n
  · simp only [eq_true h, ↓reduceIte]
  · simp only [eq_false h, ↓reduceIte]

private lemma SabsPrim127_eq_bij127 (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ)
    (A₀ ζ : ℝ) (hw : ℕ → ℂ) (M₁ M₂ N₁ N₂ Y : ℕ) (α β : ℕ → ℂ) :
    let A_Y := AYR x N k lam Y
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs)
    let I_N := Finset.Ioc N₁ N₂
    SabsPrim127 x N k lam η ψ A₀ ζ hw M₁ M₂ N₁ N₂ Y α β =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        if bijIsPrim127 a b m r n s then ‖sabsTerm127 x N η ψ A₀ Y hw α β a b m r n s‖ else 0 := by
  unfold SabsPrim127 sabsTerm127
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
  dsimp only [bijIsPrim127]
  by_cases h : Nat.Coprime a b ∧ Nat.Coprime b s ∧ Nat.Coprime a n ∧ Nat.Coprime m s ∧ Nat.Coprime r n
  · simp only [eq_true h, ↓reduceIte]
  · simp only [eq_false h, ↓reduceIte]

private lemma norm_sum6_sub_le127 {ι₁ ι₂ ι₃ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂) (s₃ : Finset ι₃)
    (f g : ι₁ → ι₁ → ι₂ → ι₂ → ι₃ → ι₃ → ℂ) :
    ‖(∑ a ∈ s₁, ∑ b ∈ s₁, ∑ m ∈ s₂, ∑ r ∈ s₂, ∑ n ∈ s₃, ∑ s ∈ s₃, f a b m r n s) -
     (∑ a ∈ s₁, ∑ b ∈ s₁, ∑ m ∈ s₂, ∑ r ∈ s₂, ∑ n ∈ s₃, ∑ s ∈ s₃, g a b m r n s)‖ ≤
    ∑ a ∈ s₁, ∑ b ∈ s₁, ∑ m ∈ s₂, ∑ r ∈ s₂, ∑ n ∈ s₃, ∑ s ∈ s₃,
      ‖f a b m r n s - g a b m r n s‖ := by
  have hsub :
      (∑ a ∈ s₁, ∑ b ∈ s₁, ∑ m ∈ s₂, ∑ r ∈ s₂, ∑ n ∈ s₃, ∑ s ∈ s₃, f a b m r n s) -
      (∑ a ∈ s₁, ∑ b ∈ s₁, ∑ m ∈ s₂, ∑ r ∈ s₂, ∑ n ∈ s₃, ∑ s ∈ s₃, g a b m r n s) =
      ∑ a ∈ s₁, ∑ b ∈ s₁, ∑ m ∈ s₂, ∑ r ∈ s₂, ∑ n ∈ s₃, ∑ s ∈ s₃,
        (f a b m r n s - g a b m r n s) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_sub_distrib]
  rw [hsub]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)

private lemma mul_sum6_eq127 {ι₁ ι₂ ι₃ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂) (s₃ : Finset ι₃)
    (c : ℝ) (f : ι₁ → ι₁ → ι₂ → ι₂ → ι₃ → ι₃ → ℝ) :
    c * (∑ a ∈ s₁, ∑ b ∈ s₁, ∑ m ∈ s₂, ∑ r ∈ s₂, ∑ n ∈ s₃, ∑ s ∈ s₃, f a b m r n s) =
    ∑ a ∈ s₁, ∑ b ∈ s₁, ∑ m ∈ s₂, ∑ r ∈ s₂, ∑ n ∈ s₃, ∑ s ∈ s₃, c * f a b m r n s := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]

private lemma lemma93_dyadic_sum_bound127
    {x : ℝ} {N : ℤ} {k M N₀ M₁ M₂ N₁ N₂ Y Hb : ℕ} {ζ ι A₀ : ℝ} {lam : ℕ → ℝ}
    (hN : N ≠ 0) (hH : 4 ≤ Hb) (hHx : (Hb : ℝ) ≤ x) (hk : 1 ≤ k) (hJ : 1 ≤ Jpar x ι)
    {η ψ : ℝ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetR x N k lam i) (markSetR x N k lam j))
    (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1))
    (hM1 : M ≤ M₁) (hM2 : M₂ ≤ 2 * M) (hN01 : N₀ ≤ N₁) (hN2 : N₂ ≤ 2 * N₀)
    (hN2_le_H : N₂ ≤ Hb) (hY1 : 1 ≤ Y) (h4Y_le_H : 4 * Y ≤ Hb)
    (hVj_lo : ∀ i : Fin k, (1 : ℝ) / 30 ≤ ∑ p ∈ markSetR x N k lam i, (1 : ℝ) / (p : ℝ))
    (hw : ℕ → ℂ) (α β : ℕ → ℂ)
    (hAY_ne : (AYR x N k lam Y).Nonempty) :
    ‖SminPrimR x N k lam η ψ A₀ ζ hw M₁ M₂ N₁ N₂ Y α β -
        ∑ r ∈ DyadicR x ι lam Y,
          ((VmassR x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairTDR x N k lam η ψ A₀ ζ ι hw M N₀ M₁ M₂ N₁ N₂ Y α β (2 ^ r)‖ ≤
      30 * (k : ℝ) * ((Jpar x ι : ℝ) ^ 2 + (Jpar x ι : ℝ) * (8 * Real.log x + 6)) *
        Real.exp (-(lam 1)) * SabsPrim127 x N k lam η ψ A₀ ζ hw M₁ M₂ N₁ N₂ Y α β := by
  set L := Real.log x
  set J := Jpar x ι
  set V := VmassR x N k lam
  set A_Y := AYR x N k lam Y
  set I_M := (Finset.Ioc M₁ M₂).filter
    (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs)
  set I_N := Finset.Ioc N₁ N₂
  have hV_pos : 0 < V := by
    show 0 < VmassR x N k lam
    unfold VmassR
    exact Finset.prod_pos fun i _ => lt_of_lt_of_le (by norm_num) (hVj_lo i)
  let D_J := (Finset.Icc 1 ((4 * Y) ^ (2 * J))).filter (isProdCardR x N k lam J)
  let term : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := sabsTerm127 x N η ψ A₀ Y hw α β
  let wDJ : ℕ → ℕ → ℕ → ℕ → ℂ := fun a b n s =>
    ∑ d ∈ D_J.filter (fun d => Nat.Coprime d (a * b * n * s)),
      ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)
  rw [sum_pairT_eq127 hN hk hdisj hlam hle hM1 hM2 hN01 hN2 hY1 hV_pos hw α β hAY_ne]
  rw [SminPrimR_eq_bij127, SabsPrim127_eq_bij127]
  refine (norm_sum6_sub_le127 A_Y I_M I_N
    (fun a b m r n s => if bijIsPrim127 a b m r n s then term a b m r n s else 0)
    (fun a b m r n s => if bijIsPrim127 a b m r n s then term a b m r n s * wDJ a b n s else 0)).trans ?_
  set errC : ℝ := 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1))
  rw [mul_sum6_eq127 A_Y I_M I_N errC
    (fun a b m r n s => if bijIsPrim127 a b m r n s then ‖term a b m r n s‖ else 0)]
  refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
    Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun r _ =>
      Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun s hs => ?_
  by_cases hpr : bijIsPrim127 a b m r n s
  · simp only [hpr, ↓reduceIte]
    have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    have hnI := Finset.mem_Ioc.mp hn
    have hsI := Finset.mem_Ioc.mp hs
    have hM_pos : 1 ≤ a * b * n * s :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    have hM_le : a * b * n * s ≤ 16 * Hb ^ 4 := by
      have haH : a ≤ Hb := haI.2.trans h4Y_le_H
      have hbH : b ≤ Hb := hbI.2.trans h4Y_le_H
      have hnH : n ≤ Hb := hnI.2.trans hN2_le_H
      have hsH : s ≤ Hb := hsI.2.trans hN2_le_H
      calc a * b * n * s ≤ Hb * Hb * Hb * Hb :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul haH hbH) hnH) hsH
        _ ≤ 16 * Hb ^ 4 := by ring_nf; omega
    obtain ⟨h0, h1⟩ := primeList_union_bound127 hH hHx hk hJ hM_pos hM_le hdisj hlam hle hVj_lo hAY_ne
    set W_real : ℝ := ∑ d ∈ D_J.filter (fun d => Nat.Coprime d (a * b * n * s)),
      ((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J)
    have hW_cast : wDJ a b n s = (W_real : ℂ) := by
      dsimp only [wDJ, W_real]; rw [Complex.ofReal_sum]
    set Z : ℂ := term a b m r n s
    rw [hW_cast, show Z - Z * (W_real : ℂ) = ((1 - W_real : ℝ) : ℂ) * Z by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg Z)
  · simp only [hpr, ↓reduceIte, sub_self, norm_zero, mul_zero, le_rfl]

/-! ## Section 3: Zero-`|N|`-loss `SabsPrim127` bound via Lemma 3.5 -/

private lemma card_Ioo_5Y127 (Y : ℕ) (hY : 1 ≤ Y) :
    ((Finset.Ioo (-((5 * Y : ℕ) : ℤ)) ((5 * Y : ℕ) : ℤ)).card : ℝ) ≤ 10 * (Y : ℝ) := by
  rw [Int.card_Ioo]
  have h1 : (((5 * Y : ℕ) : ℤ) - -((5 * Y : ℕ) : ℤ) - 1).toNat ≤ 10 * Y := by omega
  have h2 : (((((5 * Y : ℕ) : ℤ) - -((5 * Y : ℕ) : ℤ) - 1).toNat : ℕ) : ℝ) ≤
      ((10 * Y : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h2
  exact h2

private lemma sabs_fixed_pair127 {C₃₁ : ℝ} (hC31 : 0 < C₃₁)
    (h31 : ∀ T : ℕ, 3 ≤ T → ∀ a k ℓ : ℕ, Squarefree a →
      a.primeFactors.card = k → ℓ ∣ a → 1 ≤ ℓ → (ℓ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) → ∀ u₀ : ℤ,
      ∑ u ∈ (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (ℓ : ℤ) = u₀ % (ℓ : ℤ)),
          ((u.divisors.card : ℝ) ^ 2) ≤
        C₃₁ * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3)
    {x C B₀ θ₂ : ℝ} {N : ℤ} {k M₁ M₂ a b c₂ d₂ Y a' b' : ℕ}
    {lam : ℕ → ℝ} {α βc : ℕ → ℂ}
    (hF : Family x k lam B₀ θ₂) (hB0pos : 0 < B₀) (hL1 : 1 < Real.log x)
    (hT3 : 3 ≤ 4 * M₁ * M₂)
    (hmn : ∀ m ∈ Finset.Ioc a b, ∀ n ∈ Finset.Ioc c₂ d₂, 1 ≤ m * n ∧ m * n ≤ 4 * M₁ * M₂)
    (hlogT : Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ 2 * Real.log x)
    (hα : ∀ m, ‖α m‖ ≤ Real.log x ^ C) (hβ : ∀ n, ‖βc n‖ ≤ Real.log x ^ C)
    (hY : 1 ≤ Y)
    (ha' : a' ∈ AYR x N k lam Y) (hb' : b' ∈ AYR x N k lam Y) (hcop : Nat.Coprime a' b')
    (ha'T : (a' : ℝ) ≤ ((4 * M₁ * M₂ : ℕ) : ℝ) ^ (1 / 8 : ℝ))
    (hb'T : (b' : ℝ) ≤ ((4 * M₁ * M₂ : ℕ) : ℝ) ^ (1 / 8 : ℝ))
    (t₀ : ℤ) :
    (∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
      if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t₀ * N
      then ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ else 0) ≤
    32 * C₃₁ * (8 : ℝ) ^ k * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * Real.log x ^ (4 * C + 3) := by
  set L := Real.log x
  set T := 4 * M₁ * M₂
  have hLpos : 0 < L := by linarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hTR : (T : ℝ) = 4 * ((M₁ : ℝ) * (M₂ : ℝ)) := by simp only [T]; push_cast; ring
  have e : ∀ m r n s : ℕ, ((b' : ℤ) * m * n - (a' : ℤ) * r * s = t₀ * N) =
      ((b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) = t₀ * N) := by
    intro m r n s; push_cast; ring_nf
  simp only [e]
  have h4 := HA.sum4_le (fun u l => (b' : ℤ) * (u : ℤ) - (a' : ℤ) * (l : ℤ) = t₀ * N)
    (Finset.Ioc a b) (Finset.Ioc c₂ d₂) T hmn (fun m => ‖α m‖) (fun n => ‖βc n‖) (L ^ C)
    (fun m => ⟨norm_nonneg _, hα m⟩) (fun n => ⟨norm_nonneg _, hβ n⟩)
  refine le_trans h4 ?_
  obtain ⟨⟨haY, _⟩, hasq, hacard, _⟩ :=
    HA.AY_facts hF hB0pos hL1 (AYR_subset_AY127' hF hB0pos hL1 hY ha')
  obtain ⟨⟨hbY, _⟩, hbsq, hbcard, _⟩ :=
    HA.AY_facts hF hB0pos hL1 (AYR_subset_AY127' hF hB0pos hL1 hY hb')
  have hp := HA.pair_tau_bound hC31 h31 T hT3 a' b' k hasq hacard hbsq hbcard ha'T hb'T t₀ N
  rw [hcop.gcd_eq_one, Nat.cast_one, mul_one] at hp
  rw [HA.pow_C_four hLpos]
  have hLC : 0 ≤ L ^ (4 * C) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left hp hLC) ?_
  have haYR : (Y : ℝ) ≤ a' := by exact_mod_cast haY
  have hbYR : (Y : ℝ) ≤ b' := by exact_mod_cast hbY
  have hinv : (1 / (a' : ℝ) + 1 / (b' : ℝ)) / 2 ≤ 1 / (Y : ℝ) := by
    have h1 : 1 / (a' : ℝ) ≤ 1 / (Y : ℝ) := one_div_le_one_div_of_le hYpos haYR
    have h2 : 1 / (b' : ℝ) ≤ 1 / (Y : ℝ) := one_div_le_one_div_of_le hYpos hbYR
    linarith
  have hlogT0 : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega))
  have hlog3 : Real.log (T : ℝ) ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ hlogT0 hlogT 3
  have hL43 : L ^ (4 * C + 3) = L ^ (4 * C) * L ^ 3 := by
    rw [Real.rpow_add hLpos]; norm_num
  rw [hL43]
  calc L ^ (4 * C) * (C₃₁ * 8 ^ k * (T : ℝ) * Real.log (T : ℝ) ^ 3 *
        ((1 / (a' : ℝ) + 1 / (b' : ℝ)) / 2))
      ≤ L ^ (4 * C) * (C₃₁ * 8 ^ k * (T : ℝ) * (2 * L) ^ 3 * (1 / (Y : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hLC
        apply mul_le_mul _ hinv (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hlog3 (by positivity)
    _ = 32 * C₃₁ * 8 ^ k * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * (L ^ (4 * C) * L ^ 3) := by
        rw [hTR]; ring

private lemma sabs_pt_le127 {x A₀ : ℝ} {N : ℤ} {Y a' b' m r n s : ℕ}
    {η ψ : ℝ → ℝ} {h α βc : ℕ → ℂ}
    (hN : N ≠ 0) (hY : 1 ≤ Y) (hL1 : 1 ≤ Real.log x) (hA₀ : 0 < A₀)
    (hη : IsBump η) (hψ : IsCutoff ψ) (hh : ∀ u, ‖h u‖ ≤ 1)
    (hab : |(b' : ℤ) - (a' : ℤ)| ≤ 4 * (Y : ℤ)) :
    (if Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧
        Nat.Coprime m s ∧ Nat.Coprime r n then
      ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
        α m * star (α r) * βc n * star (βc s) *
        Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
    else 0) ≤
    (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = ((b' : ℤ) - (a' : ℤ)) * N
      then ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ else 0) +
    (16 * Real.log x ^ (3 * A₀) / (Y : ℝ)) *
      ∑ t₀ ∈ Finset.Ioo (-((5 * Y : ℕ) : ℤ)) ((5 * Y : ℕ) : ℤ),
        if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t₀ * N
        then ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ else 0 := by
  set L := Real.log x
  set H₀ : ℝ := 16 * L ^ (3 * A₀) / (Y : ℝ)
  set Tset := Finset.Ioo (-((5 * Y : ℕ) : ℤ)) ((5 * Y : ℕ) : ℤ)
  set w : ℝ := ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖
  set t' : ℤ := (b' : ℤ) * m * n - (a' : ℤ) * r * s
  have hLpos : 0 < L := by linarith
  have hH₀0 : 0 ≤ H₀ := by positivity
  have hw0 : 0 ≤ w := by positivity
  have hD0 : 0 ≤ (if t' = ((b' : ℤ) - (a' : ℤ)) * N then w else 0) := by
    split_ifs <;> simp [hw0]
  have hW0 : 0 ≤ H₀ * ∑ t₀ ∈ Tset, if t' = t₀ * N then w else 0 :=
    mul_nonneg hH₀0 (Finset.sum_nonneg fun _ _ => by split_ifs <;> simp [hw0])
  by_cases hcond : Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧
      Nat.Coprime m s ∧ Nat.Coprime r n
  · simp only [eq_true hcond, ↓reduceIte]
    have hηa := hη.2.2 ((a' : ℝ) / (Y : ℝ))
    have hηb := hη.2.2 ((b' : ℝ) / (Y : ℝ))
    have hcoeff : ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
        h a' * star (h b') * α m * star (α r) * βc n * star (βc s)‖ ≤ w := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
        abs_of_nonneg hηa.1, abs_of_nonneg hηb.1]
      have hηη : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) ≤ 1 := by
        nlinarith only [hηa.1, hηa.2, hηb.1, hηb.2]
      have hhh : ‖h a'‖ * ‖h b'‖ ≤ 1 := by
        have h1 := hh a'; have h2 := hh b'; have h3 := norm_nonneg (h a'); have h4 := norm_nonneg (h b')
        nlinarith only [h1, h2, h3, h4]
      have h1 : (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ))) * (‖h a'‖ * ‖h b'‖) ≤ 1 := by
        have hη0 : 0 ≤ η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) := mul_nonneg hηa.1 hηb.1
        have hh0 : 0 ≤ ‖h a'‖ * ‖h b'‖ := by positivity
        nlinarith only [hηη, hhh, hη0, hh0]
      calc η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ * ‖h b'‖ *
            ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖
          = ((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ))) * (‖h a'‖ * ‖h b'‖)) * w := by
              simp only [w]; ring
        _ ≤ 1 * w := mul_le_mul_of_nonneg_right h1 hw0
        _ = w := one_mul _
    have hsplit := KcShiftSharp.Wrap.arc_split_shift (x := x) (A₀ := A₀) hN hY hψ.2.1 t' a' b' hab
    have hHmin_eq : Hmin x N ψ A₀ Y t' a' b' =
        (if t' = ((b' : ℤ) - (a' : ℤ)) * N then (1 : ℂ) else 0) -
          Hmaj x N ψ A₀ Y t' a' b' := eq_sub_of_add_eq' hsplit
    have hHmin_le : ‖Hmin x N ψ A₀ Y t' a' b'‖ ≤
        (if t' = ((b' : ℤ) - (a' : ℤ)) * N then (1 : ℝ) else 0) +
          ‖Hmaj x N ψ A₀ Y t' a' b'‖ := by
      rw [hHmin_eq]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖if t' = ((b' : ℤ) - (a' : ℤ)) * N then (1 : ℂ) else 0‖ =
          if t' = ((b' : ℤ) - (a' : ℤ)) * N then (1 : ℝ) else 0 := by
        split_ifs <;> simp
      rw [h1]
    have hHmaj_le : w * ‖Hmaj x N ψ A₀ Y t' a' b'‖ ≤
        H₀ * ∑ t₀ ∈ Tset, if t' = t₀ * N then w else 0 := by
      have hH := HA.norm_Hmaj_le hψ hN hY hL1 hA₀ t' a' b'
      split_ifs at hH with hNt_small
      · obtain ⟨hNt, hsmall⟩ := hNt_small
        set t₀ := t' / N
        have htN : t' = t₀ * N := (Int.ediv_mul_cancel hNt).symm
        have htI : t₀ ∈ Tset := by
          rw [abs_lt] at hsmall
          refine Finset.mem_Ioo.mpr ⟨?_, ?_⟩
          · have : (-((5 * Y : ℕ) : ℤ) : ℝ) < ((t₀ : ℤ) : ℝ) := by
              push_cast; linarith only [hsmall.1]
            exact_mod_cast this
          · have : ((t₀ : ℤ) : ℝ) < (((5 * Y : ℕ) : ℤ) : ℝ) := by
              push_cast; linarith only [hsmall.2]
            exact_mod_cast this
        have hsingle := Finset.single_le_sum
          (f := fun z : ℤ => if t' = z * N then w else 0)
          (fun _ _ => by split_ifs <;> simp [hw0]) htI
        have hsingle' : w ≤ ∑ z ∈ Tset, if t' = z * N then w else 0 := by
          simpa only [eq_true htN, ↓reduceIte] using hsingle
        calc w * ‖Hmaj x N ψ A₀ Y t' a' b'‖
            ≤ w * H₀ := mul_le_mul_of_nonneg_left hH hw0
          _ = H₀ * w := mul_comm _ _
          _ ≤ H₀ * ∑ z ∈ Tset, if t' = z * N then w else 0 :=
              mul_le_mul_of_nonneg_left hsingle' hH₀0
      · exact (mul_nonpos_of_nonneg_of_nonpos hw0 hH).trans hW0
    rw [norm_mul]
    calc ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
            α m * star (α r) * βc n * star (βc s)‖ * ‖Hmin x N ψ A₀ Y t' a' b'‖
        ≤ w * ((if t' = ((b' : ℤ) - (a' : ℤ)) * N then (1 : ℝ) else 0) +
            ‖Hmaj x N ψ A₀ Y t' a' b'‖) :=
          mul_le_mul hcoeff hHmin_le (norm_nonneg _) hw0
      _ = (if t' = ((b' : ℤ) - (a' : ℤ)) * N then w else 0) +
            w * ‖Hmaj x N ψ A₀ Y t' a' b'‖ := by
          rw [mul_add]; split_ifs <;> ring
      _ ≤ (if t' = ((b' : ℤ) - (a' : ℤ)) * N then w else 0) +
            H₀ * ∑ t₀ ∈ Tset, if t' = t₀ * N then w else 0 := by
          linarith only [hHmaj_le]
  · simp only [eq_false hcond, ↓reduceIte]; linarith only [hD0, hW0]

private lemma sabs_pair_bound127 {x ζ A₀ Kp : ℝ} {N : ℤ} {a b c₂ d₂ Y a' b' : ℕ}
    {η ψ : ℝ → ℝ} {h α βc : ℕ → ℂ}
    (hN : N ≠ 0) (hY : 1 ≤ Y) (hL1 : 1 < Real.log x) (hA₀ : 0 < A₀) (hKp0 : 0 ≤ Kp)
    (hη : IsBump η) (hψ : IsCutoff ψ) (hh : ∀ u, ‖h u‖ ≤ 1)
    (ha4 : a' ≤ 4 * Y) (hb4 : b' ≤ 4 * Y)
    (hcore : Nat.Coprime a' b' → ∀ t₀ : ℤ,
      (∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
        if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t₀ * N
        then ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ else 0) ≤ Kp) :
    let I₁ := (Finset.Ioc a b).filter
      (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs)
    let I₂ := Finset.Ioc c₂ d₂
    (∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      if Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧
          Nat.Coprime m s ∧ Nat.Coprime r n then
        ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
          α m * star (α r) * βc n * star (βc s) *
          Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
      else 0) ≤
    161 * Real.log x ^ (3 * A₀) * Kp := by
  intro I₁ I₂
  set L := Real.log x
  have hLpos : 0 < L := by linarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  set I₁' := Finset.Ioc a b
  set H₀ : ℝ := 16 * L ^ (3 * A₀) / (Y : ℝ) with hH₀
  have hH₀0 : 0 ≤ H₀ := by positivity
  set Tset := Finset.Ioo (-((5 * Y : ℕ) : ℤ)) ((5 * Y : ℕ) : ℤ)
  by_cases hcop : Nat.Coprime a' b'
  · have hab : |(b' : ℤ) - (a' : ℤ)| ≤ 4 * (Y : ℤ) := by rw [abs_le]; omega
    set w : ℕ → ℕ → ℕ → ℕ → ℝ := fun m r n s => ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖
    have hw0 : ∀ m r n s, 0 ≤ w m r n s := fun _ _ _ _ => by positivity
    let ub : ℕ → ℕ → ℕ → ℕ → ℝ := fun m r n s =>
      (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = ((b' : ℤ) - (a' : ℤ)) * N
        then w m r n s else 0) +
      H₀ * ∑ t₀ ∈ Tset,
        if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t₀ * N then w m r n s else 0
    have hnn : ∀ m r n s : ℕ, 0 ≤ ub m r n s := fun m r n s => by
      exact add_nonneg (by split_ifs <;> simp [hw0])
        (mul_nonneg hH₀0 (Finset.sum_nonneg fun _ _ => by split_ifs <;> simp [hw0]))
    have hsub1 : I₁ ⊆ I₁' := Finset.filter_subset _ _
    have hsum_le :
        (∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          if Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧
              Nat.Coprime m s ∧ Nat.Coprime r n then
            ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
              α m * star (α r) * βc n * star (βc s) *
              Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
          else 0) ≤
        (∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
          if (b' : ℤ) * m * n - (a' : ℤ) * r * s = ((b' : ℤ) - (a' : ℤ)) * N
          then w m r n s else 0) +
        H₀ * ∑ t₀ ∈ Tset, ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
          if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t₀ * N then w m r n s else 0 := by
      calc _ ≤ ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, ub m r n s :=
            Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun r _ =>
              Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun s _ =>
                sabs_pt_le127 hN hY hL1.le hA₀ hη hψ hh hab
        _ ≤ ∑ m ∈ I₁', ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, ub m r n s :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun m _ _ =>
              Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun n _ =>
                Finset.sum_nonneg fun s _ => hnn m r n s
        _ ≤ ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂, ub m r n s :=
            Finset.sum_le_sum fun m _ =>
              Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun r _ _ =>
                Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun s _ => hnn m r n s
        _ = (∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
              if (b' : ℤ) * m * n - (a' : ℤ) * r * s = ((b' : ℤ) - (a' : ℤ)) * N
              then w m r n s else 0) +
            H₀ * ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂, ∑ t₀ ∈ Tset,
              if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t₀ * N then w m r n s else 0 := by
            dsimp only [ub]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = _ := by
            congr 2
            exact HA.sum4_comm I₁' I₂ Tset
              (fun m r n s t₀ => if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t₀ * N
                then w m r n s else 0)
    have hdiag := hcore hcop ((b' : ℤ) - (a' : ℤ))
    have hwin : H₀ * ∑ t₀ ∈ Tset, ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
          (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t₀ * N then w m r n s else 0) ≤
        160 * L ^ (3 * A₀) * Kp := by
      have h1 : ∑ t₀ ∈ Tset, ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
            (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t₀ * N then w m r n s else 0) ≤
          (Tset.card : ℝ) * Kp := by
        calc _ ≤ ∑ _t₀ ∈ Tset, Kp := Finset.sum_le_sum fun t₀ _ => hcore hcop t₀
          _ = (Tset.card : ℝ) * Kp := by rw [Finset.sum_const, nsmul_eq_mul]
      calc H₀ * _ ≤ H₀ * ((Tset.card : ℝ) * Kp) := mul_le_mul_of_nonneg_left h1 hH₀0
        _ ≤ H₀ * ((10 * (Y : ℝ)) * Kp) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (card_Ioo_5Y127 Y hY) hKp0) hH₀0
        _ = 160 * L ^ (3 * A₀) * Kp := by rw [hH₀]; field_simp [hYpos.ne']; ring
    have hL3A : 1 ≤ L ^ (3 * A₀) := Real.one_le_rpow hL1.le (by positivity)
    have hKp_le : Kp ≤ L ^ (3 * A₀) * Kp := le_mul_of_one_le_left hKp0 hL3A
    linarith only [hsum_le, hdiag, hwin, hKp_le]
  · have hzero : (∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        if Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧
            Nat.Coprime m s ∧ Nat.Coprime r n then
          ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
            α m * star (α r) * βc n * star (βc s) *
            Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
        else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp only [eq_false hcop, false_and, ↓reduceIte]
    rw [hzero]
    positivity

private lemma sabsPrim127_at_x {C₃₁ : ℝ} (hC31 : 0 < C₃₁)
    (h31 : ∀ T : ℕ, 3 ≤ T → ∀ a k ℓ : ℕ, Squarefree a →
      a.primeFactors.card = k → ℓ ∣ a → 1 ≤ ℓ → (ℓ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) → ∀ u₀ : ℤ,
      ∑ u ∈ (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (ℓ : ℤ) = u₀ % (ℓ : ℤ)),
          ((u.divisors.card : ℝ) ^ 2) ≤
        C₃₁ * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3)
    {x δ ε₁ θ₂ ζ C B₀ A₀ ζβ : ℝ} {N : ℤ} {k M₁ M₂ a b c₂ d₂ Y : ℕ}
    {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {h α βc : ℕ → ℂ}
    (hδ0 : 0 < δ) (hA₀ : 0 < A₀) (hB4 : 4 ≤ B₀) (hk : 1 ≤ k)
    (hη : IsBump η) (hψ : IsCutoff ψ) (hh : ∀ u, ‖h u‖ ≤ 1)
    (hx3 : 3 ≤ x) (hL20 : Real.exp 20 ≤ Real.log x) (hL30 : 30 ≤ Real.log x)
    (hLk : 32 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x)
    (hx35 : x ^ (3 / 5 : ℝ) ≤ x / 100)
    (hN : N ≠ 0) (hN35 : (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ))
    (hD : TIIData127 x N k lam B₀ δ ε₁ θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α βc)
    (hY : 1 ≤ Y) :
    SabsPrim127 x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc ≤
      (82432 * C₃₁ * (8 : ℝ) ^ k * (900 : ℝ) ^ k) * VmassR x N k lam ^ 2 *
        ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (4 * C + 3 * A₀ + 3) := by
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set L := Real.log x with hLdef
  have hL1 : 1 < L := by linarith
  have hLpos : 0 < L := by linarith
  have hB0pos : 0 < B₀ := by linarith
  have hNx : (N.natAbs : ℝ) ≤ x := by linarith
  obtain ⟨hF, hM₁, hM₂, hX34, hXle, hMa, _, hMb, hMc, _, hMd, hα, hβ, _, _⟩ := hD
  have hM₂δ : x ^ δ ≤ (M₂ : ℝ) := (le_max_left _ _).trans hM₂
  have hM₁1 : 1 ≤ M₁ := by
    have : (1 : ℝ) ≤ (M₁ : ℝ) := (Real.one_le_rpow hx1 hδ0.le).trans hM₁
    exact_mod_cast this
  have hM₂1 : 1 ≤ M₂ := by
    have : (1 : ℝ) ≤ (M₂ : ℝ) := (Real.one_le_rpow hx1 hδ0.le).trans hM₂δ
    exact_mod_cast this
  set T := 4 * M₁ * M₂ with hTdef
  have hT3 : 3 ≤ T := by
    rw [hTdef, mul_assoc]
    have hM12 : 1 ≤ M₁ * M₂ := Nat.mul_pos hM₁1 hM₂1
    omega
  have hTR : (T : ℝ) = 4 * ((M₁ : ℝ) * (M₂ : ℝ)) := by rw [hTdef]; push_cast; ring
  have hmn : ∀ m ∈ Finset.Ioc a b, ∀ n ∈ Finset.Ioc c₂ d₂, 1 ≤ m * n ∧ m * n ≤ T := by
    intro m hm n hn
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul (by omega) (by omega)
      _ = T := by ring
  have hlogT : Real.log (T : ℝ) ≤ 2 * L := by
    have hT0 : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    have hx4 : 4 ≤ x := by
      have h1 := Real.add_one_le_exp L
      rw [hLdef, Real.exp_log hxpos] at h1
      linarith only [h1, hL30]
    have hle : (T : ℝ) ≤ x ^ 2 := by rw [hTR]; nlinarith only [hXle, hx4]
    calc Real.log (T : ℝ) ≤ Real.log (x ^ 2) := Real.log_le_log hT0 hle
      _ = 2 * L := by rw [Real.log_pow]; push_cast; ring
  have hAT : ∀ a' ∈ AYR x N k lam Y, (a' : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) := by
    intro a' ha'
    have h1 := HA.AY_le_exp hF hB0pos hL1 (AYR_subset_AY127' hF hB0pos hL1 hY ha')
    have h2 : 2 * (k : ℝ) * L ^ θ₂ ≤ L * (3 / 32) := by linarith only [hLk, hLpos]
    have h3 : Real.exp (2 * (k : ℝ) * L ^ θ₂) ≤ x ^ (3 / 32 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos]; exact Real.exp_le_exp.mpr h2
    have h4 : x ^ (3 / 32 : ℝ) = (x ^ (3 / 4 : ℝ)) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_mul hxpos.le]; norm_num
    have h5 : (x ^ (3 / 4 : ℝ)) ^ (1 / 8 : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) := by
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      rw [hTR]
      have hM0 : (0 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
      linarith only [hX34, hM0]
    linarith only [h1, h3, h4, h5]
  have hk5 : Real.exp (2 * lam k) ≤ 5 * x := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hLθ : 0 ≤ L ^ θ₂ := by positivity
    have h2k : 2 * L ^ θ₂ ≤ 32 * (k : ℝ) * L ^ θ₂ :=
      mul_le_mul_of_nonneg_right (by linarith) hLθ
    have h2 : 2 * lam k ≤ L := by linarith [hF.2.1, hLk]
    calc Real.exp (2 * lam k) ≤ Real.exp L := Real.exp_le_exp.mpr h2
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith
  have hV2 : 1 ≤ (900 : ℝ) ^ k * VmassR x N k lam ^ 2 := by
    have hVold := markSet_sum_inv_ge_24_127 (N := N) hF hB4 hL20 hL30 hk5
    have hV := VmassR_lower hx3 hN hNx hF hB4 hL30 hVold
    have h1 : (((1 : ℝ) / 30) ^ k) ^ 2 ≤ VmassR x N k lam ^ 2 :=
      pow_le_pow_left₀ (by positivity) hV 2
    have h2 : (900 : ℝ) ^ k * (((1 : ℝ) / 30) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
    calc (1 : ℝ) = (900 : ℝ) ^ k * (((1 : ℝ) / 30) ^ k) ^ 2 := h2.symm
      _ ≤ (900 : ℝ) ^ k * VmassR x N k lam ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
  set Kp : ℝ := 32 * C₃₁ * (8 : ℝ) ^ k * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * L ^ (4 * C + 3) with hKp
  have hKp0 : 0 ≤ Kp := by positivity
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hcardAY : ((AYR x N k lam Y).card : ℝ) ≤ 4 * (Y : ℝ) := by
    have h1 : (AYR x N k lam Y).card ≤ (Finset.Icc Y (4 * Y)).card := by
      unfold AYR; exact Finset.card_filter_le _ _
    rw [Nat.card_Icc] at h1
    have : (AYR x N k lam Y).card ≤ 4 * Y := by omega
    exact_mod_cast this
  have hLcomb : L ^ (3 * A₀) * L ^ (4 * C + 3) = L ^ (4 * C + 3 * A₀ + 3) := by
    rw [← Real.rpow_add hLpos]; congr 1; ring
  unfold SabsPrim127
  calc _ ≤ ∑ _a' ∈ AYR x N k lam Y, ∑ _b' ∈ AYR x N k lam Y, (161 * L ^ (3 * A₀) * Kp) := by
        refine Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => ?_
        obtain ⟨⟨_, ha4⟩, _, _, _⟩ := HA.AY_facts hF hB0pos hL1 (AYR_subset_AY127' hF hB0pos hL1 hY ha')
        obtain ⟨⟨_, hb4⟩, _, _, _⟩ := HA.AY_facts hF hB0pos hL1 (AYR_subset_AY127' hF hB0pos hL1 hY hb')
        exact sabs_pair_bound127 hN hY hL1 hA₀ hKp0 hη hψ hh ha4 hb4 fun hcop t₀ =>
          sabs_fixed_pair127 hC31 h31 hF hB0pos hL1 hT3 hmn hlogT hα hβ hY ha' hb' hcop
            (hAT a' ha') (hAT b' hb') t₀
    _ = ((AYR x N k lam Y).card : ℝ) ^ 2 * (161 * L ^ (3 * A₀) * Kp) := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
    _ ≤ (4 * (Y : ℝ)) ^ 2 * (161 * L ^ (3 * A₀) * Kp) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardAY 2) (by positivity)
    _ = 82432 * C₃₁ * (8 : ℝ) ^ k * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          (L ^ (3 * A₀) * L ^ (4 * C + 3)) := by
        rw [hKp]; field_simp [hYpos.ne']; ring
    _ = 82432 * C₃₁ * (8 : ℝ) ^ k * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (4 * C + 3 * A₀ + 3) := by rw [hLcomb]
    _ ≤ 82432 * C₃₁ * (8 : ℝ) ^ k * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (4 * C + 3 * A₀ + 3) * ((900 : ℝ) ^ k * VmassR x N k lam ^ 2) :=
        le_mul_of_one_le_right (by positivity) hV2
    _ = (82432 * C₃₁ * (8 : ℝ) ^ k * (900 : ℝ) ^ k) * VmassR x N k lam ^ 2 *
          ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (4 * C + 3 * A₀ + 3) := by ring

private lemma sabsPrim127_bound :
    ∀ (θ₂ ζ ι ϱ δ C E ε₁ ζβ : ℝ) (k : ℕ), ParamHyp127 θ₂ ζ ι ϱ δ C E ε₁ ζβ k →
    ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
    ∃ Cs : ℝ, 0 < Cs ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
    ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α βc : ℕ → ℂ),
      TIIData127 x N k lam (B0127 C E ζ ζβ ι ϱ ε₁ k) δ ε₁ θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α βc →
    ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
    ∀ Y : ℕ, 1 ≤ Y → (AYR x N k lam Y).Nonempty →
      SabsPrim127 x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α βc ≤
        Cs * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          Real.log x ^ (4 * C + 3 * A0127 C E ζ ζβ ι ϱ k + 3) := by
  intro θ₂ ζ ι ϱ δ C E ε₁ ζβ k hP η ψ hη hψ
  have hP' := hP
  obtain ⟨hθ₂0, hθ₂h, hθ₂ζ, _hζ1, _hζ56, _hι0, _hθιϱ, _hϱ1, hδ0, _hδ1, _hC, _hE,
    hε10, _hε1δ, _hζβ, _hF, hk, _hιk⟩ := hP'
  obtain ⟨_, _, _, _, _, hA0_gt1, _, _, hB36, _, _, _, _, _⟩ := paramHyp127_facts hP
  set A₀ := A0127 C E ζ ζβ ι ϱ k
  set B₀ := B0127 C E ζ ζβ ι ϱ ε₁ k
  have hA₀ : 0 < A₀ := by linarith
  have hB4 : 4 ≤ B₀ := by linarith
  obtain ⟨C₃₁, hC31, h31⟩ := HA.tau_sq_prog
  set Cs : ℝ := 82432 * C₃₁ * (8 : ℝ) ^ k * (900 : ℝ) ^ k
  have hCs : 0 < Cs := by positivity
  obtain ⟨xR, hxR_3, hxR⟩ := x_large_127 (k := k) hδ0 hε10 hθ₂0 hθ₂h hθ₂ζ hk
  have hθ₂1 : θ₂ < 1 := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set L_extra : ℝ := (32 * (k : ℝ)) ^ (1 / (1 - θ₂))
  set x₀ : ℝ := max xR (Real.exp L_extra)
  have hx₀3 : 3 ≤ x₀ := le_trans hxR_3 (le_max_left _ _)
  refine ⟨Cs, hCs, x₀, hx₀3, fun x hx N hN hN35 lam M₁ M₂ a b c₂ d₂ α βc hD h hh Y hY _hne => ?_⟩
  have hxR' : xR ≤ x := le_trans (le_max_left _ _) hx
  have hxE' : Real.exp L_extra ≤ x := le_trans (le_max_right _ _) hx
  have hx3 : 3 ≤ x := le_trans hx₀3 hx
  have hxpos : 0 < x := by linarith
  obtain ⟨hL20, hL30, _, _, _, hx35, _⟩ := hxR x hxR'
  have hL1 : 1 < Real.log x := by linarith
  have hL_extra : L_extra ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]; exact hxE'
  have hLk : 32 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x := by
    have h1 := HA.rpow_gap (a := θ₂) (b := 1) (K := 32 * (k : ℝ)) hθ₂1 (by positivity) hL1.le hL_extra
    rwa [Real.rpow_one] at h1
  exact sabsPrim127_at_x hC31 h31 hδ0 hA₀ hB4 hk hη hψ hh hx3 hL20 hL30 hLk hx35 hN hN35 hD hY

/-! ## Section 4: Main theorem `lem93Shift127` -/

private lemma lem93_combine127 {x ι A₀ B₀ C E Cs : ℝ} {N : ℤ} {k M₁ M₂ a b c₂ d₂ Y : ℕ}
    {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {h α βc : ℕ → ℂ} {ζ : ℝ}
    (hL1 : 1 < Real.log x) (hι1 : ι < 1) (hCs : 0 < Cs)
    (hFam1 : B₀ * Real.log (Real.log x) ≤ lam 1)
    (hB_exp : ι + 1 + (4 * C + 3 * A₀ + 3) + E ≤ B₀)
    (h1 : ‖SminPrimR x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc -
        ∑ r ∈ DyadicR x ι lam Y,
          ((VmassR x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairTDR x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r)‖ ≤
      30 * (k : ℝ) * ((Jpar x ι : ℝ) ^ 2 + (Jpar x ι : ℝ) * (8 * Real.log x + 6)) *
        Real.exp (-(lam 1)) * SabsPrim127 x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc)
    (h2 : SabsPrim127 x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc ≤
      Cs * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
        Real.log x ^ (4 * C + 3 * A₀ + 3)) :
    ‖SminPrimR x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc -
        ∑ r ∈ DyadicR x ι lam Y,
          ((VmassR x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairTDR x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r)‖ ≤
      450 * (k : ℝ) * Cs * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
        Real.log x ^ (-E) := by
  set L := Real.log x
  set J := Jpar x ι
  have hLpos : 0 < L := by linarith
  have hJle : (J : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg hLpos.le _)
  have hJpoly : (J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6) ≤ 15 * L ^ (ι + 1) := by
    have hJ2 : (J : ℝ) ^ 2 ≤ L ^ (ι + 1) := by
      calc (J : ℝ) ^ 2 ≤ (L ^ ι) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJle 2
        _ = L ^ (ι + ι) := by rw [Real.rpow_add hLpos]; ring
        _ ≤ L ^ (ι + 1) := Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
    have hJL : (J : ℝ) * (8 * L + 6) ≤ L ^ ι * (14 * L) :=
      mul_le_mul hJle (by linarith) (by positivity) (by positivity)
    have e : L ^ ι * (14 * L) = 14 * L ^ (ι + 1) := by
      rw [Real.rpow_add hLpos, Real.rpow_one]; ring
    linarith
  have hexp : Real.exp (-(lam 1)) ≤ L ^ (-B₀) := exp_neg_le_rpow_shift hLpos hFam1
  have hLpow : L ^ (ι + 1) * L ^ (-B₀) * L ^ (4 * C + 3 * A₀ + 3) ≤ L ^ (-E) := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
  have hSabs0 : 0 ≤ SabsPrim127 x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc := by
    unfold SabsPrim127
    refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
    split_ifs <;> [exact norm_nonneg _; exact le_rfl]
  have hpref : 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) ≤
      450 * (k : ℝ) * (L ^ (ι + 1) * L ^ (-B₀)) := by
    have hstep := mul_le_mul (mul_le_mul_of_nonneg_left hJpoly (by positivity : 0 ≤ 30 * (k : ℝ)))
      hexp (Real.exp_pos _).le (by positivity)
    linarith
  calc _ ≤ 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) *
            SabsPrim127 x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc := h1
    _ ≤ (450 * (k : ℝ) * (L ^ (ι + 1) * L ^ (-B₀))) *
          (Cs * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
            L ^ (4 * C + 3 * A₀ + 3)) :=
        mul_le_mul hpref h2 hSabs0 (by positivity)
    _ = 450 * (k : ℝ) * Cs * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          (L ^ (ι + 1) * L ^ (-B₀) * L ^ (4 * C + 3 * A₀ + 3)) := by ring
    _ ≤ 450 * (k : ℝ) * Cs * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (-E) :=
        mul_le_mul_of_nonneg_left hLpow (by positivity)

theorem lem93Shift127 : L93Sabs127Stmt := by
  intro θ₂ ζ ι ϱ δ C E ε₁ ζβ k hP η ψ hη hψ
  have hP' := hP
  obtain ⟨hθ₂0, hθ₂h, hθ₂ζ, _hζ1, _hζ56, hι0, hθιϱ, hϱ1, hδ0, _hδ1, hC, hE,
    hε10, _hε1δ, _hζβ, _hF, hk, _hιk⟩ := hP'
  obtain ⟨_, _, _, _, _, hA0_gt1, _, _, hB36, _, _, hB1, _, _⟩ := paramHyp127_facts hP
  set A₀ := A0127 C E ζ ζβ ι ϱ k
  set B₀ := B0127 C E ζ ζβ ι ϱ ε₁ k
  have hB4 : 4 ≤ B₀ := by linarith only [hB36]
  have hB0pos : 0 < B₀ := by linarith only [hB36]
  obtain ⟨Cs, hCs, x_sabs, hx_sabs3, hsabs_app⟩ :=
    sabsPrim127_bound θ₂ ζ ι ϱ δ C E ε₁ ζβ k hP η ψ hη hψ
  obtain ⟨xR, hxR_3, hxR⟩ := x_large_127 (k := k) hδ0 hε10 hθ₂0 hθ₂h hθ₂ζ hk
  set x₀ : ℝ := max (max x_sabs xR) (max 4 ((2 : ℝ) ^ (1 / δ)))
  have hx₀3 : 3 ≤ x₀ := le_trans hx_sabs3 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨450 * (k : ℝ) * Cs, by positivity, x₀, hx₀3, ?_⟩
  intro x hx N hN hN35 lam M₁ M₂ a b c₂ d₂ α βc hD h hh Y hY1 hAYne
  have hx_sabs' : x_sabs ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxR' : xR ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx4 : (4 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx2d : (2 : ℝ) ^ (1 / δ) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx3 : 3 ≤ x := le_trans hx₀3 hx
  have hxpos : 0 < x := by linarith only [hx3]
  obtain ⟨hL20, hL30, _hLζ, hL10, _, hx35, _⟩ := hxR x hxR'
  set L := Real.log x with hLdef
  have hL1 : 1 < L := by linarith only [hL30]
  have hNx : (N.natAbs : ℝ) ≤ x := by linarith only [hN35, hx35, hxpos]
  have hD' := hD
  obtain ⟨hF, hM₁, _hM₂, _hX34, hX1, hMa, _, hb, hMc, _, hd, _, _, _, _⟩ := hD'
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetR x N k lam i) (markSetR x N k lam j) :=
    fun i j hij => markSetR_disjoint hF hB0pos hL1 hij
  have hlam : 0 < lam 1 := HA.lam_one_pos hF hB0pos hL1
  have hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1) := fun i =>
    HA.lam_one_le hF hB0pos hL1 _ (by omega) (by omega)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk5 : Real.exp (2 * lam k) ≤ 5 * x := by
    have hLθ : 0 ≤ L ^ θ₂ := by positivity
    have h2 : 2 * lam k ≤ L := by
      have h2a : 2 * lam k ≤ 2 * L ^ θ₂ := by linarith only [hF.2.1]
      have h2b : 2 * L ^ θ₂ ≤ 2 * (k : ℝ) * L ^ θ₂ := mul_le_mul_of_nonneg_right (by linarith only [hk1]) hLθ
      linarith only [h2a, h2b, hL10, hL30]
    calc Real.exp (2 * lam k) ≤ Real.exp L := Real.exp_le_exp.mpr h2
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith only [hxpos]
  have hVj_lo : ∀ i : Fin k, (1 : ℝ) / 30 ≤ ∑ p ∈ markSetR x N k lam i, (1 : ℝ) / (p : ℝ) :=
    fun i => VmassR_lower_factor hx3 hN hNx hF hB4 hL30
      (markSet_sum_inv_ge_24_127 hF hB4 hL20 hL30 hk5) i
  have hJ1 : 1 ≤ Jpar x ι := by
    unfold Jpar
    exact Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hL1.le hι0.le)
  have hHb : 4 ≤ Nat.floor x := Nat.le_floor (by norm_num; linarith only [hx4])
  have hHx : ((Nat.floor x : ℕ) : ℝ) ≤ x := Nat.floor_le hxpos.le
  have hxδ : 2 ≤ x ^ δ := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ0.ne', Real.rpow_one]
      _ ≤ x ^ δ := Real.rpow_le_rpow (by positivity) hx2d hδ0.le
  have hd2 : d₂ ≤ Nat.floor x := by
    apply Nat.le_floor
    have hM1r : (2 : ℝ) ≤ (M₁ : ℝ) := hxδ.trans hM₁
    have hM2r : (0 : ℝ) ≤ (M₂ : ℝ) := Nat.cast_nonneg _
    have h1 : (d₂ : ℝ) ≤ 2 * (M₂ : ℝ) := by exact_mod_cast hd
    nlinarith only [hM1r, hM2r, h1, hX1]
  have h4Y : 4 * Y ≤ Nat.floor x := by
    apply Nat.le_floor
    obtain ⟨a₀, ha₀⟩ := hAYne
    have ha₀_AY : a₀ ∈ AY x N k lam Y := AYR_subset_AY127' hF hB0pos hL1 hY1 ha₀
    have hYa := (HA.AY_facts hF hB0pos hL1 ha₀_AY).1.1
    have hae := HA.AY_le_exp hF hB0pos hL1 ha₀_AY
    have hYr : (Y : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast hYa
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have hq := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      norm_num at hq; linarith only [hq]
    have h5 : 2 + 2 * (k : ℝ) * L ^ θ₂ ≤ L := by linarith only [hL10, hL30]
    push_cast
    calc 4 * (Y : ℝ) ≤ Real.exp 2 * Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
          mul_le_mul he2 (hYr.trans hae) (by positivity) (by positivity)
      _ = Real.exp (2 + 2 * (k : ℝ) * L ^ θ₂) := (Real.exp_add _ _).symm
      _ ≤ Real.exp L := Real.exp_le_exp.mpr h5
      _ = x := Real.exp_log hxpos
  have h1 := lemma93_dyadic_sum_bound127 (x := x) (N := N) (k := k) (M := M₁) (N₀ := M₂)
    (M₁ := a) (M₂ := b) (N₁ := c₂) (N₂ := d₂) (Y := Y) (Hb := Nat.floor x)
    (ζ := ζ) (ι := ι) (A₀ := A₀) (lam := lam) (η := η) (ψ := ψ)
    hN hHb hHx hk hJ1 hdisj hlam hle hMa hb hMc hd hd2 hY1 h4Y hVj_lo h α βc hAYne
  have h2 := hsabs_app x hx_sabs' N hN hN35 lam M₁ M₂ a b c₂ d₂ α βc hD h hh Y hY1 hAYne
  have h2kι : 2 * ι ≤ 2 * (k : ℝ) * ι := by nlinarith only [hk1, hι0]
  have hB_exp : ι + 1 + (4 * C + 3 * A₀ + 3) + E ≤ B₀ := by
    linarith only [hB1, h2kι, hι0, hC, hE, hA0_gt1]
  have hι1 : ι < 1 := by linarith only [hθ₂0, hθιϱ, hϱ1]
  exact lem93_combine127 hL1 hι1 hCs hF.1 hB_exp h1 h2

end KcShiftCor127
