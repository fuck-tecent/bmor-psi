import Mathlib
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Minor.Defs
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.PrimeList

/-!
# Uniform-in-N Lemma 9.3 dyadic decomposition `lem93AbsX`

Proves `KcShift148.Minor.lem93AbsX : KcShift148.Minor.Lem93AbsXStmt` with `x₀` completely
independent of the shift `N`.

Key uniformity improvements over fixed-shift `L93Core` + `L93`:
- Coprimality of marks to `|N|` is built into `markSetX`, so no `|N| < exp(lam 1)` is needed.
- The reciprocal prime sum lower bound `1/30 ≤ ∑_{p ∈ markSetX i} 1/p` holds uniformly for
  `|N| ≤ x` via `KcShift148.markSetX_inv_sum_ge`.
- From `CoeffsX`, `α m = 0` whenever `¬ Nat.Coprime m N.natAbs`, so filtering `I_M` by
  `Nat.Coprime m N.natAbs` leaves `SminPrimRoughX`, `pairTDX`, and `SabsPrimX` unchanged
  without any `|N| < exp(L^ζ)` hypothesis.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShift148.Minor

open KcShiftTII KcShiftTII.HA KcThm26.MinRed

namespace L93X

variable {x : ℝ} {N : ℤ}

/-- A product of `m` distinct marks from each `markSetX i` is the product of a disjoint union. -/
lemma prodCard_eq_prod_biUnion_s {k : ℕ} {lam : ℕ → ℝ} {m : ℕ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j))
    (S : Fin k → Finset ℕ) (hS : ∀ i, S i ∈ (markSetX x N k lam i).powersetCard m) :
    (∏ i, ∏ p ∈ S i, p) = ∏ p ∈ Finset.univ.biUnion S, p ∧
      (Finset.univ.biUnion S).card = k * m ∧
      ∀ p ∈ Finset.univ.biUnion S, ∃ i, p ∈ markSetX x N k lam i := by
  classical
  have hsub : ∀ i, S i ⊆ markSetX x N k lam i := fun i => (Finset.mem_powersetCard.mp (hS i)).1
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

open Classical in
/-- Properties of a product of `m` distinct marks from each `markSetX i`. -/
lemma prodCard_props_s {k m c : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j))
    (hk : 1 ≤ k) (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1)) :
    (∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (markSetX x N k lam i).powersetCard m) ∧
        c = ∏ i, ∏ p ∈ S i, p) →
      Squarefree c ∧ Nat.Coprime c N.natAbs ∧ c.primeFactors.card = k * m ∧
      (∀ p : ℕ, p.Prime → p ∣ c → ∃ i, p ∈ markSetX x N k lam i) ∧
      Real.exp ((m : ℝ) * lam 1) ≤ (c : ℝ) := by
  rintro ⟨S, hS, rfl⟩
  obtain ⟨heq, hcard, hmem⟩ := prodCard_eq_prod_biUnion_s hdisj S hS
  set U := Finset.univ.biUnion S with hU
  have hprime : ∀ p ∈ U, p.Prime := fun p hp => by
    obtain ⟨i, hi⟩ := hmem p hp; exact (mem_markSetX.mp hi).2.1
  obtain ⟨hsq, hpf⟩ := squarefree_prod_distinct_primes U id hprime (Set.injOn_id _)
  simp only [id, Finset.image_id] at hsq hpf
  rw [heq]
  refine ⟨hsq, ?_, ?_, ?_, ?_⟩
  · refine Nat.Coprime.prod_left fun p hp => ?_
    obtain ⟨i, hi⟩ := hmem p hp
    have h := mem_markSetX.mp hi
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
      have h := mem_markSetX.mp hi
      exact le_trans (Real.exp_le_exp.mpr (hle i)) h.2.2.1.le
    rw [Nat.cast_prod]
    calc Real.exp ((m : ℝ) * lam 1) ≤ Real.exp (((k * m : ℕ) : ℝ) * lam 1) := by
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_right _ hlam.le
          exact_mod_cast Nat.le_mul_of_pos_left m hk
      _ = ∏ _p ∈ U, Real.exp (lam 1) := by
          rw [Finset.prod_const, hcard, ← Real.exp_nat_mul]
      _ ≤ ∏ p ∈ U, (p : ℝ) := prod_le_prod_nonneg (fun _ _ => (Real.exp_pos _).le) hlow

lemma prodCard_le_of_AY_s {k m d Y : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j))
    (hA : (AYX x N k lam Y).Nonempty)
    (hd : ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (markSetX x N k lam i).powersetCard m) ∧
        d = ∏ i, ∏ p ∈ S i, p) :
    d ≤ (4 * Y) ^ (2 * m) := by
  classical
  obtain ⟨a₀, ha₀⟩ := hA
  unfold AYX at ha₀
  obtain ⟨ha₀I, ha₀A⟩ := Finset.mem_filter.mp ha₀
  obtain ⟨f, hf, ha₀eq⟩ := inAX_prod hdisj ha₀A
  obtain ⟨S, hS, rfl⟩ := hd
  have hstep : ∀ i, ∏ p ∈ S i, p ≤ (f i ^ 2) ^ m := by
    intro i
    have hcard := (Finset.mem_powersetCard.mp (hS i)).2
    rw [← hcard]
    refine Finset.prod_le_pow_card _ _ _ fun p hp => ?_
    have hpi := mem_markSetX.mp ((Finset.mem_powersetCard.mp (hS i)).1 hp)
    have hfi := mem_markSetX.mp (hf i)
    have h1 : (p : ℝ) < ((f i ^ 2 : ℕ) : ℝ) := by
      calc (p : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) := hpi.2.2.2.1
        _ = Real.exp (lam ((i : ℕ) + 1)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ < ((f i : ℕ) : ℝ) ^ 2 := by
            apply pow_lt_pow_left₀ hfi.2.2.1 (Real.exp_pos _).le (by norm_num)
        _ = ((f i ^ 2 : ℕ) : ℝ) := by push_cast; ring
    exact_mod_cast h1.le
  calc ∏ i, ∏ p ∈ S i, p ≤ ∏ i, (f i ^ 2) ^ m := Finset.prod_le_prod fun i _ => hstep i
    _ = a₀ ^ (2 * m) := by
          rw [ha₀eq, ← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ => by rw [pow_mul]
    _ ≤ (4 * Y) ^ (2 * m) := Nat.pow_le_pow_left (Finset.mem_Icc.mp ha₀I).2 _

lemma activeProd_mul_prodCard_s {k J b d : ℕ} {lam : ℕ → ℝ} :
    let P := markSetX x N k lam
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧ c = ∏ i, ∏ p ∈ S i, p
    (∃ f : Fin k → ℕ, (∀ i, f i ∈ P i) ∧ b = ∏ i, f i) → isProdCard J d → Nat.Coprime b d →
      isProdCard (J + 1) (b * d) := by
  classical
  intro P isProdCard ⟨f, hf, hb_eq⟩ ⟨S, hS, hd_eq⟩ hcop
  have hfp : ∀ i, (f i).Prime := fun i => (mem_markSetX.mp (hf i)).2.1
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

lemma inFiber_gcd_iff_coprime_s {x y α : ℕ} (hN : N ≠ 0) (hxH : Nat.Coprime x N.natAbs)
    (hdvd : N ∣ (y : ℤ) - (α : ℤ) * (x : ℤ)) :
    Int.gcd (x : ℤ) (((y : ℤ) - (α : ℤ) * (x : ℤ)) / N) = 1 ↔ Nat.Coprime x y := by
  rcases hdvd with ⟨z, hz⟩
  have hdiv : ((y : ℤ) - (α : ℤ) * (x : ℤ)) / N = z := by
    rw [hz, Int.mul_ediv_cancel_left _ hN]
  rw [hdiv]
  have hy_eq : (y : ℤ) = (α : ℤ) * (x : ℤ) + N * z := by linarith
  constructor
  · intro hg
    by_contra hnc
    set p := (Nat.gcd x y).minFac
    have hp_pr : p.Prime := Nat.minFac_prime hnc
    have hp_x : p ∣ x := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left x y)
    have hp_y : p ∣ y := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right x y)
    have hp_Hz : (p : ℤ) ∣ N * z := by
      have : N * z = (y : ℤ) - (α : ℤ) * (x : ℤ) := by linarith
      rw [this]
      exact dvd_sub (Int.natCast_dvd_natCast.mpr hp_y)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_x) _)
    have hpc : Nat.Coprime p N.natAbs := Nat.Coprime.coprime_dvd_left hp_x hxH
    have hp_copH : IsCoprime (p : ℤ) N := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]; simpa using hpc
    have hp_z : (p : ℤ) ∣ z := hp_copH.dvd_of_dvd_mul_left hp_Hz
    have hp_g : p ∣ Int.gcd (x : ℤ) z :=
      Int.dvd_gcd (Int.natCast_dvd_natCast.mpr hp_x) hp_z
    rw [hg] at hp_g
    exact hp_pr.not_dvd_one hp_g
  · intro hcop
    by_contra hng
    set p := (Int.gcd (x : ℤ) z).minFac
    have hp_pr : p.Prime := Nat.minFac_prime hng
    have hp_g : p ∣ Int.gcd (x : ℤ) z := Nat.minFac_dvd _
    have hp_x : p ∣ x := by
      have h1 : (p : ℤ) ∣ (x : ℤ) := dvd_trans (Int.natCast_dvd_natCast.mpr hp_g) (Int.gcd_dvd_left _ _)
      exact Int.natCast_dvd_natCast.mp h1
    have hp_z : (p : ℤ) ∣ z := dvd_trans (Int.natCast_dvd_natCast.mpr hp_g) (Int.gcd_dvd_right _ _)
    have hp_y : p ∣ y := by
      have h1 : (p : ℤ) ∣ (y : ℤ) := by
        rw [hy_eq]
        exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_x) _) (dvd_mul_of_dvd_right hp_z _)
      exact Int.natCast_dvd_natCast.mp h1
    exact hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_x hp_y)

lemma isCoprime_N_of {c : ℕ} (h : Nat.Coprime c N.natAbs) : IsCoprime (c : ℤ) N := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]; simpa using h

lemma prodCard_div_activeProd_s {k J c b : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j))
    (hk : 1 ≤ k) (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1)) :
    let P := markSetX x N k lam
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧ c = ∏ i, ∏ p ∈ S i, p
    isProdCard (J + 1) c → (∃ f : Fin k → ℕ, (∀ i, f i ∈ P i) ∧ b = ∏ i, f i) → b ∣ c →
      isProdCard J (c / b) ∧ Nat.Coprime b (c / b) := by
  classical
  intro P isProdCard hc ⟨f, hf, hb_eq⟩ hbc
  obtain ⟨hsq_c, _, _, _, _⟩ := prodCard_props_s hdisj hk hlam hle hc
  rcases hc with ⟨S, hS, hc_eq⟩
  have hcop : Nat.Coprime b (c / b) := by
    have hmul : b * (c / b) = c := Nat.mul_div_cancel' hbc
    rw [← hmul] at hsq_c
    exact (Nat.squarefree_mul_iff.mp hsq_c).1
  have hfj_mem : ∀ i, f i ∈ S i := by
    intro i
    have hfp : (f i).Prime := (mem_markSetX.mp (hf i)).2.1
    have hdc : f i ∣ c :=
      dvd_trans (by rw [hb_eq]; exact Finset.dvd_prod_of_mem f (Finset.mem_univ i)) hbc
    rw [hc_eq] at hdc
    rcases prime_dvd_finset_prod hfp hdc with ⟨i', _, hdvd'⟩
    rcases prime_dvd_finset_prod hfp hdvd' with ⟨p, hpS, hp_dvd⟩
    have hpP := (Finset.mem_powersetCard.mp (hS i')).1 hpS
    have hp_pr := (mem_markSetX.mp hpP).2.1
    have hp_eq : f i = p := (Nat.prime_dvd_prime_iff_eq hfp hp_pr).mp hp_dvd
    have hi_eq : i = i' := by
      by_contra hne
      have hfi' : f i ∈ markSetX x N k lam i' := by rw [hp_eq]; exact hpP
      exact Finset.disjoint_left.mp (hdisj i i' hne) (hf i) hfi'
    subst hi_eq; rw [hp_eq]; exact hpS
  have hprod_eq : b * (∏ i, ∏ p ∈ (S i).erase (f i), p) = c := by
    rw [hb_eq, hc_eq, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => Finset.mul_prod_erase (S i) id (hfj_mem i)
  have hb_pos : 0 < b := by
    rw [hb_eq]; exact Finset.prod_pos fun i _ => (mem_markSetX.mp (hf i)).2.1.pos
  have hdiv_eq : c / b = ∏ i, ∏ p ∈ (S i).erase (f i), p := by
    rw [← hprod_eq, Nat.mul_div_cancel_left _ hb_pos]
  refine ⟨⟨fun i => (S i).erase (f i), fun i => ?_, hdiv_eq⟩, hcop⟩
  rcases Finset.mem_powersetCard.mp (hS i) with ⟨hSP, hScard⟩
  refine Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hSP, ?_⟩
  rw [Finset.card_erase_of_mem (hfj_mem i), hScard]; omega

open Classical in
/-- Union bound over the prime lists of `markSetX`. -/
lemma primeList_union_bound_s {Hb k J Y M_bad : ℕ} {lam : ℕ → ℝ}
    (hH : 4 ≤ Hb) (hHx : (Hb : ℝ) ≤ x) (hk : 1 ≤ k) (hJ : 1 ≤ J) (hM_pos : 1 ≤ M_bad)
    (hM_le : M_bad ≤ 16 * Hb ^ 4)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j))
    (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1))
    (hVj_lo : ∀ i : Fin k, (1 : ℝ) / 30 ≤ ∑ p ∈ markSetX x N k lam i, (1 : ℝ) / (p : ℝ)) :
    let L := Real.log x
    let P := markSetX x N k lam
    let V := VmassX x N k lam
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧ c = ∏ i, ∏ p ∈ S i, p
    (AYX x N k lam Y).Nonempty →
      let D_J := (Finset.Icc 1 ((4 * Y) ^ (2 * J))).filter (isProdCard J)
      let W : ℝ := ∑ d ∈ D_J.filter (fun d => Nat.Coprime d M_bad),
        ((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J)
      0 ≤ 1 - W ∧
        1 - W ≤ 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) := by
  intro L P V isProdCard hAY_ne D_J W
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
    obtain ⟨heq, _, hmem⟩ := prodCard_eq_prod_biUnion_s hdisj S hS
    have hpr : ∀ p ∈ Finset.univ.biUnion S, p.Prime := fun p hp => by
      obtain ⟨i, hi⟩ := hmem p hp
      exact (mem_markSetX.mp hi).2.1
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
      have hisP : isProdCard J (∏ i, ∏ p ∈ S i, p) := ⟨S, hsubP S hS_mem, rfl⟩
      have hge := (prodCard_props_s hdisj hk hlam hle hisP).2.2.2.2
      have hle' := prodCard_le_of_AY_s hdisj hAY_ne hisP
      have hd_pos : 1 ≤ ∏ i, ∏ p ∈ S i, p := by
        have : (1 : ℝ) ≤ ((∏ i, ∏ p ∈ S i, p : ℕ) : ℝ) :=
          le_trans (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg J) hlam.le)) hge
        exact_mod_cast this
      have hcop : Nat.Coprime (∏ i, ∏ p ∈ S i, p) M_bad := by
        refine Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_left fun p hp => ?_
        have hp' := Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS_mem i)).1 hp)
        exact (mem_markSetX.mp hp'.1).2.1.coprime_iff_not_dvd.mpr hp'.2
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
      have hp_pr := (mem_markSetX.mp (hSP hp)).2.1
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
      have hp_in := mem_markSetX.mp hp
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
        have hp_pr := (mem_markSetX.mp hpP).2.1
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

open Classical in
/-- Single dyadic scale `D` bijection for `pairTDX`. -/
lemma bijection_pairT_single_scale_s
    {k J M N₀ M₁ M₂ N₁ N₂ Y D : ℕ} {ζ A₀ : ℝ} {lam : ℕ → ℝ}
    (hN : N ≠ 0) (hk : 1 ≤ k) (hD : 1 ≤ D)
    {η ψ : ℝ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j))
    (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1))
    (hM1 : M ≤ M₁) (hM2 : M₂ ≤ 2 * M) (hN01 : N₀ ≤ N₁) (hN2 : N₂ ≤ 2 * N₀)
    (hY1 : 1 ≤ Y)
    (hV_pos : 0 < VmassX x N k lam)
    (hw : ℕ → ℂ) (α β : ℕ → ℂ) :
    let L := Real.log x
    let z := Real.exp (L ^ ζ)
    let P := markSetX x N k lam
    let V := VmassX x N k lam
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧
        c = ∏ i, ∏ p ∈ S i, p
    let A_Y := AYX x N k lam Y
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs)
    let I_N := Finset.Ioc N₁ N₂
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ majorArcs L A₀ Y
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if N ∣ t then
        ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / N - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let inFiber := fun (g : ℕ) (v : ℕ × ℕ) =>
      N ∣ (v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / N) = 1
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let S_fiber := fun (g : ℕ) =>
      (B_D.filter (inFiber g)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          hw a * star (hw b) * H_min (detv / (d : ℤ)) a b
      else 0
    let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
      if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then star (α (u.1.1 / u.2)) * β u.1.2 else 0
    let pairT : ℂ :=
      ∑ g ∈ Finset.range N.natAbs, (κ_J : ℂ) *
        ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g, star (f_D u) * K_T u u' * f_D u'
    let isPrim := fun (a b m r n s : ℕ) =>
      Nat.Coprime a b ∧ Nat.Coprime b s ∧ Nat.Coprime a n ∧ Nat.Coprime m s ∧ Nat.Coprime r n
    let D_J_D := (Finset.Icc D (2 * D - 1)).filter (isProdCard J)
    ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * pairT =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        if isPrim a b m r n s then
          ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
            hw a * star (hw b) * α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b *
            ∑ d ∈ D_J_D.filter (fun d => Nat.Coprime d (a * b * n * s)),
              ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)
        else 0 := by
  intro L z P V isProdCard A_Y I_M I_N m_arc H_min κ_J inFiber B_D S_fiber K_T f_D pairT isPrim
    D_J_D
  have : NeZero N.natAbs := ⟨Int.natAbs_ne_zero.mpr hN⟩
  have hAY_prod : ∀ a ∈ A_Y, ∃ f : Fin k → ℕ, (∀ i, f i ∈ P i) ∧ a = ∏ i, f i := fun a ha =>
    inAX_prod hdisj (Finset.mem_filter.mp ha).2
  have hAY_copH : ∀ a ∈ A_Y, Nat.Coprime a N.natAbs := by
    intro a ha
    obtain ⟨f, hf, rfl⟩ := hAY_prod a ha
    exact Nat.Coprime.prod_left fun i _ =>
      (mem_markSetX.mp (hf i)).2.1.coprime_iff_not_dvd.mpr (mem_markSetX.mp (hf i)).2.2.2.2
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
  let State := B_D ×ˢ C_set
  have hSf_sub : ∀ g, S_fiber g ⊆ State := by
    intro g u hu
    rcases Finset.mem_biUnion.mp hu with ⟨v, hv, hu_img⟩
    rcases Finset.mem_image.mp hu_img with ⟨c, hc, rfl⟩
    rcases Finset.mem_filter.mp hc with ⟨hc_dvd, hc_le, hc_pc⟩
    have hc_pos : 1 ≤ c :=
      Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hc_dvd).1 (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hc_dvd).2)
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hv).1,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc_pos, hc_le⟩, hc_pc⟩⟩
  let Cod := (Finset.range N.natAbs ×ˢ (State ×ˢ State)).filter (fun x =>
    let g := x.1; let u := x.2.1; let u' := x.2.2
    let d := Nat.gcd u.2 u'.2
    let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
    u ∈ S_fiber g ∧ u' ∈ S_fiber g ∧
    (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N ∧ (u'.1.1 / u'.2) ∈ I_M ∧ u'.1.2 ∈ I_N ∧
    (u.2 / d) ∈ A_Y ∧ (u'.2 / d) ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv)
  let Dom := (((A_Y ×ˢ A_Y) ×ˢ (I_M ×ˢ I_M)) ×ˢ ((I_N ×ˢ I_N) ×ˢ D_J_D)).filter (fun x =>
    let a := x.1.1.1; let b := x.1.1.2; let m := x.1.2.1; let r := x.1.2.2
    let n := x.2.1.1; let s := x.2.1.2; let d := x.2.2
    isPrim a b m r n s ∧ Nat.Coprime d (a * b * n * s) ∧
    N ∣ (b : ℤ) * m * n - (a : ℤ) * r * s)
  have hLHS : ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * pairT =
      ∑ x ∈ Cod, ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) *
        star (f_D x.2.1) * K_T x.2.1 x.2.2 * f_D x.2.2 := by
    dsimp only [pairT, Cod]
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
      have hsub1 : ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g,
          ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) * (star (f_D u) * K_T u u' * f_D u') =
          ∑ u ∈ State, ∑ u' ∈ State,
            if u ∈ S_fiber g ∧ u' ∈ S_fiber g then
              ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) * star (f_D u) * K_T u u' * f_D u' else 0 := by
        rw [← Finset.sum_subset (hSf_sub g) (fun u _ hu => by
          refine Finset.sum_eq_zero fun u' _ => ?_; simp only [hu, false_and, ↓reduceIte])]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [← Finset.sum_subset (hSf_sub g) (fun u' _ hu' => by simp only [hu', and_false, ↓reduceIte])]
        refine Finset.sum_congr rfl fun u' hu' => by simp only [hu, hu', and_self, ↓reduceIte]; ring
      rw [hsub1]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
      split_ifs with h1 h2 h3
      · rfl
      · have hzero : star (f_D u) * K_T u u' * f_D u' = 0 := by
          by_cases hfu : (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N
          · by_cases hfu' : (u'.1.1 / u'.2) ∈ I_M ∧ u'.1.2 ∈ I_N
            · have hKT0 : K_T u u' = 0 := by
                dsimp only [K_T]; split_ifs with hKT
                · exfalso; exact h2 ⟨h1.1, h1.2, hfu.1, hfu.2, hfu'.1, hfu'.2, hKT⟩
                · rfl
              rw [hKT0, mul_zero, zero_mul]
            · have hf0 : f_D u' = 0 := by dsimp only [f_D]; simp only [hfu', ↓reduceIte]
              rw [hf0, mul_zero]
          · have hf0 : f_D u = 0 := by dsimp only [f_D]; simp only [hfu, ↓reduceIte]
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
  have hRHS :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        if isPrim a b m r n s then
          ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
            hw a * star (hw b) * α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b *
            ∑ d ∈ D_J_D.filter (fun d => Nat.Coprime d (a * b * n * s)),
              ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)
        else 0) =
      ∑ x ∈ Dom,
        ((η ((x.1.1.1 : ℝ) / (Y : ℝ)) * η ((x.1.1.2 : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
          hw x.1.1.1 * star (hw x.1.1.2) * α x.1.2.1 * star (α x.1.2.2) * β x.2.1.1 * star (β x.2.1.2) *
          H_min ((x.1.1.2 : ℤ) * x.1.2.1 * x.2.1.1 - (x.1.1.1 : ℤ) * x.1.2.2 * x.2.1.2) x.1.1.1 x.1.1.2 *
          ((((Nat.factorial J : ℝ) ^ k) / ((x.2.2 : ℝ) * V ^ J) : ℝ) : ℂ) := by
    symm
    dsimp only [Dom]
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases hpr : isPrim a b m r n s
    · simp only [hpr, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hcd : Nat.Coprime d (a * b * n * s)
      · simp only [eq_true hcd, true_and, ↓reduceIte]
        by_cases hHd : N ∣ (b : ℤ) * m * n - (a : ℤ) * r * s
        · simp only [hHd, ↓reduceIte]
        · simp only [hHd, ↓reduceIte]
          have hH0 : H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b = 0 := by
            dsimp only [H_min]; simp only [hHd, ↓reduceIte]
          rw [hH0, mul_zero, zero_mul]
      · simp only [eq_false hcd, false_and, ↓reduceIte, mul_zero]
    · simp only [hpr, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [hLHS, hRHS]
  let fwd : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) → ℕ × (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) := fun x =>
    let a := x.1.1.1; let b := x.1.1.2; let m := x.1.2.1; let r := x.1.2.2
    let n := x.2.1.1; let s := x.2.1.2; let d := x.2.2
    let c := b * d; let c' := a * d
    let v := (c * m, s); let v' := (c' * r, n)
    let g := ((s : ZMod N.natAbs) * ((v.1 : ZMod N.natAbs)⁻¹)).val
    (g, ((v, c), (v', c')))
  let inv : ℕ × (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) → ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) := fun y =>
    let u := y.2.1; let u' := y.2.2
    let d := Nat.gcd u.2 u'.2
    let b := u.2 / d; let a := u'.2 / d
    let m := u.1.1 / u.2; let r := u'.1.1 / u'.2
    let s := u.1.2; let n := u'.1.2
    (((a, b), (m, r)), ((n, s), d))
  symm
  refine Finset.sum_nbij' fwd inv ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxP, hpr, hcop_d, hHdvd⟩
    rcases Finset.mem_product.mp hxP with ⟨hx1, hx2⟩
    rcases Finset.mem_product.mp hx1 with ⟨hab, hmr⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rcases Finset.mem_product.mp hmr with ⟨hm, hr⟩
    rcases Finset.mem_product.mp hx2 with ⟨hns, hdD⟩
    rcases Finset.mem_product.mp hns with ⟨hn, hs⟩
    rcases Finset.mem_filter.mp hdD with ⟨hdI, hd_pc⟩
    set a := x.1.1.1; set b := x.1.1.2; set m := x.1.2.1; set r := x.1.2.2
    set n := x.2.1.1; set s := x.2.1.2; set d := x.2.2
    set c := b * d; set c' := a * d
    set v : ℕ × ℕ := (c * m, s); set v' : ℕ × ℕ := (c' * r, n)
    set g : ℕ := ((s : ZMod N.natAbs) * ((v.1 : ZMod N.natAbs)⁻¹)).val
    have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    have hmI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
    have hrI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1
    have hnI := Finset.mem_Ioc.mp hn
    have hsI := Finset.mem_Ioc.mp hs
    have hd_rng : D ≤ d ∧ d < 2 * D := by
      have := Finset.mem_Icc.mp hdI; omega
    have ha_copH : Nat.Coprime a N.natAbs := hAY_copH a ha
    have hb_copH : Nat.Coprime b N.natAbs := hAY_copH b hb
    have hd_copH : Nat.Coprime d N.natAbs := (prodCard_props_s hdisj hk hlam hle hd_pc).2.1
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
    have hc_pc : isProdCard (J + 1) c :=
      activeProd_mul_prodCard_s (hAY_prod b hb) hd_pc hcop_db.symm
    have hc'_pc : isProdCard (J + 1) c' :=
      activeProd_mul_prodCard_s (hAY_prod a ha) hd_pc hcop_da.symm
    have hc_le : c ≤ 8 * D * Y := by
      calc b * d ≤ (4 * Y) * (2 * D) := Nat.mul_le_mul hbI.2 hd_rng.2.le
        _ = 8 * D * Y := by ring
    have hc'_le : c' ≤ 8 * D * Y := by
      calc a * d ≤ (4 * Y) * (2 * D) := Nat.mul_le_mul haI.2 hd_rng.2.le
        _ = 8 * D * Y := by ring
    have hc_pos : 0 < c := Nat.mul_pos (by omega) (by omega)
    have hc'_pos : 0 < c' := Nat.mul_pos (by omega) (by omega)
    have hv_BD : v ∈ B_D := by
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
        Finset.mem_Icc.mpr ⟨hN01.trans hsI.1.le, hsI.2.trans hN2⟩⟩
      · calc D * Y * M = Y * D * M := by ring
          _ ≤ b * d * m := Nat.mul_le_mul (Nat.mul_le_mul hbI.1 hd_rng.1) (hM1.trans hmI.1.le)
      · calc b * d * m ≤ (4 * Y) * (2 * D) * (2 * M) :=
              Nat.mul_le_mul (Nat.mul_le_mul hbI.2 hd_rng.2.le) (hmI.2.trans hM2)
          _ = 16 * D * Y * M := by ring
    have hv'_BD : v' ∈ B_D := by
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
        have hval : ((g : ℕ) : ZMod N.natAbs) = (s : ZMod N.natAbs) * ((v.1 : ZMod N.natAbs)⁻¹) := ZMod.natCast_zmod_val _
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
    have hv_fib : inFiber g v := by
      refine ⟨hv_dvdH, (inFiber_gcd_iff_coprime_s hN hv1_copH hv_dvdH).mpr ?_⟩
      exact (hpr.2.1.mul_left hcop_ds).mul_left hpr.2.2.2.1
    have hv'_fib : inFiber g v' := by
      refine ⟨hv'_dvdH, (inFiber_gcd_iff_coprime_s hN hv'1_copH hv'_dvdH).mpr ?_⟩
      exact (hpr.2.2.1.mul_left hcop_dn).mul_left hpr.2.2.2.2
    have hu_sf : (v, c) ∈ S_fiber g := by
      refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨hv_BD, hv_fib⟩,
        Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right c m, ?_⟩,
          hc_le, hc_pc⟩, rfl⟩⟩
      exact Nat.ne_of_gt (Nat.mul_pos hc_pos (by omega))
    have hu'_sf : (v', c') ∈ S_fiber g := by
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
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hg_lt,
      Finset.mem_product.mpr ⟨hSf_sub g hu_sf, hSf_sub g hu'_sf⟩⟩, ?_⟩
    dsimp only [fwd]
    refine ⟨hu_sf, hu'_sf, ?_, hs, ?_, hn, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.mul_div_cancel_left _ hc_pos]; exact hm
    · rw [Nat.mul_div_cancel_left _ hc'_pos]; exact hr
    · rw [hgcd_cc', Nat.mul_div_cancel _ (by omega)]; exact hb
    · rw [hgcd_cc', Nat.mul_div_cancel _ (by omega)]; exact ha
    · rw [hgcd_cc']; exact hd_rng.1
    · rw [hgcd_cc']; exact hd_rng.2
    · rw [hgcd_cc', hdet_eq]; exact dvd_mul_right _ _
  · intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyP, hu_sf, hu'_sf, hm, hs, hr, hn, hb, ha, hd1, hd2, hd_det⟩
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
    have hc_pc : isProdCard (J + 1) u.2 := by rw [hc_eq]; exact (Finset.mem_filter.mp hc₀).2.2
    have hc'_pc : isProdCard (J + 1) u'.2 := by rw [hc'_eq]; exact (Finset.mem_filter.mp hc'₀).2.2
    have hu_fib : inFiber g u.1 := by rw [hv_eq]; exact (Finset.mem_filter.mp hv₀).2
    have hu'_fib : inFiber g u'.1 := by rw [hv'_eq]; exact (Finset.mem_filter.mp hv'₀).2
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
    obtain ⟨hd_pc, hcop_bd⟩ := prodCard_div_activeProd_s hdisj hk hlam hle hc_pc (hAY_prod b hb) hb_dvd_c
    rw [hcb_eq] at hd_pc hcop_bd
    obtain ⟨_, hcop_ad⟩ := prodCard_div_activeProd_s hdisj hk hlam hle hc'_pc (hAY_prod a ha) ha_dvd_c'
    rw [hc'a_eq] at hcop_ad
    have hu1_eq : u.1.1 = b * d * m := by
      calc u.1.1 = u.2 * m := (Nat.mul_div_cancel' hc_dvd_v1).symm
        _ = b * d * m := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left u.2 u'.2)]
    have hu'1_eq : u'.1.1 = a * d * r := by
      calc u'.1.1 = u'.2 * r := (Nat.mul_div_cancel' hc'_dvd_v'1).symm
        _ = a * d * r := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right u.2 u'.2)]
    have hu1_copH : Nat.Coprime u.1.1 N.natAbs := by
      rw [← Nat.mul_div_cancel' hc_dvd_v1]
      exact (prodCard_props_s hdisj hk hlam hle hc_pc).2.1.mul_left (Finset.mem_filter.mp hm).2.2
    have hu'1_copH : Nat.Coprime u'.1.1 N.natAbs := by
      rw [← Nat.mul_div_cancel' hc'_dvd_v'1]
      exact (prodCard_props_s hdisj hk hlam hle hc'_pc).2.1.mul_left (Finset.mem_filter.mp hr).2.2
    have hcop_u1s : Nat.Coprime (b * d * m) s := by
      rw [← hu1_eq]; exact (inFiber_gcd_iff_coprime_s hN hu1_copH hu_fib.1).mp hu_fib.2
    have hcop_u'1n : Nat.Coprime (a * d * r) n := by
      rw [← hu'1_eq]; exact (inFiber_gcd_iff_coprime_s hN hu'1_copH hu'_fib.1).mp hu'_fib.2
    have hcop_bs : Nat.Coprime b s := Nat.Coprime.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right b d) m) hcop_u1s
    have hcop_ds : Nat.Coprime d s := Nat.Coprime.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left d b) m) hcop_u1s
    have hcop_ms : Nat.Coprime m s := Nat.Coprime.coprime_dvd_left (dvd_mul_left m (b * d)) hcop_u1s
    have hcop_an : Nat.Coprime a n := Nat.Coprime.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right a d) r) hcop_u'1n
    have hcop_dn : Nat.Coprime d n := Nat.Coprime.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left d a) r) hcop_u'1n
    have hcop_rn : Nat.Coprime r n := Nat.Coprime.coprime_dvd_left (dvd_mul_left r (a * d)) hcop_u'1n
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
      exact (isCoprime_N_of (prodCard_props_s hdisj hk hlam hle hd_pc).2.1).symm.dvd_of_dvd_mul_left hdet_dvdH
    have hd_mem : d ∈ D_J_D := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, by omega⟩, hd_pc⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨
      Finset.mem_product.mpr ⟨ha, hb⟩, Finset.mem_product.mpr ⟨hm, hr⟩⟩,
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hn, hs⟩, hd_mem⟩⟩, ?_⟩
    exact ⟨⟨hcop_ab, hcop_bs, hcop_an, hcop_ms, hcop_rn⟩,
      ((hcop_ad.symm.mul_right hcop_bd.symm).mul_right hcop_dn).mul_right hcop_ds, hHdvd⟩
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxP, hpr, _, _⟩
    rcases Finset.mem_product.mp hxP with ⟨hx1, hx2⟩
    have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hx1).1).1).1
    have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hx1).1).2).1
    have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hx2).2).1
    have hd_pos : 0 < x.2.2 := by omega
    have hbd_pos : 0 < x.1.1.2 * x.2.2 := Nat.mul_pos (by omega) hd_pos
    have had_pos : 0 < x.1.1.1 * x.2.2 := Nat.mul_pos (by omega) hd_pos
    have hgcd : Nat.gcd (x.1.1.2 * x.2.2) (x.1.1.1 * x.2.2) = x.2.2 := by
      rw [Nat.gcd_mul_right, hpr.1.symm.gcd_eq_one, one_mul]
    dsimp only [inv, fwd]
    rw [hgcd, Nat.mul_div_cancel _ hd_pos, Nat.mul_div_cancel _ hd_pos,
      Nat.mul_div_cancel_left _ hbd_pos, Nat.mul_div_cancel_left _ had_pos]
  · intro y hy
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
      have hc_pc : isProdCard (J + 1) y.2.1.2 := by rw [hc_eq]; exact (Finset.mem_filter.mp hc₀).2.2
      exact (prodCard_props_s hdisj hk hlam hle hc_pc).2.1.mul_left (Finset.mem_filter.mp hm).2.2
    have hg_eq : ((y.2.1.1.2 : ZMod N.natAbs) * ((y.2.1.1.1 : ZMod N.natAbs)⁻¹)).val = y.1 := by
      have hu_dvdH : N ∣ (y.2.1.1.2 : ℤ) - (y.1 : ℤ) * (y.2.1.1.1 : ℤ) := by
        rw [hv_eq]; exact (Finset.mem_filter.mp hv₀).2.1
      have hz0 : (((y.2.1.1.2 : ℤ) - (y.1 : ℤ) * (y.2.1.1.1 : ℤ) : ℤ) : ZMod N.natAbs) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ N.natAbs).mpr (Int.natAbs_dvd.mpr hu_dvdH)
      push_cast at hz0
      have hseq : (y.2.1.1.2 : ZMod N.natAbs) = (y.1 : ZMod N.natAbs) * (y.2.1.1.1 : ZMod N.natAbs) := sub_eq_zero.mp hz0
      rw [hseq, mul_assoc, ZMod.mul_inv_of_unit _ (ZMod.isUnit_iff_coprime _ _ |>.mpr hu1_copH),
        mul_one, ZMod.val_natCast_of_lt hg_lt]
    dsimp only [fwd, inv]
    rw [hu_c, hu'_c, hu_v1, hu'_v1, hg_eq]
  · rintro ⟨⟨⟨a, b⟩, ⟨m, r⟩⟩, ⟨⟨n, s⟩, d⟩⟩ hx
    rcases Finset.mem_filter.mp hx with ⟨hxP, hpr, _, _⟩
    rcases Finset.mem_product.mp hxP with ⟨hx1, hx2⟩
    rcases Finset.mem_product.mp hx1 with ⟨hab, hmr⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rcases Finset.mem_product.mp hmr with ⟨hm, hr⟩
    rcases Finset.mem_product.mp hx2 with ⟨hns, hdD⟩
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
    dsimp only [fwd, f_D, K_T]
    rw [Nat.mul_div_cancel_left _ hbd_pos, Nat.mul_div_cancel_left _ had_pos,
      hgcd, Nat.mul_div_cancel _ hd_pos, Nat.mul_div_cancel _ hd_pos, hdet_div]
    have hKT_cond : b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧
        (d : ℤ) ∣ ((b * d * m : ℕ) : ℤ) * (n : ℤ) - (s : ℤ) * ((a * d * r : ℕ) : ℤ) :=
      ⟨hb, ha, hd_rng.1, hd_rng.2, hdet ▸ dvd_mul_right _ _⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show m ∈ I_M ∧ s ∈ I_N from ⟨hm, hs⟩)),
      ite_eq_left_of_eq_true _ _ (eq_true hKT_cond),
      ite_eq_left_of_eq_true _ _ (eq_true (show r ∈ I_M ∧ n ∈ I_N from ⟨hr, hn⟩))]
    have hscalar :
        (V ^ 2 / (D : ℝ)) * κ_J * ((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ))) =
        ((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) := by
      dsimp only [κ_J]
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

open Classical in
/-- Dyadic sum of `pairT` pieces over `markSetX`. -/
lemma lemma93_dyadic_sum_bound_s
    {k J M N₀ M₁ M₂ N₁ N₂ Y : ℕ} {ζ A₀ : ℝ} {lam : ℕ → ℝ}
    {Hb : ℕ} (hN : N ≠ 0) (hH : 4 ≤ Hb) (hHx : (Hb : ℝ) ≤ x) (hk : 1 ≤ k) (hJ : 1 ≤ J)
    {η ψ : ℝ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j))
    (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1))
    (hM1 : M ≤ M₁) (hM2 : M₂ ≤ 2 * M) (hN01 : N₀ ≤ N₁) (hN2 : N₂ ≤ 2 * N₀)
    (hN2_le_H : N₂ ≤ Hb)
    (hY1 : 1 ≤ Y) (h4Y_le_H : 4 * Y ≤ Hb)
    (hVj_lo : ∀ i : Fin k, (1 : ℝ) / 30 ≤ ∑ p ∈ markSetX x N k lam i, (1 : ℝ) / (p : ℝ))
    (hw : ℕ → ℂ) (α β : ℕ → ℂ) :
    let L := Real.log x
    let z := Real.exp (L ^ ζ)
    let P := markSetX x N k lam
    let V := VmassX x N k lam
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧
        c = ∏ i, ∏ p ∈ S i, p
    let A_Y := AYX x N k lam Y
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs)
    let I_N := Finset.Ioc N₁ N₂
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ majorArcs L A₀ Y
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if N ∣ t then
        ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / N - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let inFiber := fun (g : ℕ) (v : ℕ × ℕ) =>
      N ∣ (v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / N) = 1
    let pairT_of := fun (D : ℕ) =>
      let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
      let S_fiber := fun (g : ℕ) =>
        (B_D.filter (inFiber g)).biUnion (fun v =>
          (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
            (fun c => (v, c)))
      let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
        let d := Nat.gcd u.2 u'.2
        let b := u.2 / d
        let a := u'.2 / d
        let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
        if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
          (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
            η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
            hw a * star (hw b) * H_min (detv / (d : ℤ)) a b
        else 0
      let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
        if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then star (α (u.1.1 / u.2)) * β u.1.2 else 0
      ∑ g ∈ Finset.range N.natAbs, (κ_J : ℂ) *
        ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g, star (f_D u) * K_T u u' * f_D u'
    let isPrim := fun (a b m r n s : ℕ) =>
      Nat.Coprime a b ∧ Nat.Coprime b s ∧ Nat.Coprime a n ∧ Nat.Coprime m s ∧ Nat.Coprime r n
    let S_Y_min_prim : ℂ :=
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        if isPrim a b m r n s then
          ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
            hw a * star (hw b) * α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
        else 0
    let S_Y_abs_prim : ℝ :=
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        if isPrim a b m r n s then
          ‖((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
            hw a * star (hw b) * α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖
        else 0
    A_Y.Nonempty →
      let DyadicR := (Finset.range (Nat.log 2 ((4 * Y) ^ (2 * J)) + 1)).filter
        (fun r => Real.exp ((J : ℝ) * lam 1) / 2 ≤ ((2 ^ r : ℕ) : ℝ))
      ‖S_Y_min_prim - ∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairT_of (2 ^ r)‖ ≤
        30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) * S_Y_abs_prim := by
  intro L z P V isProdCard A_Y I_M I_N m_arc H_min κ_J inFiber pairT_of isPrim S_Y_min_prim
    S_Y_abs_prim hAY_ne DyadicR
  have hV_pos : 0 < V := by
    show 0 < VmassX x N k lam
    unfold VmassX
    exact Finset.prod_pos fun i _ => lt_of_lt_of_le (by norm_num) (hVj_lo i)
  let D_J := (Finset.Icc 1 ((4 * Y) ^ (2 * J))).filter (isProdCard J)
  have hpart_DJ : ∀ M_bad : ℕ,
      (∑ r ∈ DyadicR, ∑ d ∈ ((Finset.Icc (2 ^ r) (2 * 2 ^ r - 1)).filter (isProdCard J)).filter
          (fun d => Nat.Coprime d M_bad), ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)) =
      ∑ d ∈ D_J.filter (fun d => Nat.Coprime d M_bad),
        ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ) := by
    intro M_bad
    let piece := fun r : ℕ => ((Finset.Icc (2 ^ r) (2 * 2 ^ r - 1)).filter (isProdCard J)).filter
      (fun d => Nat.Coprime d M_bad)
    have hdisjP : Set.PairwiseDisjoint (DyadicR : Set ℕ) piece := by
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
      obtain ⟨_, hd_le⟩ : _ ∧ _ := ⟨(prodCard_props_s hdisj hk hlam hle hd_pc).2.2.2.2, prodCard_le_of_AY_s hdisj hAY_ne hd_pc⟩
      have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      exact ⟨⟨⟨by omega, hd_le⟩, hd_pc⟩, hcop⟩
    · rintro ⟨⟨⟨hd1, hd2⟩, hd_pc⟩, hcop⟩
      obtain ⟨hd_ge, _⟩ : _ ∧ _ := ⟨(prodCard_props_s hdisj hk hlam hle hd_pc).2.2.2.2, prodCard_le_of_AY_s hdisj hAY_ne hd_pc⟩
      refine ⟨Nat.log 2 d, ⟨Nat.lt_succ_of_le (Nat.log_mono_right hd2), ?_⟩, ⟨⟨?_, ?_⟩, hd_pc⟩, hcop⟩
      · have hlt : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
        have hltr : (d : ℝ) < 2 * ((2 ^ Nat.log 2 d : ℕ) : ℝ) := by
          have : d < 2 * 2 ^ Nat.log 2 d := by rw [← pow_succ']; exact hlt
          exact_mod_cast this
        linarith only [hd_ge, hltr]
      · exact Nat.pow_log_le_self 2 (by omega)
      · have hlt : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
        rw [pow_succ'] at hlt; omega
  have hsum_pairT :
      (∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairT_of (2 ^ r)) =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        if isPrim a b m r n s then
          ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
            hw a * star (hw b) * α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b *
            ∑ d ∈ D_J.filter (fun d => Nat.Coprime d (a * b * n * s)),
              ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)
        else 0 := by
    have hstep :
        (∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairT_of (2 ^ r)) =
        ∑ r ∈ DyadicR, ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r' ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          if isPrim a b m r' n s then
            ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
              hw a * star (hw b) * α m * star (α r') * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r' * s) a b *
              ∑ d ∈ ((Finset.Icc (2 ^ r) (2 * 2 ^ r - 1)).filter (isProdCard J)).filter
                (fun d => Nat.Coprime d (a * b * n * s)),
                ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)
          else 0 :=
      Finset.sum_congr rfl fun r _ =>
        bijection_pairT_single_scale_s hN hk (Nat.one_le_pow r 2 (by norm_num)) hdisj hlam hle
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
    by_cases hpr : isPrim a b m r' n s
    · simp only [hpr, ↓reduceIte, ← Finset.mul_sum, hpart_DJ]
    · simp only [hpr, ↓reduceIte, Finset.sum_const_zero]
  rw [hsum_pairT]
  dsimp only [S_Y_min_prim, S_Y_abs_prim]
  simp_rw [← Finset.sum_sub_distrib]
  have htri :
      ‖∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        ((if isPrim a b m r n s then
            ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
              hw a * star (hw b) * α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
          else 0) -
         (if isPrim a b m r n s then
            ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
              hw a * star (hw b) * α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b *
              ∑ d ∈ D_J.filter (fun d => Nat.Coprime d (a * b * n * s)),
                ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)
          else 0))‖ ≤
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        ‖(if isPrim a b m r n s then
            ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
              hw a * star (hw b) * α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
          else 0) -
         (if isPrim a b m r n s then
            ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
              hw a * star (hw b) * α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b *
              ∑ d ∈ D_J.filter (fun d => Nat.Coprime d (a * b * n * s)),
                ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)
          else 0)‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
  refine htri.trans ?_
  set errC : ℝ := 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1))
  have hmul_sum : errC * ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
      (if isPrim a b m r n s then
        ‖((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
          hw a * star (hw b) * α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖
      else 0) =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        errC * (if isPrim a b m r n s then
          ‖((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
            hw a * star (hw b) * α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖
        else 0) := by
    simp_rw [Finset.mul_sum]
  rw [hmul_sum]
  refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
    Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun r _ =>
      Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun s hs => ?_
  by_cases hpr : isPrim a b m r n s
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
    obtain ⟨h0, h1⟩ := primeList_union_bound_s hH hHx hk hJ hM_pos hM_le hdisj hlam hle hVj_lo hAY_ne
    set W_real : ℝ := ∑ d ∈ D_J.filter (fun d => Nat.Coprime d (a * b * n * s)),
      ((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J)
    have hW_cast :
        (∑ d ∈ D_J.filter (fun d => Nat.Coprime d (a * b * n * s)),
          ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)) = (W_real : ℂ) := by
      dsimp only [W_real]; rw [Complex.ofReal_sum]
    set Z : ℂ := ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
      hw a * star (hw b) * α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
    rw [hW_cast, show Z - Z * (W_real : ℂ) = ((1 - W_real : ℝ) : ℂ) * Z by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg Z)
  · simp only [hpr, ↓reduceIte, sub_self, norm_zero, mul_zero, le_rfl]

private lemma exp_twenty_ge_X : (1296 : ℝ) ≤ Real.exp 20 := by
  have h5 : (6 : ℝ) ≤ Real.exp 5 := by
    have := Real.add_one_le_exp (5 : ℝ); linarith
  have h20 : Real.exp 20 = Real.exp 5 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h20]
  calc (1296 : ℝ) = 6 ^ 4 := by norm_num
    _ ≤ Real.exp 5 ^ 4 := pow_le_pow_left₀ (by norm_num) h5 4

private lemma family_large_X {x : ℝ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 2 ≤ B₀) (hθ2 : θ₂ < 1 / 2) (hL : Real.exp 20 ≤ Real.log x) :
    40 ≤ lam 1 ∧ 2 * lam k ≤ Real.log x ∧ 2 * Real.log x * Real.exp (-(lam 1)) ≤ 1 / 120 := by
  set L := Real.log x with hLdef
  have h1296 := exp_twenty_ge_X
  have hLpos : 0 < L := by linarith
  have hlogL : 20 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]; exact hL
  have hlam1 : B₀ * Real.log L ≤ lam 1 := hF.1
  have h2log : 2 * Real.log L ≤ lam 1 := by nlinarith
  refine ⟨by linarith, ?_, ?_⟩
  · have hk : lam k ≤ L ^ θ₂ := hF.2.1
    have hL1 : 1 ≤ L := by linarith
    have hrp : L ^ θ₂ ≤ L ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hL1 hθ2.le
    rw [← Real.sqrt_eq_rpow] at hrp
    have hsq := Real.sq_sqrt hLpos.le
    have hs2 : 2 ≤ Real.sqrt L := by
      rw [Real.le_sqrt (by norm_num) hLpos.le]; linarith
    nlinarith [Real.sqrt_nonneg L]
  · have hexp : Real.exp (-(lam 1)) ≤ Real.exp (-(2 * Real.log L)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hval : Real.exp (-(2 * Real.log L)) = 1 / (L * L) := by
      rw [Real.exp_neg, show 2 * Real.log L = Real.log (L * L) by
        rw [Real.log_mul hLpos.ne' hLpos.ne']; ring, Real.exp_log (by positivity), one_div]
    rw [hval] at hexp
    calc 2 * L * Real.exp (-(lam 1)) ≤ 2 * L * (1 / (L * L)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 2 / L := by field_simp
      _ ≤ 1 / 120 := by rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith

end L93X

open Classical in
/-- Uniform-in-N Lemma 9.3 dyadic decomposition `Lem93AbsXStmt`. -/
theorem lem93AbsX : Lem93AbsXStmt := by
  intro θ₂ ζ ι ϱ C E ζβ k hP η ψ hη hψ
  have hPF := paramHypX_facts hP
  obtain ⟨hθ₂, hθ₂h, _hθζ, _hζ1, _hζh, hι, _hsum, _hϱ, _hC, _hE, _hζβ, _hF0, hk, _hιk⟩ := hP
  have hB10 : 10 ≤ B0parX C E ζ ζβ ι ϱ k := by linarith [hPF.2.2.2.2.2.2.2.2.2]
  have hB2 : 2 ≤ B0parX C E ζ ζβ ι ϱ k := by linarith
  have hB0 : 0 < B0parX C E ζ ζβ ι ϱ k := by linarith
  set T4 : ℝ := (32 * (k : ℝ)) ^ (1 / (1 - θ₂)) with hT4def
  set L₀ : ℝ := max (Real.exp 20) (max T4 1) with hL₀def
  set x₀ : ℝ := max (max 3 (Real.exp L₀)) ((2 : ℝ) ^ (20 : ℝ)) with hx₀def
  have hx₀3 : (3 : ℝ) ≤ x₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨x₀, hx₀3, ?_⟩
  intro x hx N hN lam M₁ M₂ a b c₂ d₂ α β hD h _hh Y hY1 hAYne
  obtain ⟨hF, hR, hCo⟩ := hD
  obtain ⟨hM₁, _hM₂, _hX34, hX1, hNx250, hMa, hb, hMc, hd⟩ := hR
  obtain ⟨_, _, hα0, _⟩ := hCo
  set L := Real.log x with hLdef
  have hx3 : (3 : ℝ) ≤ x := le_trans hx₀3 hx
  have hxpos : 0 < x := by linarith
  have hL_ge_L₀ : L₀ ≤ L := by
    rw [Real.le_log_iff_exp_le hxpos]
    exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx)
  have h20 : Real.exp 20 ≤ L := le_trans (le_max_left _ _) hL_ge_L₀
  have hT4_le : T4 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL_ge_L₀)
  have hL1_le : (1 : ℝ) ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL_ge_L₀)
  have h1296 : (1296 : ℝ) ≤ L := le_trans L93X.exp_twenty_ge_X h20
  have hL1 : 1 < L := by linarith
  have hL4 : (4 : ℝ) ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hkL : 32 * (k : ℝ) * L ^ θ₂ ≤ L := by
    have h1 := HA.rpow_gap (a := θ₂) (b := 1) (K := 32 * (k : ℝ)) (by linarith) (by positivity)
      hL1_le hT4_le
    rwa [Real.rpow_one] at h1
  have he2 : (4 : ℝ) ≤ Real.exp 2 := by
    have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at this; linarith
  have hx4 : (4 : ℝ) ≤ x := by
    have : Real.exp 2 ≤ x := by
      rw [← Real.exp_log hxpos]; exact Real.exp_le_exp.2 (by linarith)
    linarith
  obtain ⟨h40, _h2k, hsmall⟩ := L93X.family_large_X hF hB2 hθ₂h h20
  have hNx : (N.natAbs : ℝ) ≤ x := by linarith
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j) :=
    fun i j hij => markSetX_disjoint hF hB0 hL1 hij
  have hlam : 0 < lam 1 := lam_one_pos hF hB0 hL1
  have hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1) := fun i =>
    lam_one_le hF hB0 hL1 _ (by omega) (by omega)
  have hVj : ∀ i : Fin k, (1 : ℝ) / 30 ≤ ∑ p ∈ markSetX x N k lam i, (1 : ℝ) / (p : ℝ) :=
    fun i => markSetX_inv_sum_ge hF hB10 hL4 hN hNx h40 hsmall i
  have hJ : 1 ≤ Jpar x ι := by
    unfold Jpar
    exact Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hL1.le hι.le)
  have hHb : 4 ≤ Nat.floor x := Nat.le_floor (by norm_num; linarith)
  have hHx : ((Nat.floor x : ℕ) : ℝ) ≤ x := Nat.floor_le hxpos.le
  have hx120 : (2 : ℝ) ≤ x ^ (1 / 20 : ℝ) := by
    have h2 : (2 : ℝ) ^ (20 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
    calc (2 : ℝ) = ((2 : ℝ) ^ (20 : ℝ)) ^ (1 / 20 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ x ^ (1 / 20 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
  have hd2 : d₂ ≤ Nat.floor x := by
    apply Nat.le_floor
    have hM1r : (2 : ℝ) ≤ (M₁ : ℝ) := hx120.trans hM₁
    have hM2r : (0 : ℝ) ≤ (M₂ : ℝ) := Nat.cast_nonneg _
    have h1 : (d₂ : ℝ) ≤ 2 * (M₂ : ℝ) := by exact_mod_cast hd
    nlinarith only [hM1r, hM2r, h1, hX1]
  have h4Y : 4 * Y ≤ Nat.floor x := by
    apply Nat.le_floor
    obtain ⟨a₀, ha₀⟩ := hAYne
    have hYa : Y ≤ a₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha₀).1).1
    have hsum_lam : ∑ i ∈ Finset.Icc 1 k, lam i ≤ (k : ℝ) * L ^ θ₂ := by
      calc ∑ i ∈ Finset.Icc 1 k, lam i
          ≤ ∑ _i ∈ Finset.Icc 1 k, lam k :=
            Finset.sum_le_sum fun i hi =>
              lam_mono hF hB0 hL1 i k (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 le_rfl
        _ = (k : ℝ) * lam k := by
            rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]
        _ ≤ (k : ℝ) * L ^ θ₂ := mul_le_mul_of_nonneg_left hF.2.1 (Nat.cast_nonneg k)
    have hae : (a₀ : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
      (inAX_bounds hF hB0 hL1 (Finset.mem_filter.mp ha₀).2).2.1.trans
        (Real.exp_le_exp.mpr (by linarith only [hsum_lam]))
    have hYr : (Y : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast hYa
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hθp : 0 < L ^ θ₂ := Real.rpow_pos_of_pos hLpos _
    have hkθ : 0 ≤ (k : ℝ) * L ^ θ₂ := mul_nonneg hk0.le hθp.le
    have h5 : 2 + 2 * (k : ℝ) * L ^ θ₂ ≤ L := by linarith only [hkL, h1296, hkθ]
    push_cast
    calc 4 * (Y : ℝ) ≤ Real.exp 2 * Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
          mul_le_mul he2 (hYr.trans hae) (by positivity) (by positivity)
      _ = Real.exp (2 + 2 * (k : ℝ) * L ^ θ₂) := (Real.exp_add _ _).symm
      _ ≤ Real.exp L := Real.exp_le_exp.2 h5
      _ = x := Real.exp_log hxpos
  have key := L93X.lemma93_dyadic_sum_bound_s (x := x) (N := N) (k := k) (J := Jpar x ι)
    (M := M₁) (N₀ := M₂) (M₁ := a) (M₂ := b) (N₁ := c₂) (N₂ := d₂) (Y := Y) (ζ := ζ)
    (A₀ := A0par C E ζ ζβ ι ϱ k) (lam := lam) (Hb := Nat.floor x) (η := η) (ψ := ψ)
    hN hHb hHx hk hJ hdisj hlam hle hMa hb hMc hd hd2 hY1 h4Y hVj h α β hAYne
  dsimp only at key
  set I₀ := (Finset.Ioc a b).filter
    (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) with hI₀def
  set I₁ := (Finset.Ioc a b).filter
    (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs) with hI₁def
  have hIsub : I₁ ⊆ I₀ := by
    intro m hm
    simp only [I₁, I₀, Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, hm.2.1⟩
  have hα_nc : ∀ m, ¬ Nat.Coprime m N.natAbs → α m = 0 :=
    fun m hnc => hα0 m (fun h => hnc h.2.2.2)
  have hIzero : ∀ m ∈ I₀, m ∉ I₁ → α m = 0 := by
    intro m hm hm1
    apply hα_nc
    intro hcop
    apply hm1
    simp only [I₁, I₀, Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, hm.2, hcop⟩
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · refine congrArg norm (congrArg₂ (· - ·) ?_ ?_)
    · unfold SminPrimRoughX
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
      rw [← Finset.sum_subset hIsub (fun m hm hm1 => by
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun n _ =>
          Finset.sum_eq_zero fun s _ => ?_
        split_ifs
        · rw [hIzero m hm hm1]; ring
        · rfl)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_subset hIsub (fun r hr hr1 => by
        refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ => ?_
        split_ifs
        · rw [hIzero r hr hr1, star_zero]; ring
        · rfl)]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun n _ =>
        Finset.sum_congr rfl fun s _ => ?_
      refine ite_congr rfl (fun _ => congrArg _ ?_) (fun _ => rfl)
      unfold Hmin minorArcs
      exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
    · refine Finset.sum_congr (by unfold KcShiftTII.C2Red.DyadicR; ext r; simp only [Finset.mem_filter])
        fun r _ => congrArg _ ?_
      unfold pairTDX kappaJX
      refine Finset.sum_congr rfl fun g _ => congrArg _ ?_
      refine Finset.sum_congr ?_ fun u _ => Finset.sum_congr ?_ fun u' _ => ?_
      · unfold stateSetX boxD inFiber isProdCardX
        ext w; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
      · unfold stateSetX boxD inFiber isProdCardX
        ext w; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
      have hfD_eq : ∀ u : (ℕ × ℕ) × ℕ,
          fD x ζ a b c₂ d₂ (fun m => star (α m)) β u =
          if (u.1.1 / u.2) ∈ I₁ ∧ u.1.2 ∈ Finset.Ioc c₂ d₂ then
            star (α (u.1.1 / u.2)) * β u.1.2
          else 0 := by
        intro u
        unfold fD
        by_cases h1 : (u.1.1 / u.2) ∈ I₁ ∧ u.1.2 ∈ Finset.Ioc c₂ d₂
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (show (u.1.1 / u.2) ∈ I₀ ∧ u.1.2 ∈ Finset.Ioc c₂ d₂ from ⟨hIsub h1.1, h1.2⟩)),
            ite_eq_left_of_eq_true _ _ (eq_true h1)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
          by_cases h0 : (u.1.1 / u.2) ∈ I₀ ∧ u.1.2 ∈ Finset.Ioc c₂ d₂
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
            have hnot1 : u.1.1 / u.2 ∉ I₁ := fun hm1 => h1 ⟨hm1, h0.2⟩
            dsimp only
            rw [hIzero _ h0.1 hnot1, star_zero, zero_mul]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg star (hfD_eq u)) ?_) (hfD_eq u')
      unfold KTX
      dsimp only
      refine ite_congr rfl (fun _ => congrArg _ ?_) (fun _ => rfl)
      unfold Hmin minorArcs
      exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  · refine congrArg _ ?_
    unfold SabsPrimX
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.sum_subset hIsub (fun m hm hm1 => by
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun n _ =>
        Finset.sum_eq_zero fun s _ => ?_
      split_ifs <;> simp [hIzero m hm hm1])]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_subset hIsub (fun r hr hr1 => by
      refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ => ?_
      split_ifs <;> simp [hIzero r hr hr1])]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun s _ => ?_
    refine ite_congr rfl (fun _ => congrArg norm (congrArg _ ?_)) (fun _ => rfl)
    unfold Hmin minorArcs
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

end KcShift148.Minor
