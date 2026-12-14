import Mathlib
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibWSmallPrimeSieve
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveBlocks
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.BjsBridge
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Core
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Mertens

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.WeakChen17693SmallFactorTail.SieveBridge
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset Filter
open scoped BigOperators Classical

namespace WeakChen17693

/-- General residue-N discrepancy of a finite pair set `S` modulo `d`. -/
noncomputable def discN (S : Finset (ℕ × ℕ)) (N d : ℕ) : ℝ :=
  (((S.filter (fun v => (v.1 * v.2) % d = N % d)).card : ℝ) -
    (((S.filter (fun v => Nat.Coprime (v.1 * v.2) d)).card : ℝ) / (Nat.totient d : ℝ)))

/-! ### 1. Equivalence of `BuchstabSwitching.DPlus` and `Dyadic2k.RI.UpperRosserAdmissibleSet` -/

private lemma descPrimes_strictAnti (S : Finset ℕ) :
    ∀ {i j : ℕ} (hi : i < (BuchstabSwitching.descPrimes S).length)
      (hj : j < (BuchstabSwitching.descPrimes S).length),
      i < j → (BuchstabSwitching.descPrimes S)[j] < (BuchstabSwitching.descPrimes S)[i] := by
  intro i j hi hj hij
  have hpair : (BuchstabSwitching.descPrimes S).Pairwise (· ≥ ·) :=
    Finset.pairwise_sort S (· ≥ ·)
  have hnodup : (BuchstabSwitching.descPrimes S).Nodup :=
    Finset.sort_nodup S (· ≥ ·)
  have hge : (BuchstabSwitching.descPrimes S)[i] ≥ (BuchstabSwitching.descPrimes S)[j] :=
    hpair.rel_get_of_lt hij
  have hne : (BuchstabSwitching.descPrimes S)[i] ≠ (BuchstabSwitching.descPrimes S)[j] := by
    intro heq
    have := (List.Nodup.getElem_inj_iff hnodup).mp heq
    omega
  omega

private lemma filter_ge_descPrimes_eq_image_range (S : Finset ℕ)
    {i : ℕ} (hi : i < (BuchstabSwitching.descPrimes S).length) :
    S.filter (fun q => (BuchstabSwitching.descPrimes S).getD i 0 ≤ q) =
      (Finset.range (i + 1)).image (fun j => (BuchstabSwitching.descPrimes S).getD j 0) := by
  set L := BuchstabSwitching.descPrimes S
  ext q
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hqS, hq_ge⟩
    have hqL : q ∈ L := (Finset.mem_sort (· ≥ ·)).mpr hqS
    obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hqL
    rw [BuchstabSwitching.getD_eq_getElem hi] at hq_ge
    refine ⟨j, ?_, BuchstabSwitching.getD_eq_getElem hj_lt⟩
    by_contra hnot
    have hij : i < j := by omega
    have hlt : L[j] < L[i] := descPrimes_strictAnti S hi hj_lt hij
    omega
  · rintro ⟨j, hj_lt, rfl⟩
    have hj_len : j < L.length := by omega
    rw [BuchstabSwitching.getD_eq_getElem hj_len, BuchstabSwitching.getD_eq_getElem hi]
    refine ⟨(Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hj_len), ?_⟩
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj_lt) with rfl | hji
    · exact le_rfl
    · exact (descPrimes_strictAnti S hj_len hi hji).le

private lemma getD_injOn_range (S : Finset ℕ) {m : ℕ}
    (hm : m ≤ (BuchstabSwitching.descPrimes S).length) :
    Set.InjOn (fun j => (BuchstabSwitching.descPrimes S).getD j 0) ↑(Finset.range m) := by
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have ha' : a < (BuchstabSwitching.descPrimes S).length := lt_of_lt_of_le ha hm
  have hb' : b < (BuchstabSwitching.descPrimes S).length := lt_of_lt_of_le hb hm
  dsimp only at hab
  rw [BuchstabSwitching.getD_eq_getElem ha', BuchstabSwitching.getD_eq_getElem hb'] at hab
  exact (List.Nodup.getElem_inj_iff (Finset.sort_nodup S (· ≥ ·))).mp hab

theorem DPlus_iff_upperRosser (D : ℕ) (hD : 2 ≤ D) (S : Finset ℕ) :
    BuchstabSwitching.DPlus (D : ℝ) S ↔
      S.prod id < D ∧ Dyadic2k.RI.UpperRosserAdmissibleSet D S := by
  set L := BuchstabSwitching.descPrimes S
  have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  constructor
  · intro hDP
    have hprod_real := BuchstabSwitching.DPlus_prod_lt (D : ℝ) S hD1 hDP
    have hprod_nat : S.prod id < D := by
      have hcast : ((S.prod id : ℕ) : ℝ) = ∏ p ∈ S, (p : ℝ) := by simp
      exact_mod_cast (hcast ▸ hprod_real)
    refine ⟨hprod_nat, ?_⟩
    intro p hp hnot_even
    have hpL : p ∈ L := (Finset.mem_sort (· ≥ ·)).mpr hp
    obtain ⟨i, hi_lt, rfl⟩ := List.getElem_of_mem hpL
    have heq_p : L[i] = L.getD i 0 := (BuchstabSwitching.getD_eq_getElem hi_lt).symm
    rw [heq_p] at hnot_even ⊢
    have hfilt := filter_ge_descPrimes_eq_image_range S hi_lt
    have hinj := getD_injOn_range S (Nat.succ_le_of_lt hi_lt)
    rw [hfilt, Finset.card_image_of_injOn hinj, Finset.card_range] at hnot_even
    have hi_even : i % 2 = 0 := by
      rw [Nat.even_iff] at hnot_even
      omega
    have hall := (BuchstabSwitching.DPlus_iff_forall (D : ℝ) S).mp hDP i hi_lt hi_even
    rw [hfilt, Finset.prod_image hinj]
    have hcast : ((((Finset.range (i + 1)).prod (fun x => id (L.getD x 0))) *
        L.getD i 0 ^ 2 : ℕ) : ℝ) =
        (∏ j ∈ Finset.range (i + 1), (L.getD j 0 : ℝ)) * (L.getD i 0 : ℝ) ^ 2 := by
      simp
    exact_mod_cast (hcast ▸ hall)
  · rintro ⟨_, hadm⟩
    rw [BuchstabSwitching.DPlus_iff_forall]
    intro i hi_lt hi_even
    have hpS : L.getD i 0 ∈ S := by
      rw [BuchstabSwitching.getD_eq_getElem hi_lt]
      exact (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi_lt)
    have hfilt := filter_ge_descPrimes_eq_image_range S hi_lt
    have hinj := getD_injOn_range S (Nat.succ_le_of_lt hi_lt)
    have hnot_even : ¬ Even ((S.filter (fun q => L.getD i 0 ≤ q)).card) := by
      rw [hfilt, Finset.card_image_of_injOn hinj, Finset.card_range, Nat.even_iff]
      omega
    have hlt := hadm (L.getD i 0) hpS hnot_even
    rw [hfilt, Finset.prod_image hinj] at hlt
    have hcast : ((((Finset.range (i + 1)).prod (fun x => id (L.getD x 0))) *
        L.getD i 0 ^ 2 : ℕ) : ℝ) =
        (∏ j ∈ Finset.range (i + 1), (L.getD j 0 : ℝ)) * (L.getD i 0 : ℝ) ^ 2 := by
      simp
    exact hcast ▸ (by exact_mod_cast hlt)

/-! ### 2. `oddTotientMass` of `rosserArithmeticWeight P D true` equals `WPlus chenG D P` -/

private lemma totient_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ((S.prod id).totient : ℝ) = ∏ p ∈ S, ((p : ℝ) - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (s.prod id) :=
      Nat.Coprime.prod_right fun q hq =>
        (hp.coprime_iff_not_dvd.mpr fun hdiv =>
          hps (((hs q hq).dvd_iff_eq hp.ne_one).mp hdiv ▸ hq))
    rw [Finset.prod_insert hps, Finset.prod_insert hps, id_eq,
      Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul, ih hs]
    congr 1
    exact Nat.cast_sub hp.one_le

theorem oddTotientMass_rosser_eq_WPlus (P : Finset ℕ) (D : ℕ) (hD : 2 ≤ D)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    Dyadic2k.RI.oddTotientMass D (Dyadic2k.RI.rosserArithmeticWeight P D true) =
      BuchstabSwitching.WPlus ChenCore.chenG (D : ℝ) P := by
  unfold Dyadic2k.RI.oddTotientMass Dyadic2k.RI.oddModuli BuchstabSwitching.WPlus
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hP_odd : ∀ p ∈ P, p.Prime ∧ Odd p := fun p hp =>
    ⟨(hP p hp).1, (hP p hp).1.odd_of_ne_two (by have := (hP p hp).2; omega)⟩
  let domL := ((Finset.Icc 1 D).filter Odd).filter
    (fun d => Dyadic2k.RI.rosserPermitted P D true d)
  have hlhs_eq :
      (∑ n ∈ (Finset.Icc 1 D).filter Odd,
        Dyadic2k.RI.rosserArithmeticWeight P D true n / (n.totient : ℝ)) =
      ∑ n ∈ domL, (-1 : ℝ) ^ n.primeFactors.card / (n.totient : ℝ) := by
    dsimp only [domL]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    change Dyadic2k.RI.mainRosser P D true n / (n.totient : ℝ) = _
    rw [Dyadic2k.RI.rosser_signed_indicator]
    split_ifs <;> simp
  rw [hlhs_eq]
  refine Finset.sum_bij (fun n _ => n.primeFactors) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨_, hperm⟩ := Finset.mem_filter.mp hn
    obtain ⟨hdiv, hlt, hadm⟩ := hperm
    have hpf_P : (∏ p ∈ P, p).primeFactors = P := Nat.primeFactors_prod hP_pr
    have hdvd := Nat.mem_divisors.mp hdiv
    have hsub : n.primeFactors ⊆ P := hpf_P ▸ Nat.primeFactors_mono hdvd.1 hdvd.2
    have hsq : Squarefree n := by
      have hsqP : Squarefree (∏ p ∈ P, p) := by
        have h := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
        rwa [hpf_P] at h
      exact hsqP.squarefree_of_dvd hdvd.1
    have hprod_eq : n.primeFactors.prod id = n := Nat.prod_primeFactors_of_squarefree hsq
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, ?_⟩
    exact (DPlus_iff_upperRosser D hD n.primeFactors).mpr ⟨hprod_eq.symm ▸ hlt, hadm⟩
  · intro a ha b hb hab
    obtain ⟨_, hpa⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hpb⟩ := Finset.mem_filter.mp hb
    have hpf_P : (∏ p ∈ P, p).primeFactors = P := Nat.primeFactors_prod hP_pr
    have hsqP : Squarefree (∏ p ∈ P, p) := by
      have h := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
      rwa [hpf_P] at h
    have hsqa : Squarefree a := hsqP.squarefree_of_dvd (Nat.mem_divisors.mp hpa.1).1
    have hsqb : Squarefree b := hsqP.squarefree_of_dvd (Nat.mem_divisors.mp hpb.1).1
    calc a = a.primeFactors.prod id := (Nat.prod_primeFactors_of_squarefree hsqa).symm
      _ = b.primeFactors.prod id := by rw [hab]
      _ = b := Nat.prod_primeFactors_of_squarefree hsqb
  · intro S hS
    obtain ⟨hsub, hDP⟩ := Finset.mem_filter.mp hS
    rw [Finset.mem_powerset] at hsub
    have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => hP_pr p (hsub hp)
    have hpf_S : (S.prod id).primeFactors = S := by
      simpa only [id_eq] using Nat.primeFactors_prod hS_pr
    obtain ⟨hlt, hadm⟩ := (DPlus_iff_upperRosser D hD S).mp hDP
    have hpos : 1 ≤ S.prod id := Finset.prod_pos fun p hp => (hS_pr p hp).pos
    have hodd : Odd (S.prod id) := by
      have hS_odd : ∀ p ∈ S, Odd p := fun p hp => (hP_odd p (hsub hp)).2
      clear * - hS_odd
      induction S using Finset.induction_on with
      | empty => simp
      | insert p s hps ih =>
        rw [Finset.prod_insert hps]
        exact (hS_odd p (Finset.mem_insert_self p s)).mul
          (ih fun q hq => hS_odd q (Finset.mem_insert_of_mem hq))
    have hdiv : S.prod id ∈ (∏ p ∈ P, p).divisors := by
      rw [Nat.mem_divisors]
      refine ⟨?_, (Finset.prod_pos fun p hp => (hP_pr p hp).pos).ne'⟩
      simpa only [id_eq] using Finset.prod_dvd_prod_of_subset S P id hsub
    refine ⟨S.prod id, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hpos, hlt.le⟩, hodd⟩, ⟨hdiv, hlt, ?_⟩⟩, hpf_S⟩
    simpa only [hpf_S, ↓reduceIte] using hadm
  · intro n hn
    obtain ⟨_, hperm⟩ := Finset.mem_filter.mp hn
    have hpf_P : (∏ p ∈ P, p).primeFactors = P := Nat.primeFactors_prod hP_pr
    have hsqP : Squarefree (∏ p ∈ P, p) := by
      have h := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
      rwa [hpf_P] at h
    have hdvd := Nat.mem_divisors.mp hperm.1
    have hsq : Squarefree n := hsqP.squarefree_of_dvd hdvd.1
    have hsub : n.primeFactors ⊆ P := hpf_P ▸ Nat.primeFactors_mono hdvd.1 hdvd.2
    have hS_pr : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => hP_pr p (hsub hp)
    have hprod_eq : n.primeFactors.prod id = n := Nat.prod_primeFactors_of_squarefree hsq
    have htot := totient_prod_primes hS_pr
    rw [hprod_eq] at htot
    rw [htot, div_eq_mul_inv, ← Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : 2 < p := (hP p (hsub hp)).2
    simp [ChenCore.chenG, hp2, one_div]

/-! ### 3. Direct BJS Upper Bound on `WPlus chenG D P` and Uniform Lyapunov Constant -/

noncomputable def bjsLyapBound : ℝ :=
  ∑' n : ℕ, BuchstabSwitching.tauPrimeBJS BuchstabSwitching.constDecaySeq (1 / 74) n

private lemma tauPrimeBJS_mono_eps {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    ∀ n : ℕ,
      BuchstabSwitching.tauPrimeBJS BuchstabSwitching.constDecaySeq ε₁ n ≤
        BuchstabSwitching.tauPrimeBJS BuchstabSwitching.constDecaySeq ε₂ n
  | 0 => le_rfl
  | 1 => le_rfl
  | n + 2 => by
    have ih := tauPrimeBJS_mono_eps hε₁ hε (n + 1)
    have hc : ∀ m, 1 ≤ m → 0 ≤ BuchstabSwitching.constDecaySeq m :=
      fun _ _ => by unfold BuchstabSwitching.constDecaySeq; norm_num
    have hprev := BuchstabSwitching.tauPrimeBJS_nonneg hε₁ hc (n + 1)
    have hk2 : 0 ≤ BuchstabSwitching.kappa2 := by unfold BuchstabSwitching.kappa2; norm_num
    have hg2 : 0 ≤ BuchstabSwitching.gammaBJS 2 := by
      rw [BuchstabSwitching.gammaBJS_two]; exact (Real.exp_pos _).le
    have hcoeff_nn : 0 ≤ BuchstabSwitching.kappa2 +
        (BuchstabSwitching.gammaBJS 2 + BuchstabSwitching.kappa2) * ε₁ := by positivity
    have hc2_nn : 0 ≤ (BuchstabSwitching.constDecaySeq (n + 2)) ^ (n + 1) :=
      pow_nonneg (hc (n + 2) (by omega)) _
    rw [BuchstabSwitching.tauPrimeBJS, BuchstabSwitching.tauPrimeBJS]
    have h1 := mul_le_mul ih
      (by nlinarith : BuchstabSwitching.kappa2 +
        (BuchstabSwitching.gammaBJS 2 + BuchstabSwitching.kappa2) * ε₁ ≤
        BuchstabSwitching.kappa2 +
          (BuchstabSwitching.gammaBJS 2 + BuchstabSwitching.kappa2) * ε₂)
      hcoeff_nn (hprev.trans ih)
    nlinarith

private lemma bjsLyapBound_nonneg : 0 ≤ bjsLyapBound :=
  tsum_nonneg fun n => BuchstabSwitching.tauPrimeBJS_nonneg (by norm_num)
    (fun _ _ => by unfold BuchstabSwitching.constDecaySeq; norm_num) n

private lemma tsum_comp_le_tsum_of_nonneg_sb {f : ℕ → ℝ} {φ : ℕ → ℕ}
    (hf : Summable f) (hf_nn : ∀ n, 0 ≤ f n) (hφ : Function.Injective φ) :
    ∑' k : ℕ, f (φ k) ≤ ∑' n : ℕ, f n := by
  refine le_of_tendsto (hf.comp_injective hφ).hasSum (Eventually.of_forall fun S => ?_)
  change ∑ b ∈ S, f (φ b) ≤ ∑' n, f n
  rw [← sum_image (f := f) (fun _ _ _ _ h => hφ h)]
  exact hf.sum_le_tsum (S.image φ) (fun n _ => hf_nn n)

private lemma C1_bjs_le_lyapBound {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 74) :
    BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε ≤ bjsLyapBound := by
  have hφ : Function.Injective (fun k : ℕ => 2 * k + 1) := by intro x y h; dsimp only at h; omega
  have hsum := BuchstabSwitching.tauBJS_odd_summable hε0 hε BuchstabSwitching.validDecaySeq_const
  have htop := BuchstabSwitching.tauPrimeBJS_summable (by norm_num) le_rfl
    BuchstabSwitching.validDecaySeq_const
  have hhc : ∀ m, 1 ≤ m → 0 ≤ BuchstabSwitching.constDecaySeq m :=
    fun _ _ => by unfold BuchstabSwitching.constDecaySeq; norm_num
  exact (hsum.tsum_le_tsum
      (fun k => (BuchstabSwitching.tauBJS_le_tauPrimeBJS hε0 hε hhc _).trans
        (tauPrimeBJS_mono_eps hε0.le hε _))
      (htop.comp_injective hφ)).trans
    (tsum_comp_le_tsum_of_nonneg_sb htop
      (fun n => BuchstabSwitching.tauPrimeBJS_nonneg (by norm_num) hhc n) hφ)

private lemma exp_two_mul_h_bjs_le_one {s : ℝ} (hs : 0 ≤ s) :
    Real.exp 2 * BuchstabSwitching.h_bjs s ≤ 1 := by
  have hanti : BuchstabSwitching.h_bjs s ≤ Real.exp (-2) := by
    simpa [BuchstabSwitching.h_bjs_of_le_two (by norm_num : (0 : ℝ) ≤ 2)] using
      BuchstabSwitching.h_bjs_antitone hs
  calc Real.exp 2 * BuchstabSwitching.h_bjs s
      ≤ Real.exp 2 * Real.exp (-2) := mul_le_mul_of_nonneg_left hanti (Real.exp_pos 2).le
    _ = 1 := by rw [← Real.exp_add]; simp

theorem WPlus_le_buchstabF {P : Finset ℕ} {z D ε : ℝ}
    (hz : 1 < z) (hDz : z ≤ D) (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ (p : ℝ) < z)
    (hCond : BuchstabSwitching.AllLevelsMertensCond ChenCore.chenG P (1 + ε)) :
    let s := Real.log D / Real.log z
    BuchstabSwitching.WPlus ChenCore.chenG D P ≤
      BuchstabSwitching.sieveV ChenCore.chenG P *
        (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s + ε * bjsLyapBound) := by
  intro s
  have hP1 : ∀ p ∈ P, 1 ≤ p := fun p hp => (hP p hp).1.one_le
  have hP2z : ∀ p ∈ P, 2 ≤ p ∧ (p : ℝ) < z := fun p hp =>
    ⟨(hP p hp).1.two_le, (hP p hp).2.2⟩
  have hg : ∀ p ∈ P, 0 ≤ ChenCore.chenG p ∧ ChenCore.chenG p ≤ 1 := by
    intro p hp
    have hp2 : 2 < p := (hP p hp).2.1
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have hpos_p : 0 < (p : ℝ) - 1 := by linarith
    simp only [ChenCore.chenG, hp2, ↓reduceIte]
    exact ⟨div_nonneg zero_le_one hpos_p.le, div_le_one_of_le₀ (by linarith) hpos_p.le⟩
  have hK1 : (1 : ℝ) ≤ 1 + ε := by linarith
  have hs_ge1 : 1 ≤ s :=
    (one_le_div (Real.log_pos hz)).mpr (Real.log_le_log (by linarith) hDz)
  have hId := BuchstabSwitching.ri_main_term_upper_eq ChenCore.chenG D P hP1
  change BuchstabSwitching.WPlus ChenCore.chenG D P = _ at hId
  rw [hId]
  have hIcc_eq : ∑ k ∈ Finset.Icc 1 P.card,
      BuchstabSwitching.T_sum ChenCore.chenG (2 * k - 1) D P =
      ∑ k ∈ Finset.range P.card,
        BuchstabSwitching.T_sum ChenCore.chenG (2 * k + 1) D P := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
    · intro k hk; rw [Finset.mem_range] at hk
      refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; omega
  rw [hIcc_eq]
  have hT_le : ∀ k ∈ Finset.range P.card,
      BuchstabSwitching.T_sum ChenCore.chenG (2 * k + 1) D P ≤
        BuchstabSwitching.sieveV ChenCore.chenG P *
          (BuchstabSwitching.fHat (2 * k + 1) s +
            BuchstabSwitching.E_bjs (1 + ε) (2 * k + 1) s) := by
    intro k _
    exact BuchstabSwitching.T_sum_le_fHat_add_E_bjs (by omega : 1 ≤ 2 * k + 1) hz
      (by simp [hDz]) hP2z hg hK1 hCond
  have hsum_T : ∑ k ∈ Finset.range P.card,
      BuchstabSwitching.T_sum ChenCore.chenG (2 * k + 1) D P ≤
      BuchstabSwitching.sieveV ChenCore.chenG P *
        ((∑ k ∈ Finset.range P.card, BuchstabSwitching.fHat (2 * k + 1) s) +
          (∑ k ∈ Finset.range P.card, BuchstabSwitching.E_bjs (1 + ε) (2 * k + 1) s)) := by
    calc ∑ k ∈ Finset.range P.card, BuchstabSwitching.T_sum ChenCore.chenG (2 * k + 1) D P
        ≤ ∑ k ∈ Finset.range P.card,
            BuchstabSwitching.sieveV ChenCore.chenG P *
              (BuchstabSwitching.fHat (2 * k + 1) s +
                BuchstabSwitching.E_bjs (1 + ε) (2 * k + 1) s) :=
          Finset.sum_le_sum hT_le
      _ = BuchstabSwitching.sieveV ChenCore.chenG P *
            ((∑ k ∈ Finset.range P.card, BuchstabSwitching.fHat (2 * k + 1) s) +
              (∑ k ∈ Finset.range P.card, BuchstabSwitching.E_bjs (1 + ε) (2 * k + 1) s)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hF_has := BuchstabSwitching.External.buchstabSeriesPremise_proved.1 s hs_ge1
  have hf_sum : ∑ k ∈ Finset.range P.card, BuchstabSwitching.fHat (2 * k + 1) s ≤
      BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s - 1 := by
    rw [← hF_has.tsum_eq]
    exact (BuchstabSwitching.fHat_odd_summable hs_ge1).sum_le_tsum _
      (fun k _ => BuchstabSwitching.fHat_nonneg _ _)
  have hc := BuchstabSwitching.validDecaySeq_const
  have hE_sum : ∑ k ∈ Finset.range P.card, BuchstabSwitching.E_bjs (1 + ε) (2 * k + 1) s ≤
      ε * bjsLyapBound := by
    have h1 : ∑ k ∈ Finset.range P.card, BuchstabSwitching.E_bjs (1 + ε) (2 * k + 1) s ≤
        ε * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε *
          (Real.exp 2 * BuchstabSwitching.h_bjs s) := by
      calc ∑ k ∈ Finset.range P.card, BuchstabSwitching.E_bjs (1 + ε) (2 * k + 1) s
          ≤ ∑ k ∈ Finset.range P.card,
              ε * BuchstabSwitching.tauBJS BuchstabSwitching.constDecaySeq ε (2 * k + 1) *
                Real.exp 2 * BuchstabSwitching.h_bjs s :=
            Finset.sum_le_sum fun k _ =>
              BuchstabSwitching.E_bjs_le_tauBJS hε0 hε hc (2 * k + 1) s (by omega) hs_ge1
        _ = ε * (∑ k ∈ Finset.range P.card,
              BuchstabSwitching.tauBJS BuchstabSwitching.constDecaySeq ε (2 * k + 1)) *
              (Real.exp 2 * BuchstabSwitching.h_bjs s) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]; ring
        _ ≤ ε * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε *
              (Real.exp 2 * BuchstabSwitching.h_bjs s) := by
            have hτ_le : ∑ k ∈ Finset.range P.card,
                BuchstabSwitching.tauBJS BuchstabSwitching.constDecaySeq ε (2 * k + 1) ≤
                BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε :=
              (BuchstabSwitching.tauBJS_odd_summable hε0 hε hc).sum_le_tsum _
                (fun k _ => BuchstabSwitching.tauBJS_nonneg hε0.le
                  (fun m hm => (hc.1 m hm).1.le) _)
            have hprod_nn : 0 ≤ Real.exp 2 * BuchstabSwitching.h_bjs s :=
              mul_nonneg (Real.exp_pos 2).le (BuchstabSwitching.h_bjs_nonneg s)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le hε0.le) hprod_nn
    have hC1_nn : 0 ≤ BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε :=
      tsum_nonneg fun _ => BuchstabSwitching.tauBJS_nonneg hε0.le
        (fun m hm => (hc.1 m hm).1.le) _
    have h2 : ε * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε *
          (Real.exp 2 * BuchstabSwitching.h_bjs s) ≤
        ε * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε * 1 :=
      mul_le_mul_of_nonneg_left (exp_two_mul_h_bjs_le_one (by linarith)) (by positivity)
    have h3 : ε * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε ≤ ε * bjsLyapBound :=
      mul_le_mul_of_nonneg_left (C1_bjs_le_lyapBound hε0 hε) hε0.le
    linarith
  have hV_nn : 0 ≤ BuchstabSwitching.sieveV ChenCore.chenG P :=
    Finset.prod_nonneg fun p hp => sub_nonneg.mpr (hg p hp).2
  nlinarith

/-! ### 4. Complete 2-Factor Well-Factorable Upper Linear Sieve Theorem per Band -/

private lemma chenG_lt_one_on_siftPrimes {N d p : ℕ} {z : ℝ}
    (hp : p ∈ ChenCore.siftPrimes N d z) : 0 ≤ ChenCore.chenG p ∧ ChenCore.chenG p < 1 := by
  have hp2 : 2 < p := (Finset.mem_filter.mp hp).2.2.1
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
  have hpos_p : 0 < (p : ℝ) - 1 := by linarith
  simp only [ChenCore.chenG, hp2, ↓reduceIte]
  exact ⟨div_nonneg zero_le_one hpos_p.le, (div_lt_one hpos_p).mpr (by linarith)⟩

private lemma allLevelsMertensCond_tail_filter
    {N z₀ : ℕ} {z u₀ K : ℝ}
    (hK : 1 ≤ K) (hu_le : u₀ ≤ ((z₀ + 1 : ℕ) : ℝ))
    (hCond : BuchstabSwitching.AllLevelsMertensCond ChenCore.chenG
      ((ChenCore.siftPrimes N 1 z).filter (fun p : ℕ => u₀ ≤ (p : ℝ))) K) :
    BuchstabSwitching.AllLevelsMertensCond ChenCore.chenG
      ((ChenCore.siftPrimes N 1 z).filter (fun p : ℕ => z₀ < p)) K := by
  set P₀ : Finset ℕ := (ChenCore.siftPrimes N 1 z).filter (fun p : ℕ => u₀ ≤ (p : ℝ))
  set P₁ : Finset ℕ := (ChenCore.siftPrimes N 1 z).filter (fun p : ℕ => z₀ < p)
  have hP₁_eq : P₁ = P₀.filter (fun p : ℕ => ((z₀ + 1 : ℕ) : ℝ) ≤ (p : ℝ)) := by
    ext p
    simp only [P₁, P₀, Finset.mem_filter]
    constructor
    · rintro ⟨hs, hgt⟩
      have hge : ((z₀ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show z₀ + 1 ≤ p by omega)
      exact ⟨⟨hs, le_trans hu_le hge⟩, hge⟩
    · rintro ⟨⟨hs, _⟩, hge⟩
      have hgt : z₀ + 1 ≤ p := by exact_mod_cast hge
      exact ⟨hs, by omega⟩
  rw [hP₁_eq]
  have hg₀ : ∀ p ∈ P₀, 0 ≤ ChenCore.chenG p ∧ ChenCore.chenG p < 1 := fun p hp =>
    chenG_lt_one_on_siftPrimes (Finset.filter_subset _ _ hp)
  have hg₁ : ∀ p ∈ P₀.filter (fun p : ℕ => ((z₀ + 1 : ℕ) : ℝ) ≤ (p : ℝ)), ChenCore.chenG p ≤ 1 :=
    fun p hp => (hg₀ p (Finset.filter_subset _ _ hp)).2.le
  refine BjsBridge.allLevelsMertensCond_of_from_and_ge hg₁
    (fun p hp => (Finset.mem_filter.mp hp).2) hK ?_
  intro w z₁ hw huw hwz
  rw [BuchstabSwitching.sieveV_filter_lt_eq_prod_mul
      (fun p hp => (hg₀ p (Finset.filter_subset _ _ hp)).2) hwz]
  have hsame :
      (P₀.filter (fun p : ℕ => ((z₀ + 1 : ℕ) : ℝ) ≤ (p : ℝ))).filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁) =
      P₀.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, h1, h2⟩; exact ⟨hp, h1, h2⟩
    · rintro ⟨hp, h1, h2⟩; exact ⟨⟨hp, le_trans huw h1⟩, h1, h2⟩
  rw [hsame]
  have hbase := hCond hw hwz
  rw [BuchstabSwitching.sieveV_filter_lt_eq_prod_mul (fun p hp => (hg₀ p hp).2) hwz] at hbase
  have hVz₀_pos : 0 < BuchstabSwitching.sieveV ChenCore.chenG
      (P₀.filter (fun p : ℕ => (p : ℝ) < z₁)) :=
    BuchstabSwitching.sieveV_pos fun p hp => (hg₀ p (Finset.filter_subset _ _ hp)).2
  have hprod_le :
      (∏ p ∈ P₀.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁), (1 - ChenCore.chenG p)⁻¹) ≤
        K * (Real.log z₁ / Real.log w) :=
    le_of_mul_le_mul_right (by linarith) hVz₀_pos
  have hVz₁_nn : 0 ≤ BuchstabSwitching.sieveV ChenCore.chenG
      ((P₀.filter (fun p : ℕ => ((z₀ + 1 : ℕ) : ℝ) ≤ (p : ℝ))).filter (fun p : ℕ => (p : ℝ) < z₁)) :=
    BuchstabSwitching.sieveV_nonneg fun p hp => hg₁ p (Finset.filter_subset _ _ hp)
  exact mul_le_mul_of_nonneg_right hprod_le hVz₁_nn

private lemma siftPrimes_split_small_large {N z₀ z₁ : ℕ} (hz : z₀ < z₁) :
    ChenCore.siftPrimes N 1 (z₁ : ℝ) =
      Dyadic2k.RI.oddCoprimePrimesUpTo N z₀ ∪
        ((ChenCore.siftPrimes N 1 (z₁ : ℝ)).filter (fun p => z₀ < p)) ∧
    Disjoint (Dyadic2k.RI.oddCoprimePrimesUpTo N z₀)
      ((ChenCore.siftPrimes N 1 (z₁ : ℝ)).filter (fun p => z₀ < p)) := by
  have hceil : Nat.ceil ((z₁ : ℕ) : ℝ) = z₁ := Nat.ceil_natCast z₁
  constructor
  · ext p
    simp only [ChenCore.siftPrimes, hceil, Dyadic2k.RI.oddCoprimePrimesUpTo,
      Dyadic2k.RI.oddPrimesUpTo, Finset.mem_union, Finset.mem_filter, Finset.mem_range, mul_one]
    constructor
    · rintro ⟨hplt, hpr, hp2, hnd⟩
      have hodd : Odd p := hpr.odd_of_ne_two (by omega)
      rcases le_or_gt p z₀ with hle | hgt
      · exact Or.inl ⟨⟨Nat.lt_succ_of_le hle, hpr, hodd⟩, hnd⟩
      · exact Or.inr ⟨⟨hplt, hpr, hp2, hnd⟩, hgt⟩
    · rintro (⟨⟨hple, hpr, hodd⟩, hnd⟩ | ⟨hs, _⟩)
      · have hp2 : 2 < p := by
          have := hpr.two_le
          by_contra hnot
          have heq : p = 2 := by omega
          exact (by decide : ¬ Odd (2 : ℕ)) (heq ▸ hodd)
        exact ⟨by omega, hpr, hp2, hnd⟩
      · exact hs
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 : p < z₀ + 1 :=
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1
    have h2 : z₀ < p := (Finset.mem_filter.mp hp2).2
    omega

private lemma convolution_support_properties
    {N A B : ℕ} {P Q : Finset ℕ} (hPQ : Disjoint P Q)
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p ∧ ¬ p ∣ N)
    (hQ : ∀ p ∈ Q, p.Prime ∧ Odd p ∧ ¬ p ∣ N)
    {sU rU : ArithmeticFunction ℝ}
    (hsU_supp : ∀ n, ¬ (Odd n ∧ n ≤ A) → sU n = 0)
    (hsU_pf : Dyadic2k.RI.HasPrimeSupport P sU)
    (hsU_sq : ∀ n, sU n ≠ 0 → Squarefree n)
    (hrU_supp : ∀ n, ¬ (Odd n ∧ n ≤ B) → rU n = 0)
    (hrU_pf : Dyadic2k.RI.HasPrimeSupport Q rU)
    (hrU_sq : ∀ n, rU n ≠ 0 → Squarefree n)
    {d : ℕ} (hd : Dyadic2k.RI.presievedUpper sU rU d ≠ 0) :
    1 ≤ d ∧ d ≤ A * B ∧ Odd d ∧ Squarefree d ∧ Nat.Coprime d N ∧ d.primeFactors ⊆ P ∪ Q := by
  have hd0 : d ≠ 0 := fun h => hd (by simp [Dyadic2k.RI.presievedUpper, h])
  have hodd_le : Odd d ∧ d ≤ A * B := by
    by_contra hnot
    exact hd (Dyadic2k.RI.oddSupport_convolution le_rfl hsU_supp hrU_supp d hnot)
  change (sU * rU) d ≠ 0 at hd
  rw [Dyadic2k.RI.convolution_apply] at hd
  obtain ⟨l, hl_div, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hl_ne : sU l ≠ 0 := left_ne_zero_of_mul hprod
  have hr_ne : rU (d / l) ≠ 0 := right_ne_zero_of_mul hprod
  have hcop_lr : Nat.Coprime l (d / l) :=
    Dyadic2k.RI.coprime_of_disjoint_prime_support hPQ hsU_pf hrU_pf hl_ne hr_ne
  have hmul_eq : l * (d / l) = d := Nat.mul_div_cancel' (Nat.mem_divisors.mp hl_div).1
  have hsq : Squarefree d := by
    rw [← hmul_eq]
    exact (Nat.squarefree_mul hcop_lr).mpr ⟨hsU_sq l hl_ne, hrU_sq (d / l) hr_ne⟩
  have hl0 : l ≠ 0 := fun h => hl_ne (by simp [h])
  have hr0 : d / l ≠ 0 := fun h => hr_ne (by simp [h])
  have hpf_sub : d.primeFactors ⊆ P ∪ Q := by
    rw [← hmul_eq, Nat.primeFactors_mul hl0 hr0]
    exact Finset.union_subset_union (hsU_pf l hl_ne) (hrU_pf (d / l) hr_ne)
  have hcopN : Nat.Coprime d N := by
    refine Nat.coprime_of_dvd fun p hp hpd hpN => ?_
    have hmem := hpf_sub (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0⟩)
    rcases Finset.mem_union.mp hmem with hmP | hmQ
    · exact (hP p hmP).2.2 hpN
    · exact (hQ p hmQ).2.2 hpN
  exact ⟨Nat.pos_of_ne_zero hd0, hodd_le.2, hodd_le.1, hsq, hcopN, hpf_sub⟩

private lemma pair_sieve_upper_of_divisorSum
    {N : ℕ} {S_mod : Finset ℕ} {P_all : Finset ℕ} {w : ℕ → ℝ} {T : Finset (ℕ × ℕ)}
    (hw_zero : ∀ d, w d ≠ 0 → d ∈ S_mod)
    (hdiv_ge : ∀ m : ℕ, m ≠ 0 →
      Dyadic2k.RI.sieveSetIndicator P_all m ≤ Dyadic2k.RI.divisorSum w m)
    (hT_lt : ∀ v ∈ T, v.1 * v.2 < N)
    (hT_cop : ∀ v ∈ T, ∀ d ∈ S_mod, Nat.Coprime (v.1 * v.2) d) :
    (((T.filter (fun v => ∀ p ∈ P_all, (v.1 * v.2) % p ≠ N % p)).card : ℝ)) ≤
      (T.card : ℝ) * (∑ d ∈ S_mod, w d / (d.totient : ℝ)) +
        ∑ d ∈ S_mod, w d * discN T N d := by
  have hpt : ∀ v ∈ T,
      (if ∀ p ∈ P_all, (v.1 * v.2) % p ≠ N % p then (1 : ℝ) else 0) ≤
        ∑ d ∈ S_mod, if (v.1 * v.2) % d = N % d then w d else 0 := by
    intro v hv
    have hltN : v.1 * v.2 < N := hT_lt v hv
    have hm_ne : N - v.1 * v.2 ≠ 0 := by omega
    have h1 := hdiv_ge (N - v.1 * v.2) hm_ne
    have hmod_iff : ∀ d : ℕ, d ∣ (N - v.1 * v.2) ↔ (v.1 * v.2) % d = N % d := by
      intro d
      constructor
      · rintro ⟨k, hk⟩
        have : N = v.1 * v.2 + d * k := by omega
        rw [this, Nat.add_mul_mod_self_left]
      · intro hmod
        exact (Nat.modEq_iff_dvd' hltN.le).mp hmod
    have hlhs :
        (if ∀ p ∈ P_all, (v.1 * v.2) % p ≠ N % p then (1 : ℝ) else 0) =
          Dyadic2k.RI.sieveSetIndicator P_all (N - v.1 * v.2) := by
      unfold Dyadic2k.RI.sieveSetIndicator
      congr 1
      exact propext ⟨fun h p hp hd => h p hp ((hmod_iff p).mp hd),
        fun h p hp hm => h p hp ((hmod_iff p).mpr hm)⟩
    have hrhs :
        Dyadic2k.RI.divisorSum w (N - v.1 * v.2) =
          ∑ d ∈ S_mod, if (v.1 * v.2) % d = N % d then w d else 0 := by
      unfold Dyadic2k.RI.divisorSum
      rw [← Finset.sum_filter, ← Finset.sum_filter_ne_zero,
        ← Finset.sum_filter_ne_zero (s := S_mod.filter _)]
      congr 1
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, hmod_iff]
      exact ⟨fun ⟨⟨hmod, _⟩, hw⟩ => ⟨⟨hw_zero d hw, hmod⟩, hw⟩,
        fun ⟨⟨_, hmod⟩, hw⟩ => ⟨⟨hmod, hm_ne⟩, hw⟩⟩
    rw [hlhs, ← hrhs]
    exact h1
  have hsum_v :
      (((T.filter (fun v => ∀ p ∈ P_all, (v.1 * v.2) % p ≠ N % p)).card : ℝ)) ≤
        ∑ d ∈ S_mod, w d * ((T.filter (fun v => (v.1 * v.2) % d = N % d)).card : ℝ) := by
    calc (((T.filter (fun v => ∀ p ∈ P_all, (v.1 * v.2) % p ≠ N % p)).card : ℝ))
        = ∑ v ∈ T, (if ∀ p ∈ P_all, (v.1 * v.2) % p ≠ N % p then (1 : ℝ) else 0) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
      _ ≤ ∑ v ∈ T, ∑ d ∈ S_mod, (if (v.1 * v.2) % d = N % d then w d else 0) :=
            Finset.sum_le_sum hpt
      _ = ∑ d ∈ S_mod, ∑ v ∈ T, (if (v.1 * v.2) % d = N % d then w d else 0) :=
            Finset.sum_comm
      _ = ∑ d ∈ S_mod, w d * ((T.filter (fun v => (v.1 * v.2) % d = N % d)).card : ℝ) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hdecomp :
      ∑ d ∈ S_mod, w d * ((T.filter (fun v => (v.1 * v.2) % d = N % d)).card : ℝ) =
        (T.card : ℝ) * (∑ d ∈ S_mod, w d / (d.totient : ℝ)) +
          ∑ d ∈ S_mod, w d * discN T N d := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hcop_eq : T.filter (fun v => Nat.Coprime (v.1 * v.2) d) = T :=
      Finset.filter_eq_self.mpr fun v hv => hT_cop v hv d hd
    unfold discN
    rw [hcop_eq]
    ring
  linarith

private lemma eventually_rpow_const_lt {α β : ℝ} (hαβ : α < β) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * x ^ α ≤ x ^ β := by
  have hdiff : 0 < β - α := sub_pos.mpr hαβ
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hdiff).eventually_ge_atTop (max 1 C)] with x hx1 hxC
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hC : C ≤ x ^ (β - α) := (le_max_right 1 C).trans hxC
  calc C * x ^ α ≤ x ^ (β - α) * x ^ α :=
        mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hx0.le α)
    _ = x ^ β := by rw [← Real.rpow_add hx0]; congr 1; ring

set_option maxHeartbeats 2500000 in
theorem well_factorable_upper_sieve_band
    (ϑ σ₁ σ₂ δ : ℝ)
    (hϑ_lo : 2 / 5 ≤ ϑ) (hϑ_hi : ϑ ≤ 3 / 5)
    (hσ₁ : 1 / 10 ≤ σ₁) (hσ₂ : 1 / 50 ≤ σ₂) (hsum : σ₁ + σ₂ = ϑ)
    (hδ : 0 < δ) :
    ∃ (J K_cost N₀ : ℕ) (C_cost : ℝ),
      0 < J ∧ 0 < C_cost ∧ 64 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → Even N →
        let A := Nat.floor ((N : ℝ) ^ σ₁)
        let B := Nat.floor ((N : ℝ) ^ σ₂)
        let S_mod := (Finset.Icc 1 (A * B)).filter
          (fun d => Odd d ∧ Squarefree d ∧ Nat.Coprime d N)
        ∃ (z₁ : ℕ) (w : ℕ → ℝ),
          2 ≤ z₁ ∧ (z₁ : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) ∧
          (∀ d, w d ≠ 0 → d ∈ S_mod ∧ ∀ p ∈ d.primeFactors, p < z₁) ∧
          Dyadic2k.RI.RealBilinearExpansion S_mod w A B J
            (C_cost * (Real.log (N : ℝ)) ^ K_cost) ∧
          ∀ T : Finset (ℕ × ℕ),
            (∀ v ∈ T, z₁ ≤ v.1 ∧ z₁ ≤ v.2 ∧ v.1.Prime ∧ v.2.Prime ∧ v.1 * v.2 < N) →
            (((T.filter (fun v =>
                ∀ p ∈ ChenCore.siftPrimes N 1 (z₁ : ℝ), (v.1 * v.2) % p ≠ N % p)).card : ℝ)) ≤
              (T.card : ℝ) *
                ((4 / ϑ + δ) * ChenCore.singularFactor N 1 / Real.log (N : ℝ)) +
              ∑ d ∈ S_mod, w d * discN T N d := by
  -- 1. Choose τ > 0 so 4 / (ϑ - 2 * τ) ≤ 4 / ϑ + δ / 2.
  set τ : ℝ := min (1 / 200) (δ / 400)
  have hτ_pos : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ_hi : τ ≤ 1 / 200 := min_le_left _ _
  set ϑ' : ℝ := ϑ - τ
  have hϑ'_lo : 39 / 100 ≤ ϑ' := by dsimp [ϑ']; linarith
  have hϑ'_hi : ϑ' < 3 / 5 := by dsimp [ϑ']; linarith
  have h_inv_step : 4 / (ϑ - 2 * τ) ≤ 4 / ϑ + δ / 2 := by
    have h1 : 0 < ϑ - 2 * τ := by linarith
    have h2 : 0 < ϑ := by linarith
    have h3 : (1 / 7 : ℝ) ≤ (ϑ - 2 * τ) * ϑ := by nlinarith
    have h4 : 4 / (ϑ - 2 * τ) - 4 / ϑ = 8 * τ / ((ϑ - 2 * τ) * ϑ) := by
      field_simp [h1.ne', h2.ne']; ring
    have h5 : 8 * τ / ((ϑ - 2 * τ) * ϑ) ≤ 8 * (δ / 400) / (1 / 7 : ℝ) := by
      apply div_le_div₀ (by positivity)
      · exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      · norm_num
      · exact h3
    have h6 : 8 * (δ / 400) / (1 / 7 : ℝ) ≤ δ / 2 := by linarith
    linarith
  -- 2. Choose tiny relative error parameter ν > 0 so (1 + ν)^3 * (4 / (ϑ - 2*τ)) ≤ 4 / ϑ + δ.
  set M_cap : ℝ := 4 / (ϑ - 2 * τ)
  have hM_pos : 0 < M_cap := by dsimp [M_cap]; exact div_pos (by norm_num) (by linarith)
  have hM_le20 : M_cap ≤ 20 := by
    dsimp [M_cap]
    rw [div_le_iff₀ (by linarith)]
    linarith
  set ν : ℝ := min (1 / 10) (δ / 300)
  have hν_pos : 0 < ν := lt_min (by norm_num) (by positivity)
  have hν_le10 : ν ≤ 1 / 10 := min_le_left _ _
  have hν_prod : M_cap * (1 + ν) ^ 3 ≤ 4 / ϑ + δ := by
    have hν2 : ν * ν ≤ (1 / 10 : ℝ) * ν := mul_le_mul_of_nonneg_right hν_le10 hν_pos.le
    have hν3 : ν * ν * ν ≤ (1 / 10 : ℝ) * ((1 / 10 : ℝ) * ν) := by
      calc ν * ν * ν ≤ ((1 / 10 : ℝ) * ν) * (1 / 10 : ℝ) :=
            mul_le_mul hν2 hν_le10 hν_pos.le (by positivity)
        _ = (1 / 10 : ℝ) * ((1 / 10 : ℝ) * ν) := by ring
    have hcube : (1 + ν) ^ 3 ≤ 1 + 4 * ν := by
      have : (1 + ν) ^ 3 = 1 + 3 * ν + 3 * (ν * ν) + ν * ν * ν := by ring
      linarith
    have h1 : M_cap * (1 + ν) ^ 3 ≤ M_cap * (1 + 4 * ν) :=
      mul_le_mul_of_nonneg_left hcube hM_pos.le
    have h2 : M_cap * 4 * ν ≤ 20 * 4 * (δ / 300) := by
      have hm1 : M_cap * 4 ≤ 20 * 4 := by linarith
      exact mul_le_mul hm1 (min_le_right _ _) hν_pos.le (by norm_num)
    linarith
  -- 3. Pick e, ε_bjs, ε_mert from ν.
  set e : ℝ := Real.log (1 + ν)
  have he_pos : 0 < e := Real.log_pos (by linarith)
  have hexp_e : Real.exp e = 1 + ν := Real.exp_log (by linarith)
  obtain ⟨M_aux, hM_aux_pos, hSmall⟩ :=
    Dyadic2k.RI.exists_smallPrime_coprime_sieve_weights e he_pos
  set ε_bjs : ℝ := min (1 / 74) (ν / ((bjsLyapBound + 1) * 2))
  have hbjs1_pos : 0 < (bjsLyapBound + 1) * 2 := by linarith [bjsLyapBound_nonneg]
  have hε_bjs_pos : 0 < ε_bjs := lt_min (by norm_num) (div_pos hν_pos hbjs1_pos)
  have hε_bjs_74 : ε_bjs ≤ 1 / 74 := min_le_left _ _
  have hε_bjs_err : ε_bjs * bjsLyapBound * Real.exp (-Real.eulerMascheroniConstant) ≤ (2 / 3 : ℝ) * ν := by
    have hexp_neg_le1 : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
    have hden_pos : 0 < ν / ((bjsLyapBound + 1) * 2) := div_pos hν_pos hbjs1_pos
    have h1 : ε_bjs * bjsLyapBound ≤ (ν / ((bjsLyapBound + 1) * 2)) * (bjsLyapBound + 1) :=
      mul_le_mul (min_le_right _ _) (by linarith) bjsLyapBound_nonneg hden_pos.le
    have h2 : (ν / ((bjsLyapBound + 1) * 2)) * (bjsLyapBound + 1) = ν / 2 := by
      field_simp [(by linarith [bjsLyapBound_nonneg] : bjsLyapBound + 1 ≠ 0)]
    have h3 : ε_bjs * bjsLyapBound * Real.exp (-Real.eulerMascheroniConstant) ≤ (ν / 2) * 1 :=
      mul_le_mul (h1.trans_eq h2) hexp_neg_le1 (Real.exp_pos _).le (by positivity)
    linarith
  obtain ⟨u₀, hu₀_exp, hMertCond⟩ := ChenMertens.chen_allLevelsMertensCond hε_bjs_pos
  obtain ⟨N_mert, hMertAsymp⟩ := ChenMertens.chen_eulerProd_asymp_mul ν hν_pos
  -- 4. Set η, R, and cost constants.
  set η : ℝ := min (ChenCore.t0 / 2) (τ / (4 * (M_aux : ℝ) + 8))
  have hη_pos : 0 < η := lt_min (by unfold ChenCore.t0; norm_num) (by positivity)
  have hMη_le : (M_aux : ℝ) * η ≤ τ / 4 := by
    have hle : η ≤ τ / (4 * (M_aux : ℝ) + 8) := min_le_right _ _
    have hden : 0 < 4 * (M_aux : ℝ) + 8 := by positivity
    have h1 : (M_aux : ℝ) * (τ / (4 * (M_aux : ℝ) + 8)) ≤ τ / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num)]
      have hM0 : (0 : ℝ) ≤ (M_aux : ℝ) := Nat.cast_nonneg _
      nlinarith only [hτ_pos, hM0]
    exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)).trans h1
  set R_deg : ℕ := Nat.ceil (2 / η)
  obtain ⟨C_dyad, hC_dyad_nn, hCostDyad⟩ := Dyadic2k.RI.rosserWholeCost_dyadic R_deg
  set K_cost : ℕ := (R_deg + 1) ^ 2
  set C_cost : ℝ := (C_dyad + 1) * (4 : ℝ) ^ K_cost
  have hC_cost_pos : 0 < C_cost := by dsimp [C_cost]; positivity
  -- 5. Asymptotic threshold for N.
  have h_ev1 := eventually_rpow_const_lt (by linarith : ϑ - 3 * τ / 4 < ϑ)
    (8 * ((2 ^ (R_deg + 2) : ℕ) : ℝ))
  have h_ev2 := eventually_rpow_const_lt (by linarith : ϑ' / 3 < 1 / 4) (2 : ℝ)
  have h_ev3 := eventually_rpow_const_lt (by linarith : (M_aux : ℝ) * η < σ₁) (2 : ℝ)
  have h_ev4 := (tendsto_rpow_atTop hη_pos).eventually_ge_atTop (max 4 (u₀ + 2))
  have h_ev5 := (tendsto_rpow_atTop (by positivity : 0 < η / 2)).eventually_ge_atTop
    ((2 : ℝ) ^ (η / 2) + 2)
  have h_ev6 := (tendsto_rpow_atTop (by linarith : 0 < σ₁)).eventually_ge_atTop (4 : ℝ)
  have h_ev7 := (tendsto_rpow_atTop (by linarith : 0 < σ₂)).eventually_ge_atTop (4 : ℝ)
  have h_ev8 := (tendsto_rpow_atTop (by linarith : 0 < ϑ')).eventually_ge_atTop (64 : ℝ)
  have h_ev9 := eventually_rpow_const_lt (by linarith : ϑ - 2 * τ < ϑ') (2 : ℝ)
  have h_ev10 := eventually_rpow_const_lt
    (by unfold ChenCore.t0; linarith : 3 * (ChenCore.t0 / 2) < ϑ') (2 : ℝ)
  have h_ev_all := ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (h_ev1.and (h_ev2.and (h_ev3.and (h_ev4.and (h_ev5.and
      (h_ev6.and (h_ev7.and (h_ev8.and (h_ev9.and h_ev10)))))))))).and
    (eventually_ge_atTop (max 64 N_mert))
  obtain ⟨N₀_raw, hN₀_raw⟩ := eventually_atTop.mp h_ev_all
  set N₀ : ℕ := max 64 N₀_raw
  refine ⟨R_deg + 1, K_cost, N₀, C_cost, by omega, hC_cost_pos, le_max_left _ _, ?_⟩
  intro N hN hEven
  obtain ⟨⟨hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10⟩, hN_base⟩ :=
    hN₀_raw N ((le_max_right _ _).trans hN)
  have hN64 : 64 ≤ N := (le_max_left _ _).trans hN_base
  have hN_mert : N_mert ≤ N := (le_max_right _ _).trans hN_base
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN_ge2 : (2 : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp 2 ≤ (64 : ℝ) := by
      have he1 := Real.exp_one_lt_d9.le
      have he0 := (Real.exp_pos 1).le
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [he1, he0, hsq]
    have h2 : Real.exp 2 ≤ (N : ℝ) := h1.trans (by exact_mod_cast hN64)
    simpa using Real.log_le_log (Real.exp_pos 2) h2
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  -- Construct cutoffs for this N.
  let A := Nat.floor ((N : ℝ) ^ σ₁)
  let B := Nat.floor ((N : ℝ) ^ σ₂)
  let S_mod := (Finset.Icc 1 (A * B)).filter
    (fun d => Odd d ∧ Squarefree d ∧ Nat.Coprime d N)
  set D_ros : ℕ := Nat.floor ((N : ℝ) ^ ϑ')
  set z₁ : ℕ := Nat.ceil ((D_ros : ℝ) ^ (1 / 3 : ℝ))
  set z₀ : ℕ := Nat.floor ((N : ℝ) ^ η)
  set u_aux : ℕ := Nat.floor ((N : ℝ) ^ ((M_aux : ℝ) * η))
  have hD_ros_hi : (D_ros : ℝ) ≤ (N : ℝ) ^ ϑ' := Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
  have hD_ros_lo : (1 / 2 : ℝ) * (N : ℝ) ^ ϑ' ≤ (D_ros : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ ϑ')
    linarith only [hfl, hev8]
  have hD_ros_ge32 : 32 ≤ D_ros := by
    have : (32 : ℝ) ≤ (D_ros : ℝ) := by linarith only [hD_ros_lo, hev8]
    exact_mod_cast this
  have hD_ros_le_N : D_ros ≤ N := by
    have : (D_ros : ℝ) ≤ (N : ℝ) :=
      hD_ros_hi.trans ((Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)).trans_eq (Real.rpow_one _))
    exact_mod_cast this
  have hz₁_ge4 : 4 ≤ z₁ := by
    have h1 : (3 : ℝ) < (D_ros : ℝ) ^ (1 / 3 : ℝ) := by
      have : (27 : ℝ) < (D_ros : ℝ) := by exact_mod_cast (show 27 < D_ros by omega)
      calc (3 : ℝ) = (27 : ℝ) ^ (1 / 3 : ℝ) := by
            rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
        _ < (D_ros : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_lt_rpow (by norm_num) this (by norm_num)
    have h2 : 3 < z₁ := Nat.lt_ceil.mpr (by exact_mod_cast h1)
    omega
  have hz₁_lo : (D_ros : ℝ) ^ (1 / 3 : ℝ) ≤ (z₁ : ℝ) := Nat.le_ceil _
  have hz₁_hi_D : (z₁ : ℝ) ≤ (D_ros : ℝ) ^ (1 / 3 : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)).le
  have hz₁_le_quarter : (z₁ : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (D_ros : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (ϑ' / 3) := by
      calc (D_ros : ℝ) ^ (1 / 3 : ℝ) ≤ ((N : ℝ) ^ ϑ') ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hD_ros_hi (by norm_num)
        _ = (N : ℝ) ^ (ϑ' / 3) := by rw [← Real.rpow_mul hN_pos.le]; ring_nf
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (ϑ' / 3) :=
      Real.one_le_rpow hN_ge1 (by linarith)
    calc (z₁ : ℝ) ≤ (D_ros : ℝ) ^ (1 / 3 : ℝ) + 1 := hz₁_hi_D
      _ ≤ 2 * (N : ℝ) ^ (ϑ' / 3) := by linarith only [h1, h2]
      _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := hev2
  have hz₀_ge2 : 2 ≤ z₀ := by
    have h4N : (4 : ℝ) ≤ (N : ℝ) ^ η := (le_max_left _ _).trans hev4
    have hfl : (N : ℝ) ^ η < (z₀ : ℝ) + 1 := Nat.lt_floor_add_one ((N : ℝ) ^ η)
    have hzR : (3 : ℝ) < (z₀ : ℝ) := by linarith only [h4N, hfl]
    have : 3 < z₀ := by exact_mod_cast hzR
    omega
  have hu₀_le_z₀ : u₀ ≤ ((z₀ + 1 : ℕ) : ℝ) := by
    have h1 : u₀ + 2 ≤ (N : ℝ) ^ η := (le_max_right _ _).trans hev4
    have h2 := Nat.lt_floor_add_one ((N : ℝ) ^ η)
    push_cast
    linarith
  have hz₀_lt_z₁ : z₀ < z₁ := by
    have h1 : (z₀ : ℝ) ≤ (N : ℝ) ^ η := Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
    have h2 : η ≤ τ / 4 := by
      have : (1 : ℝ) ≤ (M_aux : ℝ) := by exact_mod_cast hM_aux_pos
      nlinarith [hMη_le]
    have h3 : (N : ℝ) ^ η < (1 / 2 : ℝ) * (N : ℝ) ^ (ϑ' / 3) := by
      have h4le : (4 : ℝ) ≤ (N : ℝ) ^ η := (le_max_left 4 (u₀ + 2)).trans hev4
      have h4 : (4 : ℝ) * (N : ℝ) ^ η ≤ (N : ℝ) ^ (ϑ' / 3) := by
        calc (4 : ℝ) * (N : ℝ) ^ η ≤ (N : ℝ) ^ η * (N : ℝ) ^ η :=
              mul_le_mul_of_nonneg_right h4le (Real.rpow_nonneg hN_pos.le _)
          _ = (N : ℝ) ^ (2 * η) := by rw [← Real.rpow_add hN_pos]; ring_nf
          _ ≤ (N : ℝ) ^ (ϑ' / 3) := Real.rpow_le_rpow_of_exponent_le hN_ge1
              (by linarith only [h2, hτ_hi, hϑ'_lo])
      have hpos_η : 0 < (N : ℝ) ^ η := Real.rpow_pos_of_pos hN_pos η
      linarith only [h4, hpos_η]
    have h4 : ((1 / 2 : ℝ) * (N : ℝ) ^ ϑ') ^ (1 / 3 : ℝ) ≤ (D_ros : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hD_ros_lo (by norm_num)
    have h5 : (1 / 2 : ℝ) * (N : ℝ) ^ (ϑ' / 3) ≤ ((1 / 2 : ℝ) * (N : ℝ) ^ ϑ') ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hN_pos.le _),
        ← Real.rpow_mul hN_pos.le, show ϑ' * (1 / 3 : ℝ) = ϑ' / 3 by ring]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN_pos.le _)
      have hcube : (1 / 2 : ℝ) ^ (3 : ℕ) ≤ (1 / 2 : ℝ) := by norm_num
      have := Real.rpow_le_rpow (by norm_num) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
      norm_num at this
      exact this
    have hltR : (z₀ : ℝ) < (z₁ : ℝ) := by linarith only [h1, h3, h4, h5, hz₁_lo]
    exact_mod_cast hltR
  have hz₀M_le_u : z₀ ^ M_aux ≤ u_aux := by
    apply Nat.le_floor
    calc ((z₀ ^ M_aux : ℕ) : ℝ) = (z₀ : ℝ) ^ M_aux := by push_cast; rfl
      _ ≤ ((N : ℝ) ^ η) ^ M_aux :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hN_pos.le _)) _
      _ = (N : ℝ) ^ ((M_aux : ℝ) * η) := by
          rw [← Real.rpow_natCast _ M_aux, ← Real.rpow_mul hN_pos.le, mul_comm]
  -- Obtain small-prime Brun weights and large-prime Rosser weight.
  obtain ⟨sL, sU, hs_supp, hs_abs, hs_pf, hsU_sq, hs_div, hs_mass⟩ :=
    hSmall N z₀ u_aux hz₀_ge2 hz₀M_le_u
  set P_small := Dyadic2k.RI.oddCoprimePrimesUpTo N z₀
  set P_large := (ChenCore.siftPrimes N 1 (z₁ : ℝ)).filter (fun p => z₀ < p)
  set P_all := ChenCore.siftPrimes N 1 (z₁ : ℝ)
  obtain ⟨hP_union, hP_disj⟩ := siftPrimes_split_small_large (N := N) hz₀_lt_z₁
  set rU := Dyadic2k.RI.rosserArithmeticWeight P_large D_ros true
  set w_fn : ArithmeticFunction ℝ := Dyadic2k.RI.presievedUpper sU rU
  have hPl_odd : ∀ p ∈ P_large, p.Prime ∧ Odd p := by
    intro p hp
    have hs := (Finset.mem_filter.mp hp).1
    have hpr : p.Prime := (Finset.mem_filter.mp hs).2.1
    have hp2 : 2 < p := (Finset.mem_filter.mp hs).2.2.1
    exact ⟨hpr, hpr.odd_of_ne_two (by omega)⟩
  have hPs_full : ∀ p ∈ P_small, p.Prime ∧ Odd p ∧ ¬ p ∣ N := by
    intro p hp
    obtain ⟨hodd, hnd⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hpr, hod⟩ := Finset.mem_filter.mp hodd
    exact ⟨hpr, hod, hnd⟩
  have hPl_full : ∀ p ∈ P_large, p.Prime ∧ Odd p ∧ ¬ p ∣ N := by
    intro p hp
    have hs := (Finset.mem_filter.mp hp).1
    have hnd : ¬ p ∣ N := by simpa using (Finset.mem_filter.mp hs).2.2.2
    exact ⟨(hPl_odd p hp).1, (hPl_odd p hp).2, hnd⟩
  have hsU_pf : Dyadic2k.RI.HasPrimeSupport P_small sU := by
    intro n hn p hp
    by_contra hnot
    exact hn ((hs_pf n p hp hnot).2)
  have hrU_pf : Dyadic2k.RI.HasPrimeSupport P_large rU := fun n hn =>
    (Dyadic2k.RI.rosserArithmeticWeight_support P_large D_ros true hPl_odd hn).2.2.2
  have hrU_sq : ∀ n, rU n ≠ 0 → Squarefree n := by
    intro n hn
    have hdiv := (Dyadic2k.RI.rosserArithmeticWeight_support P_large D_ros true hPl_odd hn).1
    have hpf : (∏ p ∈ P_large, p).primeFactors = P_large :=
      Nat.primeFactors_prod fun p hp => (hPl_odd p hp).1
    have hsqP : Squarefree (∏ p ∈ P_large, p) := by
      have h := Nat.squarefree_prod_primeFactors (∏ p ∈ P_large, p)
      rwa [hpf] at h
    exact hsqP.squarefree_of_dvd (Nat.mem_divisors.mp hdiv).1
  have hrU_supp : ∀ n, ¬ (Odd n ∧ n ≤ D_ros) → rU n = 0 := by
    intro n hn
    by_contra hne
    have h := Dyadic2k.RI.rosserArithmeticWeight_support P_large D_ros true hPl_odd hne
    exact hn ⟨h.2.1, h.2.2.1.le⟩
  have hA_lo : (1 / 2 : ℝ) * (N : ℝ) ^ σ₁ ≤ (A : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ σ₁); linarith only [hfl, hev6]
  have hB_lo : (1 / 2 : ℝ) * (N : ℝ) ^ σ₂ ≤ (B : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ σ₂); linarith only [hfl, hev7]
  have hB_ge1 : 1 ≤ B := by
    have h2B : (1 : ℝ) ≤ (B : ℝ) := by linarith only [hB_lo, hev7]
    exact_mod_cast h2B
  have hu_le_A : u_aux ≤ A := by
    have h1 : (u_aux : ℝ) ≤ (N : ℝ) ^ ((M_aux : ℝ) * η) :=
      Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
    have hnn : 0 ≤ (N : ℝ) ^ ((M_aux : ℝ) * η) := Real.rpow_nonneg hN_pos.le _
    have h2 : (u_aux : ℝ) ≤ (A : ℝ) := by linarith only [h1, hnn, hev3, hA_lo]
    exact_mod_cast h2
  have hlevel_AB : u_aux * (2 ^ (R_deg + 2) * D_ros) ≤ A * B := by
    have h1 : (u_aux : ℝ) ≤ (N : ℝ) ^ (τ / 4) :=
      (Nat.floor_le (Real.rpow_nonneg hN_pos.le _)).trans
        (Real.rpow_le_rpow_of_exponent_le hN_ge1 hMη_le)
    have h2 : (u_aux : ℝ) * (((2 ^ (R_deg + 2) : ℕ) : ℝ) * (D_ros : ℝ)) ≤
        ((2 ^ (R_deg + 2) : ℕ) : ℝ) * (N : ℝ) ^ (ϑ - 3 * τ / 4) := by
      have hmul := mul_le_mul h1 hD_ros_hi (Nat.cast_nonneg _) (by positivity)
      calc (u_aux : ℝ) * (((2 ^ (R_deg + 2) : ℕ) : ℝ) * (D_ros : ℝ))
          = ((2 ^ (R_deg + 2) : ℕ) : ℝ) * ((u_aux : ℝ) * (D_ros : ℝ)) := by ring
        _ ≤ ((2 ^ (R_deg + 2) : ℕ) : ℝ) * ((N : ℝ) ^ (τ / 4) * (N : ℝ) ^ ϑ') :=
            mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
        _ = ((2 ^ (R_deg + 2) : ℕ) : ℝ) * (N : ℝ) ^ (ϑ - 3 * τ / 4) := by
            rw [← Real.rpow_add hN_pos]; congr 2; dsimp [ϑ']; ring
    have h3 : (1 / 4 : ℝ) * (N : ℝ) ^ ϑ ≤ (A : ℝ) * (B : ℝ) := by
      calc (1 / 4 : ℝ) * (N : ℝ) ^ ϑ
          = ((1 / 2 : ℝ) * (N : ℝ) ^ σ₁) * ((1 / 2 : ℝ) * (N : ℝ) ^ σ₂) := by
              rw [← hsum, Real.rpow_add hN_pos]; ring
        _ ≤ (A : ℝ) * (B : ℝ) := mul_le_mul hA_lo hB_lo (by positivity) (Nat.cast_nonneg _)
    have h4 : (u_aux : ℝ) * (((2 ^ (R_deg + 2) : ℕ) : ℝ) * (D_ros : ℝ)) ≤ (A : ℝ) * (B : ℝ) := by
      have hev1' : ((2 ^ (R_deg + 2) : ℕ) : ℝ) * (N : ℝ) ^ (ϑ - 3 * τ / 4) ≤ (1 / 8 : ℝ) * (N : ℝ) ^ ϑ := by
        linarith only [hev1]
      have hNϑ_nn : 0 ≤ (N : ℝ) ^ ϑ := Real.rpow_nonneg hN_pos.le ϑ
      linarith only [h2, hev1', h3, hNϑ_nn]
    exact_mod_cast h4
  have huD_le_AB : u_aux * D_ros ≤ A * B := by
    calc u_aux * D_ros ≤ u_aux * (2 ^ (R_deg + 2) * D_ros) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
      _ ≤ A * B := hlevel_AB
  refine ⟨z₁, (w_fn : ℕ → ℝ), by omega, hz₁_le_quarter, ?_, ?_, ?_⟩
  -- (a) Support in S_mod and primeFactors < z₁
  · intro d hd
    obtain ⟨hd1, hd_le, hd_odd, hd_sq, hd_cop, hd_pf⟩ :=
      convolution_support_properties hP_disj hPs_full hPl_full
        (fun n hn => (hs_supp n hn).2) hsU_pf hsU_sq hrU_supp hrU_pf hrU_sq hd
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_le.trans huD_le_AB⟩,
      hd_odd, hd_sq, hd_cop⟩, ?_⟩
    intro p hp
    have hmem : p ∈ P_all := by dsimp only [P_all]; rw [hP_union]; exact hd_pf hp
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
    rwa [Nat.ceil_natCast] at hlt
  -- (b) 2-Factor RealBilinearExpansion via dyadic power k = Nat.log 2 N + 1
  · set k_dyad : ℕ := Nat.log 2 N + 1
    have hN_lt_2k : N < 2 ^ k_dyad := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    have h2k_le_2N : 2 ^ k_dyad ≤ 2 * N := by
      dsimp [k_dyad]
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    have hPl_dyad : ∀ p ∈ P_large,
        p.Prime ∧ (((2 ^ k_dyad : ℕ) : ℝ) ^ (η / 2)) ≤ (p : ℝ) ∧ p ≤ 2 ^ k_dyad := by
      intro p hp
      obtain ⟨hs, hgt⟩ := Finset.mem_filter.mp hp
      have hpr : p.Prime := (Finset.mem_filter.mp hs).2.1
      have hplt : p < z₁ := by
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
        rwa [Nat.ceil_natCast] at h1
      have hp_le_N : p ≤ N := by
        have h1 : (p : ℝ) ≤ (N : ℝ) :=
          ((Nat.cast_le.mpr hplt.le).trans hz₁_le_quarter).trans
            ((Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)).trans_eq (Real.rpow_one _))
        exact_mod_cast h1
      have hp_lo : (((2 ^ k_dyad : ℕ) : ℝ) ^ (η / 2)) ≤ (p : ℝ) := by
        have h1 : (((2 ^ k_dyad : ℕ) : ℝ) ^ (η / 2)) ≤ ((2 : ℝ) * (N : ℝ)) ^ (η / 2) := by
          refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by positivity)
          exact_mod_cast h2k_le_2N
        have h2 : ((2 : ℝ) * (N : ℝ)) ^ (η / 2) = (2 : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2) :=
          Real.mul_rpow (by norm_num) hN_pos.le
        have h3 : (2 : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2) ≤ (N : ℝ) ^ η := by
          calc (2 : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2)
              ≤ (N : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2) :=
                mul_le_mul_of_nonneg_right (by linarith only [hev5]) (Real.rpow_nonneg hN_pos.le _)
            _ = (N : ℝ) ^ η := by rw [← Real.rpow_add hN_pos]; ring_nf
        have h4 : (N : ℝ) ^ η < ((z₀ + 1 : ℕ) : ℝ) := by
          push_cast; exact Nat.lt_floor_add_one _
        have h5 : ((z₀ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show z₀ + 1 ≤ p by omega)
        linarith only [h1, h2, h3, h4, h5]
      exact ⟨hpr, hp_lo, hp_le_N.trans hN_lt_2k.le⟩
    have hR_ceil : Nat.ceil (1 / (η / 2)) ≤ R_deg := by
      dsimp [R_deg]
      rw [show 1 / (η / 2) = 2 / η by ring]
    have hexp := Dyadic2k.RI.seeded_rosser_real_split (N := 2 ^ k_dyad) (D := D_ros)
      (R := R_deg) (A := A) (B := B) (u := u_aux) (J := 0) (b := η / 2)
      (by positivity) (by omega) (hD_ros_le_N.trans hN_lt_2k.le) hR_ceil
      true P_large hPl_dyad (by simp) hlevel_AB sU S_mod hu_le_A hB_ge1
      (fun n hn => (hs_supp n (fun h => Nat.not_le.mpr hn h.2)).2)
      (fun n => by simpa using (hs_abs n).2)
    simp only [Nat.zero_add] at hexp
    refine hexp.cost_mono ?_
    have hk_le : 1 + (k_dyad : ℝ) ≤ 4 * Real.log (N : ℝ) := by
      have h1 : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
        have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have hlog := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow] at hlog
        exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr (by linarith)
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h2 : Real.log (N : ℝ) / Real.log 2 ≤ 2 * Real.log (N : ℝ) := by
        rw [div_le_iff₀ (by linarith only [hlog2])]
        nlinarith only [hlog2, hlogN_pos]
      dsimp [k_dyad]
      push_cast
      linarith only [h1, h2, hlogN_ge2]
    calc (∑ r : Fin (R_deg + 1), Dyadic2k.RI.rosserExpansionCost (2 ^ k_dyad) r.val)
        ≤ C_dyad * (1 + (k_dyad : ℝ)) ^ K_cost := hCostDyad k_dyad
      _ ≤ (C_dyad + 1) * (4 * Real.log (N : ℝ)) ^ K_cost := by
          refine mul_le_mul (by linarith)
            (pow_le_pow_left₀ (by positivity) hk_le K_cost) (by positivity) (by linarith)
      _ = C_cost * (Real.log (N : ℝ)) ^ K_cost := by
          dsimp [C_cost]; rw [mul_pow]; ring
  -- (c) Sieve upper bound on T with main term <= (4 / ϑ + δ) * singularFactor N 1 / log N
  · intro T hT
    have hdiv_ge : ∀ m : ℕ, m ≠ 0 →
        Dyadic2k.RI.sieveSetIndicator P_all m ≤ Dyadic2k.RI.divisorSum (w_fn : ℕ → ℝ) m := by
      intro m hm
      have hs_m := hs_div m hm
      have hPl_D : ∀ p ∈ P_large, p < D_ros := by
        intro p hp
        have hplt : p < z₁ := by
          have h1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
          rwa [Nat.ceil_natCast] at h1
        have h1 : (z₁ : ℝ) ≤ (D_ros : ℝ) := by
          have hd3 : (D_ros : ℝ) ^ (1 / 3 : ℝ) + 1 ≤ (D_ros : ℝ) := by
            have hge32 : (32 : ℝ) ≤ (D_ros : ℝ) := by exact_mod_cast hD_ros_ge32
            have hc : (D_ros : ℝ) ^ (1 / 3 : ℝ) ≤ (D_ros : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            have hsq : (D_ros : ℝ) ^ (1 / 2 : ℝ) * (D_ros : ℝ) ^ (1 / 2 : ℝ) = (D_ros : ℝ) := by
              rw [← Real.rpow_add (by linarith), add_halves, Real.rpow_one]
            have hge4 : (4 : ℝ) ≤ (D_ros : ℝ) ^ (1 / 2 : ℝ) := by
              have := Real.rpow_le_rpow (by norm_num)
                (show (16 : ℝ) ≤ (D_ros : ℝ) by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 2)
              have h16 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
                rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by norm_num)]; norm_num
              linarith
            nlinarith only [hc, hsq, hge4]
          exact hz₁_hi_D.trans hd3
        exact lt_of_lt_of_le hplt (by exact_mod_cast h1)
      have hl_m := Dyadic2k.RI.rosser_divisor_sum_sandwich P_large D_ros hm
        (fun p hp => (hPl_odd p hp).1) hPl_D (by omega)
      have hsl_pf : Dyadic2k.RI.HasPrimeSupport P_small sL := by
        intro n hn p hp
        by_contra hnot
        exact hn ((hs_pf n p hp hnot).1)
      have hrl_pf : Dyadic2k.RI.HasPrimeSupport P_large
          (Dyadic2k.RI.rosserArithmeticWeight P_large D_ros false) := fun n hn =>
        (Dyadic2k.RI.rosserArithmeticWeight_support P_large D_ros false hPl_odd hn).2.2.2
      have hcomb := (Dyadic2k.RI.presievedRosser_pointwise hP_disj sL sU
        (Dyadic2k.RI.rosserArithmeticWeight P_large D_ros false) rU
        hsl_pf hsU_pf hrl_pf hrU_pf hm hs_m hl_m).2
      rwa [← hP_union] at hcomb
    have hw_in_S : ∀ d, w_fn d ≠ 0 → d ∈ S_mod := by
      intro d hd
      obtain ⟨hd1, hd_le, hd_odd, hd_sq, hd_cop, _⟩ :=
        convolution_support_properties hP_disj hPs_full hPl_full
          (fun n hn => (hs_supp n hn).2) hsU_pf hsU_sq hrU_supp hrU_pf hrU_sq hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_le.trans huD_le_AB⟩,
        hd_odd, hd_sq, hd_cop⟩

    set S_supp := S_mod.filter (fun d => w_fn d ≠ 0)
    have hT_cop_supp : ∀ v ∈ T, ∀ d ∈ S_supp, Nat.Coprime (v.1 * v.2) d := by
      intro v hv d hd
      have hd_ne : w_fn d ≠ 0 := (Finset.mem_filter.mp hd).2
      obtain ⟨_, _, _, _, _, hd_pf⟩ :=
        convolution_support_properties hP_disj hPs_full hPl_full
          (fun n hn => (hs_supp n hn).2) hsU_pf hsU_sq hrU_supp hrU_pf hrU_sq hd_ne
      obtain ⟨hv1_ge, hv2_ge, hv1_pr, hv2_pr, _⟩ := hT v hv
      have hcop_one : ∀ q : ℕ, q.Prime → z₁ ≤ q → Nat.Coprime q d := by
        intro q hq hqz
        refine hq.coprime_iff_not_dvd.mpr fun hqd => ?_
        have hd0 : d ≠ 0 := fun h => hd_ne (by simp [h])
        have hmem : q ∈ P_all := by dsimp only [P_all]; rw [hP_union]; exact hd_pf (Nat.mem_primeFactors.mpr ⟨hq, hqd, hd0⟩)
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
        rw [Nat.ceil_natCast] at hlt
        omega
      exact (hcop_one v.1 hv1_pr hv1_ge).mul_left (hcop_one v.2 hv2_pr hv2_ge)
    have hstep1 := pair_sieve_upper_of_divisorSum (S_mod := S_supp) (P_all := P_all)
      (w := (w_fn : ℕ → ℝ)) (T := T)
      (fun d hd => Finset.mem_filter.mpr ⟨hw_in_S d hd, hd⟩)
      hdiv_ge (fun v hv => (hT v hv).2.2.2.2) hT_cop_supp
    have hsum_mass_eq :
        ∑ d ∈ S_supp, w_fn d / (d.totient : ℝ) =
          Dyadic2k.RI.oddTotientMass (A * B) w_fn := by
      unfold Dyadic2k.RI.oddTotientMass Dyadic2k.RI.oddModuli
      rw [← Finset.sum_filter_ne_zero (s := S_supp),
        ← Finset.sum_filter_ne_zero (s := (Finset.Icc 1 (A * B)).filter Odd)]
      congr 1
      ext d
      simp only [S_supp, S_mod, Finset.mem_filter]
      have hdiv_ne : ∀ x : ℝ, (d.totient : ℝ) ≠ 0 → (x / (d.totient : ℝ) ≠ 0 ↔ x ≠ 0) :=
        fun x hne => div_ne_zero_iff.trans (and_iff_left hne)
      constructor
      · rintro ⟨⟨⟨hIcc, hodd, _, _⟩, hw⟩, _⟩
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hIcc).1
        exact ⟨⟨hIcc, hodd⟩, div_ne_zero hw (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd1).ne')⟩
      · rintro ⟨⟨hIcc, hodd⟩, hq_ne⟩
        have hw : w_fn d ≠ 0 := fun h0 => by simp [h0] at hq_ne
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hIcc).1
        exact ⟨⟨Finset.mem_filter.mp (hw_in_S d hw), hw⟩, hq_ne⟩
    have hsum_disc_eq :
        ∑ d ∈ S_supp, w_fn d * discN T N d = ∑ d ∈ S_mod, w_fn d * discN T N d := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
      have h0 : w_fn d = 0 := not_not.mp fun hne => hnot (Finset.mem_filter.mpr ⟨hd, hne⟩)
      simp [h0]
    rw [hsum_mass_eq, hsum_disc_eq] at hstep1
    -- Now bound oddTotientMass (A * B) w_fn!
    refine hstep1.trans (add_le_add
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) le_rfl)
    have hrl_supp : ∀ n, ¬ (Odd n ∧ n ≤ D_ros) →
        Dyadic2k.RI.rosserArithmeticWeight P_large D_ros false n = 0 := by
      intro n hn
      by_contra hne
      have h := Dyadic2k.RI.rosserArithmeticWeight_support P_large D_ros false hPl_odd hne
      exact hn ⟨h.2.1, h.2.2.1.le⟩
    have hrl_pf : Dyadic2k.RI.HasPrimeSupport P_large
        (Dyadic2k.RI.rosserArithmeticWeight P_large D_ros false) := fun n hn =>
      (Dyadic2k.RI.rosserArithmeticWeight_support P_large D_ros false hPl_odd hn).2.2.2
    have hsl_pf : Dyadic2k.RI.HasPrimeSupport P_small sL := by
      intro n hn p hp
      by_contra hnot
      exact hn ((hs_pf n p hp hnot).1)
    have hmass_prod := (Dyadic2k.RI.presievedRosser_totient_mass hP_disj sL sU
      (Dyadic2k.RI.rosserArithmeticWeight P_large D_ros false) rU
      hsl_pf hsU_pf hrl_pf hrU_pf huD_le_AB
      (fun n hn => (hs_supp n hn).1) (fun n hn => (hs_supp n hn).2) hrl_supp hrU_supp).2
    rw [hmass_prod]
    have hrU_WPlus : Dyadic2k.RI.oddTotientMass D_ros rU =
        BuchstabSwitching.WPlus ChenCore.chenG (D_ros : ℝ) P_large :=
      oddTotientMass_rosser_eq_WPlus P_large D_ros (by omega)
        (fun p hp => ⟨(hPl_odd p hp).1,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1⟩)
    rw [hrU_WPlus]
    have hz₁_gt1 : (1 : ℝ) < (z₁ : ℝ) := by exact_mod_cast (show 1 < z₁ by omega)
    have hz₁_le_D : (z₁ : ℝ) ≤ (D_ros : ℝ) := by
      have hge32 : (32 : ℝ) ≤ (D_ros : ℝ) := by exact_mod_cast hD_ros_ge32
      have hc : (D_ros : ℝ) ^ (1 / 3 : ℝ) ≤ (D_ros : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hsq : (D_ros : ℝ) ^ (1 / 2 : ℝ) * (D_ros : ℝ) ^ (1 / 2 : ℝ) = (D_ros : ℝ) := by
        rw [← Real.rpow_add (by linarith), add_halves, Real.rpow_one]
      have hge4 : (4 : ℝ) ≤ (D_ros : ℝ) ^ (1 / 2 : ℝ) := by
        have := Real.rpow_le_rpow (by norm_num)
          (show (16 : ℝ) ≤ (D_ros : ℝ) by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have h16 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
          rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
        linarith
      nlinarith only [hc, hsq, hge4, hz₁_hi_D]
    have hCond_Pl : BuchstabSwitching.AllLevelsMertensCond ChenCore.chenG P_large (1 + ε_bjs) :=
      allLevelsMertensCond_tail_filter (by linarith only [hε_bjs_pos]) hu₀_le_z₀ (hMertCond N 1 (z₁ : ℝ))
    have hWPlus_le := WPlus_le_buchstabF hz₁_gt1 hz₁_le_D hε_bjs_pos hε_bjs_74
      (fun p hp => by
        have hs := (Finset.mem_filter.mp hp).1
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
        rw [Nat.ceil_natCast] at hlt
        exact ⟨(Finset.mem_filter.mp hs).2.1, (Finset.mem_filter.mp hs).2.2.1,
          by exact_mod_cast hlt⟩)
      hCond_Pl
    dsimp only at hWPlus_le
    set s_val := Real.log (D_ros : ℝ) / Real.log (z₁ : ℝ)
    have hs_pos : 0 < s_val := div_pos
      (Real.log_pos (lt_of_lt_of_le hz₁_gt1 hz₁_le_D)) (Real.log_pos hz₁_gt1)
    have hD_ros_pos : (0 : ℝ) < (D_ros : ℝ) := by exact_mod_cast (show 0 < D_ros by omega)
    have hs_le3 : s_val ≤ 3 := by
      dsimp [s_val]
      rw [div_le_iff₀ (Real.log_pos hz₁_gt1)]
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hD_ros_pos _) hz₁_lo
      rw [Real.log_rpow hD_ros_pos] at hlog
      linarith only [hlog]
    have hV_small_eq :
        (∏ p ∈ P_small, (1 - 1 / ((p : ℝ) - 1))) =
          BuchstabSwitching.sieveV ChenCore.chenG P_small := by
      unfold BuchstabSwitching.sieveV
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpr := (hPs_full p hp).1
      have hodd := (hPs_full p hp).2.1
      have hp2 : 2 < p := by
        have := hpr.two_le
        by_contra hnot
        have heq : p = 2 := by omega
        exact (by decide : ¬ Odd (2 : ℕ)) (heq ▸ hodd)
      simp [ChenCore.chenG, hp2]
    have hV_small_nn : 0 ≤ BuchstabSwitching.sieveV ChenCore.chenG P_small := by
      rw [← hV_small_eq]
      exact Finset.prod_nonneg fun p hp => by
        have hpr := (hPs_full p hp).1
        have hodd := (hPs_full p hp).2.1
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
          have := hpr.two_le
          have hne2 : p ≠ 2 := fun h2 => (by decide : ¬ Odd (2 : ℕ)) (h2 ▸ hodd)
          exact_mod_cast (show 3 ≤ p by omega)
        have hle1 : 1 / ((p : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ (by linarith only [hp3]) (by linarith only [hp3])
        linarith only [hle1]
    have hsU_nn : 0 ≤ Dyadic2k.RI.oddTotientMass u_aux sU :=
      hV_small_nn.trans (hV_small_eq ▸ hs_mass.2.2.1)
    have hsU_hi : Dyadic2k.RI.oddTotientMass u_aux sU ≤
        BuchstabSwitching.sieveV ChenCore.chenG P_small * (1 + ν) := by
      have h := hs_mass.2.1
      rwa [hV_small_eq, hexp_e] at h
    have hV_large_nn : 0 ≤ BuchstabSwitching.sieveV ChenCore.chenG P_large :=
      BuchstabSwitching.sieveV_nonneg fun p hp =>
        (chenG_lt_one_on_siftPrimes (Finset.filter_subset _ _ hp)).2.le
    have hF_pos : 0 < BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s_val :=
      BuchstabSwitching.buchstabF_pos (by unfold BuchstabSwitching.cBuchstab; positivity) hs_pos
    have hW_rhs_nn : 0 ≤ BuchstabSwitching.sieveV ChenCore.chenG P_large *
        (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s_val + ε_bjs * bjsLyapBound) :=
      mul_nonneg hV_large_nn (add_nonneg hF_pos.le (mul_nonneg hε_bjs_pos.le bjsLyapBound_nonneg))
    have hprod_bound :
        Dyadic2k.RI.oddTotientMass u_aux sU *
            BuchstabSwitching.WPlus ChenCore.chenG (D_ros : ℝ) P_large ≤
          BuchstabSwitching.eulerProd ChenCore.chenG P_all *
            (1 + ν) *
            (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s_val +
              ε_bjs * bjsLyapBound) := by
      have h1 : Dyadic2k.RI.oddTotientMass u_aux sU *
            BuchstabSwitching.WPlus ChenCore.chenG (D_ros : ℝ) P_large ≤
          Dyadic2k.RI.oddTotientMass u_aux sU *
            (BuchstabSwitching.sieveV ChenCore.chenG P_large *
              (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s_val +
                ε_bjs * bjsLyapBound)) :=
        mul_le_mul_of_nonneg_left hWPlus_le hsU_nn
      have h2 : Dyadic2k.RI.oddTotientMass u_aux sU *
            (BuchstabSwitching.sieveV ChenCore.chenG P_large *
              (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s_val +
                ε_bjs * bjsLyapBound)) ≤
          (BuchstabSwitching.sieveV ChenCore.chenG P_small * (1 + ν)) *
            (BuchstabSwitching.sieveV ChenCore.chenG P_large *
              (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s_val +
                ε_bjs * bjsLyapBound)) :=
        mul_le_mul_of_nonneg_right hsU_hi hW_rhs_nn
      have hV_union : BuchstabSwitching.sieveV ChenCore.chenG P_small *
          BuchstabSwitching.sieveV ChenCore.chenG P_large =
          BuchstabSwitching.eulerProd ChenCore.chenG P_all := by
        unfold BuchstabSwitching.sieveV BuchstabSwitching.eulerProd
        rw [← Finset.prod_union hP_disj, ← hP_union]
      calc Dyadic2k.RI.oddTotientMass u_aux sU *
            BuchstabSwitching.WPlus ChenCore.chenG (D_ros : ℝ) P_large
          ≤ (BuchstabSwitching.sieveV ChenCore.chenG P_small * (1 + ν)) *
              (BuchstabSwitching.sieveV ChenCore.chenG P_large *
                (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s_val +
                  ε_bjs * bjsLyapBound)) := h1.trans h2
        _ = (BuchstabSwitching.sieveV ChenCore.chenG P_small *
              BuchstabSwitching.sieveV ChenCore.chenG P_large) *
              (1 + ν) *
              (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s_val +
                ε_bjs * bjsLyapBound) := by ring
        _ = _ := by rw [hV_union]
    have hz₁_mert_lo : (N : ℝ) ^ (ChenCore.t0 / 2) ≤ (z₁ : ℝ) := by
      have hnn10 : 0 ≤ (N : ℝ) ^ (3 * (ChenCore.t0 / 2)) := Real.rpow_nonneg hN_pos.le _
      have h1 : (N : ℝ) ^ (3 * (ChenCore.t0 / 2)) ≤ (D_ros : ℝ) := by linarith only [hev10, hD_ros_lo, hnn10]
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hN_pos.le _) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_mul hN_pos.le,
        show 3 * (ChenCore.t0 / 2) * (1 / 3 : ℝ) = ChenCore.t0 / 2 by ring] at h2
      exact h2.trans hz₁_lo
    have hz₁_le_NR : (z₁ : ℝ) ≤ (N : ℝ) :=
      hz₁_le_quarter.trans
        ((Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)).trans_eq (Real.rpow_one _))
    have hmert_raw := hMertAsymp N 1 (z₁ : ℝ) hN_mert hEven le_rfl (by norm_num; omega)
      hz₁_mert_lo hz₁_le_NR
    set E_mert := 2 * ChenCore.singularFactor N 1 *
      Real.exp (-Real.eulerMascheroniConstant) / Real.log (z₁ : ℝ)
    have hE_mert_pos : 0 < E_mert := by
      dsimp [E_mert]
      exact div_pos (mul_pos (mul_pos (by norm_num) (ChenCore.singularFactor_pos N 1))
        (Real.exp_pos _)) (Real.log_pos hz₁_gt1)
    have heul_hi : BuchstabSwitching.eulerProd ChenCore.chenG P_all ≤ (1 + ν) * E_mert := by
      have habs := (abs_le.mp hmert_raw).2
      dsimp only [E_mert, P_all] at habs ⊢
      linarith only [habs]
    have hF_exp : (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s_val +
          ε_bjs * bjsLyapBound) * Real.exp (-Real.eulerMascheroniConstant) ≤
        (2 / s_val) * (1 + ν) := by
      rw [add_mul, BjsBridge.buchstabF_cBuchstab_mul_exp_neg_gamma hs_pos.ne',
        BjsBridge.u_F_on_zero_three hs_pos hs_le3, mul_one]
      have h23_le : (2 / 3 : ℝ) ≤ 2 / s_val :=
        div_le_div_of_nonneg_left (by norm_num) hs_pos hs_le3
      have herr : ε_bjs * bjsLyapBound * Real.exp (-Real.eulerMascheroniConstant) ≤
          (2 / s_val) * ν :=
        hε_bjs_err.trans (mul_le_mul_of_nonneg_right h23_le hν_pos.le)
      linarith only [herr]
    have hlogD_lo : (ϑ - 2 * τ) * Real.log (N : ℝ) ≤ Real.log (D_ros : ℝ) := by
      have hnn9 : 0 ≤ (N : ℝ) ^ (ϑ - 2 * τ) := Real.rpow_nonneg hN_pos.le _
      have h1 : (N : ℝ) ^ (ϑ - 2 * τ) ≤ (D_ros : ℝ) := by linarith only [hev9, hD_ros_lo, hnn9]
      have h2 := Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) h1
      rwa [Real.log_rpow hN_pos] at h2
    have hϑ2τ_pos : 0 < ϑ - 2 * τ := by linarith only [hϑ_lo, hτ_hi]
    have hlogD_pos : 0 < Real.log (D_ros : ℝ) :=
      lt_of_lt_of_le (mul_pos hϑ2τ_pos hlogN_pos) hlogD_lo
    have hlogz_pos : 0 < Real.log (z₁ : ℝ) := Real.log_pos hz₁_gt1
    have hSF_pos : 0 < ChenCore.singularFactor N 1 := ChenCore.singularFactor_pos N 1
    have hs_logz : s_val * Real.log (z₁ : ℝ) = Real.log (D_ros : ℝ) :=
      div_mul_cancel₀ _ hlogz_pos.ne'
    have hstep_comb :
        BuchstabSwitching.eulerProd ChenCore.chenG P_all * (1 + ν) *
            (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s_val +
              ε_bjs * bjsLyapBound) ≤
          (1 + ν) ^ 3 * (4 * ChenCore.singularFactor N 1 / Real.log (D_ros : ℝ)) := by
      have hbr_nn : 0 ≤ (1 + ν) *
          (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s_val +
            ε_bjs * bjsLyapBound) :=
        mul_nonneg (by positivity)
          (add_nonneg hF_pos.le (mul_nonneg hε_bjs_pos.le bjsLyapBound_nonneg))
      have h1 : BuchstabSwitching.eulerProd ChenCore.chenG P_all *
            ((1 + ν) * (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s_val +
              ε_bjs * bjsLyapBound)) ≤
          ((1 + ν) * E_mert) *
            ((1 + ν) * (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s_val +
              ε_bjs * bjsLyapBound)) :=
        mul_le_mul_of_nonneg_right heul_hi hbr_nn
      have h2 : ((1 + ν) * E_mert) *
            ((1 + ν) * (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s_val +
              ε_bjs * bjsLyapBound)) =
          ((1 + ν) ^ 2 * (2 * ChenCore.singularFactor N 1 / Real.log (z₁ : ℝ))) *
            ((BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s_val +
              ε_bjs * bjsLyapBound) * Real.exp (-Real.eulerMascheroniConstant)) := by
        dsimp [E_mert]; ring
      have h3 : ((1 + ν) ^ 2 * (2 * ChenCore.singularFactor N 1 / Real.log (z₁ : ℝ))) *
            ((BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s_val +
              ε_bjs * bjsLyapBound) * Real.exp (-Real.eulerMascheroniConstant)) ≤
          ((1 + ν) ^ 2 * (2 * ChenCore.singularFactor N 1 / Real.log (z₁ : ℝ))) *
            ((2 / s_val) * (1 + ν)) :=
        mul_le_mul_of_nonneg_left hF_exp (by positivity)
      have h4 : ((1 + ν) ^ 2 * (2 * ChenCore.singularFactor N 1 / Real.log (z₁ : ℝ))) *
            ((2 / s_val) * (1 + ν)) =
          (1 + ν) ^ 3 * (4 * ChenCore.singularFactor N 1 / (s_val * Real.log (z₁ : ℝ))) := by
        field_simp [hlogz_pos.ne', hs_pos.ne']; ring
      rw [hs_logz] at h4
      calc BuchstabSwitching.eulerProd ChenCore.chenG P_all * (1 + ν) *
              (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s_val +
                ε_bjs * bjsLyapBound)
          = BuchstabSwitching.eulerProd ChenCore.chenG P_all *
              ((1 + ν) * (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s_val +
                ε_bjs * bjsLyapBound)) := by ring
        _ ≤ _ := (h1.trans_eq h2).trans (h3.trans_eq h4)
    have h4_div : 4 * ChenCore.singularFactor N 1 / Real.log (D_ros : ℝ) ≤
        M_cap * ChenCore.singularFactor N 1 / Real.log (N : ℝ) := by
      have h1 : 4 * ChenCore.singularFactor N 1 / Real.log (D_ros : ℝ) ≤
          4 * ChenCore.singularFactor N 1 / ((ϑ - 2 * τ) * Real.log (N : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity)
          (mul_pos hϑ2τ_pos hlogN_pos) hlogD_lo
      have h2 : 4 * ChenCore.singularFactor N 1 / ((ϑ - 2 * τ) * Real.log (N : ℝ)) =
          M_cap * ChenCore.singularFactor N 1 / Real.log (N : ℝ) := by
        dsimp [M_cap]
        field_simp [hϑ2τ_pos.ne', hlogN_pos.ne']
      exact h1.trans_eq h2
    calc Dyadic2k.RI.oddTotientMass u_aux sU *
            BuchstabSwitching.WPlus ChenCore.chenG (D_ros : ℝ) P_large
        ≤ (1 + ν) ^ 3 * (4 * ChenCore.singularFactor N 1 / Real.log (D_ros : ℝ)) :=
          hprod_bound.trans hstep_comb
      _ ≤ (1 + ν) ^ 3 * (M_cap * ChenCore.singularFactor N 1 / Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left h4_div (by positivity)
      _ = (M_cap * (1 + ν) ^ 3) * (ChenCore.singularFactor N 1 / Real.log (N : ℝ)) := by ring
      _ ≤ (4 / ϑ + δ) * (ChenCore.singularFactor N 1 / Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hν_prod (by positivity)
      _ = (4 / ϑ + δ) * ChenCore.singularFactor N 1 / Real.log (N : ℝ) := by ring

end WeakChen17693
