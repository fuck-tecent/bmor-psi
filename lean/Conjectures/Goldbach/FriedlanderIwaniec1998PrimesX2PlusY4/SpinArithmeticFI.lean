import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.MiddleDispersionFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.SpinGeometryFI

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped Classical BigOperators

/-! Arithmetic weights for the complementary divisor. The determinant sign and
size constraints stay separate from the periodic part of the weight. -/

private lemma SpinCrossNeFI {x δ : ℝ} {D N : ℕ} {a b : GaussianInt}
    (h : (a,b) ∈ superGoodOffPos x δ D N) : gCross a b ≠ 0 :=
  abs_pos.mp (lt_of_le_of_lt (Int.natCast_nonneg _)
    (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1)

private lemma SpinCleanOddFI {a b : GaussianInt} {d : ℕ}
    (hd : d ∈ (qClean a b).divisors) : Odd d := by
  apply Odd.of_dvd_nat _ (Nat.dvd_of_mem_divisors hd)
  unfold qClean
  exact Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one
    (fun _ hp => (Finset.mem_filter.mp hp).2.1)

private lemma SpinCleanSqFI {a b : GaussianInt} {d : ℕ}
    (hd : d ∈ (qClean a b).divisors) : Squarefree d := by
  have hrad : qClean a b ∣ ∏ p ∈ (gCross a b).natAbs.primeFactors, p :=
    Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)
  exact Squarefree.squarefree_of_dvd ((Nat.dvd_of_mem_divisors hd).trans hrad)
    (Nat.squarefree_prod_primeFactors _)

def SpinBadPrimeFI (u : ℕ) (a b : GaussianInt) (p : ℕ) : Prop :=
  Odd p ∧ ((u * p : ℕ) : ℤ) ∣ gCross a b ∧
    (((p ^ 2 : ℕ) : ℤ) ∣ gCross a b ∨ (p : ℤ) ∣ a.re)

noncomputable def SpinBadSetFI (u : ℕ) (a b : GaussianInt) : Finset ℕ :=
  (gCross a b).natAbs.primeFactors.filter (SpinBadPrimeFI u a b)

private lemma SpinBadMulFI {u : ℕ} {a b : GaussianInt}
    (hu : u ∣ (gCross a b).natAbs) (hc : gCross a b ≠ 0) (p : ℕ) :
    ((u * p : ℕ) : ℤ) ∣ gCross a b ↔ p ∣ (gCross a b).natAbs / u := by
  have hu' := Nat.pos_of_dvd_of_pos hu (Int.natAbs_pos.mpr hc)
  rw [Int.natCast_dvd, ← Nat.mul_dvd_mul_iff_left (b := p) hu', Nat.mul_div_cancel' hu]

theorem SpinCleanIffFI {u : ℕ} {a b : GaussianInt}
    (hu : u ∣ (gCross a b).natAbs) (hc : gCross a b ≠ 0) :
    (gCross a b).natAbs / u ∈ (qClean a b).divisors ↔
      ¬ ((u * 2 : ℕ) : ℤ) ∣ gCross a b ∧ SpinBadSetFI u a b = ∅ := by
  let d := (gCross a b).natAbs / u
  have hn := Int.natAbs_ne_zero.mpr hc
  have hd : d ∣ (gCross a b).natAbs := Nat.div_dvd_of_dvd hu
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (Int.natAbs_pos.mpr hc)
  rw [SpinBadMulFI hu hc, ← even_iff_two_dvd, Nat.not_even_iff_odd]
  constructor
  · intro h
    have ho := SpinCleanOddFI h
    have hcl := (mem_divisors_qClean_iff hd1 ho (SpinCleanSqFI h) hc).mp h
    refine ⟨ho, Finset.eq_empty_of_forall_notMem ?_⟩
    intro p hp
    obtain ⟨hp', _, hpd, hb⟩ := Finset.mem_filter.mp hp
    have hpf : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp', (SpinBadMulFI hu hc p).mp hpd, by omega⟩
    exact hb.elim (hcl p hpf).2.1 (hcl p hpf).2.2
  · rintro ⟨ho, hem⟩
    have hcl : isCleanDivMod d a b := by
      intro p hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hpf := Nat.primeFactors_mono hd hn hp
      have hn' : ¬ (((p ^ 2 : ℕ) : ℤ) ∣ gCross a b ∨ (p : ℤ) ∣ a.re) := by
        intro hbad
        have hmem : p ∈ SpinBadSetFI u a b := Finset.mem_filter.mpr
          ⟨hpf, Odd.of_dvd_nat ho hpd, (SpinBadMulFI hu hc p).mpr hpd, hbad⟩
        simp [hem] at hmem
      exact ⟨Int.natCast_dvd.mpr (hpd.trans hd), not_or.mp hn'⟩
    have hsq : Squarefree d := by
      refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hp2 => ?_
      have hpd := (dvd_mul_right p p).trans hp2
      apply (hcl p (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)).2.1
      rw [Int.natCast_dvd, sq]
      exact hp2.trans hd
    exact (mem_divisors_qClean_iff hd1 ho hsq hc).mpr hcl

theorem SpinBadProductFI {x δ : ℝ} {D N : ℕ} {a b : GaussianInt}
    (h : (a,b) ∈ superGoodOffPos x δ D N) (hP : 1 ≤ P0Clean x) (u : ℕ) :
    ∏ p ∈ SpinBadSetFI u a b, p ≤ P0Clean x ^ 4 := by
  have hc := SpinCrossNeFI h
  obtain ⟨hf, _, hs, hr, _⟩ := Finset.mem_filter.mp h
  have ha := (mem_gBoxAll_iff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hf).1).1).1
  refine le_trans ?_ (bBad_le_pow_four hP ha hc hs hr)
  let n := (gCross a b).natAbs
  let S := n.primeFactors.filter
    (fun p => Odd p ∧ (2 ≤ padicValNat p n ∨ (p : ℤ) ∣ a.re))
  have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr hc
  have hsub : SpinBadSetFI u a b ⊆ S := by
    intro p hp
    obtain ⟨hp', ho, _, hb⟩ := Finset.mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hp'
    refine Finset.mem_filter.mpr ⟨hp', ho, hb.imp_left ?_⟩
    intro h2
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ hpr]
    exact (hpr.pow_dvd_iff_le_factorization hn).mp (Int.natCast_dvd.mp h2)
  calc
    _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun _ hp _ => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le)
    _ ≤ ∏ p ∈ S, p ^ padicValNat p n := by
      apply Finset.prod_le_prod
      intro p hp
      have hpf := (Finset.mem_filter.mp hp).1
      have hpr := Nat.prime_of_mem_primeFactors hpf
      rw [Nat.padicValNat_def, ← Nat.factorization_def _ hpr]
      have he : 1 ≤ n.factorization p := (hpr.pow_dvd_iff_le_factorization hn).mp
        (by simpa using Nat.dvd_of_mem_primeFactors hpf)
      exact Nat.le_self_pow (by omega) p

noncomputable def SpinSieveIndexFI (x : ℝ) :=
  (Finset.Icc 1 (P0Clean x ^ 4)).filter (fun s => (∏ p ∈ s.primeFactors, p) = s)

noncomputable def SpinSieveTermFI (u s : ℕ) (a b : GaussianInt) : ℝ :=
  if (u : ℤ) ∣ gCross a b ∧ ¬ ((u * 2 : ℕ) : ℤ) ∣ gCross a b ∧
      ∀ p ∈ s.primeFactors, SpinBadPrimeFI u a b p
    then (-1 : ℝ) ^ s.primeFactors.card else 0

noncomputable def SpinSieveFI (x : ℝ) (u : ℕ) (a b : GaussianInt) : ℝ :=
  ∑ s ∈ SpinSieveIndexFI x, SpinSieveTermFI u s a b

private lemma SpinBadSubsetFI {a b : GaussianInt} (hc : gCross a b ≠ 0)
    (u s : ℕ) :
    (∀ p ∈ s.primeFactors, SpinBadPrimeFI u a b p) ↔
      s.primeFactors ⊆ SpinBadSetFI u a b := by
  constructor
  · intro h p hp
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, (dvd_mul_left p u).trans
        (Int.natCast_dvd.mp (h p hp).2.1), Int.natAbs_ne_zero.mpr hc⟩, h p hp⟩
  · exact fun h _ hp => (Finset.mem_filter.mp (h hp)).2

theorem SpinSieveExactFI {x δ : ℝ} {D N : ℕ} {a b : GaussianInt}
    (h : (a,b) ∈ superGoodOffPos x δ D N) (hP : 1 ≤ P0Clean x) (u : ℕ) :
    SpinSieveFI x u a b =
      if u ∣ (gCross a b).natAbs ∧ (gCross a b).natAbs / u ∈ (qClean a b).divisors
      then 1 else 0 := by
  have hc := SpinCrossNeFI h
  by_cases hu : u ∣ (gCross a b).natAbs
  · simp only [SpinCleanIffFI hu hc]
    by_cases h2 : ((u * 2 : ℕ) : ℤ) ∣ gCross a b
    · simp only [SpinSieveFI, SpinSieveTermFI, h2, not_true, false_and, and_false,
        ite_false, Finset.sum_const_zero]
    let S := SpinBadSetFI u a b
    have hp (p : ℕ) (hmem : p ∈ S) : p.Prime :=
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hmem).1
    have he : SpinSieveFI x u a b = ∑ T ∈ S.powerset, ∏ _p ∈ T, (-1 : ℝ) := by
      simp only [SpinSieveFI, SpinSieveTermFI, (Int.natCast_dvd.mpr hu : (u : ℤ) ∣ gCross a b),
        h2, not_false_eq_true, true_and, SpinBadSubsetFI hc, ← Finset.sum_filter]
      symm
      refine Finset.sum_bij' (fun T _ => ∏ p ∈ T, p) (fun s _ => s.primeFactors)
        ?_ ?_ ?_ ?_ ?_
      · intro T hT
        have ht := Finset.mem_powerset.mp hT
        have hpf := Nat.primeFactors_prod (s := T) fun p hpt => hp p (ht hpt)
        have hpos : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hpt => (hp p (ht hpt)).pos
        have hle := (Finset.prod_le_prod_of_subset_of_one_le ht
          (fun p hps _ => (hp p hps).one_le)).trans (SpinBadProductFI h hP u)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, by rw [hpf]⟩, by rw [hpf]; exact ht⟩
      · exact fun _ hs => Finset.mem_powerset.mpr (Finset.mem_filter.mp hs).2
      · exact fun T hT => Nat.primeFactors_prod fun p hpt => hp p (Finset.mem_powerset.mp hT hpt)
      · exact fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
      · intro T hT
        rw [Nat.primeFactors_prod (s := T) (fun p hpt => hp p (Finset.mem_powerset.mp hT hpt)),
          Finset.prod_const]
    rw [he, ← Finset.prod_one_add (f := fun _ : ℕ => (-1 : ℝ))]
    change _ = if u ∣ (gCross a b).natAbs ∧ _ ∧ S = ∅ then _ else _
    by_cases hem : S = ∅
    · simp only [hem, hu, h2, not_false_eq_true, and_self, ite_true, Finset.prod_empty]
    · obtain ⟨p, hp'⟩ := Finset.nonempty_iff_ne_empty.mpr hem
      rw [Finset.prod_eq_zero hp' (by norm_num)]
      simp [hu, hem]
  · have hnu : ¬ (u : ℤ) ∣ gCross a b := mt Int.natCast_dvd.mp hu
    simp [SpinSieveFI, SpinSieveTermFI, hu, hnu]

theorem SpinSieveBoundFI {a b : GaussianInt} (hc : gCross a b ≠ 0) (x : ℝ) (u : ℕ) :
    |SpinSieveFI x u a b| ≤ ((gCross a b).natAbs.divisors.card : ℝ) := by
  let n := (gCross a b).natAbs
  have he : SpinSieveFI x u a b =
      ∑ s ∈ (SpinSieveIndexFI x).filter (fun s => s ∣ n), SpinSieveTermFI u s a b := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro s hs hns
    unfold SpinSieveTermFI
    split
    · next h =>
      have hsub : s.primeFactors ⊆ n.primeFactors :=
        Finset.Subset.trans ((SpinBadSubsetFI hc u s).mp h.2.2) (Finset.filter_subset _ _)
      apply False.elim (hns (Finset.mem_filter.mpr ⟨hs, ?_⟩))
      rw [← (Finset.mem_filter.mp hs).2]
      exact (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd n)
    · rfl
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsub : (SpinSieveIndexFI x).filter (fun s => s ∣ n) ⊆ n.divisors :=
    fun _ hs => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hs).2, Int.natAbs_ne_zero.mpr hc⟩
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) ?_).trans ?_
  · intro s _
    unfold SpinSieveTermFI
    split <;> simp [abs_pow]
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr (Finset.card_le_card hsub)

theorem SpinSievePeriodicFI (u s : ℕ) (a : GaussianInt) :
    SpinPeriodicFI (u * 2 * s ^ 2) (SpinSieveTermFI u s a) := by
  intro v w hr hi _ _
  have hc : gCross a v ≡ gCross a w [ZMOD ((u * 2 * s ^ 2 : ℕ) : ℤ)] :=
    (hi.mul_left a.re).sub (hr.mul_left a.im)
  have he (m : ℕ) (hm : m ∣ u * 2 * s ^ 2) :
      (m : ℤ) ∣ gCross a v ↔ (m : ℤ) ∣ gCross a w :=
    (hc.of_dvd (Int.natCast_dvd_natCast.mpr hm)).dvd_iff
  have hb : (∀ p ∈ s.primeFactors, SpinBadPrimeFI u a v p) ↔
      ∀ p ∈ s.primeFactors, SpinBadPrimeFI u a w p := by
    refine forall_congr' fun p => forall_congr' fun hp => ?_
    have hps := Nat.dvd_of_mem_primeFactors hp
    have h1 : u * p ∣ u * 2 * s ^ 2 :=
      mul_dvd_mul (dvd_mul_right _ _) (hps.trans (dvd_pow_self s (by decide)))
    have h2 : p ^ 2 ∣ u * 2 * s ^ 2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hps _) _
    simp only [SpinBadPrimeFI, he _ h1, he _ h2]
  have h2 : u * 2 ∣ u * 2 * s ^ 2 := dvd_mul_right _ _
  simp only [SpinSieveTermFI, he _ ((dvd_mul_right _ _).trans h2), he _ h2, hb]

noncomputable def SpinCleanIndicesFI (x : ℝ) :=
  sqfSupportSet (oddPrimesLe (P0Clean x)) ⌊(Real.log x) ^ 800⌋₊

noncomputable def SpinBadIndicesFI (x : ℝ) (u r : ℕ) :=
  (fullSupportSet (oddPrimesLe (P0Clean x)) (P0Clean x ^ 4)).filter
    (fun t => Nat.Coprime r t ∧ t ∣ u)

noncomputable def SpinRatioFI (x : ℝ) (u : ℕ) (a b : GaussianInt) : ℝ :=
  ∑ r ∈ SpinCleanIndicesFI x, ∑ t ∈ SpinBadIndicesFI x u r, tripleLocalWeight 1 r t a b

private lemma SpinBadDvdFI {u d r t : ℕ} {a b : GaussianInt}
    (hc : gCross a b ≠ 0) (hd : d ∈ (qClean a b).divisors)
    (he : (gCross a b).natAbs = d * u) (ht : 1 ≤ t)
    (hn : tripleLocalWeight 1 r t a b ≠ 0) : t ∣ u := by
  have hd1 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
    (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
  have hcl := (mem_divisors_qClean_iff hd1 (SpinCleanOddFI hd) (SpinCleanSqFI hd) hc).mp hd
  unfold tripleLocalWeight at hn
  split at hn
  · next h =>
    have hu : u ≠ 0 := right_ne_zero_of_mul (he ▸ Int.natAbs_ne_zero.mpr hc)
    rw [← Nat.factorization_le_iff_dvd (by omega : t ≠ 0) hu]
    intro p
    by_cases hp : p ∈ t.primeFactors
    · have hpr := Nat.prime_of_mem_primeFactors hp
      obtain ⟨hdv, _, hb⟩ := h.2.2 p hp
      have hdv' := Int.natCast_dvd.mp hdv
      have hnd : ¬ p ∣ d := by
        intro hpd
        have hpf := Nat.mem_primeFactors.mpr ⟨hpr, hpd, hd1.ne'⟩
        rcases hb with h2 | hre
        · exact (hcl p hpf).2.1 (Int.natCast_dvd.mpr ((pow_dvd_pow p h2).trans hdv'))
        · exact (hcl p hpf).2.2 hre
      rw [he] at hdv'
      exact (hpr.pow_dvd_iff_le_factorization hu).mp
        (((hpr.coprime_iff_not_dvd.mpr hnd).pow_left _).dvd_of_dvd_mul_left hdv')
    · have hnd : t.factorization p = 0 := by
        by_contra hne
        exact hp (by rwa [← Nat.support_factorization, Finsupp.mem_support_iff])
      simp [hnd]
  · contradiction

theorem SpinRatioExactFI {x : ℝ} {u : ℕ} {a b : GaussianInt} (hL : 1 ≤ Real.log x)
    (hc : gCross a b ≠ 0) (hu : u ∣ (gCross a b).natAbs)
    (hd : (gCross a b).natAbs / u ∈ (qClean a b).divisors) :
    SpinRatioFI x u a b = midRatioFI x a b := by
  have hM : 1 ≤ ⌊(Real.log x) ^ 800⌋₊ := Nat.le_floor (one_le_pow₀ hL)
  have he : sqfSupportSet ∅ ⌊(Real.log x) ^ 800⌋₊ = {1} := by
    ext m
    simp only [sqfSupportSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hs, hp⟩
      rw [← Nat.prod_primeFactors_of_squarefree hs, Finset.subset_empty.mp hp, Finset.prod_empty]
    · rintro rfl
      simp [hM]
  unfold midRatioFI prodTruncRatio SpinRatioFI
  rw [he, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_subset ?_ ?_
  · exact fun t ht => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2.1⟩
  · intro t ht hnt
    obtain ⟨ht', hcop⟩ := Finset.mem_filter.mp ht
    have ht1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht').1).1
    by_contra hn
    exact hnt (Finset.mem_filter.mpr ⟨ht', hcop, SpinBadDvdFI hc hd
      (Nat.div_mul_cancel hu).symm ht1 hn⟩)

private lemma SpinTwoCardFI {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ n.primeFactors.card ≤ (n.divisors.card : ℝ) := by
  have hh : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
    rw [Nat.card_divisors (by omega : n ≠ 0), ← Finset.prod_const]
    refine Finset.prod_le_prod fun p hp => ?_
    have hp' := Nat.prime_of_mem_primeFactors hp
    have he : 1 ≤ n.factorization p := (hp'.pow_dvd_iff_le_factorization (by omega)).mp
      (by simpa using Nat.dvd_of_mem_primeFactors hp)
    omega
  exact_mod_cast hh

noncomputable def SpinTripleModFI (r t : ℕ) : ℕ := 1 * r ^ 2 * (t * natRad t)

private lemma SpinModEqFI {v w : GaussianInt} {Q : ℕ}
    (hr : v.re ≡ w.re [ZMOD (Q : ℤ)]) (hi : v.im ≡ w.im [ZMOD (Q : ℤ)]) :
    GaussianChen.gModMk (Q : GaussianInt) v = GaussianChen.gModMk (Q : GaussianInt) w := by
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hr.symm
  obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp hi.symm
  refine GaussianChen.gModMk_eq_iff.mpr ⟨⟨c,d⟩, ?_⟩
  ext <;> simp [Zsqrtd.re_sub, Zsqrtd.im_sub, hc, hd]

theorem SpinTripleFI {x : ℝ} {u r t : ℕ} {a : GaussianInt}
    (ha : IsPrimitive a) (hr : r ∈ SpinCleanIndicesFI x) (ht : t ∈ SpinBadIndicesFI x u r) :
    SpinPeriodicFI (SpinTripleModFI r t) (tripleLocalWeight 1 r t a) ∧
    ∀ b : GaussianInt, |tripleLocalWeight 1 r t a b| ≤
      ((r.divisors.card : ℝ) / r) * (t.divisors.card : ℝ) ^ 5 := by
  obtain ⟨hrI, hrs, hrp⟩ := Finset.mem_filter.mp hr
  obtain ⟨htI, htp⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
  have hr1 := (Finset.mem_Icc.mp hrI).1
  have ht1 := (Finset.mem_Icc.mp htI).1
  obtain ⟨g, hg, hb⟩ := exists_modular_tripleLocalWeight
    (Finset.Subset.refl (oddPrimesLe (P0Clean x))) (Finset.empty_subset _)
    (a₀ := 1) (a₁ := r) (a₂ := t) (by simp [sqfSupportSet])
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, le_rfl⟩, hrs, hrp⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, le_rfl⟩, htp⟩)
  constructor
  · intro v w h1 h2 _ _
    apply Complex.ofReal_injective
    rw [← hg, ← hg]
    exact congrArg (g a) (SpinModEqFI h1 h2)
  intro b
  have h := hb a ha (GaussianChen.gModMk _ b)
  rw [hg, Complex.norm_real, Real.norm_eq_abs] at h
  simp only [Nat.primeFactors_one, Finset.card_empty, pow_zero, Nat.cast_one, div_one,
    one_mul] at h
  have h9 : (9 : ℝ) ^ t.primeFactors.card ≤ (t.divisors.card : ℝ) ^ 4 := by
    refine (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9) (by norm_num : (9 : ℝ) ≤ 2 ^ 4) _).trans ?_
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (SpinTwoCardFI ht1) _
  refine h.trans ?_
  rw [show (5 : ℕ) = 4 + 1 by decide, pow_succ]
  exact mul_le_mul (div_le_div_of_nonneg_right (SpinTwoCardFI hr1) (by positivity))
    (mul_le_mul_of_nonneg_right h9 (by positivity)) (by positivity) (by positivity)

theorem SpinRatioBoundFI {x : ℝ} {u : ℕ} {a : GaussianInt}
    (hL : 1 ≤ Real.log x) (hu : 1 ≤ u) (ha : IsPrimitive a) (b : GaussianInt) :
    |SpinRatioFI x u a b| ≤ (Real.log (⌊(Real.log x) ^ 800⌋₊ : ℝ) + 1) ^ 2 *
      (u.divisors.card : ℝ) ^ 6 := by
  have hM : 1 ≤ ⌊(Real.log x) ^ 800⌋₊ := Nat.le_floor (one_le_pow₀ hL)
  have hsub (r : ℕ) : SpinBadIndicesFI x u r ⊆ u.divisors :=
    fun _ ht => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp ht).2.2, by omega⟩
  have hsum : ∑ r ∈ SpinCleanIndicesFI x, ((r.divisors.card : ℝ) / r) ≤
      (Real.log (⌊(Real.log x) ^ 800⌋₊ : ℝ) + 1) ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)).trans (sum_divisors_div_le_sq hM)
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right hsum (by positivity :
      0 ≤ (u.divisors.card : ℝ) ^ 6)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r hr => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => ((r.divisors.card : ℝ) / r) *
    (u.divisors.card : ℝ) ^ 5) fun t ht => ((SpinTripleFI ha hr ht).2 b).trans ?_).trans ?_
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr (Finset.card_le_card
        (Nat.divisors_subset_of_dvd (by omega : u ≠ 0) (Nat.dvd_of_mem_divisors (hsub r ht))))) _) (by positivity)
  · rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (hsub r)))
      (by positivity)).trans_eq ?_
    ring

noncomputable def SpinNormIndicesFI (x : ℝ) :=
  (Finset.Icc 1 ⌊(Real.log x) ^ 600⌋₊).filter (fun h =>
    Odd h ∧ Squarefree h ∧ ∀ p ∈ h.primeFactors, p ∈ oddPrimesLe (P0Clean x) \ ∅)

noncomputable def SpinNormTermFI (h : ℕ) (a b : GaussianInt) : ℝ :=
  if (h : ℤ) ∣ a.norm ∧ (h : ℤ) ∣ b.norm
  then (-1 : ℝ) ^ h.primeFactors.card / (h : ℝ) ^ 2 else 0

noncomputable def SpinConstFI (x : ℝ) : ℝ :=
  ∏ p ∈ oddPrimesLe (P0Clean x), (1 - 1 / (p : ℝ) ^ 2)

noncomputable def SpinLocalBaseFI (x : ℝ) (a b : GaussianInt) : ℝ :=
  SpinConstFI x * baseUNat (P0Clean x) ∅ a.norm.toNat * baseUNat (P0Clean x) ∅ b.norm.toNat

noncomputable def SpinLocalFI (x : ℝ) (u : ℕ) (a b : GaussianInt) : ℝ :=
  SpinLocalBaseFI x a b * truncBaseGNEx (P0Clean x) ⌊(Real.log x) ^ 600⌋₊ ∅ a b *
    SpinRatioFI x u a b * SpinSieveFI x u a b

noncomputable def SpinLocalTermFI (u s h r t : ℕ) (a b : GaussianInt) : ℝ :=
  SpinNormTermFI h a b * tripleLocalWeight 1 r t a b * SpinSieveTermFI u s a b

noncomputable def SpinLocalModFI (u s h r t : ℕ) : ℕ :=
  h * SpinTripleModFI r t * (u * 2 * s ^ 2)

noncomputable def SpinLocalAlphaFI (x : ℝ) (α : ℕ → ℝ) (n : ℕ) : ℝ :=
  α n * baseUNat (P0Clean x) ∅ n

noncomputable def SpinLocalFactoredFI {x : ℝ} {Y D N : ℕ} {α : ℕ → ℝ}
    (h : PrimeFactoredCoeff Y D N α) (hp : P0Clean x ≤ Y) :
    PrimeFactoredCoeff Y D N (SpinLocalAlphaFI x α) :=
  h.mul_smooth (baseUNat (P0Clean x) ∅)
    (fun n => by rw [abs_of_nonneg (baseUNat_bounds _ _ n).1]; exact (baseUNat_bounds _ _ n).2)
    (fun _ _ _ hpr hgt => baseUNat_mul_prime_gt hp ∅ hpr hgt)

theorem SpinLocalSeparateFI (x : ℝ) (u : ℕ) (a b : GaussianInt) (α : ℕ → ℝ) :
    α a.norm.toNat * α b.norm.toNat * SpinLocalFI x u a b =
      SpinConstFI x * SpinLocalAlphaFI x α a.norm.toNat * SpinLocalAlphaFI x α b.norm.toNat *
        ∑ s ∈ SpinSieveIndexFI x, ∑ h ∈ SpinNormIndicesFI x, ∑ r ∈ SpinCleanIndicesFI x,
          ∑ t ∈ SpinBadIndicesFI x u r, SpinLocalTermFI u s h r t a b := by
  have hgn : truncBaseGNEx (P0Clean x) ⌊(Real.log x) ^ 600⌋₊ ∅ a b =
      ∑ h ∈ SpinNormIndicesFI x, SpinNormTermFI h a b := rfl
  unfold SpinLocalFI SpinLocalBaseFI SpinLocalAlphaFI SpinSieveFI SpinRatioFI SpinLocalTermFI
  rw [hgn]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem SpinConstBoundFI (x : ℝ) : |SpinConstFI x| ≤ 1 := by
  unfold SpinConstFI
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_oddPrimesLe_iff.mp hp).1.one_le
  have h2 : 1 / (p : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ h1)
  rw [abs_of_nonneg (sub_nonneg.mpr h2)]
  exact sub_le_self _ (by positivity)

lemma SpinBaseBoundFI (x : ℝ) (a b : GaussianInt) : |SpinLocalBaseFI x a b| ≤ 1 := by
  have hb (n : ℕ) : |baseUNat (P0Clean x) ∅ n| ≤ 1 := by
    rw [abs_of_nonneg (baseUNat_bounds _ _ _).1]
    exact (baseUNat_bounds _ _ _).2
  rw [SpinLocalBaseFI, abs_mul, abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (hb _)).trans
    ((mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (SpinConstBoundFI _))

theorem SpinLocalPeriodicFI {x : ℝ} {u s h r t : ℕ} {a : GaussianInt}
    (ha : IsPrimitive a) (hr : r ∈ SpinCleanIndicesFI x) (ht : t ∈ SpinBadIndicesFI x u r) :
    SpinPeriodicFI (SpinLocalModFI u s h r t) (SpinLocalTermFI u s h r t a) := by
  intro v w h1 h2 h3 h4
  have hv {m : ℕ} (hm : m ∣ SpinLocalModFI u s h r t) :=
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hm) h1
  have hw {m : ℕ} (hm : m ∣ SpinLocalModFI u s h r t) :=
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hm) h2
  have hs : u * 2 * s ^ 2 ∣ SpinLocalModFI u s h r t := dvd_mul_left _ _
  have hm : SpinTripleModFI r t ∣ SpinLocalModFI u s h r t :=
    (dvd_mul_left _ h).trans (dvd_mul_right _ _)
  have hh : h ∣ SpinLocalModFI u s h r t :=
    (dvd_mul_right _ (SpinTripleModFI r t)).trans (dvd_mul_right _ _)
  have hn : v.norm ≡ w.norm [ZMOD (h : ℤ)] := by
    rw [gnorm_eq, gnorm_eq]
    exact ((hv hh).pow 2).add ((hw hh).pow 2)
  have he : SpinNormTermFI h a v = SpinNormTermFI h a w := by
    simp only [SpinNormTermFI, hn.dvd_iff]
  rw [SpinLocalTermFI, SpinLocalTermFI, he, (SpinTripleFI ha hr ht).1 v w (hv hm) (hw hm) h3 h4,
    SpinSievePeriodicFI u s a v w (hv hs) (hw hs) h3 h4]

theorem SpinLocalTermBoundFI {x : ℝ} {u s h r t : ℕ} {a : GaussianInt}
    (ha : IsPrimitive a) (hh : h ∈ SpinNormIndicesFI x)
    (hr : r ∈ SpinCleanIndicesFI x) (ht : t ∈ SpinBadIndicesFI x u r) (b : GaussianInt) :
    |SpinLocalTermFI u s h r t a b| ≤ ((r.divisors.card : ℝ) / r) * (t.divisors.card : ℝ) ^ 5 := by
  have hn : |SpinNormTermFI h a b| ≤ 1 := by
    have h1 : (1 : ℝ) ≤ h := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1
    unfold SpinNormTermFI
    split
    · rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (sq_nonneg _)]
      exact (div_le_one (by positivity)).mpr (one_le_pow₀ h1)
    · simp
  have hs : |SpinSieveTermFI u s a b| ≤ 1 := by
    unfold SpinSieveTermFI
    split <;> simp [abs_pow]
  rw [SpinLocalTermFI, abs_mul, abs_mul]
  exact (mul_le_of_le_one_right (by positivity) hs).trans
    ((mul_le_of_le_one_left (abs_nonneg _) hn).trans ((SpinTripleFI ha hr ht).2 b))

private lemma SpinLocalProductFI (x : ℝ) (a b : GaussianInt) :
    (∏ p ∈ oddPrimesLe (P0Clean x), baseFactor p a b) =
      SpinLocalBaseFI x a b * ∏ p ∈ oddPrimesLe (P0Clean x) \ ∅, baseGN p a b := by
  simp only [SpinLocalBaseFI, SpinConstFI, baseUNat_eq_prod_baseU, Finset.sdiff_empty,
    baseFactor, Finset.prod_mul_distrib]

private lemma SpinFactorsBoundFI {n : ℕ} (hn : n ≠ 0) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, (padicValNat p n + 1) ≤ n.divisors.card := by
  rw [Nat.card_divisors hn]
  have he : ∏ p ∈ P, (padicValNat p n + 1) = ∏ p ∈ P ∩ n.primeFactors, (n.factorization p + 1) := by
    calc
      _ = ∏ p ∈ P, (n.factorization p + 1) := Finset.prod_congr rfl fun p hp => by
        rw [Nat.factorization_def _ (hP p hp), ← Nat.padicValNat_def]
      _ = _ := by
        symm
        refine Finset.prod_subset Finset.inter_subset_left ?_
        intro p hp hnot
        have hd : ¬ p ∣ n := fun h => hnot (Finset.mem_inter.mpr
          ⟨hp, Nat.mem_primeFactors.mpr ⟨hP p hp, h, hn⟩⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd hd, zero_add]
  rw [he]
  exact Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right (fun _ _ _ => Nat.succ_pos _)

private lemma SpinJacWeightErrorFI {P d : ℕ} {a b : GaussianInt}
    (hp : 1 ≤ P) (ha : IsPrimitive a) (hb : IsPrimitive b) (hc : gCross a b ≠ 0)
    (hd : d ∈ (qClean a b).divisors) :
    |(∏ p ∈ oddPrimesLe P, localF2NonJac P a b p) * jacWeightBig P d -
      (∏ p ∈ oddPrimesLe P, localF2NonJac P a b p)| ≤
      ((gCross a b).natAbs.divisors.card : ℝ) ^ 2 / P := by
  let n := (gCross a b).natAbs
  have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr hc
  have hprod : |∏ p ∈ oddPrimesLe P, localF2NonJac P a b p| ≤ (n.divisors.card : ℝ) := by
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun p h =>
      abs_localF2NonJac_le_padicVal_add_one (mem_oddPrimesLe_iff.mp h).1
        (mem_oddPrimesLe_iff.mp h).2.1 (mem_oddPrimesLe_iff.mp h).2.2 ha hb)).trans ?_
    exact_mod_cast SpinFactorsBoundFI hn (P := oddPrimesLe P) (fun _ h => (mem_oddPrimesLe_iff.mp h).1)
  have hsub : d.primeFactors ⊆ n.divisors := fun _ h => Nat.mem_divisors.mpr
    ⟨(Nat.dvd_of_mem_primeFactors h).trans ((Nat.dvd_of_mem_divisors hd).trans
      (qClean_dvd_cross a b)), hn⟩
  rw [← mul_sub_one, abs_mul, sq, mul_div_assoc]
  exact mul_le_mul hprod ((abs_jacWeightBig_sub_one_le hp (SpinCleanOddFI hd)).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)))
    (abs_nonneg _) (by positivity)

private lemma SpinFloorLowerFI {L : ℝ} (hL : 2 ≤ L) {m : ℕ} (hm : m ≠ 0) :
    L ^ m / 2 ≤ (⌊L ^ m⌋₊ : ℝ) := by
  have h := hL.trans (le_self_pow₀ (by linarith : 1 ≤ L) hm)
  linarith only [h, Nat.lt_floor_add_one (L ^ m)]

private lemma SpinTaperFI {L T : ℝ} (hL : 2 ≤ L) (ht : 1 ≤ T) (hT : T ≤ L ^ 40) :
    T ^ 2 / (⌊(L ^ 10) ^ 10⌋₊ : ℝ) + 2 * T ^ 8 / (⌊L ^ 800⌋₊ : ℝ) +
      1 / (⌊L ^ 600⌋₊ : ℝ) * (L ^ 2 * T) ≤ 8 / L ^ 100 * T ^ 2 := by
  have h1 : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  rw [← pow_mul, show (10 : ℕ) * 10 = 100 by decide]
  have hA : T ^ 2 / (⌊L ^ 100⌋₊ : ℝ) ≤ 2 / L ^ 100 * T ^ 2 := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (SpinFloorLowerFI hL (by decide : (100 : ℕ) ≠ 0))).trans_eq ?_
    ring
  have hB : 2 * T ^ 8 / (⌊L ^ 800⌋₊ : ℝ) ≤ 4 / L ^ 100 * T ^ 2 := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (SpinFloorLowerFI hL (by decide : (800 : ℕ) ≠ 0))).trans ?_
    have h6 : T ^ 6 ≤ L ^ 700 := (pow_le_pow_left₀ (by positivity) hT 6).trans
      (by rw [← pow_mul]; exact pow_le_pow_right₀ h1 (by decide))
    calc
      _ = 4 / L ^ 100 * T ^ 2 * (T ^ 6 / L ^ 700) := by field_simp; norm_num
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr h6)
  have hC : 1 / (⌊L ^ 600⌋₊ : ℝ) * (L ^ 2 * T) ≤ 2 / L ^ 100 * T ^ 2 := by
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (SpinFloorLowerFI hL (by decide : (600 : ℕ) ≠ 0))) (by positivity)).trans ?_
    calc
      _ = 2 / L ^ 598 * T := by field_simp
      _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ h1 (by decide))) (le_self_pow₀ ht (by decide)) (by positivity) (by positivity)
  exact (add_le_add (add_le_add hA hB) hC).trans_eq (by ring)

set_option maxHeartbeats 500000 in
private lemma SpinCleanErrorFI {x δ : ℝ} {D N u : ℕ} {a b : GaussianInt}
    (h : (a,b) ∈ superGoodOffPos x δ D N) (hL : 2 ≤ Real.log x) (ht : MidTauFI x)
    (hu : u ∣ (gCross a b).natAbs) (hd : (gCross a b).natAbs / u ∈ (qClean a b).divisors) :
    |(∏ p ∈ oddPrimesLe (P0Clean x) \ ((gCross a b).natAbs / u).primeFactors,
        localF2NonJac (P0Clean x) a b p) * jacWeight ((gCross a b).natAbs / u) -
      SpinLocalFI x u a b| ≤
      8 / (Real.log x) ^ 100 * ((gCross a b).natAbs.divisors.card : ℝ) ^ 2 := by
  have h1 : 1 ≤ Real.log x := by linarith
  have hp : 1 ≤ P0Clean x := Nat.le_floor (one_le_pow₀ (one_le_pow₀ h1))
  have hm : 1 ≤ ⌊(Real.log x) ^ 800⌋₊ := Nat.le_floor (one_le_pow₀ h1)
  have hh : 1 ≤ ⌊(Real.log x) ^ 600⌋₊ := Nat.le_floor (one_le_pow₀ h1)
  have hc := SpinCrossNeFI h
  obtain ⟨hf, hτ, hs, hr, _⟩ := Finset.mem_filter.mp h
  obtain ⟨hA,hB⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hf).1
  have ha := (mem_gBoxAll_iff.mp hA).1
  have hb := (mem_gBoxAll_iff.mp hB).1
  let n := (gCross a b).natAbs
  let T : ℝ := n.divisors.card
  have hT : T ≤ (Real.log x) ^ 40 := (Nat.cast_le.mpr hτ).trans (Nat.floor_le (by positivity))
  have ht1 : 1 ≤ T := by
    have hn : 0 < n.divisors.card := Finset.card_pos.mpr
      ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, Int.natAbs_ne_zero.mpr hc⟩⟩
    unfold T
    exact_mod_cast (show 1 ≤ n.divisors.card from hn)
  have htr := abs_prod_local_sub_prodTruncRatio_le hm
    (Finset.Subset.refl (oddPrimesLe (P0Clean x))) (Finset.empty_subset _)
    (Finset.disjoint_empty_right _) ha hb hc (bBad_le_pow_four hp ha hc hs hr)
  simp only [Finset.prod_empty, mul_one, Finset.union_empty, SpinLocalProductFI] at htr
  have hj := SpinJacWeightErrorFI hp ha hb hc hd
  have hg := abs_prod_baseGN_ex_sub_trunc_le (P0Clean x) _ hh ∅ a b
  rw [prod_localF2NonJac_sdiff_mul_jacWeight hc hd, SpinLocalFI, SpinSieveExactFI h hp,
    ite_eq_left (And.intro hu hd), mul_one, SpinRatioExactFI h1 hc hu hd]
  refine le_trans ?_ (SpinTaperFI hL ht1 hT)
  have h12 := (abs_sub_le _ _ _).trans (add_le_add hj htr)
  refine (abs_sub_le _ _ _).trans (add_le_add h12 ?_)
  change |SpinLocalBaseFI x a b * _ * midRatioFI x a b - _| ≤ _
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
  exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (SpinBaseBoundFI _ _ _)).trans hg)
    (ht a b ha hb hc) (abs_nonneg _) (by positivity)

/-- All nonperiodic tests in the outer weight, written without natural division. -/
def SpinLocalWindowFI (x : ℝ) (N u : ℕ) (σ : Bool) (a b : GaussianInt) : Prop :=
  decide (0 ≤ gCross a b) = σ ∧
    u * (max (max 1 ⌊(Real.log x) ^ 8500⌋₊) (largeDThreshold N) + 1) ≤ (gCross a b).natAbs

noncomputable def SpinOuterApproxFI (x : ℝ) (N u : ℕ) (σ : Bool) (a b : GaussianInt) : ℝ :=
  if SpinLocalWindowFI x N u σ a b then SpinLocalFI x u a b else 0

theorem SpinLocalSupportFI {x : ℝ} {u : ℕ} {a b : GaussianInt}
    (hu : ¬ u ∣ (gCross a b).natAbs) : SpinLocalFI x u a b = 0 := by
  have hnu : ¬ (u : ℤ) ∣ gCross a b := mt Int.natCast_dvd.mp hu
  simp [SpinLocalFI, SpinSieveFI, SpinSieveTermFI, hnu]

theorem SpinOuterErrorFI {x δ : ℝ} {D N u : ℕ} {a b : GaussianInt}
    (h : (a,b) ∈ superGoodOffPos x δ D N) (hL : 2 ≤ Real.log x) (ht : MidTauFI x)
    (hu : 0 < u) (σ : Bool) :
    |SpinOuterFI x N u σ a b - SpinOuterApproxFI x N u σ a b| ≤
      if u ∣ (gCross a b).natAbs then
        8 / (Real.log x) ^ 100 * ((gCross a b).natAbs.divisors.card : ℝ) ^ 2 else 0 := by
  have h1 : 1 ≤ Real.log x := by linarith
  have hp : 1 ≤ P0Clean x := Nat.le_floor (one_le_pow₀ (one_le_pow₀ h1))
  have hw : SpinLocalWindowFI x N u σ a b ↔ decide (0 ≤ gCross a b) = σ ∧
      (1 < (gCross a b).natAbs / u ∧ ⌊(Real.log x) ^ 8500⌋₊ < (gCross a b).natAbs / u) ∧
        largeDThreshold N < (gCross a b).natAbs / u := by
    unfold SpinLocalWindowFI
    rw [mul_comm u, ← Nat.le_div_iff_mul_le hu, Nat.succ_le_iff, max_lt_iff, max_lt_iff]
  unfold SpinOuterFI SpinOuterApproxFI
  dsimp only
  by_cases hdv : u ∣ (gCross a b).natAbs
  · rw [ite_eq_left hdv]
    by_cases hd : (gCross a b).natAbs / u ∈ (qClean a b).divisors
    · simp only [upperDivisorsFI, Finset.mem_filter, hdv, hd, true_and, hw]
      split
      · exact SpinCleanErrorFI h hL ht hdv hd
      · rw [sub_zero, abs_zero]; positivity
    · have he : SpinLocalFI x u a b = 0 := by
        rw [SpinLocalFI, SpinSieveExactFI h hp, ite_eq_right (fun hh => hd hh.2), mul_zero]
      simp [upperDivisorsFI, hd, he]
      positivity
  · simp [hdv, SpinLocalSupportFI hdv]

def SpinLocalSmallFI (x : ℝ) : Prop :=
  ∀ (u : ℕ), 1 ≤ u → (u : ℝ) ≤ (Real.log x) ^ 200000 →
    ∀ a b : GaussianInt, IsPrimitive a → |SpinRatioFI x u a b| ≤ (Real.log x) ^ 2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem EventuallySpinLocalSmallFI : ∀ᶠ x : ℝ in Filter.atTop, SpinLocalSmallFI x := by
  obtain ⟨C, hC, hdiv⟩ := divisor_card_le_rpow (by norm_num : (0 : ℝ) < 1 / 2400000)
  have hl := Real.tendsto_log_atTop
  have ho := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [hl.eventually (Filter.eventually_ge_atTop 2),
    hl.eventually (Filter.eventually_ge_atTop (801 ^ 2 * C ^ 6)),
    hl.eventually (ho.bound zero_lt_one)] with x hL hc hlog
  set L := Real.log x
  have h1 : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  intro u hu hu' a b ha
  have hlog' : Real.log L ≤ L ^ (1 / 4 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h1),
      abs_of_nonneg (Real.rpow_nonneg h0.le _), one_mul] using hlog
  let M := ⌊L ^ 800⌋₊
  have hm : 1 ≤ M := Nat.le_floor (one_le_pow₀ h1)
  have hm' : 1 ≤ (M : ℝ) := by exact_mod_cast hm
  have hlg : Real.log (M : ℝ) + 1 ≤ 801 * L ^ (1 / 4 : ℝ) := by
    have hb := Real.log_le_log (by positivity : 0 < (M : ℝ))
      (show (M : ℝ) ≤ L ^ 800 from Nat.floor_le (by positivity))
    rw [Real.log_pow] at hb
    norm_num at hb
    linarith only [hb, hlog', Real.one_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hτ : (u.divisors.card : ℝ) ≤ C * L ^ (1 / 12 : ℝ) := by
    refine (hdiv u hu).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hu' (by norm_num : (0 : ℝ) ≤ 1 / 2400000)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    norm_num
  refine (SpinRatioBoundFI h1 hu ha b).trans ?_
  refine (mul_le_mul (pow_le_pow_left₀ (by linarith [Real.log_nonneg hm']) hlg 2)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hτ 6) (by positivity) (by positivity)).trans ?_
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast h0.le, ← Real.rpow_mul_natCast h0.le,
    mul_mul_mul_comm, ← Real.rpow_add h0, show (1 / 4 : ℝ) * ↑(2 : ℕ) + 1 / 12 * ↑(6 : ℕ) = 1 by norm_num,
    Real.rpow_one, sq L]
  exact mul_le_mul_of_nonneg_right hc h0.le

theorem SpinLocalOffBoundFI {x : ℝ} {a b : GaussianInt}
    (hL : 1 ≤ Real.log x) (hx : SpinLocalSmallFI x)
    (ha : IsPrimitive a) (hc : gCross a b ≠ 0)
    (U : Finset ℕ) (hu : ∀ u ∈ U, 1 ≤ u ∧ (u : ℝ) ≤ (Real.log x) ^ 200000) :
    ∑ u ∈ U, |SpinLocalFI x u a b| ≤
      2 * (Real.log x) ^ 2 * ((gCross a b).natAbs.divisors.card : ℝ) ^ 2 := by
  let n := (gCross a b).natAbs
  have hh : 1 ≤ ⌊(Real.log x) ^ 600⌋₊ := Nat.le_floor (one_le_pow₀ hL)
  have he : ∑ u ∈ U, |SpinLocalFI x u a b| =
      ∑ u ∈ U.filter (fun u => u ∣ n), |SpinLocalFI x u a b| := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu' hnu => ?_
    rw [SpinLocalSupportFI (fun huv => hnu (Finset.mem_filter.mpr ⟨hu', huv⟩)), abs_zero]
  have hsub : U.filter (fun u => u ∣ n) ⊆ n.divisors :=
    fun _ h => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp h).2, Int.natAbs_ne_zero.mpr hc⟩
  rw [he]
  refine (Finset.sum_le_sum (g := fun _ => 2 * (Real.log x) ^ 2 * (n.divisors.card : ℝ)) ?_).trans ?_
  · intro u hu'
    obtain ⟨h1,h2⟩ := hu u (Finset.mem_filter.mp hu').1
    rw [SpinLocalFI, abs_mul, abs_mul, abs_mul]
    have hgn := abs_truncBaseGNEx_le (P0Clean x) _ hh ∅ a b
    exact mul_le_mul (mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _)
      (SpinBaseBoundFI x a b)).trans hgn) (hx u h1 h2 a b ha) (abs_nonneg _) (by norm_num))
      (SpinSieveBoundFI hc x u) (abs_nonneg _) (by positivity)
  · rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
      (by positivity)).trans_eq ?_
    unfold n
    ring

theorem SpinLocalModBoundFI {x : ℝ} {u s h r t : ℕ} (hL : 2 ≤ Real.log x)
    (hu : 1 ≤ u) (hu' : (u : ℝ) ≤ (Real.log x) ^ 200000)
    (hs : s ∈ SpinSieveIndexFI x) (hh : h ∈ SpinNormIndicesFI x)
    (hr : r ∈ SpinCleanIndicesFI x) (ht : t ∈ SpinBadIndicesFI x u r) :
    1 ≤ SpinLocalModFI u s h r t ∧
      (SpinLocalModFI u s h r t : ℝ) ≤ (Real.log x) ^ 203801 := by
  obtain ⟨hs1,hs'⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
  obtain ⟨hh1,hh'⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
  obtain ⟨hr1,hr'⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
  obtain ⟨ht1,ht'⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have hrad := natRad_pos t
  have h0 : 0 < Real.log x := by linarith
  have hp : (P0Clean x : ℝ) ≤ (Real.log x) ^ 100 := by
    unfold P0Clean
    rw [← pow_mul]
    exact Nat.floor_le (by positivity)
  have hp4 : ((P0Clean x ^ 4 : ℕ) : ℝ) ≤ (Real.log x) ^ 400 := by
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hp 4).trans_eq (by rw [← pow_mul])
  have hs2 := (Nat.cast_le.mpr hs').trans hp4
  have ht2 := (Nat.cast_le.mpr ht').trans hp4
  have hrad' := (Nat.cast_le.mpr (natRad_le ht1)).trans ht2
  have hr2 : (r : ℝ) ≤ (Real.log x) ^ 800 := (Nat.cast_le.mpr hr').trans (Nat.floor_le (by positivity))
  have hh2 : (h : ℝ) ≤ (Real.log x) ^ 600 := (Nat.cast_le.mpr hh').trans (Nat.floor_le (by positivity))
  unfold SpinLocalModFI SpinTripleModFI
  constructor
  · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  push_cast
  calc
    _ ≤ (Real.log x) ^ 600 * (1 * ((Real.log x) ^ 800) ^ 2 *
        ((Real.log x) ^ 400 * (Real.log x) ^ 400)) *
          ((Real.log x) ^ 200000 * Real.log x * ((Real.log x) ^ 400) ^ 2) := by gcongr
    _ = _ := by ring

noncomputable def SpinRowPhaseFI (x : ℝ) (N u E : ℕ) (hu : 0 < u) (σ : Bool)
    (a b : GaussianInt) : ℝ :=
  (SpinCellWeightFI x N u E hu (σ, SpinPointFI (SpinModulusFI u E) a,
    SpinPointFI (SpinModulusFI u E) b) : ℝ)

lemma SpinRowPhaseBoundFI (x : ℝ) (N u E : ℕ) (hu : 0 < u) (σ : Bool) (a b : GaussianInt) :
    |SpinRowPhaseFI x N u E hu σ a b| ≤ 1 := SpinCellWeightBoundFI _ _ _ _ _ _

lemma SpinRowPhasePeriodicFI (x : ℝ) (N u E : ℕ) (hu : 0 < u) (σ : Bool) (a : GaussianInt) :
    SpinPeriodicFI (SpinModulusFI u E) (SpinRowPhaseFI x N u E hu σ a) := by
  intro v w hr hi hs _
  have he : SpinPointFI (SpinModulusFI u E) v = SpinPointFI (SpinModulusFI u E) w := by
    simp only [SpinPointFI, Prod.mk.injEq]
    rw [ZMod.intCast_eq_intCast_iff, ZMod.intCast_eq_intCast_iff]
    exact ⟨decide_eq_decide.mpr hs, hr, hi⟩
  unfold SpinRowPhaseFI
  rw [he]

noncomputable def SpinRowTermFI (x : ℝ) (N u E : ℕ) (hu : 0 < u) (σ : Bool)
    (s h r t : ℕ) (a b : GaussianInt) : ℝ :=
  if SpinLowFI E b then SpinRowPhaseFI x N u E hu σ a b * SpinLocalTermFI u s h r t a b else 0

theorem SpinRowPeriodicFI {x : ℝ} {N u E s h r t : ℕ} {a : GaussianInt}
    (hu : 0 < u) (σ : Bool) (ha : IsPrimitive a) (hr : r ∈ SpinCleanIndicesFI x)
    (ht : t ∈ SpinBadIndicesFI x u r) :
    SpinPeriodicFI (SpinModulusFI u E * SpinLocalModFI u s h r t)
      (SpinRowTermFI x N u E hu σ s h r t a) := by
  intro v w hr' hi hs hs'
  have hv {m : ℕ} (hm : m ∣ SpinModulusFI u E * SpinLocalModFI u s h r t) :=
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hm) hr'
  have hw {m : ℕ} (hm : m ∣ SpinModulusFI u E * SpinLocalModFI u s h r t) :=
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hm) hi
  have hm := dvd_mul_right (SpinModulusFI u E) (SpinLocalModFI u s h r t)
  have hm' := dvd_mul_left (SpinLocalModFI u s h r t) (SpinModulusFI u E)
  have h2 : 2 ^ (E + 1) ∣ SpinModulusFI u E := by
    rw [SpinModulusFI, pow_succ]
    exact mul_dvd_mul (dvd_mul_left _ _) (by decide)
  have hl : SpinLowFI E v ↔ SpinLowFI E w := by
    unfold SpinLowFI
    rw [← Int.natCast_dvd, ← Int.natCast_dvd, (hv (h2.trans hm)).dvd_iff]
  simp only [SpinRowTermFI, hl,
    SpinRowPhasePeriodicFI x N u E hu σ a v w (hv hm) (hw hm) hs hs',
    SpinLocalPeriodicFI ha hr ht v w (hv hm') (hw hm') hs hs']

theorem SpinRowTermBoundFI {x : ℝ} {N u E s h r t : ℕ} {a : GaussianInt}
    (hu : 0 < u) (σ : Bool) (ha : IsPrimitive a) (hh : h ∈ SpinNormIndicesFI x)
    (hr : r ∈ SpinCleanIndicesFI x) (ht : t ∈ SpinBadIndicesFI x u r) (b : GaussianInt) :
    |SpinRowTermFI x N u E hu σ s h r t a b| ≤
      ((r.divisors.card : ℝ) / r) * (t.divisors.card : ℝ) ^ 5 := by
  unfold SpinRowTermFI
  split
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (SpinRowPhaseBoundFI _ _ _ _ _ _ _ _)).trans
      (SpinLocalTermBoundFI ha hh hr ht b)
  · rw [abs_zero]; positivity

private lemma SpinSpinBoundFI (a : GaussianInt) : |(gSpin a : ℝ)| ≤ 1 := by
  unfold gSpin
  rcases jacobiSym.trichotomy a.im a.re.natAbs with h | h | h <;> rw [h] <;> norm_num

theorem SpinLowIdentityFI {x δ : ℝ} {D N u E : ℕ} {a b : GaussianInt}
    (h : (a,b) ∈ SpinLowPairsFI x δ D N E) (hu : 0 < u) :
    spinSummandFI x N u a b =
      SpinRowPhaseFI x N u E hu (decide (0 ≤ gCross a b)) a b *
        SpinOuterFI x N u (decide (0 ≤ gCross a b)) a b * (gSpin a : ℝ) * (gSpin b : ℝ) := by
  obtain ⟨h', ha, hb⟩ := Finset.mem_filter.mp h
  have he := SpinSummandSeparatedFI h' hu ha hb (fun _ => 1)
  let i := SpinIndexFI (SpinModulusFI u E) a b
  have : NeZero (SpinModulusFI u E) := ⟨by unfold SpinModulusFI; positivity⟩
  rw [Finset.sum_eq_single_of_mem i (by unfold SpinClassesFI; exact Finset.mem_univ _)] at he
  · simpa only [one_mul, SpinSingleWeightFI, i, SpinIndexFI, ite_true, SpinRowPhaseFI] using he
  · rintro ⟨σ,j,k⟩ _ hne
    unfold SpinSingleWeightFI SpinOuterFI
    dsimp only
    split_ifs with hs h₁ h₂ <;> simp
    exact (hne (Prod.ext hs.1.symm (Prod.ext h₁.symm h₂.symm))).elim

noncomputable def SpinLowModelFI (x : ℝ) (N u E : ℕ) (a b : GaussianInt) : ℝ :=
  if hu : 0 < u then
    SpinRowPhaseFI x N u E hu (decide (0 ≤ gCross a b)) a b *
      SpinOuterApproxFI x N u (decide (0 ≤ gCross a b)) a b * (gSpin a : ℝ) * (gSpin b : ℝ)
  else 0

theorem SpinLowModelErrorFI {x δ : ℝ} {D N E : ℕ} {a b : GaussianInt}
    (h : (a,b) ∈ SpinLowPairsFI x δ D N E) (hL : 2 ≤ Real.log x) (ht : MidTauFI x)
    (U : Finset ℕ) (hu : ∀ u ∈ U, 0 < u) :
    ∑ u ∈ U, |spinSummandFI x N u a b - SpinLowModelFI x N u E a b| ≤
      8 / (Real.log x) ^ 100 * ((gCross a b).natAbs.divisors.card : ℝ) ^ 3 := by
  let n := (gCross a b).natAbs
  let B := 8 / (Real.log x) ^ 100 * (n.divisors.card : ℝ) ^ 2
  have h' := (Finset.mem_filter.mp h).1
  have hc := SpinCrossNeFI h'
  refine (Finset.sum_le_sum (g := fun u => if u ∣ n then B else 0) ?_).trans ?_
  · intro u hu'
    rw [SpinLowIdentityFI h (hu u hu'), SpinLowModelFI, dite_eq_left (hu u hu'),
      ← sub_mul, ← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_mul]
    refine (mul_le_of_le_one_right (by positivity) (SpinSpinBoundFI b)).trans ?_
    refine (mul_le_of_le_one_right (by positivity) (SpinSpinBoundFI a)).trans ?_
    exact (mul_le_of_le_one_left (abs_nonneg _) (SpinRowPhaseBoundFI _ _ _ _ _ _ _ _)).trans
      (SpinOuterErrorFI h' hL ht (hu u hu') _)
  · have hsub : U.filter (fun u => u ∣ n) ⊆ n.divisors :=
      fun _ hm => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hm).2, Int.natAbs_ne_zero.mpr hc⟩
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
      (show 0 ≤ B by unfold B; positivity)).trans_eq ?_
    unfold B n
    ring

private lemma SpinLocalCoefBoundFI {x : ℝ} {D N k M₀ M₁ : ℕ}
    (hx : 0 < x) (hL : 16 ≤ Real.log x) (hd : 1 ≤ D) (hdn : D ≤ N) (hn : N ≤ 2 * D)
    (hm : N * M₁ ≤ ⌊x⌋₊) {α : ℕ → ℝ} (ha : ∀ n, |α n| ≤ 1)
    {i : GaussianInt × GaussianInt} (hi : i ∈ midBoxFI D N) :
    |midCoefFI x k M₀ M₁ α i| ≤ midScaleFI x N * (200 * Real.log x) := by
  obtain ⟨hz,hy⟩ := Finset.mem_product.mp hi
  obtain ⟨hd', h16,_⟩ := mid_smoothing_params hL
  have hl : 0 < Real.log x := by linarith
  have hs := mid_rad_scale hx (hd.trans hdn) hm
  have hlog : Real.log (2 / (1 / (Real.log x) ^ 44)) ≤ 50 * Real.log x := by
    rw [div_div_eq_mul_div, div_one, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos hl]
  rw [midCoefFI, abs_mul, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans (ha _))).trans ?_
  refine (abs_archMain_le_of_mem_gBoxAll hd' (h16.trans (by norm_num)) hd hn hz hy).trans ?_
  calc
    _ = Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt N *
        (2 * Real.log (2 / (1 / (Real.log x) ^ 44))) := by ring
    _ ≤ Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt N * (2 * (50 * Real.log x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by norm_num)) (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq (by ring)

private lemma SpinLocalBudgetFI {x : ℝ} {N : ℕ}
    (hL : 16 ≤ Real.log x) (hn : 1 ≤ N) (hx : (N : ℝ) ≤ x) :
    midScaleFI x N * (200 * Real.log x) * (8 / (Real.log x) ^ 100) *
      (288 * (N : ℝ) ^ 2 * (Real.log (N : ℝ) + 1) ^ (2 ^ (3 : ℕ))) ≤
      1 / 128 * midBudgetFI x N := by
  let L := Real.log x
  have h1 : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  have hn1 : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have hle : Real.log (N : ℝ) + 1 ≤ 2 * L := by
    linarith only [Real.log_le_log (by positivity : 0 < (N : ℝ)) hx, h1]
  have hp := Real.log_nonneg hn1
  have ht : (16 : ℝ) ^ 12 ≤ L ^ 49 :=
    (pow_le_pow_left₀ (by norm_num) hL 12).trans (pow_le_pow_right₀ h1 (by decide))
  have hs : 0 ≤ midScaleFI x N := by unfold midScaleFI; positivity
  rw [show (2 : ℕ) ^ 3 = 8 by decide]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith : 0 ≤ Real.log (N : ℝ) + 1) hle 8) (by positivity))
    (by positivity)).trans ?_
  have hh : 200 * 8 * 288 * (2 : ℝ) ^ 8 * 128 * 576 ≤ L ^ 49 := by
    exact le_trans (by norm_num) ht
  unfold midScaleFI midBudgetFI
  change Real.sqrt x / (N : ℝ) * (200 * L) * (8 / L ^ 100) *
    (288 * (N : ℝ) ^ 2 * (2 * L) ^ 8) ≤ 1 / 128 * ((N : ℝ) * Real.sqrt x / (576 * L ^ 42))
  calc
    _ = (1 / 128 * ((N : ℝ) * Real.sqrt x / (576 * L ^ 42))) *
        (200 * 8 * 288 * 2 ^ 8 * 128 * 576 / L ^ 49) := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hh)

set_option maxHeartbeats 650000 in
/-- The replacement costs one 128th of the dispersion budget, uniformly in the
positive set of complementary divisors and in the cutoff on real parts. -/
theorem SpinLowModelBudgetFI {x δ : ℝ} {D N E k M₀ M₁ : ℕ} {α : ℕ → ℝ}
    (hx : 0 < x) (hL : 16 ≤ Real.log x) (ht : MidTauFI x)
    (hd : 1 ≤ D) (hdn : D ≤ N) (hn : N ≤ 2 * D) (hnx : (N : ℝ) ≤ x)
    (hm : N * M₁ ≤ ⌊x⌋₊) (ha : ∀ n, |α n| ≤ 1) (U : Finset ℕ) (hu : ∀ u ∈ U, 0 < u) :
    |(∑ u ∈ U, ∑ i ∈ SpinLowPairsFI x δ D N E,
      midCoefFI x k M₀ M₁ α i * spinSummandFI x N u i.1 i.2) -
     (∑ u ∈ U, ∑ i ∈ SpinLowPairsFI x δ D N E,
      midCoefFI x k M₀ M₁ α i * SpinLowModelFI x N u E i.1 i.2)| ≤
      1 / 128 * midBudgetFI x N := by
  let A := midScaleFI x N * (200 * Real.log x)
  let B := 8 / (Real.log x) ^ 100
  have h0 : 0 < Real.log x := by linarith
  have hA : 0 ≤ A := by unfold A midScaleFI; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hsub : SpinLowPairsFI x δ D N E ⊆
      (midBoxFI D N).filter (fun i => gCross i.1 i.2 ≠ 0) := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).1
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1, SpinCrossNeFI h⟩
  have hτ : ∑ i ∈ SpinLowPairsFI x δ D N E, ((gCross i.1 i.2).natAbs.divisors.card : ℝ) ^ 3 ≤
      288 * (N : ℝ) ^ 2 * (Real.log (N : ℝ) + 1) ^ (2 ^ (3 : ℕ)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (sum_nonzero_gCross_divisors_pow_le 3 hd hdn hn)
  rw [Finset.sum_comm, Finset.sum_comm (s := U), ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    ((mul_le_mul_of_nonneg_left hτ (mul_nonneg hA hB)).trans (SpinLocalBudgetFI hL (hd.trans hdn) hnx)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← Finset.mul_sum, abs_mul]
  rw [mul_assoc A]
  exact mul_le_mul (SpinLocalCoefBoundFI hx hL hd hdn hn hm ha (Finset.mem_filter.mp (hsub hi)).1)
    ((Finset.abs_sum_le_sum_abs _ _).trans (SpinLowModelErrorFI hi (by linarith) ht U hu))
    (abs_nonneg _) hA

/-- After fixing a row and a determinant window, all dependence on the
second point outside its coefficient and spin is a sum of periodic terms. -/
theorem SpinRowExpansionFI {x : ℝ} {N u E : ℕ} {σ : Bool} {a b : GaussianInt}
    (hu : 0 < u) (hs : decide (0 ≤ gCross a b) = σ) (α : ℕ → ℝ) :
    (if SpinLowFI E b then α a.norm.toNat * α b.norm.toNat * SpinLowModelFI x N u E a b else 0) =
      if SpinLocalWindowFI x N u σ a b then
        SpinConstFI x * (SpinLocalAlphaFI x α a.norm.toNat * (gSpin a : ℝ)) *
          (SpinLocalAlphaFI x α b.norm.toNat * (gSpin b : ℝ)) *
          ∑ s ∈ SpinSieveIndexFI x, ∑ h ∈ SpinNormIndicesFI x, ∑ r ∈ SpinCleanIndicesFI x,
            ∑ t ∈ SpinBadIndicesFI x u r, SpinRowTermFI x N u E hu σ s h r t a b
      else 0 := by
  by_cases hl : SpinLowFI E b
  · rw [ite_eq_left hl, SpinLowModelFI, dite_eq_left hu, hs, SpinOuterApproxFI]
    split
    · simp only [SpinRowTermFI, hl, ite_true, ← Finset.mul_sum]
      rw [show α a.norm.toNat * α b.norm.toNat *
          (SpinRowPhaseFI x N u E hu σ a b * SpinLocalFI x u a b * (gSpin a : ℝ) * (gSpin b : ℝ)) =
          (α a.norm.toNat * α b.norm.toNat * SpinLocalFI x u a b) *
            SpinRowPhaseFI x N u E hu σ a b * (gSpin a : ℝ) * (gSpin b : ℝ) by ring,
        SpinLocalSeparateFI]
      ring
    · ring
  · simp [hl, SpinRowTermFI]

set_option maxRecDepth 4096 in
private lemma SpinCutoffPowerFI {x : ℝ} (hL : 2 ≤ Real.log x) :
    ((2 ^ spinCutoffFI x : ℕ) : ℝ) ≤ (Real.log x) ^ 126 := by
  have h1 : 1 ≤ Real.log x := by linarith
  have h0 : 0 < Real.log x := by linarith
  have hc : 0 < ⌈(Real.log x) ^ 125⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hceil := Nat.ceil_lt_add_one (a := (Real.log x) ^ 125) (by positivity)
  refine (Nat.cast_le.mpr (Nat.pow_log_le_self 2 hc.ne')).trans ?_
  rw [show (126 : ℕ) = 125 + 1 by decide, pow_succ (Real.log x) 125]
  linarith only [hceil, one_le_pow₀ h1 (n := 125),
    mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ (Real.log x) ^ 125)]

theorem SpinRowModBoundFI {x : ℝ} {u s h r t : ℕ} (hL : 2 ≤ Real.log x)
    (hu : 1 ≤ u) (hu' : (u : ℝ) ≤ (Real.log x) ^ 200000)
    (hs : s ∈ SpinSieveIndexFI x) (hh : h ∈ SpinNormIndicesFI x)
    (hr : r ∈ SpinCleanIndicesFI x) (ht : t ∈ SpinBadIndicesFI x u r) :
    1 ≤ SpinModulusFI u (spinCutoffFI x) * SpinLocalModFI u s h r t ∧
      ((SpinModulusFI u (spinCutoffFI x) * SpinLocalModFI u s h r t : ℕ) : ℝ) ≤
        (Real.log x) ^ 403930 := by
  obtain ⟨hm, hm'⟩ := SpinLocalModBoundFI hL hu hu' hs hh hr ht
  have h0 : 0 < Real.log x := by linarith
  have he := SpinCutoffPowerFI hL
  have h8 : (8 : ℝ) ≤ (Real.log x) ^ 3 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL 3)
  constructor
  · unfold SpinModulusFI
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [Nat.cast_mul, SpinModulusFI, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  refine (mul_le_mul (mul_le_mul (mul_le_mul hu' he (by positivity) (by positivity))
    h8 (by positivity) (by positivity)) hm' (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_add, ← pow_add, ← pow_add]

private lemma SpinDivisorCountFI {n : ℕ} (hn : 1 ≤ n) : n.divisors.card ≤ n := by
  have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd => Finset.mem_Icc.mpr
    ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn,
      Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)⟩
  simpa using Finset.card_le_card hsub

theorem SpinRowUniformFI {x : ℝ} {N u E s h r t : ℕ} {a : GaussianInt}
    (hL : 2 ≤ Real.log x) (hu : 0 < u) (σ : Bool) (ha : IsPrimitive a)
    (hh : h ∈ SpinNormIndicesFI x) (hr : r ∈ SpinCleanIndicesFI x)
    (ht : t ∈ SpinBadIndicesFI x u r) (b : GaussianInt) :
    |SpinRowTermFI x N u E hu σ s h r t a b| ≤ (Real.log x) ^ 2000 := by
  have hr1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
  obtain ⟨ht1,ht'⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have hp : (P0Clean x : ℝ) ≤ (Real.log x) ^ 100 := by
    unfold P0Clean
    rw [← pow_mul]
    exact Nat.floor_le (by positivity)
  have hdiv : ((t.divisors.card : ℝ)) ≤ ((Real.log x) ^ 100) ^ 4 := by
    refine (Nat.cast_le.mpr ((SpinDivisorCountFI ht1).trans ht')).trans ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hp _
  refine (SpinRowTermBoundFI hu σ ha hh hr ht b).trans ?_
  refine (mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr
    (Nat.cast_le.mpr (SpinDivisorCountFI hr1)))).trans ?_
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv 5).trans_eq (by rw [← pow_mul, ← pow_mul])

private lemma SpinRangeCardFI {S : Finset ℕ} {m : ℕ}
    (h : S ⊆ Finset.Icc 1 m) : (S.card : ℝ) ≤ (m : ℝ) := by
  exact Nat.cast_le.mpr (by simpa using Finset.card_le_card h)

theorem SpinRowCountFI {x : ℝ} (u : ℕ) :
    ∑ _s ∈ SpinSieveIndexFI x, ∑ _h ∈ SpinNormIndicesFI x, ∑ r ∈ SpinCleanIndicesFI x,
      ∑ _t ∈ SpinBadIndicesFI x u r, (1 : ℝ) ≤ (Real.log x) ^ 2200 := by
  have hp : (P0Clean x : ℝ) ≤ (Real.log x) ^ 100 := by
    unfold P0Clean
    rw [← pow_mul, show (10 : ℕ) * 10 = 100 by decide]
    exact Nat.floor_le (by positivity)
  have hp4 : ((P0Clean x ^ 4 : ℕ) : ℝ) ≤ (Real.log x) ^ 400 := by
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hp 4).trans_eq (by rw [← pow_mul])
  have hs : ((SpinSieveIndexFI x).card : ℝ) ≤ (Real.log x) ^ 400 :=
    (SpinRangeCardFI (Finset.filter_subset _ _)).trans hp4
  have hh : ((SpinNormIndicesFI x).card : ℝ) ≤ (Real.log x) ^ 600 :=
    (SpinRangeCardFI (Finset.filter_subset _ _)).trans (Nat.floor_le (by positivity))
  have hr : ((SpinCleanIndicesFI x).card : ℝ) ≤ (Real.log x) ^ 800 :=
    (SpinRangeCardFI (Finset.filter_subset _ _)).trans (Nat.floor_le (by positivity))
  have ht (r : ℕ) : ((SpinBadIndicesFI x u r).card : ℝ) ≤ (Real.log x) ^ 400 :=
    (SpinRangeCardFI (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans hp4
  have hrt : ∑ r ∈ SpinCleanIndicesFI x, ((SpinBadIndicesFI x u r).card : ℝ) ≤
      (Real.log x) ^ 800 * (Real.log x) ^ 400 := by
    refine (Finset.sum_le_sum fun r _ => ht r).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hr (by positivity)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  refine (mul_le_mul hs (mul_le_mul hh hrt (by positivity) (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_add, ← pow_add, ← pow_add]

noncomputable def SpinLocalSectorFI (x : ℝ) (N u : ℕ) (hu : 0 < u) (σ : Bool)
    (s h r t : ℕ) (a : GaussianInt) (lo hi : ℝ) : SpinSectorFI where
  Q := SpinModulusFI u (spinCutoffFI x) * SpinLocalModFI u s h r t
  W := SpinRowTermFI x N u (spinCutoffFI x) hu σ s h r t a
  M := (Real.log x) ^ 2000
  lo := lo
  hi := hi

theorem SpinLocalSectorValidFI {x : ℝ} {D N u s h r t : ℕ} {a : GaussianInt}
    (hL : 2 ≤ Real.log x) (hu : 0 < u) (hu' : (u : ℝ) ≤ (Real.log x) ^ 200000)
    (σ : Bool) (ha : IsPrimitive a) (hs : s ∈ SpinSieveIndexFI x)
    (hh : h ∈ SpinNormIndicesFI x) (hr : r ∈ SpinCleanIndicesFI x)
    (ht : t ∈ SpinBadIndicesFI x u r) (lo hi : ℝ) :
    (SpinLocalSectorFI x N u hu σ s h r t a lo hi).Valid x 403930 D N := by
  obtain ⟨hm, hm'⟩ := SpinRowModBoundFI hL hu hu' hs hh hr ht
  have he : (Real.log x) ^ (403930 : ℝ) = (Real.log x) ^ (403930 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  refine ⟨hm, hm'.trans_eq he.symm, ?_, fun b _ => SpinRowUniformFI hL hu σ ha hh hr ht b,
    SpinRowPeriodicFI hu σ ha hr ht⟩
  change 0 ≤ (Real.log x) ^ 2000
  positivity

theorem SpinLowModelOffBoundFI {x : ℝ} {N E : ℕ} {a b : GaussianInt}
    (hL : 1 ≤ Real.log x) (hx : SpinLocalSmallFI x)
    (ha : IsPrimitive a) (hc : gCross a b ≠ 0)
    (U : Finset ℕ) (hu : ∀ u ∈ U, 1 ≤ u ∧ (u : ℝ) ≤ (Real.log x) ^ 200000) :
    ∑ u ∈ U, |SpinLowModelFI x N u E a b| ≤
      2 * (Real.log x) ^ 2 * ((gCross a b).natAbs.divisors.card : ℝ) ^ 2 := by
  refine le_trans (Finset.sum_le_sum ?_) (SpinLocalOffBoundFI hL hx ha hc U hu)
  intro u hu'
  rw [SpinLowModelFI, dite_eq_left (show 0 < u from (hu u hu').1), abs_mul, abs_mul, abs_mul]
  refine (mul_le_of_le_one_right (by positivity) (SpinSpinBoundFI b)).trans ?_
  refine (mul_le_of_le_one_right (by positivity) (SpinSpinBoundFI a)).trans ?_
  refine (mul_le_of_le_one_left (abs_nonneg _) (SpinRowPhaseBoundFI _ _ _ _ _ _ _ _)).trans ?_
  unfold SpinOuterApproxFI
  split
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

theorem SpinLowModelDiagonalFI {a b : GaussianInt} (hc : gCross a b = 0)
    (x : ℝ) (N u E : ℕ) : SpinLowModelFI x N u E a b = 0 := by
  by_cases hu : 0 < u
  · have hw : ¬ SpinLocalWindowFI x N u (decide (0 ≤ gCross a b)) a b := by
      intro h
      have h' := h.2
      rw [hc, Int.natAbs_zero] at h'
      exact (Nat.not_lt_of_ge h') (Nat.mul_pos hu (Nat.succ_pos _))
    rw [SpinLowModelFI, dite_eq_left hu, SpinOuterApproxFI, ite_eq_right hw]
    ring
  · rw [SpinLowModelFI, dite_eq_right hu]

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-- Complement of the full clean part, including the entire two-part. -/
noncomputable def spinBadFI (a b : GaussianInt) :=
  (gCross a b).natAbs / qClean a b

lemma spinCleanPropsFI (a b : GaussianInt) :
    Odd (qClean a b) ∧ Squarefree (qClean a b) ∧
      (qClean a b).Coprime a.re.natAbs := by
  unfold qClean
  refine ⟨Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one
    (fun p hp => (Finset.mem_filter.mp hp).2.1), ?_, ?_⟩
  · suffices ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → Squarefree (∏ p ∈ T, p) from
      this _ fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      intro h
      rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
      have hp := h a (Finset.mem_insert_self _ _)
      exact ⟨Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (h q (Finset.mem_insert_of_mem hq))).mpr
          (fun hq' => ha (hq' ▸ hq)), hp.squarefree, ih fun q hq => h q (Finset.mem_insert_of_mem hq)⟩
  · exact Nat.Coprime.prod_left fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).coprime_iff_not_dvd.mpr
        (fun h => (Finset.mem_filter.mp hp).2.2.2 (Int.natCast_dvd.mpr h))

lemma spinCleanFactorFI (a b : GaussianInt) :
    qClean a b * spinBadFI a b = (gCross a b).natAbs :=
  Nat.mul_div_cancel' (qClean_dvd_cross a b)

private lemma spinCrossReDvdFI {a b : GaussianInt} (ha : IsPrimitive a)
    {p : ℕ} (hc : p ∣ (gCross a b).natAbs) (hr : p ∣ a.re.natAbs) :
    p ∣ Nat.gcd a.re.natAbs b.re.natAbs := by
  have hm : (p : ℤ) ∣ a.im * b.re := by
    have hid : a.im * b.re = a.re * b.im - gCross a b := by unfold gCross; ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hr) _) (Int.natCast_dvd.mpr hc)
  have hc' : Nat.Coprime p a.im.natAbs := Nat.Coprime.coprime_dvd_left hr ha
  have hv := Int.natCast_dvd.mp hm
  rw [Int.natAbs_mul] at hv
  exact Nat.dvd_gcd hr (hc'.dvd_of_dvd_mul_left hv)

private lemma spinSquarefreeSplitFI {m n : ℕ} (hm : Squarefree m) :
    (m / Nat.gcd m n).Coprime n ∧ Squarefree (m / Nat.gcd m n) := by
  have h := Nat.gcd_dvd_left m n
  have h' := Nat.squarefree_mul_iff.mp (show Squarefree (m / Nat.gcd m n * Nat.gcd m n) by
    rwa [Nat.div_mul_cancel h])
  refine ⟨Nat.coprime_of_dvd fun p hp hd hn => ?_, h'.2.1⟩
  exact hp.coprime_iff_not_dvd.mp (h'.1.coprime_dvd_left hd)
    (Nat.dvd_gcd (hd.trans (Nat.div_dvd_of_dvd h)) hn)

private lemma spinSquarefreeCleanFI {a b : GaussianInt} (ha : IsPrimitive a)
    (hc : gCross a b ≠ 0) {s m : ℕ} (hm : Squarefree m)
    (he : s ^ 2 * m = (gCross a b).natAbs) :
    m / Nat.gcd m (2 * s * Nat.gcd a.re.natAbs b.re.natAbs) ∣ qClean a b := by
  let v := 2 * s * Nat.gcd a.re.natAbs b.re.natAbs
  let r := m / Nat.gcd m v
  obtain ⟨hr, hsq⟩ := spinSquarefreeSplitFI (n := v) hm
  have hod : Odd r := Nat.coprime_two_right.mp
    (hr.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
  apply Nat.dvd_of_mem_divisors
  apply (mem_divisors_qClean_iff hod.pos hod hsq hc).mpr
  intro p hp
  obtain ⟨hp', hpr, _⟩ := Nat.mem_primeFactors.mp hp
  have hpm : p ∣ m := hpr.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m v))
  have hpn : p ∣ (gCross a b).natAbs := he ▸ dvd_mul_of_dvd_right hpm _
  have hpv : Nat.Coprime p v := hr.coprime_dvd_left hpr
  refine ⟨Int.natCast_dvd.mpr hpn, ?_, ?_⟩
  · intro hd
    have hd' := Int.natCast_dvd.mp hd
    rw [← he] at hd'
    have hps := hpv.coprime_dvd_right (show s ∣ v from dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    have h2 := (hps.pow 2 2).dvd_of_dvd_mul_left hd'
    rw [sq] at h2
    exact hp'.ne_one (Nat.isUnit_iff.mp (hm p h2))
  · intro h
    exact hp'.coprime_iff_not_dvd.mp hpv (dvd_mul_of_dvd_right
      (spinCrossReDvdFI ha hpn (Int.natCast_dvd.mp h)) _)

theorem spinBadBoundFI {a b : GaussianInt} {P : ℕ} (ha : IsPrimitive a)
    (hc : gCross a b ≠ 0) (hg : 0 < Nat.gcd a.re.natAbs b.re.natAbs)
    (hg' : Nat.gcd a.re.natAbs b.re.natAbs ≤ P)
    (hsq : ∀ s : ℕ, P < s → ¬ ((s ^ 2 : ℕ) : ℤ) ∣ gCross a b) :
    1 ≤ spinBadFI a b ∧ spinBadFI a b ≤ 2 * P ^ 4 := by
  obtain ⟨s, m, he, hm⟩ := exists_sq_mul_squarefree (gCross a b).natAbs
  have hp := Int.natAbs_pos.mpr hc
  have hsp : 0 < s := Nat.pos_of_ne_zero (by intro hz; simp [hz] at he; exact hp.ne' he.symm)
  have hs : s ≤ P := le_of_not_gt fun h =>
    hsq s h (Int.natCast_dvd.mpr (he ▸ dvd_mul_right _ _))
  let g := Nat.gcd a.re.natAbs b.re.natAbs
  let v := 2 * s * g
  let w := Nat.gcd m v
  have hw : w ≤ v := Nat.le_of_dvd (by unfold v g; positivity) (Nat.gcd_dvd_right _ _)
  have hm' : m / w ≤ qClean a b :=
    Nat.le_of_dvd (spinCleanPropsFI a b).1.pos (spinSquarefreeCleanFI ha hc hm he)
  constructor
  · exact Nat.pos_of_ne_zero fun h => hp.ne' (by rw [← spinCleanFactorFI, h, mul_zero])
  apply Nat.le_of_mul_le_mul_left _ (spinCleanPropsFI a b).1.pos
  rw [spinCleanFactorFI]
  calc
    (gCross a b).natAbs = m / w * (s ^ 2 * w) := by
      rw [mul_left_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left m v), he]
    _ ≤ qClean a b * (s ^ 2 * v) :=
      Nat.mul_le_mul hm' (Nat.mul_le_mul_left _ hw)
    _ ≤ qClean a b * (P ^ 2 * (2 * P * P)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hs 2)
        (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs) hg'))
    _ = qClean a b * (2 * P ^ 4) := by ring


lemma spinCleanRightCoprimeFI {a b : GaussianInt} (hb : IsPrimitive b) :
    (qClean a b).Coprime b.re.natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp hq hb'
  have hd : p ∣ (gCross b a).natAbs := by
    rw [show gCross b a = -gCross a b by unfold gCross; ring, Int.natAbs_neg]
    exact hq.trans (qClean_dvd_cross _ _)
  have ha := (spinCrossReDvdFI hb hd hb').trans (Nat.gcd_dvd_right _ _)
  exact hp.coprime_iff_not_dvd.mp ((spinCleanPropsFI a b).2.2.coprime_dvd_left hq) ha

lemma spinCleanJacobiSqFI {a b : GaussianInt} (hb : IsPrimitive b)
    {r : ℕ} (hr : r ∣ qClean a b) :
    jacobiSym (a.re * b.re) r ^ 2 = 1 := by
  apply jacobiSym.sq_one
  rw [Int.gcd_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
  exact (((spinCleanPropsFI a b).2.2.mul_right (spinCleanRightCoprimeFI hb)).coprime_dvd_left hr).symm

/-- The full clean symbol absorbs every repeated prime, including the whole
two-part of the determinant, into a single spin coefficient. -/
theorem spinCleanJacobiFlipFI {a b : GaussianInt} (hb : IsPrimitive b)
    {d r : ℕ} (he : d * r = qClean a b) :
    jacobiSym (a.re * b.re) d =
      jacobiSym (a.re * b.re) (qClean a b) * jacobiSym (a.re * b.re) r := by
  have hpos := (spinCleanPropsFI a b).1.pos
  rw [← he] at hpos
  have : NeZero d := ⟨left_ne_zero_of_mul hpos.ne'⟩
  have : NeZero r := ⟨right_ne_zero_of_mul hpos.ne'⟩
  have hs := spinCleanJacobiSqFI hb (show r ∣ qClean a b by rw [← he]; exact dvd_mul_left _ _)
  rw [← he, jacobiSym.mul_right, mul_assoc, ← sq, hs, mul_one]

lemma spinLargeRangeFI (D : ℕ) :
    D / (largeDThreshold D + 1) ≤ largeDThreshold D := by
  rcases D.eq_zero_or_pos with h | h
  · simp [h]
  have hl : 1 ≤ (⌈Real.sqrt (D : ℝ)⌉₊ : ℝ) := by
    exact_mod_cast Nat.one_le_ceil_iff.mpr (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr h))
  exact Nat.le_floor ((complementary_range_le D).trans
    (Real.rpow_le_rpow_of_exponent_le hl (by norm_num)))

lemma spinBadQuotientFI {a b : GaussianInt} {d : ℕ} (hd : d ∣ qClean a b) :
    (gCross a b).natAbs / d = spinBadFI a b * (qClean a b / d) := by
  rw [← Nat.mul_div_assoc _ hd, mul_comm, spinCleanFactorFI]

lemma spinBadSupportFI {x δ : ℝ} {D₀ D d : ℕ} {zz : GaussianInt × GaussianInt}
    (hz : zz ∈ superGoodOffPos x δ D₀ D) (hd : d ∈ upperDivisorsFI x D zz.1 zz.2) :
    1 ≤ spinBadFI zz.1 zz.2 ∧ spinBadFI zz.1 zz.2 ≤ 2 * P0Clean x ^ 4 ∧
    SpinSupportFI x D (spinBadFI zz.1 zz.2) zz.1 zz.2 ∧
    complementSpinSymbol x D (spinBadFI zz.1 zz.2) zz.1 zz.2 =
      jacobiSym (zz.1.re * zz.2.re) (qClean zz.1 zz.2) := by
  obtain ⟨hcut, _, hsq, _⟩ := Finset.mem_filter.mp hz
  obtain ⟨hbox, hΔ, _⟩ := Finset.mem_filter.mp hcut
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hbox
  have hp := (mem_gBoxAll_iff.mp ha).1
  have hq := (mem_gBoxAll_iff.mp hb).1
  have hc : gCross zz.1 zz.2 ≠ 0 :=
    abs_pos.mp (lt_of_le_of_lt (Int.natCast_nonneg _) hΔ)
  obtain ⟨hn, hm⟩ := upperDivisorsFI_nonzero hd hq
  obtain ⟨s⟩ := reducedSpinPair_nonempty hp hq hn hm
  have hg := s.g_le hz
  have hg' := s.gpos
  rw [s.hg] at hg hg'
  obtain ⟨ht, ht'⟩ := spinBadBoundFI hp hc hg' hg hsq
  have hnt := Nat.div_dvd_of_dvd (qClean_dvd_cross zz.1 zz.2)
  have he : (gCross zz.1 zz.2).natAbs / spinBadFI zz.1 zz.2 = qClean zz.1 zz.2 :=
    Nat.div_div_self (qClean_dvd_cross _ _) (Int.natAbs_ne_zero.mpr hc)
  have hs : SpinSupportFI x D (spinBadFI zz.1 zz.2) zz.1 zz.2 := by
    refine ⟨hp, hq, hnt, ?_, hg⟩
    rw [he]
    obtain ⟨hmem, ⟨hd1, hd2⟩, hd3⟩ := Finset.mem_filter.mp hd
    have hp' := (spinCleanPropsFI zz.1 zz.2).1.pos
    have hdq := Nat.le_of_dvd hp' (Nat.dvd_of_mem_divisors hmem)
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _, hp'.ne'⟩,
      ⟨hd1.trans_le hdq, hd2.trans_le hdq⟩, hd3.trans_le hdq⟩
  obtain ⟨_, _, hsym, _⟩ := hs.Extract
  rw [he] at hsym
  exact ⟨ht, ht', hs, hsym⟩

noncomputable def spinLargeMinFI (x : ℝ) :=
  2 * P0Clean x ^ 4 * max 1 ⌊(Real.log x) ^ 8500⌋₊

theorem spinLargeModulusFI {x δ : ℝ} {D₀ D d K : ℕ} {zz : GaussianInt × GaussianInt}
    (hz : zz ∈ superGoodOffPos x δ D₀ D) (hd : d ∈ upperDivisorsFI x D zz.1 zz.2)
    (hK : spinLargeMinFI x ≤ K) (hu : K < (gCross zz.1 zz.2).natAbs / d) :
    qClean zz.1 zz.2 / d ∈ midModuliFI x D := by
  obtain ⟨hcut, hτ, _⟩ := Finset.mem_filter.mp hz
  obtain ⟨hbox, hΔ, _⟩ := Finset.mem_filter.mp hcut
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hbox
  have hc : gCross zz.1 zz.2 ≠ 0 :=
    abs_pos.mp (lt_of_le_of_lt (Int.natCast_nonneg _) hΔ)
  obtain ⟨_, ht, _⟩ := spinBadSupportFI hz hd
  obtain ⟨hm, _, hd'⟩ := Finset.mem_filter.mp hd
  have hdq := Nat.dvd_of_mem_divisors hm
  have hr := Nat.div_dvd_of_dvd hdq
  have hrd := hr.trans (qClean_dvd_cross _ _)
  have hτ' := (Finset.card_le_card (Nat.divisors_subset_of_dvd (Int.natAbs_ne_zero.mpr hc)
    hrd)).trans hτ
  have hlo : max 1 ⌊(Real.log x) ^ 8500⌋₊ < qClean zz.1 zz.2 / d := by
    by_contra! hn
    rw [spinBadQuotientFI hdq] at hu
    exact hu.not_ge ((Nat.mul_le_mul ht hn).trans hK)
  have hi := (Nat.div_le_div_right (Nat.le_of_dvd (Int.natAbs_pos.mpr hc)
    (qClean_dvd_cross zz.1 zz.2))).trans ((Nat.div_le_div_right (gCross_natAbs_le ha hb)).trans
      (Nat.div_le_div_left hd' (Nat.succ_pos _)))
  obtain ⟨ho, hs, _⟩ := spinCleanPropsFI zz.1 zz.2
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(max_lt_iff.mp hlo).1,
    hi.trans (spinLargeRangeFI D)⟩, (max_lt_iff.mp hlo).2,
    Odd.of_dvd_nat ho hr, hs.squarefree_of_dvd hr, hτ'⟩


noncomputable def spinLargeRangeSetFI (D K : ℕ) :=
  (Finset.Icc 1 (D / (largeDThreshold D + 1))).filter (K < ·)

noncomputable def spinLargeCleanSetFI (x : ℝ) (D K : ℕ) (a b : GaussianInt) :=
  (midModuliFI x D).filter fun r =>
    r ∣ qClean a b ∧ K < spinBadFI a b * r ∧ qClean a b / r ∈ upperDivisorsFI x D a b

noncomputable def spinLargeWeightFI (x : ℝ) (a b : GaussianInt) (r : ℕ) : ℝ :=
  let d := qClean a b / r
  (∏ p ∈ oddPrimesLe (P0Clean x) \ d.primeFactors, localF2NonJac (P0Clean x) a b p) *
    jacWeight d

lemma spinLargeUpperSumFI {x δ : ℝ} {D₀ D K : ℕ} {zz : GaussianInt × GaussianInt}
    (hz : zz ∈ superGoodOffPos x δ D₀ D) :
    ∑ u ∈ spinLargeRangeSetFI D K, spinSummandFI x D u zz.1 zz.2 =
      ∑ d ∈ (upperDivisorsFI x D zz.1 zz.2).filter
        (fun d => K < (gCross zz.1 zz.2).natAbs / d), upperJacobiFI x zz.1 zz.2 d := by
  obtain ⟨hbox, hΔ, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hz).1
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hbox
  have hc : gCross zz.1 zz.2 ≠ 0 :=
    abs_pos.mp (lt_of_le_of_lt (Int.natCast_nonneg _) hΔ)
  have hs : ∀ d ∈ (upperDivisorsFI x D zz.1 zz.2).filter
      (fun d => K < (gCross zz.1 zz.2).natAbs / d),
      d ∣ (gCross zz.1 zz.2).natAbs ∧ largeDThreshold D < d := by
    intro d hd
    obtain ⟨hmem, _, hB⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hd).1
    exact ⟨(Nat.dvd_of_mem_divisors hmem).trans (qClean_dvd_cross _ _), hB⟩
  rw [complementary_sum_reindex (Int.natAbs_pos.mpr hc) (gCross_natAbs_le ha hb) _ hs]
  unfold spinLargeRangeSetFI
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hu' : spinSummandFI x D u zz.1 zz.2 = complementaryJacobiFI x D u zz.1 zz.2 :=
    (complementaryJacobiFI_eq_spin hz u).symm
  rw [hu']
  unfold complementaryJacobiFI
  dsimp only
  by_cases hu : u ∣ (gCross zz.1 zz.2).natAbs
  · simp only [Finset.mem_filter, Nat.div_div_self hu (Int.natAbs_ne_zero.mpr hc), hu, true_and]
    by_cases h : K < u <;> simp [h, upperJacobiFI]
  · simp [hu]

theorem spinLargeReindexFI {x δ : ℝ} {D₀ D K : ℕ} {zz : GaussianInt × GaussianInt}
    (hz : zz ∈ superGoodOffPos x δ D₀ D) (hK : spinLargeMinFI x ≤ K) :
    ∑ u ∈ spinLargeRangeSetFI D K, spinSummandFI x D u zz.1 zz.2 =
      (complementSpinSymbol x D (spinBadFI zz.1 zz.2) zz.1 zz.2 : ℝ) *
      ∑ r ∈ spinLargeCleanSetFI x D K zz.1 zz.2,
        spinLargeWeightFI x zz.1 zz.2 r * (jacobiSym (zz.1.re * zz.2.re) r : ℝ) := by
  have hp := (spinCleanPropsFI zz.1 zz.2).1.pos
  have hb := (mem_gBoxAll_iff.mp (Finset.mem_product.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).2).1
  rw [spinLargeUpperSumFI hz, Finset.mul_sum]
  apply Finset.sum_bij' (fun d _ => qClean zz.1 zz.2 / d)
    (fun r _ => qClean zz.1 zz.2 / r)
  · intro d hd
    obtain ⟨hm, hu⟩ := Finset.mem_filter.mp hd
    have hdq := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1
    refine Finset.mem_filter.mpr ⟨spinLargeModulusFI hz hm hK hu, Nat.div_dvd_of_dvd hdq,
      ?_, ?_⟩
    · rwa [← spinBadQuotientFI hdq]
    · rwa [Nat.div_div_self hdq hp.ne']
  · intro r hr
    obtain ⟨_, hrq, hu, hd⟩ := Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨hd, ?_⟩
    rwa [spinBadQuotientFI (Nat.div_dvd_of_dvd hrq), Nat.div_div_self hrq hp.ne']
  · intro d hd
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors
      (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1) hp.ne'
  · intro r hr
    exact Nat.div_div_self (Finset.mem_filter.mp hr).2.1 hp.ne'
  · intro d hd
    have hm := (Finset.mem_filter.mp hd).1
    have hdq := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1
    have he := (spinBadSupportFI hz hm).2.2.2
    have hf := spinCleanJacobiFlipFI hb (Nat.mul_div_cancel' hdq)
    unfold upperJacobiFI spinLargeWeightFI
    dsimp only
    rw [Nat.div_div_self hdq hp.ne', he, hf, Int.cast_mul]
    ring

theorem spinLargeSumFI (x δ : ℝ) (D₀ D K E : ℕ) (hK : spinLargeMinFI x ≤ K)
    (W : GaussianInt → GaussianInt → ℝ) :
    ∑ u ∈ spinLargeRangeSetFI D K, ∑ zz ∈ SpinLowPairsFI x δ D₀ D E,
        W zz.1 zz.2 * spinSummandFI x D u zz.1 zz.2 =
      ∑ zz ∈ SpinLowPairsFI x δ D₀ D E, W zz.1 zz.2 *
        ((complementSpinSymbol x D (spinBadFI zz.1 zz.2) zz.1 zz.2 : ℝ) *
          ∑ r ∈ spinLargeCleanSetFI x D K zz.1 zz.2,
            spinLargeWeightFI x zz.1 zz.2 r * (jacobiSym (zz.1.re * zz.2.re) r : ℝ)) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun zz hz => ?_
  rw [← Finset.mul_sum, spinLargeReindexFI (Finset.mem_filter.mp hz).1 hK]


set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma spinLarge_four_pow_le {x : ℝ} (h : 4 ≤ Real.log x) {k : ℕ}
    (hk : k ≤ twoAdicCutoffK x) : (4 : ℝ) ^ k ≤ ((Real.log x) ^ 1150) ^ 2 := by
  have hl : 0 < Real.log x := by linarith
  have hll := Real.log_nonneg (show 1 ≤ Real.log x by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkc : (k : ℝ) ≤ 24 * Real.log (Real.log x) / Real.log 2 + 1 :=
    (Nat.cast_le.mpr hk).trans (Nat.ceil_lt_add_one (by positivity)).le
  have hmul := mul_le_mul_of_nonneg_right hkc hl2.le
  have hcancel : (24 * Real.log (Real.log x) / Real.log 2 + 1) * Real.log 2 =
      24 * Real.log (Real.log x) + Real.log 2 := by field_simp
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, h4, Real.log_pow, Real.log_pow]
  have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ Real.log x)
  push_cast
  linarith only [hmul, hcancel, h2, hll]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma spinLarge_log_two_le {L : ℕ} {x : ℝ} (hL : 1 ≤ L)
    (hx : (L : ℝ) ≤ x) (h : 10 ≤ Real.log x) :
    ((Nat.log 2 L + 1 : ℕ) : ℝ) ≤ (Real.log x) ^ 1150 := by
  have he : (2 : ℝ) ^ Nat.log 2 L ≤ x := by
    refine le_trans ?_ hx
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : L ≠ 0)
  have ht := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at ht
  push_cast
  have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmul := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (Nat.log 2 L))
  refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ Real.log x) (by decide : 2 ≤ 1150))
  nlinarith only [ht, hmul, h]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma spinLarge_log_cutoff_le {H : ℝ} {N n : ℕ} (hH : 10 ≤ H)
    (hll : 1000 * Real.log H ≤ H) (hN : 1 ≤ N) (hN' : (N : ℝ) ≤ H ^ n)
    (hn : n ≤ 800) :
    0 ≤ Real.log N + 1 ∧ Real.log N + 1 ≤ H := by
  have hp : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hq := Real.log_nonneg hp
  have ht := Real.log_le_log (by positivity) hN'
  rw [Real.log_pow] at ht
  have h8 := mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (n : ℝ) ≤ 800)
    (Real.log_nonneg (by linarith : 1 ≤ H))
  constructor <;> linarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma spinLarge_eventual_logs (n : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop, c * (Real.log x) ^ n ≤ x ^ a := by
  have hlim := isLittleO_log_rpow_rpow_atTop (n : ℝ) ha
  rw [Asymptotics.isLittleO_iff] at hlim
  filter_upwards [hlim (show (0 : ℝ) < 1 / c by positivity),
    Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hl := Real.log_nonneg hx1
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hx
  calc
    _ ≤ c * (1 / c * x ^ a) := mul_le_mul_of_nonneg_left hx hc.le
    _ = _ := by field_simp

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma spinLarge_L_bounds {D₀ D₁ : ℕ} (h0 : 2 ≤ D₀) (h01 : D₀ ≤ D₁) (h12 : D₁ ≤ 2 * D₀) :
    let L := ⌈Real.sqrt (D₁ : ℝ)⌉₊
    1 ≤ L ∧ L ≤ D₁ ∧ D₁ ≤ L ^ 2 ∧ (L : ℝ) ^ 2 ≤ 8 * (D₀ : ℝ) := by
  intro L
  have hd : 1 ≤ (D₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ D₁)
  have hs : 1 ≤ Real.sqrt (D₁ : ℝ) := Real.one_le_sqrt.mpr hd
  have hl : Real.sqrt (D₁ : ℝ) ≤ L := Nat.le_ceil _
  have hu : (L : ℝ) ≤ Real.sqrt (D₁ : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hs' := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) D₁)
  have h12' : (D₁ : ℝ) ≤ 2 * D₀ := by exact_mod_cast h12
  refine ⟨by exact_mod_cast hs.trans hl, Nat.ceil_le.mpr ?_, ?_, ?_⟩
  · nlinarith
  · have h : (D₁ : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
    exact_mod_cast h
  · nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) L)
      (by linarith : (L : ℝ) ≤ 2 * Real.sqrt (D₁ : ℝ)) 2]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma spinLarge_growth {x : ℝ} {D₀ D₁ : ℕ}
    (hx : 1 ≤ x) (hx' : 2 ≤ x ^ ((1 : ℝ) / 20))
    (hH : (Real.log x) ^ 579600 ≤ x ^ ((1 : ℝ) / 10000))
    (hd : ⌊x ^ ((1 : ℝ) / 4)⌋₊ ≤ D₀) (h01 : D₀ ≤ D₁) :
    ((Real.log x) ^ 1150) ^ 504 ≤
      (⌈Real.sqrt (D₁ : ℝ)⌉₊ : ℝ) ^ ((1 : ℝ) / 1000) := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ ((1 : ℝ) / 5) + 1 ≤ x ^ ((1 : ℝ) / 4) := by
    have h1 := Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 5)
    calc
      _ ≤ x ^ ((1 : ℝ) / 5) * x ^ ((1 : ℝ) / 20) := by nlinarith only [h1,hx']
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  have h5 : x ^ ((1 : ℝ) / 5) ≤ (D₁ : ℝ) := by
    have hle : (⌊x ^ ((1 : ℝ) / 4)⌋₊ : ℝ) ≤ D₁ := by exact_mod_cast hd.trans h01
    linarith only [hpow, hle, Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 4))]
  have hs : x ^ ((1 : ℝ) / 10) ≤ (⌈Real.sqrt (D₁ : ℝ)⌉₊ : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [Real.le_sqrt (by positivity) (by positivity)]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le,
      show ((1 : ℝ) / 10) * ((2 : ℕ) : ℝ) = 1 / 5 by norm_num]
    exact h5
  have hr := Real.rpow_le_rpow (by positivity) hs (by norm_num : (0 : ℝ) ≤ 1 / 1000)
  rw [← Real.rpow_mul hx0.le, show (1 : ℝ) / 10 * (1 / 1000) = 1 / 10000 by norm_num] at hr
  rw [← pow_mul]
  exact hH.trans hr

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
/-- A stronger saving on the clean moduli arising from large complements.
The bounded weights and modulus subset can be chosen independently for each x. -/
theorem spinLargeFejerSavingFI :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
    ∀ {D₀ D₁ k r M R K P : ℕ} {S A : Finset ℕ} {δ ε : ℝ},
      ⌊x ^ ((1 : ℝ) / 4)⌋₊ ≤ D₀ → 2 ≤ D₀ → D₀ ≤ D₁ → D₁ ≤ 2 * D₀ →
      (D₁ : ℝ) ≤ x → k ≤ twoAdicCutoffK x →
      1 ≤ M → 1 ≤ R → (M : ℝ) ≤ (Real.log x) ^ 800 → (R : ℝ) ≤ (Real.log x) ^ 400 →
      1 ≤ r → (r : ℝ) ≤ (Real.log x) ^ 6900 → (P : ℝ) ≤ (Real.log x) ^ 100 →
      (K : ℝ) ≤ (Real.log x) ^ 600 → (∀ p ∈ S, Odd p) →
      (∀ d ∈ A, ⌊(Real.log x) ^ 195500⌋₊ < d ∧ d ≤ largeDThreshold D₁ ∧
        Odd d ∧ Squarefree d ∧ d.divisors.card ≤ ⌊(Real.log x) ^ 40⌋₊) →
      0 < δ → δ ≤ 1 / 16 → 1 / δ ≤ (Real.log x) ^ 1150 → 0 < ε → ε ≤ δ / 4 →
      ∀ (w : ℕ → ℂ), (∀ d ∈ A, ‖w d‖ ≤ 1) →
      ∀ (β α : GaussianInt → ℂ), (∀ z, ‖β z‖ ≤ 1) → (∀ z, ‖α z‖ ≤ 1) →
      ‖localFormFI D₀ D₁ k r (prodTruncRatio S ∅ M R)
        (fun z y => (polarFejerKernel δ ε K z y : ℂ) * jacobiCleanSliceFI A w P z y) β α‖ ≤
      (D₁ : ℝ) * Real.sqrt (D₁ : ℝ) / (Real.log x) ^ 10349 := by
  obtain ⟨C, hC, L₀, hbound⟩ := mid_fejer_full_budget_fi
  have ht := Real.tendsto_log_atTop
  have hg := spinLarge_eventual_logs 579600 (by norm_num : (0 : ℝ) < 1 / 10000)
    (by norm_num : (0 : ℝ) < 1)
  have hg' := spinLarge_eventual_logs 0 (by norm_num : (0 : ℝ) < 1 / 20)
    (by norm_num : (0 : ℝ) < 2)
  have hj := ht.eventually (spinLarge_eventual_logs 1 (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1000))
  have hlarge := ht.eventually (Filter.eventually_ge_atTop (max 1000000 (max C (L₀ : ℝ))))
  obtain ⟨X, hx⟩ := Filter.eventually_atTop.mp ((hg.and hg').and (hj.and hlarge))
  refine ⟨max 16 X, le_max_left _ _, ?_⟩
  intro x hx' D₀ D₁ k r M R K P S A δ ε hd h0 h01 h12 h1x hk hM hR hM' hR' hr hr'
    hP hK hS hA hd0 hd16 hd' he he' w hw β α hβ hα
  obtain ⟨h16, hX⟩ := max_le_iff.mp hx'
  obtain ⟨⟨hpow, hpow'⟩, hll, hlarge'⟩ := hx x hX
  simp only [one_mul, pow_zero, mul_one] at hpow hpow'
  simp only [pow_one, Real.rpow_one] at hll
  obtain ⟨hH, hc, hl⟩ := (max_le_iff.mp hlarge').imp_right max_le_iff.mp
  let H := Real.log x
  let B := H ^ 1150
  let L := ⌈Real.sqrt (D₁ : ℝ)⌉₊
  have hh : 1 ≤ H := by unfold H; linarith
  have hh0 : 0 < H := by linarith
  have hhb : H ≤ B := le_self_pow₀ hh (by decide)
  have hb : 1 ≤ B := hh.trans hhb
  have hY : B ^ 504 ≤ (L : ℝ) ^ ((1 : ℝ) / 1000) :=
    spinLarge_growth (by linarith) hpow' hpow hd h01
  have hbY : B ≤ (L : ℝ) ^ ((1 : ℝ) / 1000) :=
    (le_self_pow₀ hb (by decide : 504 ≠ 0)).trans hY
  obtain ⟨hl1, hld, hdL, hsc⟩ := spinLarge_L_bounds h0 h01 h12
  have hl1' : (1 : ℝ) ≤ L := by exact_mod_cast hl1
  have hL : L₀ ≤ L := by
    have ht' := hl.trans (hhb.trans hbY)
    exact_mod_cast ht'.trans (Real.rpow_le_self_of_one_le hl1' (by norm_num))
  have hlog := spinLarge_log_two_le hl1 ((Nat.cast_le.mpr hld).trans h1x)
    (by linarith : 10 ≤ Real.log x)
  let T := ⌊H ^ 40⌋₊
  have hT : 1 ≤ T := Nat.le_floor (by rw [Nat.cast_one]; exact one_le_pow₀ hh)
  have ht' : (T : ℝ) ≤ B := (Nat.floor_le (by positivity : 0 ≤ H ^ 40)).trans
    (pow_le_pow_right₀ hh (by decide))
  have hab : ∀ d ∈ A, B ^ 170 ≤ (d : ℝ) ∧
        (d : ℝ) ≤ (L : ℝ) ^ (101 / 100 : ℝ) ∧ Odd d ∧ Squarefree d ∧ d.divisors.card ≤ T := by
    intro d hdm
    obtain ⟨hlo, hhi, hrest⟩ := hA d hdm
    refine ⟨?_, (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by positivity)), hrest⟩
    unfold B H
    rw [← pow_mul]
    have hhh : ((⌊(Real.log x) ^ 195500⌋₊ + 1 : ℕ) : ℝ) ≤ (d : ℝ) :=
      Nat.cast_le.mpr hlo
    rw [Nat.cast_add, Nat.cast_one] at hhh
    exact (Nat.lt_floor_add_one ((Real.log x) ^ 195500)).le.trans hhh
  have hmlog : (Real.log M + 1) ^ 8 ≤ B := by
    have ht'' := spinLarge_log_cutoff_le (by linarith : 10 ≤ Real.log x) hll hM hM' le_rfl
    exact (pow_le_pow_left₀ ht''.1 ht''.2 8).trans (pow_le_pow_right₀ hh (by decide))
  have hrlog : (Real.log R + 1) ^ 128 ≤ B ^ 3 := by
    have ht'' := spinLarge_log_cutoff_le (by linarith : 10 ≤ Real.log x) hll hR hR' (by decide)
    unfold B
    rw [← pow_mul]
    exact (pow_le_pow_left₀ ht''.1 ht''.2 128).trans (pow_le_pow_right₀ hh (by decide))
  have hmB : (M : ℝ) ≤ B ^ 16 := by
    unfold B; rw [← pow_mul]; exact hM'.trans (pow_le_pow_right₀ hh (by decide))
  have hrB : (R : ℝ) ≤ B ^ 8 := by
    unfold B; rw [← pow_mul]; exact hR'.trans (pow_le_pow_right₀ hh (by decide))
  have hrB' : (r : ℝ) ≤ B ^ 6 := by unfold B; rw [← pow_mul]; exact hr'
  have hpB : (P : ℝ) ≤ B ^ 2 := by
    unfold B; rw [← pow_mul]; exact hP.trans (pow_le_pow_right₀ hh (by decide))
  have hkB : (K : ℝ) ≤ B ^ 12 := by
    unfold B; rw [← pow_mul]; exact hK.trans (pow_le_pow_right₀ hh (by decide))
  have hhB : 1000000 ≤ B := hH.trans hhb
  have hs := hbound hhB hY (hc.trans (hhb.trans hbY)) hL hT ht' hlog h0 h01 h12 hdL hsc
    hM hR hmB hrB hmlog hrlog hr hrB' hpB hkB (spinLarge_four_pow_le (by linarith) hk)
    hS hab hd0 hd16 hd' he he' w hw β α hβ hα
  refine hs.trans ?_
  have hroot := Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ D₁ by exact_mod_cast (by omega : 1 ≤ D₁))
  have hL2 : (L : ℝ) ≤ 2 * Real.sqrt (D₁ : ℝ) := by
    have hlt : (L : ℝ) < Real.sqrt (D₁ : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  calc
    _ ≤ 2 * (2 * Real.sqrt (D₁ : ℝ)) ^ 3 / B ^ 9 := by gcongr
    _ = 16 * (D₁ : ℝ) * Real.sqrt (D₁ : ℝ) / B ^ 9 := by
      rw [mul_pow, pow_succ (Real.sqrt _), Real.sq_sqrt (by positivity)]
      ring
    _ ≤ H * (D₁ : ℝ) * Real.sqrt (D₁ : ℝ) / B ^ 9 := by
      have h16' : 16 ≤ H := by unfold H; linarith
      gcongr
    _ = _ := by
      change _ = (D₁ : ℝ) * Real.sqrt (D₁ : ℝ) / H ^ 10349
      unfold B
      rw [← pow_mul, show 1150 * 9 = 10349 + 1 by decide, pow_succ]
      field_simp


noncomputable def spinLargeKFI (x : ℝ) := ⌊(Real.log x) ^ 200000⌋₊

noncomputable def spinLargeHeightFI (x : ℝ) (D : ℕ) :=
  max (max 1 ⌊(Real.log x) ^ 8500⌋₊) (largeDThreshold D) + 1

noncomputable def spinLargeBandFI (x : ℝ) (D K t B : ℕ) :=
  (midModuliFI x D).filter fun r => K < t * r ∧ r ≤ B

lemma spinLargeCleanSetEqFI (x : ℝ) (D K : ℕ) (a b : GaussianInt) :
    spinLargeCleanSetFI x D K a b =
      (spinLargeBandFI x D K (spinBadFI a b) (qClean a b / spinLargeHeightFI x D)).filter
        (fun r => r ∈ (qClean a b).divisors) := by
  have hQ := (spinCleanPropsFI a b).1.pos.ne'
  ext r
  simp only [spinLargeCleanSetFI, spinLargeBandFI, Finset.mem_filter, Nat.mem_divisors,
    upperDivisorsFI]
  by_cases hd : r ∣ qClean a b
  · have hr : 0 < r := Nat.pos_of_dvd_of_pos hd (spinCleanPropsFI a b).1.pos
    have hH : 0 < spinLargeHeightFI x D := Nat.succ_pos _
    have hh : r ≤ qClean a b / spinLargeHeightFI x D ↔
        (1 < qClean a b / r ∧ ⌊(Real.log x) ^ 8500⌋₊ < qClean a b / r) ∧
        largeDThreshold D < qClean a b / r := by
      rw [Nat.le_div_iff_mul_le hH, mul_comm, ← Nat.le_div_iff_mul_le hr]
      simp only [spinLargeHeightFI, Nat.succ_le_iff, max_lt_iff]
    simp [hd, Nat.div_dvd_of_dvd hd, hh, hQ]
  · simp [hd]

noncomputable def spinLargeCharFI (x : ℝ) (D K t B : ℕ) :=
  jacobiCleanSliceFI (spinLargeBandFI x D K t B)
    (fun r => (jacWeightBig (P0Clean x) r : ℂ)) (P0Clean x)

theorem spinLargeCharEqFI {x δ : ℝ} {D₀ D : ℕ} {zz : GaussianInt × GaussianInt}
    (hz : zz ∈ superGoodOffPos x δ D₀ D) (K : ℕ) :
    spinLargeCharFI x D K (spinBadFI zz.1 zz.2) (qClean zz.1 zz.2 / spinLargeHeightFI x D)
        zz.1 zz.2 =
    ((∑ r ∈ spinLargeCleanSetFI x D K zz.1 zz.2,
      jacWeightBig (P0Clean x) r * (jacobiSym (zz.1.re * zz.2.re) r : ℝ) : ℝ) : ℂ) := by
  obtain ⟨hf, _, hs, _⟩ := Finset.mem_filter.mp hz
  have hc : gCross zz.1 zz.2 ≠ 0 := abs_pos.mp
    (lt_of_le_of_lt (Int.natCast_nonneg _) (Finset.mem_filter.mp hf).2.1)
  unfold spinLargeCharFI
  rw [spinLargeCleanSetEqFI, jacobiCleanSliceFI_eq _ hc hs]
  · push_cast
    rfl
  · intro r hr
    obtain ⟨hi, _, ho, hq, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hr).1
    exact ⟨(by decide : 1 ≤ 2).trans (Finset.mem_Icc.mp hi).1, ho, hq⟩

lemma spinLargePowerFI {x : ℝ} (hx : 2 ≤ Real.log x) :
    ((2 * P0Clean x ^ 4 : ℕ) : ℝ) ≤ (Real.log x) ^ 401 := by
  have h : 1 ≤ Real.log x := by linarith
  have hp : (P0Clean x : ℝ) ≤ (Real.log x) ^ 100 := by
    unfold P0Clean
    rw [← pow_mul]
    exact Nat.floor_le (by positivity)
  push_cast
  refine (mul_le_mul hx (pow_le_pow_left₀ (by positivity) hp 4) (by positivity)
    (by linarith)).trans ?_
  rw [← pow_mul, ← pow_succ']

lemma spinLargeMinLeFI {x : ℝ} (hx : 2 ≤ Real.log x) :
    spinLargeMinFI x ≤ spinLargeKFI x := by
  have hl : 1 ≤ Real.log x := by linarith
  have hm : ((max 1 ⌊(Real.log x) ^ 8500⌋₊ : ℕ) : ℝ) ≤ (Real.log x) ^ 8500 := by
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (one_le_pow₀ hl) (Nat.floor_le (by positivity))
  apply Nat.le_floor
  unfold spinLargeMinFI
  rw [Nat.cast_mul]
  refine (mul_le_mul (spinLargePowerFI hx) hm (by positivity) (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hl (by decide)

lemma spinLargeBandRangeFI {x : ℝ} {D t K B r : ℕ}
    (hx : 2 ≤ Real.log x) (ht : t ≤ 2 * P0Clean x ^ 4) (hK : spinLargeKFI x ≤ K)
    (hr : r ∈ spinLargeBandFI x D K t B) :
    ⌊(Real.log x) ^ 195500⌋₊ < r ∧ r ≤ largeDThreshold D ∧
      Odd r ∧ Squarefree r ∧ r.divisors.card ≤ ⌊(Real.log x) ^ 40⌋₊ := by
  obtain ⟨hm, hu, _⟩ := Finset.mem_filter.mp hr
  obtain ⟨hi, _, hrest⟩ := Finset.mem_filter.mp hm
  refine ⟨?_, (Finset.mem_Icc.mp hi).2, hrest⟩
  by_contra! hn
  apply hu.not_ge
  refine le_trans ?_ hK
  apply Nat.le_floor
  rw [Nat.cast_mul]
  have hl : 1 ≤ Real.log x := by linarith
  refine (mul_le_mul ((Nat.cast_le.mpr ht).trans (spinLargePowerFI hx))
    ((Nat.cast_le.mpr hn).trans (Nat.floor_le (by positivity))) (by positivity)
      (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hl (by decide)


/-- A condition on one coordinate and the small factor alone. -/
def spinLargeBadShapeFI (a : GaussianInt) (t : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ t → Odd p → p ^ 2 ∣ t ∨ p ∣ a.re.natAbs

lemma spinCleanCoprimeBadFI {a b : GaussianInt} (hc : gCross a b ≠ 0) :
    (qClean a b).Coprime (spinBadFI a b) := by
  obtain ⟨ho, hs, _⟩ := spinCleanPropsFI a b
  have he := (mem_divisors_qClean_iff ho.pos ho hs hc).mp
    (Nat.mem_divisors.mpr ⟨dvd_refl _, ho.pos.ne'⟩)
  refine Nat.coprime_of_dvd fun p hp hq ht => ?_
  have hpf := Nat.mem_primeFactors.mpr ⟨hp, hq, ho.pos.ne'⟩
  apply (he p hpf).2.1
  rw [Int.natCast_dvd, ← spinCleanFactorFI, sq]
  exact Nat.mul_dvd_mul hq ht

lemma spinLargeBadShapeOfEqFI {a b : GaussianInt} (hc : gCross a b ≠ 0) :
    spinLargeBadShapeFI a (spinBadFI a b) := by
  intro p hp ht ho
  have hcop := (spinCleanCoprimeBadFI hc).symm.coprime_dvd_left ht
  by_contra! hn
  apply hp.coprime_iff_not_dvd.mp hcop
  apply Nat.dvd_of_mem_divisors
  apply (mem_divisors_qClean_iff hp.pos ho hp.squarefree hc).mpr
  intro q hq
  have hqp := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) hp).mp
    (Nat.dvd_of_mem_primeFactors hq)
  subst q
  simp only [Int.natCast_dvd, ← spinCleanFactorFI]
  exact ⟨dvd_mul_of_dvd_right ht _, fun h => hn.1 ((hcop.pow_left 2).dvd_of_dvd_mul_left h), hn.2⟩

lemma spinLargeCleanQuotientFI {a b : GaussianInt} (hc : gCross a b ≠ 0)
    {t m : ℕ} (he : t * m = (gCross a b).natAbs) (ht : spinLargeBadShapeFI a t)
    (hm : m.Coprime (2 * t)) (ha : m.Coprime a.re.natAbs) (hs : Squarefree m) :
    m = qClean a b := by
  obtain ⟨hmo, hmt⟩ := Nat.coprime_mul_iff_right.mp hm
  have ho := Nat.coprime_two_right.mp hmo
  obtain ⟨hqo, hqs, hqa⟩ := spinCleanPropsFI a b
  have hqc := (mem_divisors_qClean_iff hqo.pos hqo hqs hc).mp
    (Nat.mem_divisors.mpr ⟨dvd_refl _, hqo.pos.ne'⟩)
  have hqt : (qClean a b).Coprime t := by
    refine Nat.coprime_of_dvd fun p hp hpq hpt => ?_
    have hp' := Odd.of_dvd_nat hqo hpq
    rcases ht p hp hpt hp' with hp2 | hpa
    · apply (hqc p (Nat.mem_primeFactors.mpr ⟨hp, hpq, hqo.pos.ne'⟩)).2.1
      exact Int.natCast_dvd.mpr (he ▸ dvd_mul_of_dvd_left hp2 _)
    · exact hp.coprime_iff_not_dvd.mp (hqa.coprime_dvd_left hpq) hpa
  refine Nat.dvd_antisymm ?_ (hqt.dvd_of_dvd_mul_left (he.symm ▸ qClean_dvd_cross a b))
  apply Nat.dvd_of_mem_divisors
  apply (mem_divisors_qClean_iff ho.pos ho hs hc).mpr
  intro p hp
  obtain ⟨hp', hpm, _⟩ := Nat.mem_primeFactors.mp hp
  simp only [Int.natCast_dvd, ← he]
  refine ⟨dvd_mul_of_dvd_right hpm _, ?_, hp'.coprime_iff_not_dvd.mp (ha.coprime_dvd_left hpm)⟩
  intro hd
  have hd' := ((hmt.coprime_dvd_left hpm).pow_left 2).dvd_of_dvd_mul_left hd
  rw [sq] at hd'
  exact hp'.ne_one (Nat.isUnit_iff.mp (hs p hd'))

theorem spinLargeBadIffFI {a b : GaussianInt} (hc : gCross a b ≠ 0)
    {t : ℕ} (ht : 0 < t) :
    spinBadFI a b = t ↔
      spinLargeBadShapeFI a t ∧ t ∣ (gCross a b).natAbs ∧
        ((gCross a b).natAbs / t).Coprime (2 * t) ∧
        ((gCross a b).natAbs / t).Coprime a.re.natAbs ∧
        Squarefree ((gCross a b).natAbs / t) := by
  constructor
  · rintro rfl
    refine ⟨spinLargeBadShapeOfEqFI hc, Nat.div_dvd_of_dvd (qClean_dvd_cross _ _), ?_⟩
    rw [show (gCross a b).natAbs / spinBadFI a b = qClean a b from
      Nat.div_div_self (qClean_dvd_cross _ _) (Int.natAbs_ne_zero.mpr hc)]
    obtain ⟨ho, hs, ha⟩ := spinCleanPropsFI a b
    exact ⟨(Nat.coprime_two_right.mpr ho).mul_right (spinCleanCoprimeBadFI hc), ha, hs⟩
  · rintro ⟨hb, hd, hm, ha, hs⟩
    have hq := spinLargeCleanQuotientFI hc (Nat.mul_div_cancel' hd) hb hm ha hs
    unfold spinBadFI
    rw [← hq, Nat.div_div_self hd (Int.natAbs_ne_zero.mpr hc)]


noncomputable def spinLargeCutFI (x : ℝ) := ⌊(Real.log x) ^ 1400⌋₊

def spinLargeIndicesFI (t P : ℕ) :=
  (2 * t).divisors ×ˢ Finset.Icc 1 P ×ˢ Finset.Icc 1 P

def spinLargeModFI (t : ℕ) (i : ℕ × ℕ × ℕ) := t * Nat.lcm i.1 (Nat.lcm i.2.1 (i.2.2 ^ 2))

noncomputable def spinLargeMobWeightFI (t : ℕ) (i : ℕ × ℕ × ℕ) (a : GaussianInt) : ℝ :=
  if spinLargeBadShapeFI a t ∧ i.2.1 ∣ a.re.natAbs then
    (ArithmeticFunction.moebius i.1 : ℝ) * (ArithmeticFunction.moebius i.2.1 : ℝ) *
      (ArithmeticFunction.moebius i.2.2 : ℝ)
  else 0

noncomputable def spinLargeMobFI (t P : ℕ) (a b : GaussianInt) : ℝ :=
  ∑ i ∈ spinLargeIndicesFI t P,
    if (spinLargeModFI t i : ℤ) ∣ gCross a b then spinLargeMobWeightFI t i a else 0

lemma spinLargeMobWeightBoundFI (t : ℕ) (i : ℕ × ℕ × ℕ) (a : GaussianInt) :
    |spinLargeMobWeightFI t i a| ≤ 1 := by
  unfold spinLargeMobWeightFI
  split
  · simp only [abs_mul]
    have hm (u v : ℝ) (hu : u ≤ 1) (hv : v ≤ 1) (hp : 0 ≤ v) : u * v ≤ 1 :=
      (mul_le_mul hu hv hp zero_le_one).trans (by norm_num)
    exact hm _ _ (hm _ _ (abs_moebius_le_one _) (abs_moebius_le_one _) (abs_nonneg _))
      (abs_moebius_le_one _) (abs_nonneg _)
  · norm_num

lemma spinLargeMobProdFI {a b : GaussianInt} {t : ℕ} (P : ℕ)
    (hd : t ∣ (gCross a b).natAbs) (hshape : spinLargeBadShapeFI a t) :
    let m := (gCross a b).natAbs / t
    spinLargeMobFI t P a b =
      (∑ j ∈ (2 * t).divisors.filter (fun j => j ∣ m), (ArithmeticFunction.moebius j : ℝ)) *
      (∑ q ∈ (Finset.Icc 1 P).filter (fun q => q ∣ m ∧ q ∣ a.re.natAbs),
        (ArithmeticFunction.moebius q : ℝ)) *
      (∑ s ∈ (Finset.Icc 1 P).filter (fun s => s ^ 2 ∣ m), (ArithmeticFunction.moebius s : ℝ)) := by
  intro m
  unfold spinLargeMobFI spinLargeIndicesFI
  rw [Finset.sum_product, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  rw [Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [spinLargeModFI, Int.natCast_dvd, ← Nat.dvd_div_iff_mul_dvd hd, Nat.lcm_dvd_iff,
    spinLargeMobWeightFI, hshape, true_and, m]
  by_cases hj : j ∣ (gCross a b).natAbs / t
  · by_cases hq : q ∣ (gCross a b).natAbs / t
    · by_cases hs : s ^ 2 ∣ (gCross a b).natAbs / t
      · simp [hj, hq, hs, ite_mul]
      · simp [hs]
    · simp [hq]
  · simp [hj]

lemma spinLargeMobZeroFI {a b : GaussianInt} {t : ℕ} (P : ℕ)
    (h : ¬ (spinLargeBadShapeFI a t ∧ t ∣ (gCross a b).natAbs)) :
    spinLargeMobFI t P a b = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  split
  · rename_i hi
    have hd : t ∣ (gCross a b).natAbs :=
      (dvd_mul_right _ _).trans (Int.natCast_dvd.mp hi)
    simp [spinLargeMobWeightFI, show ¬ spinLargeBadShapeFI a t from fun hs => h ⟨hs, hd⟩]
  · rfl

lemma spinLargeMobExactFI {a b : GaussianInt} {t P : ℕ} (ha : IsPrimitive a)
    (hc : gCross a b ≠ 0) (ht : 0 < t)
    (hsq : ∀ s : ℕ, P < s → ¬ ((s ^ 2 : ℕ) : ℤ) ∣ gCross a b)
    (hre : ∀ q : ℕ, P < q → ¬ ((q : ℤ) ∣ a.re ∧ (q : ℤ) ∣ b.re)) :
    spinLargeMobFI t P a b = if spinBadFI a b = t then 1 else 0 := by
  simp only [spinLargeBadIffFI hc ht]
  by_cases h : spinLargeBadShapeFI a t ∧ t ∣ (gCross a b).natAbs
  · obtain ⟨hshape, hd⟩ := h
    let m := (gCross a b).natAbs / t
    have hpos : 0 < m := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hc) hd) ht
    have hmd : m ∣ (gCross a b).natAbs := Nat.div_dvd_of_dvd hd
    have h1 : (2 * t).divisors.filter (fun j => j ∣ m) = (Nat.gcd m (2 * t)).divisors := by
      have hn : 2 * t ≠ 0 := by positivity
      ext j
      rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors, and_iff_left hn,
        and_iff_left (Nat.gcd_pos_of_pos_left (2 * t) hpos).ne', Nat.dvd_gcd_iff, and_comm]
    have h2 : (Finset.Icc 1 P).filter (fun q => q ∣ m ∧ q ∣ a.re.natAbs) =
        (Nat.gcd m a.re.natAbs).divisors := by
      ext q
      rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors,
        and_iff_left (Nat.gcd_pos_of_pos_left _ hpos).ne', Nat.dvd_gcd_iff]
      refine ⟨fun h => h.2, fun hv => ⟨⟨Nat.pos_of_dvd_of_pos hv.1 hpos, ?_⟩, hv⟩⟩
      apply le_of_not_gt
      intro hgt
      have hg := spinCrossReDvdFI ha (hv.1.trans hmd) hv.2
      exact hre q hgt ⟨Int.natCast_dvd.mpr hv.2,
        Int.natCast_dvd.mpr (hg.trans (Nat.gcd_dvd_right _ _))⟩
    have h3 : (Finset.Icc 1 P).filter (fun s => s ^ 2 ∣ m) =
        (Finset.Icc 1 m).filter (fun s => s ^ 2 ∣ m) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun h => ⟨⟨h.1.1, (Nat.le_self_pow (by decide : 2 ≠ 0) s).trans
        (Nat.le_of_dvd hpos h.2)⟩, h.2⟩, fun h => ⟨⟨h.1.1, ?_⟩, h.2⟩⟩
      exact le_of_not_gt fun hgt => hsq s hgt (Int.natCast_dvd.mpr (h.2.trans hmd))
    rw [spinLargeMobProdFI P hd hshape]
    rw [h1, h2, h3, sum_moebius_divisors_real, sum_moebius_divisors_real,
      sum_moebius_sq_divisors_eq_ite_seam hpos]
    simp only [Nat.coprime_iff_gcd_eq_one, hshape, hd, true_and, m]
    split_ifs <;> norm_num <;> tauto
  · rw [spinLargeMobZeroFI P h, ite_eq_right fun he => h ⟨he.1, he.2.1⟩]


private lemma spinLargeLcmBoundFI {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Nat.lcm m n ≤ m * n :=
  Nat.le_of_dvd (Nat.mul_pos hm hn) (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))

lemma spinLargeModRangeFI {x : ℝ} {t : ℕ} {i : ℕ × ℕ × ℕ} (hx : 2 ≤ Real.log x)
    (ht : 1 ≤ t) (ht' : t ≤ 2 * P0Clean x ^ 4)
    (hi : i ∈ spinLargeIndicesFI t (spinLargeCutFI x)) :
    1 ≤ spinLargeModFI t i ∧ (spinLargeModFI t i : ℝ) ≤ (Real.log x) ^ 6900 := by
  obtain ⟨hj, hqs⟩ := Finset.mem_product.mp hi
  obtain ⟨hq, hs⟩ := Finset.mem_product.mp hqs
  obtain ⟨hq1,hq2⟩ := Finset.mem_Icc.mp hq
  obtain ⟨hs1,hs2⟩ := Finset.mem_Icc.mp hs
  have hj1 := Nat.pos_of_mem_divisors hj
  have hj2 := Nat.le_of_dvd (show 0 < 2 * t by omega) (Nat.dvd_of_mem_divisors hj)
  have hu := Nat.lcm_pos hq1 (pow_pos hs1 2)
  refine ⟨Nat.mul_pos ht (Nat.lcm_pos hj1 hu), ?_⟩
  have hle : spinLargeModFI t i ≤ t * (2 * t * (spinLargeCutFI x * spinLargeCutFI x ^ 2)) :=
    Nat.mul_le_mul_left _ ((spinLargeLcmBoundFI hj1 hu).trans
      (Nat.mul_le_mul hj2 ((spinLargeLcmBoundFI hq1 (pow_pos hs1 2)).trans
        (Nat.mul_le_mul hq2 (Nat.pow_le_pow_left hs2 2)))))
  have htR := (Nat.cast_le.mpr ht').trans (spinLargePowerFI hx)
  have hP : (spinLargeCutFI x : ℝ) ≤ Real.log x ^ 1400 := Nat.floor_le (by positivity)
  refine (Nat.cast_le.mpr hle).trans ?_
  push_cast
  calc
    _ ≤ (Real.log x) ^ 401 * (Real.log x * Real.log x ^ 401 *
        (Real.log x ^ 1400 * (Real.log x ^ 1400) ^ 2)) := by gcongr
    _ ≤ _ := by
      have hh : 1 ≤ Real.log x := by linarith
      rw [← pow_mul, ← pow_add, ← pow_succ', ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ hh (by decide)

lemma spinLargeIndicesCardFI {x : ℝ} {t : ℕ} (hx : 2 ≤ Real.log x)
    (ht' : t ≤ 2 * P0Clean x ^ 4) :
    ((spinLargeIndicesFI t (spinLargeCutFI x)).card : ℝ) ≤ (Real.log x) ^ 3202 := by
  have hsub : (2 * t).divisors ⊆ Finset.Icc 1 (2 * t) := by
    intro j hj
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hj,
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hj).2) (Nat.dvd_of_mem_divisors hj)⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  have htR := (Nat.cast_le.mpr ht').trans (spinLargePowerFI hx)
  have hP : (spinLargeCutFI x : ℝ) ≤ Real.log x ^ 1400 := Nat.floor_le (by positivity)
  unfold spinLargeIndicesFI
  rw [Finset.card_product, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
  refine (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hcard)).trans ?_
  push_cast
  calc
    _ ≤ Real.log x * Real.log x ^ 401 * (Real.log x ^ 1400 * Real.log x ^ 1400) := by gcongr
    _ = _ := by rw [← pow_succ', ← pow_add, ← pow_add]

lemma spinLargeClassesCardFI {x : ℝ} {t : ℕ} (hx : 16 ≤ Real.log x) (ht : 1 ≤ t)
    (ht' : t ≤ 2 * P0Clean x ^ 4) :
    ((SpinClassesFI t (spinCutoffFI x) ht).card : ℝ) ≤ (Real.log x) ^ 2113 := by
  have h8 : 8 ≤ Real.log x := by linarith
  have htR := (Nat.cast_le.mpr ht').trans (spinLargePowerFI (by linarith : 2 ≤ Real.log x))
  have h1 : 1 ≤ Real.log x := by linarith
  have hc : 1 ≤ ⌈Real.log x ^ 125⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
  have h2 : (2 : ℝ) ^ spinCutoffFI x ≤ Real.log x ^ 126 := by
    have hh : (2 : ℝ) ^ spinCutoffFI x ≤ (⌈Real.log x ^ 125⌉₊ : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌈Real.log x ^ 125⌉₊ ≠ 0)
    refine hh.trans ((Nat.ceil_lt_add_one (by positivity)).le.trans ?_)
    have ho := one_le_pow₀ h1 (n := 125)
    rw [pow_succ]
    nlinarith only [ho, hx]
  rw [SpinClassesSizeFI]
  unfold SpinModulusFI
  push_cast
  calc
    _ ≤ Real.log x * (Real.log x ^ 401 * Real.log x ^ 126 * Real.log x) ^ 4 := by gcongr
    _ = _ := by rw [← pow_add, ← pow_succ, ← pow_mul, ← pow_succ']

noncomputable def spinLargeFormFI (x : ℝ) (D₀ D k K t m : ℕ) (A : Finset ℕ)
    (w : ℕ → ℂ) (β α : GaussianInt → ℂ) : ℂ :=
  localFormFI D₀ D k m (midRatioFI x) (fun z y =>
    (polarFejerKernel (1 / Real.log x ^ 44) (midEpsFI x) (midKFI x) z y : ℂ) *
    jacobiCleanSliceFI ((spinLargeBandFI x D K t D) ∩ A) w (P0Clean x) z y) β α

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem spinLargeFormBoundFI :
    ∀ᶠ x : ℝ in Filter.atTop,
    ∀ {D₀ D k K t : ℕ} {i : ℕ × ℕ × ℕ} {A : Finset ℕ} {w : ℕ → ℂ} {β α : GaussianInt → ℂ},
      ⌊x ^ ((1 : ℝ) / 4)⌋₊ ≤ D₀ → 2 ≤ D₀ → D₀ ≤ D → D ≤ 2 * D₀ →
      (D : ℝ) ≤ x → k ≤ twoAdicCutoffK x → spinLargeKFI x ≤ K →
      1 ≤ t → t ≤ 2 * P0Clean x ^ 4 → i ∈ spinLargeIndicesFI t (spinLargeCutFI x) →
      (∀ r, ‖w r‖ ≤ 1) → (∀ z, ‖β z‖ ≤ 1) → (∀ z, ‖α z‖ ≤ 1) →
      ‖spinLargeFormFI x D₀ D k K t (spinLargeModFI t i) A w β α‖ ≤
        (D : ℝ) * Real.sqrt (D : ℝ) / (Real.log x) ^ 10349 := by
  obtain ⟨X, _, hsave⟩ := spinLargeFejerSavingFI
  filter_upwards [Filter.eventually_ge_atTop X, Real.tendsto_log_atTop.eventually
      (Filter.eventually_ge_atTop 16)] with x hx hl
  intro D₀ D k K t i A w β α hd h0 h01 h12 hdx hk hK ht ht' hi hw hβ hα
  have h1 : 1 ≤ Real.log x := by linarith
  have h2 : 2 ≤ Real.log x := by linarith
  obtain ⟨hd0,hd16,he,hed⟩ := mid_smoothing_params hl
  obtain ⟨hm, hm'⟩ := spinLargeModRangeFI h2 ht ht' hi
  have hP : 1 ≤ P0Clean x := Nat.le_floor (one_le_pow₀ (one_le_pow₀ h1))
  have hP' : (P0Clean x : ℝ) ≤ Real.log x ^ 100 := by
    unfold P0Clean
    rw [← pow_mul]
    exact Nat.floor_le (by positivity)
  have hR : ((P0Clean x ^ 4 : ℕ) : ℝ) ≤ Real.log x ^ 400 := by
    rw [Nat.cast_pow]
    simpa only [← pow_mul] using pow_le_pow_left₀ (Nat.cast_nonneg _) hP' 4
  have hk' : (midKFI x : ℝ) ≤ Real.log x ^ 600 := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ (Real.log x) ^ 360)).le.trans ?_
    have hpow := one_le_pow₀ h1 (n := 360)
    calc
      _ ≤ (Real.log x) ^ 360 * 2 := by rw [mul_two]; exact add_le_add le_rfl hpow
      _ ≤ (Real.log x) ^ 360 * Real.log x := mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hpow)
      _ ≤ _ := by rw [← pow_succ]; exact pow_le_pow_right₀ h1 (by decide)
  have hδ : 1 / (1 / Real.log x ^ 44) ≤ Real.log x ^ 1150 := by
    rw [one_div_one_div]; exact pow_le_pow_right₀ h1 (by decide)
  refine hsave x hx (M := ⌊(Real.log x) ^ 800⌋₊) (R := P0Clean x ^ 4) (K := midKFI x)
    (P := P0Clean x) (S := oddPrimesLe (P0Clean x)) (A := (spinLargeBandFI x D K t D) ∩ A)
    hd h0 h01 h12 hdx hk (Nat.le_floor (one_le_pow₀ h1)) (Nat.one_le_pow _ _ hP)
    (Nat.floor_le (by positivity)) hR hm hm' hP' hk'
    (fun _ hp => (mem_oddPrimesLe_iff.mp hp).2.1)
    (fun _ hr => spinLargeBandRangeFI h2 ht' hK (Finset.mem_inter.mp hr).1)
    hd0 hd16 hδ he hed w (fun _ _ => hw _) β α hβ hα

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical
open Filter

private noncomputable def smallWeightFI (x : ℝ) (u : ℕ) (a b : GaussianInt) :=
  ∑ s ∈ SpinSieveIndexFI x, ∑ h ∈ SpinNormIndicesFI x, ∑ r ∈ SpinCleanIndicesFI x,
    ∑ t ∈ SpinBadIndicesFI x u r, SpinLocalTermFI u s h r t a b

private lemma smallU_bounds {x : ℝ} {u : ℕ} (hu : u ∈ SpinTailSmallFI x) :
    1 ≤ u ∧ (u : ℝ) ≤ Real.log x ^ 200000 := by
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hu
  exact ⟨h1, (Nat.cast_le.mpr h2).trans (Nat.floor_le (by positivity))⟩

private lemma small_cost {x : ℝ} (hl : 2 ≤ Real.log x) (D N : ℕ)
    (u : ℕ) (hu : u ∈ SpinArchSmallFI x) :
    SpinArchCostFI x 203801 D N (smallWeightFI x u) ((Real.log x) ^ (203801 : ℝ)) := by
  obtain ⟨hu1,hu2⟩ := smallU_bounds hu
  refine SpinArchFourCostFI (S := SpinSieveIndexFI x) (H := SpinNormIndicesFI x)
    (R := SpinCleanIndicesFI x) (T := SpinBadIndicesFI x u) hl (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun _ _ => (Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    (SpinLocalTermFI u) ?_ ?_
  · intro s _ h hh r hr t ht a ha b
    exact SpinLocalTermBoundFI ha hh hr ht b
  · intro s hs h hh r hr t ht a ha
    obtain ⟨hQ,hQ'⟩ := SpinLocalModBoundFI hl hu1 hu2 hs hh hr ht
    exact ⟨_, hQ, hQ', SpinLocalPeriodicFI ha hr ht⟩

private lemma eventually_small_smooth :
    ∀ᶠ x : ℝ in atTop, P0Clean x ≤ ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ := by
  have hs := isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 2 / 3)
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    Real.tendsto_log_atTop.eventually (hs.bound (by norm_num : (0 : ℝ) < 1 / 100))]
    with x hl h
  have hl0 : 0 < Real.log x := by linarith
  simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hl),
    abs_of_nonneg (Real.rpow_nonneg hl0.le ((2 : ℝ) / 3))] at h
  unfold P0Clean
  apply Nat.floor_mono
  rw [← pow_mul, ← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
    Real.log_pow, Real.log_exp]
  push_cast
  linarith

private lemma small_full_budget :
    ∀ᶠ x : ℝ in atTop, ∀ (δ : ℝ) (D N M₀ M₁ k : ℕ) (α : ℕ → ℝ),
      0 < δ → ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D → D ≤ N → N ≤ 2 * D →
      N ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ → N * M₁ ≤ ⌊x⌋₊ → k ≤ twoAdicCutoffK x →
      PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D N α →
      |∑ u ∈ SpinTailSmallFI x, SpinArchFormFI x D N M₀ M₁ k u (spinCutoffFI x) α
        (SpinLocalFI x u)| ≤ 1 / 128 * midBudgetFI x N := by
  filter_upwards [SpinArchLocalBudgetFI 203801 (1 / 128) (by norm_num) (by norm_num),
    eventually_small_smooth, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2)]
    with x h hp hl
  intro δ D N M₀ M₁ k α hd hd' hdn hn hn' hm hk ha
  exact h δ D N M₀ M₁ k α (SpinLocalAlphaFI x α) (SpinConstFI x)
    (SpinLocalFI x) (smallWeightFI x) hd hd' hdn hn hn' hm hk (SpinLocalFactoredFI ha hp)
    (SpinConstBoundFI x) (fun u _ a b => SpinLocalSeparateFI x u a b α) (small_cost hl D N)

private noncomputable def smallDiffFI (x δ : ℝ) (D N E u : ℕ) (i : GaussianInt × GaussianInt) :=
  (if i ∈ SpinLowPairsFI x δ D N E then SpinLowModelFI x N u E i.1 i.2 else 0) -
    SpinLocalFI x u i.1 i.2 * SpinArchPhaseFI x N u E i.1 i.2

private lemma smallDiff_core {x δ : ℝ} {D N E u : ℕ} {i : GaussianInt × GaussianInt}
    (hl : 16 ≤ Real.log x) (hbig : Real.log x ^ 804000 ≤ (N : ℝ))
    (hi : i ∈ SpinArchBoxFI D N E) (hc : i ∈ SpinTailCoreFI x δ D N)
    (hu : u ∈ SpinTailSmallFI x) :
    smallDiffFI x δ D N E u i = 0 := by
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hi
  obtain ⟨hg,hn⟩ := Finset.mem_filter.mp hc
  have hmem : i ∈ SpinLowPairsFI x δ D N E :=
    Finset.mem_filter.mpr ⟨hg, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
  have hw : SpinLocalWindowFI x N u (decide (0 ≤ gCross i.1 i.2)) i.1 i.2 :=
    ⟨rfl, by rw [mul_comm]; exact (SpinTailBandProductFI hl hbig hu).trans hn.le⟩
  have hu0 : 0 < u := (smallU_bounds hu).1
  rw [smallDiffFI, ite_eq_left hmem, SpinLowModelFI, dite_eq_left hu0,
    SpinOuterApproxFI, ite_eq_left hw, SpinArchPhaseFI, dite_eq_left hu0]
  unfold SpinRowPhaseFI SpinIndexFI
  ring

private lemma smallDiff_bound {x δ : ℝ} {D N E : ℕ} {i : GaussianInt × GaussianInt}
    (hl : 1 ≤ Real.log x) (hx : SpinLocalSmallFI x) (hi : i ∈ SpinArchBoxFI D N E) :
    ∑ u ∈ SpinTailSmallFI x, |smallDiffFI x δ D N E u i| ≤ SpinTailMassFI x i := by
  have ha := (mem_gBoxAll_iff.mp (Finset.mem_filter.mp (Finset.mem_product.mp hi).1).1).1
  have hm : ∑ u ∈ SpinTailSmallFI x, |SpinLocalFI x u i.1 i.2| ≤ SpinTailMassFI x i := by
    by_cases hc : gCross i.1 i.2 = 0
    · have hz (u : ℕ) : SpinLocalFI x u i.1 i.2 = 0 := by
        simp [SpinLocalFI, SpinSieveFI, SpinSieveTermFI, hc]
      simpa only [hz, abs_zero, Finset.sum_const_zero] using
        (SpinTailMassNonnegFI x i : 0 ≤ SpinTailMassFI x i)
    exact SpinLocalOffBoundFI hl hx ha hc _ (fun _ h => smallU_bounds h)
  refine le_trans (Finset.sum_le_sum ?_) hm
  intro u hu
  have hu0 : 0 < u := (smallU_bounds hu).1
  have hbd : |0 - SpinLocalFI x u i.1 i.2 * SpinArchPhaseFI x N u E i.1 i.2| ≤
      |SpinLocalFI x u i.1 i.2| := by
    rw [zero_sub, abs_neg, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (SpinTailPhaseBoundFI x N u E _ _)
  unfold smallDiffFI
  split
  · rw [SpinLowModelFI, dite_eq_left hu0, SpinOuterApproxFI]
    split
    · rw [SpinArchPhaseFI, dite_eq_left hu0]
      unfold SpinRowPhaseFI SpinIndexFI
      ring_nf
      simp
    · simpa only [mul_zero, zero_mul] using hbd
  · exact hbd

set_option maxHeartbeats 1000000 in
private lemma small_model_compare {x δ : ℝ} {D N : ℕ} (M₀ M₁ k E : ℕ) (α : ℕ → ℝ)
    (hl : 16 ≤ Real.log x) (hbig : Real.log x ^ 804000 ≤ (N : ℝ))
    (hs : SpinLocalSmallFI x) :
    |(∑ u ∈ SpinTailSmallFI x, ∑ i ∈ SpinLowPairsFI x δ D N E,
      midCoefFI x k M₀ M₁ α i * SpinLowModelFI x N u E i.1 i.2) -
      (∑ u ∈ SpinTailSmallFI x, SpinArchFormFI x D N M₀ M₁ k u E α (SpinLocalFI x u))| ≤
    ∑ i ∈ midBoxFI D N \ SpinTailCoreFI x δ D N,
      |midCoefFI x k M₀ M₁ α i * SpinTailMassFI x i| := by
  let A := midCoefFI x k M₀ M₁ α
  let U := SpinTailSmallFI x
  let T := SpinArchBoxFI D N E
  let G := SpinTailCoreFI x δ D N
  let F := smallDiffFI x δ D N E
  have hsub : SpinLowPairsFI x δ D N E ⊆ SpinArchBoxFI D N E := by
    intro i hi
    obtain ⟨hg, hl1, hl2⟩ := Finset.mem_filter.mp hi
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha, hl1⟩, Finset.mem_filter.mpr ⟨hb, hl2⟩⟩
  have hsub' : T ⊆ midBoxFI D N := by
    intro i hi
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hi
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1⟩
  have he (u : ℕ) :
      (∑ i ∈ SpinLowPairsFI x δ D N E, A i * SpinLowModelFI x N u E i.1 i.2) -
        SpinArchFormFI x D N M₀ M₁ k u E α (SpinLocalFI x u) =
        ∑ i ∈ T, A i * F u i := by
    dsimp only [F, smallDiffFI, A, SpinArchFormFI, T]
    simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  rw [← Finset.sum_sub_distrib]
  calc
    _ = |∑ i ∈ T, ∑ u ∈ U, A i * F u i| := by
      congr 1
      rw [Finset.sum_comm (s := T)]
      exact Finset.sum_congr rfl fun u _ => he u
    _ ≤ ∑ i ∈ T, ∑ u ∈ U, |A i * F u i| := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i ∈ T \ G, ∑ u ∈ U, |A i * F u i| := by
      symm
      apply Finset.sum_subset Finset.sdiff_subset
      intro i hi h
      have hg : i ∈ G := by by_contra hh; exact h (Finset.mem_sdiff.mpr ⟨hi,hh⟩)
      exact Finset.sum_eq_zero fun u hu => by
        have hz : F u i = 0 := smallDiff_core hl hbig hi hg hu
        rw [hz, mul_zero, abs_zero]
    _ ≤ ∑ i ∈ T \ G, |A i * SpinTailMassFI x i| := by
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [abs_mul, ← Finset.mul_sum, abs_of_nonneg (SpinTailMassNonnegFI x i)]
      exact mul_le_mul_of_nonneg_left
        (smallDiff_bound (by linarith) hs (Finset.mem_sdiff.mp hi).1) (abs_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.sdiff_subset_sdiff hsub' (Finset.Subset.refl _)) (fun _ _ _ => abs_nonneg _)

private lemma small_triangle {a b c d m : ℝ}
    (hab : |a - b| ≤ 1 / 64 * m) (hac : |a - c| ≤ 1 / 128 * m)
    (hcd : |c - d| ≤ 1 / 64 * m) (hd : |d| ≤ 1 / 128 * m) :
    |b| ≤ 3 / 64 * m := by
  have h1 : |a| ≤ |a - c| + |c| := by simpa using abs_add_le (a - c) c
  have h2 : |c| ≤ |c - d| + |d| := by simpa using abs_add_le (c - d) d
  have h3 : |b| ≤ |a - b| + |a| := by
    rw [abs_sub_comm]
    simpa using abs_add_le (b - a) a
  linarith only [h1,h2,h3,hab,hac,hcd,hd]

set_option maxHeartbeats 2200000 in
/-- The full small complementary-divisor sum after removing the size tests,
with a simultaneous estimate over all u and the full primitive box. -/
theorem SpinSmallBudgetFI (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 40) :
    ∃ X : ℝ, 16 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      ∀ (D N M₀ M₁ k : ℕ) (α : ℕ → ℝ),
        ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D →
        D ≤ N → N ≤ 2 * D → N ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
        1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ → N * M₁ ≤ ⌊x⌋₊ →
        x / (2 * (Real.log x) ^ 8) ≤ (D : ℝ) * M₀ →
        k ≤ twoAdicCutoffK x →
        PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D N α →
        |∑ u ∈ SpinTailSmallFI x, SpinTailNewSumFI x D N M₀ M₁ k (spinCutoffFI x) α u| ≤
          3 / 64 * midBudgetFI x N := by
  obtain ⟨X, hX, htail⟩ := SpinTailBudgetFI δ hδ hδ'
  obtain ⟨Y, hy⟩ := eventually_atTop.1 (((small_full_budget.and
    (SpinTailEventualSizeFI hδ)).and eventually_midTauFI).and EventuallySpinLocalSmallFI)
  refine ⟨max X Y, hX.trans (le_max_left _ _), ?_⟩
  intro x hx D N M₀ M₁ k α hd hdn hn hn' hm₀ hm₁ hm₂ hm hlo hk ha
  obtain ⟨hxX, hxY⟩ := max_le_iff.mp hx
  obtain ⟨⟨⟨hfull, hx16, hl, hbig⟩, ht⟩, hs⟩ := hy x hxY
  have hx0 : 0 < x := by linarith
  have hl16 : 16 ≤ Real.log x := by linarith only [hl]
  have hbig' := hbig.trans (Nat.cast_le.mpr (hd.trans hdn))
  have hd' : 1 ≤ D := le_trans (Nat.le_floor
    (by rw [Nat.cast_one]; exact Real.one_le_rpow (by linarith) (by positivity))) hd
  have hnx : (N : ℝ) ≤ x := by
    refine ((Nat.cast_le.mpr hn').trans (Nat.floor_le (by positivity))).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x)
      (by linarith : (1 : ℝ) / 2 - δ ≤ 1)).trans_eq (Real.rpow_one _)
  let E := spinCutoffFI x
  let U := SpinTailSmallFI x
  have htau := htail x hxX D N M₀ M₁ k α hd hdn hn hn' hm₀ hm₁ hm₂ hm hlo hk ha.bound
  have herr : |(∑ u ∈ U, SpinTailOldSumFI x δ D N M₀ M₁ k E α u) -
      ∑ u ∈ U, SpinTailNewSumFI x D N M₀ M₁ k E α u| ≤ 1 / 64 * midBudgetFI x N := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((SpinTailComparisonFI M₀ M₁ k E α hl16 hbig' (Finset.Subset.refl U)).trans htau)
  have hlocal := SpinLowModelBudgetFI (δ := δ) (E := E) (k := k) (M₀ := M₀)
    hx0 hl16 ht hd' hdn hn hnx hm ha.bound U (fun _ hu => (smallU_bounds hu).1)
  have hext := (small_model_compare (δ := δ) (D := D) M₀ M₁ k E α hl16 hbig' hs).trans htau
  exact small_triangle herr hlocal hext (hfull δ D N M₀ M₁ k α hδ hd hdn hn hn' hm hk ha)

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
