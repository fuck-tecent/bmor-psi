import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart001
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart002

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.SieveTheory.LinearSieve.FiniteWeights

namespace MathlibNt.SieveTheory.LinearSieve

open Real BoundingSieve

open scoped Classical

def HasUpperLevelSupport (P D : ℕ) (muPlus : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, d ∣ P → ¬d < D → muPlus d = 0

def IsUpperMoebiusOn (P : ℕ) (muPlus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, n ∣ P →
    (if n = 1 then 1 else 0) ≤ ∑ d ∈ n.divisors, muPlus d

theorem siftedSum_le_sum_of_upperMoebiusOn {S : BoundingSieve}
    (muPlus : ℕ → ℝ) (hmu : IsUpperMoebiusOn S.prodPrimes muPlus) :
    S.siftedSum ≤
      ∑ d ∈ S.prodPrimes.divisors, muPlus d * S.multSum d := by
  calc
    S.siftedSum ≤ ∑ n ∈ S.support, S.weights n *
        ∑ d ∈ (Nat.gcd S.prodPrimes n).divisors, muPlus d := by
      rw [S.siftedSum_eq_sum_support_mul_ite]
      gcongr with n
      exact hmu (Nat.gcd S.prodPrimes n) (Nat.gcd_dvd_left _ _)
    _ = ∑ n ∈ S.support, ∑ d ∈ S.prodPrimes.divisors,
        if d ∣ n then S.weights n * muPlus d else 0 := by
      simp_rw [Finset.mul_sum, ← Finset.sum_filter]
      congr with n
      congr
      · rw [← Nat.divisors_filter_dvd_of_dvd S.prodPrimes_ne_zero
          (Nat.gcd_dvd_left _ _)]
        ext x
        simp +contextual [Nat.dvd_gcd_iff]
    _ = ∑ d ∈ S.prodPrimes.divisors, muPlus d * S.multSum d := by
      rw [Finset.sum_comm]
      simp_rw [BoundingSieve.multSum, ← Finset.sum_filter, Finset.mul_sum, mul_comm]

def upperErrSum (S : BoundingSieve) (D : ℕ) (muPlus : ℕ → ℝ) : ℝ :=
  ∑ d ∈ S.prodPrimes.divisors with d < D, |muPlus d| * |S.rem d|

theorem errSum_eq_upperErrSum {S : BoundingSieve} {D : ℕ} {muPlus : ℕ → ℝ}
    (hsupp : HasUpperLevelSupport S.prodPrimes D muPlus) :
    S.errSum muPlus = upperErrSum S D muPlus := by
  rw [BoundingSieve.errSum, upperErrSum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hD : d < D
  · simp [hD]
  · have hzero : muPlus d = 0 :=
      hsupp d (Nat.mem_divisors.mp hd).1 hD
    simp [hD, hzero]

theorem siftedSum_le_mainSum_add_upperErrSum_of_upperMoebiusOn
  {S : BoundingSieve} (D : ℕ) (muPlus : ℕ → ℝ)
  (hmu : IsUpperMoebiusOn S.prodPrimes muPlus)
  (hsupp : HasUpperLevelSupport S.prodPrimes D muPlus) :
  S.siftedSum ≤
    S.totalMass * S.mainSum muPlus + upperErrSum S D muPlus := by
  calc
  S.siftedSum ≤
      ∑ d ∈ S.prodPrimes.divisors, muPlus d * S.multSum d :=
    siftedSum_le_sum_of_upperMoebiusOn muPlus hmu
  _ = S.totalMass * S.mainSum muPlus +
      ∑ d ∈ S.prodPrimes.divisors, muPlus d * S.rem d := by
    rw [BoundingSieve.mainSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr with d
    rw [BoundingSieve.rem]
    ring
  _ ≤ S.totalMass * S.mainSum muPlus + S.errSum muPlus := by
    rw [BoundingSieve.errSum]
    gcongr _ + ∑ d ∈ _, ?_ with d
    rw [← abs_mul]
    exact le_abs_self (muPlus d * S.rem d)
  _ = S.totalMass * S.mainSum muPlus + upperErrSum S D muPlus := by
    rw [errSum_eq_upperErrSum hsupp]

namespace UpperSelbergWeightsAtLevel

end UpperSelbergWeightsAtLevel

def IsLowerMoebiusOn (P : ℕ) (muMinus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, n ∣ P →
    ∑ d ∈ n.divisors, muMinus d ≤ if n = 1 then 1 else 0

def LowerRosserAdmissibleSet (D : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, Even ((s.filter (fun q => p ≤ q)).card) →
    (s.filter (fun q => p ≤ q)).prod id * p ^ 2 < D

def LowerRosserAdmissible (D d : ℕ) : Prop :=
  LowerRosserAdmissibleSet D d.primeFactors

noncomputable def lowerRosserSetWeight (D : ℕ) (s : Finset ℕ) : ℝ :=
  if s.prod id < D ∧ LowerRosserAdmissibleSet D s then
    if Even s.card then 1 else -1
  else 0

theorem Internal.sum_divisors_eq_sum_primeFactors_powerset {n : ℕ}
    (hn : Squarefree n) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, f d =
      ∑ s ∈ n.primeFactors.powerset, f (s.prod id) := by
  refine Finset.sum_bij (fun d _ ↦ d.primeFactors) ?_ ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hn.ne_zero
  · intro d₁ hd₁ d₂ hd₂ heq
    have hs₁ : Squarefree d₁ :=
      Squarefree.squarefree_of_dvd (Nat.mem_divisors.mp hd₁).1 hn
    have hs₂ : Squarefree d₂ :=
      Squarefree.squarefree_of_dvd (Nat.mem_divisors.mp hd₂).1 hn
    calc
      d₁ = d₁.primeFactors.prod id := by
        simpa only [id_eq] using (Nat.prod_primeFactors_of_squarefree hs₁).symm
      _ = d₂.primeFactors.prod id := by rw [heq]
      _ = d₂ := by
        simpa only [id_eq] using Nat.prod_primeFactors_of_squarefree hs₂
  · intro s hs
    have hsub : s ⊆ n.primeFactors := Finset.mem_powerset.mp hs
    have hprime : ∀ p ∈ s, p.Prime := fun p hp ↦
      Nat.prime_of_mem_primeFactors (hsub hp)
    refine ⟨s.prod id, ?_, Nat.primeFactors_prod hprime⟩
    rw [Nat.mem_divisors]
    refine ⟨?_, hn.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hn]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s n.primeFactors id hsub
  · intro d hd
    have hsd : Squarefree d :=
      Squarefree.squarefree_of_dvd (Nat.mem_divisors.mp hd).1 hn
    congr 1
    simpa only [id_eq] using (Nat.prod_primeFactors_of_squarefree hsd).symm

private theorem wu206_lowerRosserAdmissibleSet_insert_min_of_even
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : LowerRosserAdmissibleSet D s)
    (heven : Even s.card) :
    LowerRosserAdmissibleSet D (insert q s) := by
  intro p hp hcard
  obtain hp_eq | hp_s := Finset.mem_insert.mp hp
  · subst p
    have hfilter : (insert q s).filter (fun r ↦ q ≤ r) = insert q s :=
      Finset.filter_eq_self.mpr fun r hr ↦ by
        obtain rfl | hr_s := Finset.mem_insert.mp hr
        · exact le_rfl
        · exact hqmin r hr_s
    rw [hfilter, Finset.card_insert_of_notMem hqs, Nat.even_add_one] at hcard
    exact (hcard heven).elim
  · have hpq : ¬p ≤ q := by
      rw [not_le]
      exact lt_of_le_of_ne (hqmin p hp_s) (Ne.symm fun h ↦ hqs (h ▸ hp_s))
    have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
        s.filter (fun r ↦ p ≤ r) := by
      simp [Finset.filter_insert, hpq]
    rw [hfilter] at hcard ⊢
    exact hs p hp_s hcard

private theorem wu206_lowerRosserAdmissibleSet_of_insert_min
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : LowerRosserAdmissibleSet D (insert q s)) :
    LowerRosserAdmissibleSet D s := by
  intro p hp hcard
  have hpq : ¬p ≤ q := by
    rw [not_le]
    exact lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h ↦ hqs (h ▸ hp))
  have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
      s.filter (fun r ↦ p ≤ r) := by
    simp [Finset.filter_insert, hpq]
  rw [← hfilter] at hcard ⊢
  exact hs p (Finset.mem_insert_of_mem hp) hcard

private theorem wu206_prod_insert_min_lt_of_lowerRosserAdmissibleSet_even
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : LowerRosserAdmissibleSet D s) (heven : Even s.card) :
    (insert q s).prod id < D := by
  by_cases hs0 : s = ∅
  · subst s
    simpa using hqD
  · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    let p := s.min' hsne
    have hp : p ∈ s := Finset.min'_mem s hsne
    have hpmin : ∀ r ∈ s, p ≤ r := fun r hr ↦ Finset.min'_le s r hr
    have hfilter : s.filter (fun r ↦ p ≤ r) = s :=
      Finset.filter_eq_self.mpr hpmin
    have htest := hs p hp (by simpa [hfilter] using heven)
    rw [hfilter] at htest
    have hqp2 : q ≤ p ^ 2 := by
      calc
        q ≤ p := hqmin p hp
        _ ≤ p * p := Nat.le_mul_of_pos_right p
          (lt_of_lt_of_le hqprime.pos (hqmin p hp))
        _ = p ^ 2 := by ring
    rw [Finset.prod_insert hqs]
    exact lt_of_le_of_lt (by
      simpa [mul_comm] using Nat.mul_le_mul_right (s.prod id) hqp2) htest

private theorem wu206_lowerRosserSetWeight_pair_nonpos
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p) :
    lowerRosserSetWeight D s + lowerRosserSetWeight D (insert q s) ≤ 0 := by
  have hcard : (insert q s).card = s.card + 1 :=
    Finset.card_insert_of_notMem hqs
  by_cases heven : Even s.card
  · have hodd : ¬Even (insert q s).card := by
      rw [hcard, Nat.even_add_one]
      exact not_not_intro heven
    by_cases hbase :
        s.prod id < D ∧ LowerRosserAdmissibleSet D s
    · have hins :
          (insert q s).prod id < D ∧
            LowerRosserAdmissibleSet D (insert q s) :=
        ⟨wu206_prod_insert_min_lt_of_lowerRosserAdmissibleSet_even
            hqs hqprime hqD hqmin hbase.2 heven,
          wu206_lowerRosserAdmissibleSet_insert_min_of_even
            hqs hqmin hbase.2 heven⟩
      unfold lowerRosserSetWeight
      rw [ite_eq_left hbase, ite_eq_left hins, ite_eq_left heven, ite_eq_right hodd]
      norm_num
    · unfold lowerRosserSetWeight
      rw [ite_eq_right hbase]
      split <;> norm_num
  · have hinsEven : Even (insert q s).card := by
      rw [hcard, Nat.even_add_one]
      exact heven
    have hback :
        (insert q s).prod id < D ∧
            LowerRosserAdmissibleSet D (insert q s) →
          s.prod id < D ∧ LowerRosserAdmissibleSet D s := by
      intro hins
      refine ⟨?_, wu206_lowerRosserAdmissibleSet_of_insert_min hqs hqmin hins.2⟩
      exact lt_of_le_of_lt (by
        rw [Finset.prod_insert hqs]
        exact Nat.le_mul_of_pos_left (s.prod id) hqprime.pos) hins.1
    by_cases hbase :
        s.prod id < D ∧ LowerRosserAdmissibleSet D s
    · unfold lowerRosserSetWeight
      rw [ite_eq_left hbase, ite_eq_right heven]
      split <;> norm_num
    · have hins :
          ¬((insert q s).prod id < D ∧
            LowerRosserAdmissibleSet D (insert q s)) :=
        fun h ↦ hbase (hback h)
      unfold lowerRosserSetWeight
      rw [ite_eq_right hbase, ite_eq_right hins]
      norm_num

private theorem wu206_sum_lowerRosserSetWeight_nonpos
    {D : ℕ} {S : Finset ℕ} (hS : S.Nonempty)
    (hprime : ∀ p ∈ S, p.Prime) (hD : ∀ p ∈ S, p < D) :
    ∑ s ∈ S.powerset, lowerRosserSetWeight D s ≤ 0 := by
  let q := S.min' hS
  let T := S.erase q
  have hqS : q ∈ S := Finset.min'_mem S hS
  have hqT : q ∉ T := by simp [T]
  have hST : insert q T = S := Finset.insert_erase hqS
  rw [← hST, Finset.sum_powerset_insert hqT, ← Finset.sum_add_distrib]
  apply Finset.sum_nonpos
  intro s hs
  have hsubT : s ⊆ T := Finset.mem_powerset.mp hs
  have hqs : q ∉ s := fun h ↦ hqT (hsubT h)
  apply wu206_lowerRosserSetWeight_pair_nonpos hqs (hprime q hqS) (hD q hqS)
  intro p hp
  exact Finset.min'_le S p (Finset.erase_subset q S (hsubT hp))

noncomputable def lowerRosserWeight (P D d : ℕ) : ℝ :=
  if d ∈ P.divisors ∧ d < D ∧ LowerRosserAdmissible D d then
    if Even d.primeFactors.card then 1 else -1
  else 0

private theorem wu206_lowerRosserWeight_prod_eq_setWeight {P D : ℕ}
    (hP : Squarefree P) {s : Finset ℕ} (hsub : s ⊆ P.primeFactors) :
    lowerRosserWeight P D (s.prod id) = lowerRosserSetWeight D s := by
  have hprime : ∀ p ∈ s, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∈ P.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hP.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hP]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s P.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  unfold lowerRosserWeight lowerRosserSetWeight LowerRosserAdmissible
  rw [hpf]
  simp only [hdiv, true_and]

theorem lowerRosser_insert_min_active_iff_cube_lt
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ s, q ≤ p) (hodd : ¬Even s.card)
    (hs : s.prod id < D ∧ LowerRosserAdmissibleSet D s) :
    (insert q s).prod id < D ∧
        LowerRosserAdmissibleSet D (insert q s) ↔
      s.prod id * q ^ 3 < D := by
  have hfilterq :
      (insert q s).filter (fun r ↦ q ≤ r) = insert q s :=
    Finset.filter_eq_self.mpr fun r hr ↦ by
      obtain rfl | hr_s := Finset.mem_insert.mp hr
      · exact le_rfl
      · exact hqmin r hr_s
  have hinsEven : Even (insert q s).card := by
    rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
    exact hodd
  constructor
  · intro hins
    have htest := hins.2 q (Finset.mem_insert_self q s) (by
      simpa [hfilterq] using hinsEven)
    rw [hfilterq, Finset.prod_insert hqs] at htest
    simpa only [id_eq, pow_succ, mul_assoc, mul_comm, mul_left_comm] using htest
  · intro hcube
    constructor
    · rw [Finset.prod_insert hqs]
      have hqle : q ≤ q ^ 3 := by
        exact Nat.le_pow (by norm_num)
      exact lt_of_le_of_lt
        (by simpa [mul_comm] using Nat.mul_le_mul_left (s.prod id) hqle)
        (by simpa [mul_comm] using hcube)
    · intro p hp hcard
      obtain rfl | hp_s := Finset.mem_insert.mp hp
      · rw [hfilterq, Finset.prod_insert hqs]
        simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hcube
      · have hpq : ¬p ≤ q := by
          rw [not_le]
          exact lt_of_le_of_ne (hqmin p hp_s)
            (Ne.symm fun h ↦ hqs (h ▸ hp_s))
        have hfilter :
            (insert q s).filter (fun r ↦ p ≤ r) =
              s.filter (fun r ↦ p ≤ r) := by
          simp [Finset.filter_insert, hpq]
        rw [hfilter] at hcard ⊢
        exact hs.2 p hp_s hcard

def LowerRosserBoundarySet (D q : ℕ) (s : Finset ℕ) : Prop :=
  ¬Even s.card ∧
    s.prod id < D ∧ LowerRosserAdmissibleSet D s ∧
    ¬((insert q s).prod id < D ∧
      LowerRosserAdmissibleSet D (insert q s))

theorem lowerRosserBoundarySet_iff_cube_le
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ s, q ≤ p) :
    LowerRosserBoundarySet D q s ↔
      ¬Even s.card ∧
        s.prod id < D ∧ LowerRosserAdmissibleSet D s ∧
        D ≤ s.prod id * q ^ 3 := by
  constructor
  · rintro ⟨hodd, hsD, hsAdmissible, hins⟩
    refine ⟨hodd, hsD, hsAdmissible, ?_⟩
    rw [← not_lt]
    exact fun hcube ↦ hins
      ((lowerRosser_insert_min_active_iff_cube_lt hqs hqprime hqmin hodd
        ⟨hsD, hsAdmissible⟩).mpr hcube)
  · rintro ⟨hodd, hsD, hsAdmissible, hcube⟩
    refine ⟨hodd, hsD, hsAdmissible, ?_⟩
    intro hins
    have hlt :=
      (lowerRosser_insert_min_active_iff_cube_lt hqs hqprime hqmin hodd
        ⟨hsD, hsAdmissible⟩).mp hins
    omega

theorem lowerRosserSetWeight_insert_min_pair
    (nu : ℕ → ℝ) {D q : ℕ} {s : Finset ℕ}
    (hqs : q ∉ s) (hqprime : q.Prime) (hqmin : ∀ p ∈ s, q ≤ p)
    (hodd : ¬Even s.card)
    (hs : s.prod id < D ∧ LowerRosserAdmissibleSet D s) :
    lowerRosserSetWeight D s +
        nu q * lowerRosserSetWeight D (insert q s) =
      (1 - nu q) * lowerRosserSetWeight D s -
        if LowerRosserBoundarySet D q s then nu q else 0 := by
  have hactive := lowerRosser_insert_min_active_iff_cube_lt
    hqs hqprime hqmin hodd hs
  have hinseven : Even (insert q s).card := by
    rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
    exact hodd
  by_cases hcube : s.prod id * q ^ 3 < D
  · have hins := hactive.mpr hcube
    have hboundary : ¬LowerRosserBoundarySet D q s := by
      intro hb
      exact hb.2.2.2 hins
    have hsprod : ∏ x ∈ s, x < D := by simpa using hs.1
    have hinsprod : ∏ x ∈ insert q s, x < D := by simpa using hins.1
    simp [lowerRosserSetWeight, hsprod, hs.2, hinsprod, hodd, hinseven,
      hins.2, hboundary]
    ring
  · have hins : ¬((insert q s).prod id < D ∧
        LowerRosserAdmissibleSet D (insert q s)) := by
      exact fun ha ↦ hcube (hactive.mp ha)
    have hboundary : LowerRosserBoundarySet D q s :=
      ⟨hodd, hs.1, hs.2, hins⟩
    have hsprod : ∏ x ∈ s, x < D := by simpa using hs.1
    have hins' : ¬((∏ x ∈ insert q s, x) < D ∧
        LowerRosserAdmissibleSet D (insert q s)) := by simpa using hins
    simp [lowerRosserSetWeight, hsprod, hs.2, hodd, hins', hboundary]

noncomputable def lowerRosserSetDensitySum
    (nu : ℕ → ℝ) (D : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ s ∈ P.powerset, lowerRosserSetWeight D s * ∏ p ∈ s, nu p

theorem lowerRosserSetWeight_insert_min_pair_all
    (nu : ℕ → ℝ) {D q : ℕ} {s : Finset ℕ}
    (hqs : q ∉ s) (hqprime : q.Prime) (hqD : q < D)
    (hqmin : ∀ p ∈ s, q ≤ p) :
    lowerRosserSetWeight D s +
        nu q * lowerRosserSetWeight D (insert q s) =
      (1 - nu q) * lowerRosserSetWeight D s -
        if LowerRosserBoundarySet D q s then nu q else 0 := by
  by_cases hactive : s.prod id < D ∧ LowerRosserAdmissibleSet D s
  · by_cases heven : Even s.card
    · have hins : (insert q s).prod id < D ∧
          LowerRosserAdmissibleSet D (insert q s) :=
        ⟨wu206_prod_insert_min_lt_of_lowerRosserAdmissibleSet_even
            hqs hqprime hqD hqmin hactive.2 heven,
          wu206_lowerRosserAdmissibleSet_insert_min_of_even
            hqs hqmin hactive.2 heven⟩
      have hodd : ¬Even (insert q s).card := by
        rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
        exact not_not_intro heven
      have hboundary : ¬LowerRosserBoundarySet D q s :=
        fun hb ↦ hb.1 heven
      have hsprod : ∏ x ∈ s, x < D := by simpa using hactive.1
      have hinsprod : ∏ x ∈ insert q s, x < D := by simpa using hins.1
      simp [lowerRosserSetWeight, hsprod, hinsprod, hactive.2, hins.2,
        heven, hodd, hboundary]
      ring
    · exact lowerRosserSetWeight_insert_min_pair
        nu hqs hqprime hqmin heven hactive
  · have hins : ¬((insert q s).prod id < D ∧
          LowerRosserAdmissibleSet D (insert q s)) := by
      intro ha
      apply hactive
      refine ⟨?_, wu206_lowerRosserAdmissibleSet_of_insert_min hqs hqmin ha.2⟩
      exact lt_of_le_of_lt (by
        rw [Finset.prod_insert hqs]
        exact Nat.le_mul_of_pos_left (s.prod id) hqprime.pos) ha.1
    have hboundary : ¬LowerRosserBoundarySet D q s :=
      fun hb ↦ hactive ⟨hb.2.1, hb.2.2.1⟩
    have hactive' : ¬((∏ x ∈ s, x) < D ∧
        LowerRosserAdmissibleSet D s) := by simpa using hactive
    have hins' : ¬((∏ x ∈ insert q s, x) < D ∧
        LowerRosserAdmissibleSet D (insert q s)) := by simpa using hins
    simp [lowerRosserSetWeight, hactive', hins', hboundary]

theorem lowerRosserSetDensitySum_insert_min
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ}
    (hqP : q ∉ P) (hqprime : q.Prime) (hqD : q < D)
    (hqmin : ∀ p ∈ P, q ≤ p) :
    lowerRosserSetDensitySum nu D (insert q P) =
      (1 - nu q) * lowerRosserSetDensitySum nu D P -
        nu q * ∑ s ∈ P.powerset.filter (LowerRosserBoundarySet D q),
          ∏ p ∈ s, nu p := by
  unfold lowerRosserSetDensitySum
  rw [Finset.sum_powerset_insert hqP, ← Finset.sum_add_distrib]
  calc
    _ = ∑ s ∈ P.powerset,
        (((1 - nu q) * lowerRosserSetWeight D s -
          if LowerRosserBoundarySet D q s then nu q else 0) *
          ∏ p ∈ s, nu p) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hsub : s ⊆ P := Finset.mem_powerset.mp hs
      have hqs : q ∉ s := fun h ↦ hqP (hsub h)
      rw [Finset.prod_insert hqs]
      calc
        _ = (lowerRosserSetWeight D s +
              nu q * lowerRosserSetWeight D (insert q s)) *
              ∏ p ∈ s, nu p := by ring
        _ = _ := by
          rw [lowerRosserSetWeight_insert_min_pair_all nu hqs hqprime hqD
            (fun p hp ↦ hqmin p (hsub hp))]
    _ = (1 - nu q) *
          ∑ s ∈ P.powerset,
            lowerRosserSetWeight D s * ∏ p ∈ s, nu p -
        nu q * ∑ s ∈ P.powerset.filter (LowerRosserBoundarySet D q),
          ∏ p ∈ s, nu p := by
      rw [Finset.mul_sum]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro s hs
        ring
      · rw [Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s hs
        split <;> simp_all

noncomputable def lowerRosserSetRelativeDensity
    (nu : ℕ → ℝ) (D : ℕ) (P : Finset ℕ) : ℝ :=
  lowerRosserSetDensitySum nu D P / ∏ p ∈ P, (1 - nu p)

theorem lowerRosserSetRelativeDensity_empty
    (nu : ℕ → ℝ) {D : ℕ} (hD : 1 < D) :
    lowerRosserSetRelativeDensity nu D ∅ = 1 := by
  simp [lowerRosserSetRelativeDensity, lowerRosserSetDensitySum,
    lowerRosserSetWeight, LowerRosserAdmissibleSet, hD]

theorem lowerRosserSetDensitySum_insert_min_cube
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ}
    (hqP : q ∉ P) (hqprime : q.Prime) (hqD : q < D)
    (hqmin : ∀ p ∈ P, q ≤ p) :
    lowerRosserSetDensitySum nu D (insert q P) =
      (1 - nu q) * lowerRosserSetDensitySum nu D P -
        nu q * ∑ s ∈ P.powerset.filter (fun s ↦
          ¬Even s.card ∧ s.prod id < D ∧
            LowerRosserAdmissibleSet D s ∧ D ≤ s.prod id * q ^ 3),
          ∏ p ∈ s, nu p := by
  rw [lowerRosserSetDensitySum_insert_min nu hqP hqprime hqD hqmin]
  have hfilter :
      P.powerset.filter (LowerRosserBoundarySet D q) =
        P.powerset.filter (fun s ↦
          ¬Even s.card ∧ s.prod id < D ∧
            LowerRosserAdmissibleSet D s ∧ D ≤ s.prod id * q ^ 3) := by
    apply Finset.filter_congr
    intro s hs
    have hsub : s ⊆ P := Finset.mem_powerset.mp hs
    exact lowerRosserBoundarySet_iff_cube_le
      (fun h ↦ hqP (hsub h)) hqprime (fun p hp ↦ hqmin p (hsub hp))
  rw [hfilter]

noncomputable def lowerRosserBoundaryMass
    (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ s ∈ P.powerset.filter (fun s ↦
      ¬Even s.card ∧ s.prod id < D ∧
        LowerRosserAdmissibleSet D s ∧ D ≤ s.prod id * q ^ 3),
    ∏ p ∈ s, nu p

noncomputable def lowerRosserBoundaryAccum
    (nu : ℕ → ℝ) (D : ℕ) (P : Finset ℕ) : List ℕ → ℝ
  | [] => 0
  | q :: qs =>
      (1 - nu q) * lowerRosserBoundaryAccum nu D P qs +
        nu q * lowerRosserBoundaryMass nu D q (qs.foldr insert P)

private theorem wu206_mem_foldr_insert_iff {x : ℕ} {P : Finset ℕ} :
    ∀ qs : List ℕ, x ∈ qs.foldr insert P ↔ x ∈ P ∨ x ∈ qs
  | [] => by simp
  | q :: qs => by
      rw [List.foldr_cons]
      simp only [Finset.mem_insert, wu206_mem_foldr_insert_iff qs, List.mem_cons]
      aesop

theorem lowerRosserSetDensitySum_foldr_insert
    (nu : ℕ → ℝ) (D : ℕ) (P : Finset ℕ) (qs : List ℕ)
    (hprime : ∀ q ∈ qs, q.Prime)
    (hD : ∀ q ∈ qs, q < D)
    (hordered : qs.Pairwise (· < ·))
    (hdisjoint : ∀ q ∈ qs, q ∉ P)
    (hbase : ∀ q ∈ qs, ∀ p ∈ P, q ≤ p) :
    lowerRosserSetDensitySum nu D (qs.foldr insert P) =
      (qs.map (fun q ↦ 1 - nu q)).prod * lowerRosserSetDensitySum nu D P -
        lowerRosserBoundaryAccum nu D P qs := by
  induction qs with
  | nil => simp [lowerRosserBoundaryAccum]
  | cons q qs ih =>
      have hord := List.pairwise_cons.mp hordered
      have hqnot : q ∉ qs.foldr insert P := by
        rw [wu206_mem_foldr_insert_iff]
        rintro (hqP | hq)
        · exact hdisjoint q (by simp) hqP
        · exact (Nat.lt_irrefl q) (hord.1 q hq)
      have hqmin : ∀ p ∈ qs.foldr insert P, q ≤ p := by
        intro p hp
        rw [wu206_mem_foldr_insert_iff] at hp
        rcases hp with hp | hp
        · exact hbase q (by simp) p hp
        · exact (hord.1 p hp).le
      have ih' := ih
        (fun r hr ↦ hprime r (by simp [hr]))
        (fun r hr ↦ hD r (by simp [hr]))
        hord.2
        (fun r hr ↦ hdisjoint r (by simp [hr]))
        (fun r hr p hp ↦ hbase r (by simp [hr]) p hp)
      rw [List.foldr_cons,
        lowerRosserSetDensitySum_insert_min_cube nu hqnot
          (hprime q (by simp)) (hD q (by simp)) hqmin,
        ih']
      simp only [List.map_cons, List.prod_cons, lowerRosserBoundaryAccum,
        lowerRosserBoundaryMass]
      ring

theorem mainSum_lowerRosserWeight_eq_setDensitySum
    (S : BoundingSieve) (D : ℕ) :
    S.mainSum (lowerRosserWeight S.prodPrimes D) =
      lowerRosserSetDensitySum S.nu D S.prodPrimes.primeFactors := by
  unfold BoundingSieve.mainSum lowerRosserSetDensitySum
  rw [Internal.sum_divisors_eq_sum_primeFactors_powerset S.prodPrimes_squarefree]
  apply Finset.sum_congr rfl
  intro s hs
  have hsub : s ⊆ S.prodPrimes.primeFactors :=
    Finset.mem_powerset.mp hs
  have hdiv : s.prod id ∣ S.prodPrimes := by
    rw [← Nat.prod_primeFactors_of_squarefree S.prodPrimes_squarefree]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s S.prodPrimes.primeFactors id hsub
  have hprime : ∀ p ∈ s, p.Prime :=
    fun p hp ↦ Nat.prime_of_mem_primeFactors (hsub hp)
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  rw [wu206_lowerRosserWeight_prod_eq_setWeight S.prodPrimes_squarefree hsub,
    ← S.prod_primeFactors_nu hdiv, hpf]

theorem abs_lowerRosserWeight_le_one (P D d : ℕ) :
    |lowerRosserWeight P D d| ≤ 1 := by
  unfold lowerRosserWeight
  split
  · split <;> norm_num
  · norm_num

theorem lowerRosserWeight_dvd {P D d : ℕ}
    (h : lowerRosserWeight P D d ≠ 0) : d ∣ P := by
  unfold lowerRosserWeight at h
  split at h
  · exact (Nat.mem_divisors.mp ‹d ∈ P.divisors ∧ d < D ∧ LowerRosserAdmissible D d›.1).1
  · simp at h

theorem lowerRosserWeight_lt_level {P D d : ℕ}
    (h : lowerRosserWeight P D d ≠ 0) : d < D := by
  unfold lowerRosserWeight at h
  split at h
  · exact ‹d ∈ P.divisors ∧ d < D ∧ LowerRosserAdmissible D d›.2.1
  · simp at h

def IsLowerRosserCertificate (P D : ℕ) : Prop :=
  IsLowerMoebiusOn P (lowerRosserWeight P D)

theorem lowerRosserWeight_certificate {P D : ℕ} (hP : Squarefree P)
    (hP0 : P ≠ 0) (hD : ∀ p ∈ P.primeFactors, p < D) :
    IsLowerRosserCertificate P D := by
  intro n hn
  have hnSquarefree : Squarefree n := Squarefree.squarefree_of_dvd hn hP
  rw [Internal.sum_divisors_eq_sum_primeFactors_powerset hnSquarefree]
  by_cases hn1 : n = 1
  · subst n
    simp only [Nat.primeFactors_one, Finset.powerset_empty,
      Finset.sum_singleton, Finset.prod_empty]
    unfold lowerRosserWeight
    split <;> norm_num
  · rw [ite_eq_right hn1]
    have hnFactors : n.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rcases Nat.primeFactors_eq_empty.mp hempty with hn0 | hn_one
      · exact hnSquarefree.ne_zero hn0
      · exact hn1 hn_one
    have hsub : n.primeFactors ⊆ P.primeFactors :=
      Nat.primeFactors_mono hn hP0
    calc
      ∑ s ∈ n.primeFactors.powerset, lowerRosserWeight P D (s.prod id) =
          ∑ s ∈ n.primeFactors.powerset, lowerRosserSetWeight D s := by
        apply Finset.sum_congr rfl
        intro s hs
        exact wu206_lowerRosserWeight_prod_eq_setWeight hP
          ((Finset.mem_powerset.mp hs).trans hsub)
      _ ≤ 0 := wu206_sum_lowerRosserSetWeight_nonpos hnFactors
        (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
        (fun p hp ↦ hD p (hsub hp))

theorem lowerRosserWeight_divisor_sum {P D n : ℕ}
    (hcert : IsLowerRosserCertificate P D) (hn : n ∣ P) :
    ∑ d ∈ n.divisors, lowerRosserWeight P D d ≤ if n = 1 then 1 else 0 :=
  hcert n hn

end MathlibNt.SieveTheory.LinearSieve

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.RosserChains

namespace MathlibNt.SieveTheory.LinearSieve

open Real BoundingSieve

open scoped Classical

def UpperRosserAdmissibleSet (D : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, ¬Even ((s.filter (fun q => p ≤ q)).card) →
    (s.filter (fun q => p ≤ q)).prod id * p ^ 2 < D

def UpperRosserAdmissible (D d : ℕ) : Prop :=
  UpperRosserAdmissibleSet D d.primeFactors

noncomputable def upperRosserSetWeight (D : ℕ) (s : Finset ℕ) : ℝ :=
  if s.prod id < D ∧ UpperRosserAdmissibleSet D s then
    if Even s.card then 1 else -1
  else 0

def UpperRosserBoundarySet (D q : ℕ) (s : Finset ℕ) : Prop :=
  Even s.card ∧
    s.prod id < D ∧ UpperRosserAdmissibleSet D s ∧
    ¬((insert q s).prod id < D ∧
      UpperRosserAdmissibleSet D (insert q s))

theorem sorted_prefix_toFinset_eq_filter_ge (s : Finset ℕ) (i : ℕ)
    (hi : i < (s.sort (· ≥ ·)).length) :
    ((s.sort (· ≥ ·)).take (i + 1)).toFinset =
      s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q) := by
  symm
  have hl := Finset.sortedGT_sort s
  ext x
  simp only [Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨hxs, hix⟩
    have hxl : x ∈ s.sort (· ≥ ·) := (Finset.mem_sort (· ≥ ·)).mpr hxs
    obtain ⟨j, hjlen, hjx⟩ := List.mem_iff_getElem.mp hxl
    have hji : j ≤ i := by
      by_contra hnot
      have hij : i < j := by omega
      have hrel := hl.getElem_gt_getElem_of_lt
        (i := j) (j := i) (hi := hjlen) (hj := hi) hij
      rw [hjx] at hrel
      exact (not_lt_of_ge hix) hrel
    rw [List.mem_take_iff_getElem]
    exact ⟨j, lt_min (by omega) hjlen, hjx⟩
  · intro hx
    rw [List.mem_take_iff_getElem] at hx
    obtain ⟨j, hj, hjx⟩ := hx
    have hjlen : j < (s.sort (· ≥ ·)).length :=
      lt_of_lt_of_le hj (Nat.min_le_right _ _)
    have hxs : x ∈ s := (Finset.mem_sort (· ≥ ·)).mp <| by
      rw [← hjx]
      exact List.getElem_mem hjlen
    refine ⟨hxs, ?_⟩
    have hji : j ≤ i := by
      have : j < i + 1 := lt_of_lt_of_le hj (Nat.min_le_left _ _)
      omega
    rcases hji.eq_or_lt with rfl | hji
    · exact hjx.le
    · have hrel := hl.getElem_gt_getElem_of_lt
        (i := i) (j := j) (hi := hi) (hj := hjlen) hji
      rw [hjx] at hrel
      exact hrel.le

private theorem wu207_sorted_prefix_card_eq_filter_ge (s : Finset ℕ) (i : ℕ)
    (hi : i < (s.sort (· ≥ ·)).length) :
    (s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q)).card = i + 1 := by
  rw [← sorted_prefix_toFinset_eq_filter_ge s i hi,
    List.toFinset_card_of_nodup (Finset.sort_nodup s (· ≥ ·)).take,
    List.length_take]
  exact Nat.min_eq_left (by omega)

theorem sorted_prefix_prod_eq_filter_ge (s : Finset ℕ) (i : ℕ)
    (hi : i < (s.sort (· ≥ ·)).length) :
    (s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q)).prod id =
      ((s.sort (· ≥ ·)).take i).prod * (s.sort (· ≥ ·))[i] := by
  rw [← sorted_prefix_toFinset_eq_filter_ge s i hi]
  rw [List.prod_toFinset id (Finset.sort_nodup s (· ≥ ·)).take]
  simp only [List.map_id_fun, id_eq]
  rw [← List.take_concat_get hi, List.prod_concat]

theorem upperRosserAdmissibleSet_iff_sorted_prefix_cube_lt
    {D : ℕ} {s : Finset ℕ} :
    UpperRosserAdmissibleSet D s ↔
      ∀ i (hi : i < (s.sort (· ≥ ·)).length), Even i →
        ((s.sort (· ≥ ·)).take i).prod *
          (s.sort (· ≥ ·))[i] ^ 3 < D := by
  constructor
  · intro hs i hi heven
    let p := (s.sort (· ≥ ·))[i]
    have hp : p ∈ s :=
      (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi)
    have hcard : (s.filter (fun q => p ≤ q)).card = i + 1 :=
      wu207_sorted_prefix_card_eq_filter_ge s i hi
    have hodd : ¬Even (s.filter (fun q => p ≤ q)).card := by
      rw [hcard]
      intro h
      exact (Nat.even_add_one.mp h) heven
    have htest := hs p hp hodd
    rw [sorted_prefix_prod_eq_filter_ge s i hi] at htest
    simpa [p, pow_succ, mul_assoc, mul_comm, mul_left_comm] using htest
  · intro hs p hp hodd
    have hpl : p ∈ s.sort (· ≥ ·) := (Finset.mem_sort (· ≥ ·)).mpr hp
    obtain ⟨i, hi, hip⟩ := List.mem_iff_getElem.mp hpl
    have hcard : (s.filter (fun q => p ≤ q)).card = i + 1 := by
      rw [← hip]
      exact wu207_sorted_prefix_card_eq_filter_ge s i hi
    have heven : Even i := by
      by_contra hiOdd
      apply hodd
      rw [hcard, Nat.even_add_one]
      exact hiOdd
    have htest := hs i hi heven
    subst p
    rw [sorted_prefix_prod_eq_filter_ge s i hi]
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using htest

theorem lowerRosserAdmissibleSet_iff_sorted_prefix_cube_lt
    {D : ℕ} {s : Finset ℕ} :
    LowerRosserAdmissibleSet D s ↔
      ∀ i (hi : i < (s.sort (· ≥ ·)).length), ¬Even i →
        ((s.sort (· ≥ ·)).take i).prod *
          (s.sort (· ≥ ·))[i] ^ 3 < D := by
  constructor
  · intro hs i hi hodd
    let p := (s.sort (· ≥ ·))[i]
    have hp : p ∈ s :=
      (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi)
    have hcard : (s.filter (fun q => p ≤ q)).card = i + 1 :=
      wu207_sorted_prefix_card_eq_filter_ge s i hi
    have heven : Even (s.filter (fun q => p ≤ q)).card := by
      rw [hcard, Nat.even_add_one]
      exact hodd
    have htest := hs p hp heven
    rw [sorted_prefix_prod_eq_filter_ge s i hi] at htest
    simpa [p, pow_succ, mul_assoc, mul_comm, mul_left_comm] using htest
  · intro hs p hp heven
    have hpl : p ∈ s.sort (· ≥ ·) := (Finset.mem_sort (· ≥ ·)).mpr hp
    obtain ⟨i, hi, hip⟩ := List.mem_iff_getElem.mp hpl
    have hcard : (s.filter (fun q => p ≤ q)).card = i + 1 := by
      rw [← hip]
      exact wu207_sorted_prefix_card_eq_filter_ge s i hi
    have hodd : ¬Even i := by
      rw [hcard, Nat.even_add_one] at heven
      exact heven
    have htest := hs i hi hodd
    subst p
    rw [sorted_prefix_prod_eq_filter_ge s i hi]
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using htest

def LowerRosserBoundaryChain (D q : ℕ) (l : List ℕ) : Prop :=
  l.SortedGT ∧ ¬Even l.length ∧ l.prod < D ∧
    (∀ i : Fin l.length, ¬Even i.val →
      (l.take i.val).prod * (l.get i) ^ 3 < D) ∧
    D ≤ l.prod * q ^ 3

theorem lowerRosserBoundarySet_iff_sorted_chain
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ s, q ≤ p) :
    LowerRosserBoundarySet D q s ↔
      LowerRosserBoundaryChain D q (s.sort (· ≥ ·)) := by
  rw [lowerRosserBoundarySet_iff_cube_le hqs hqprime hqmin]
  have hprod : (s.sort (· ≥ ·)).prod = s.prod id := by
    simpa using
      (List.prod_toFinset id (Finset.sort_nodup s (· ≥ ·))).symm
  constructor
  · rintro ⟨hodd, hprodD, hadm, hcube⟩
    refine ⟨Finset.sortedGT_sort s, ?_, ?_, ?_, ?_⟩
    · simpa using hodd
    · simpa [hprod] using hprodD
    · intro i hi
      exact lowerRosserAdmissibleSet_iff_sorted_prefix_cube_lt.mp hadm
        i.val i.isLt hi
    · simpa [hprod] using hcube
  · rintro ⟨hsorted, hodd, hprodD, hadm, hcube⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using hodd
    · simpa [hprod] using hprodD
    · apply lowerRosserAdmissibleSet_iff_sorted_prefix_cube_lt.mpr
      intro i hi hiOdd
      exact hadm ⟨i, hi⟩ hiOdd
    · simpa [hprod] using hcube

def UpperRosserBoundaryChain (D q : ℕ) (l : List ℕ) : Prop :=
  l.SortedGT ∧ Even l.length ∧ l.prod < D ∧
    (∀ i : Fin l.length, Even i.val →
      (l.take i.val).prod * (l.get i) ^ 3 < D) ∧
    D ≤ l.prod * q ^ 3

private theorem wu207_lt_ceilDiv_iff_mul_lt_nat
    {D c n : ℕ} (hc : 0 < c) :
    n < D ⌈/⌉ c ↔ c * n < D := by
  rw [← not_le, ceilDiv_le_iff_le_mul hc]
  omega

theorem lowerRosserBoundaryChain_singleton_iff {D q p : ℕ} :
    LowerRosserBoundaryChain D q [p] ↔
      p < D ∧ D ≤ p * q ^ 3 := by
  constructor
  · rintro ⟨_, _, hprod, _, hterminal⟩
    simpa using And.intro hprod hterminal
  · rintro ⟨hpD, hterminal⟩
    refine ⟨?_, by simp, by simpa using hpD, ?_, by simpa using hterminal⟩
    · intro i j hij
      fin_cases i; fin_cases j
      simp at hij
    · intro i hiOdd
      fin_cases i
      simp at hiOdd

theorem lowerRosserBoundaryChain_cons_cons_iff
    {D q p₀ p₁ : ℕ} {xs : List ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) :
    LowerRosserBoundaryChain D q (p₀ :: p₁ :: xs) ↔
      p₁ < p₀ ∧ (∀ p ∈ xs, p < p₁) ∧ p₀ * p₁ ^ 3 < D ∧
        LowerRosserBoundaryChain (D ⌈/⌉ (p₀ * p₁)) q xs := by
  have hc : 0 < p₀ * p₁ := Nat.mul_pos hp₀ hp₁
  constructor
  · rintro ⟨hsorted, hodd, hprod, hprefix, hterminal⟩
    have hpw := List.sortedGT_iff_pairwise.mp hsorted
    simp only [List.pairwise_cons] at hpw
    refine ⟨hpw.1 p₁ (by simp), hpw.2.1, ?_, ?_⟩
    · have h := hprefix ⟨1, by simp⟩ (by norm_num)
      simpa using h
    · refine ⟨List.sortedGT_iff_pairwise.mpr hpw.2.2, ?_, ?_, ?_, ?_⟩
      · simpa [Nat.even_add] using hodd
      · apply (wu207_lt_ceilDiv_iff_mul_lt_nat hc).2
        simpa [mul_assoc] using hprod
      · intro i hiOdd
        let j : Fin (p₀ :: p₁ :: xs).length :=
          ⟨i.val + 2, by simp⟩
        have hjOdd : ¬Even j.val := by
          simpa [j, Nat.even_add] using hiOdd
        have h := hprefix j hjOdd
        apply (wu207_lt_ceilDiv_iff_mul_lt_nat hc).2
        simpa [j, mul_assoc] using h
      · apply (ceilDiv_le_iff_le_mul hc).2
        simpa [mul_assoc] using hterminal
  · rintro ⟨h10, hxs1, hhead, hsorted, hodd, hprod, hprefix, hterminal⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.sortedGT_iff_pairwise, List.pairwise_cons, List.pairwise_cons,
        ← List.sortedGT_iff_pairwise]
      constructor
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact h10
        · exact (hxs1 p hp).trans h10
      · exact ⟨hxs1, hsorted⟩
    · simpa [Nat.even_add] using hodd
    · have h := (wu207_lt_ceilDiv_iff_mul_lt_nat hc).1 hprod
      simpa [mul_assoc] using h
    · intro i hiOdd
      rcases i with ⟨i, hi⟩
      cases i with
      | zero => simp at hiOdd
      | succ i =>
          cases i with
          | zero => simpa using hhead
          | succ i =>
              let j : Fin xs.length := ⟨i, by simp at hi; omega⟩
              have hjOdd : ¬Even j.val := by
                simpa [j, Nat.even_add] using hiOdd
              have h := (wu207_lt_ceilDiv_iff_mul_lt_nat hc).1 (hprefix j hjOdd)
              simpa [j, mul_assoc] using h
    · have h := (ceilDiv_le_iff_le_mul hc).1 hterminal
      simpa [mul_assoc] using h

noncomputable def lowerRosserBoundaryChains
    (D q : ℕ) (P : Finset ℕ) : Finset (List ℕ) :=
  (P.powerset.filter (LowerRosserBoundarySet D q)).image
    (fun s => s.sort (· ≥ ·))

theorem mem_lowerRosserBoundaryChains_iff
    {D q : ℕ} {P : Finset ℕ} (hqs : q ∉ P) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p) {l : List ℕ} :
    l ∈ lowerRosserBoundaryChains D q P ↔
      l.Nodup ∧ l.SortedGT ∧ l.toFinset ⊆ P ∧
        LowerRosserBoundaryChain D q l := by
  constructor
  · intro hl
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hl
    have hup := Finset.mem_filter.mp hu
    refine ⟨Finset.sort_nodup u (· ≥ ·), Finset.sortedGT_sort u, ?_, ?_⟩
    · simpa using Finset.mem_powerset.mp hup.1
    · exact (lowerRosserBoundarySet_iff_sorted_chain
        (fun hqu => hqs (Finset.mem_powerset.mp hup.1 hqu)) hqprime
        (fun p hp => hqmin p (Finset.mem_powerset.mp hup.1 hp))).mp hup.2
  · rintro ⟨hnodup, hsorted, hsub, hchain⟩
    let u := l.toFinset
    have hsort : u.sort (· ≥ ·) = l :=
      (List.toFinset_sort (r := (· ≥ ·)) hnodup).mpr
        hsorted.sortedGE.pairwise
    apply Finset.mem_image.mpr
    refine ⟨u, ?_, hsort⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hsub, ?_⟩
    apply (lowerRosserBoundarySet_iff_sorted_chain
      (fun hqu => hqs (hsub hqu)) hqprime
      (fun p hp => hqmin p (hsub hp))).mpr
    rw [hsort]
    exact hchain

theorem sum_lowerRosserBoundary_eq_sum_chains
    (D q : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) :
    ∑ u ∈ P.powerset.filter (LowerRosserBoundarySet D q),
        ∏ p ∈ u, w p =
      ∑ l ∈ lowerRosserBoundaryChains D q P, (l.map w).prod := by
  rw [lowerRosserBoundaryChains, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro u hu
    simpa using List.prod_toFinset w (Finset.sort_nodup u (· ≥ ·))
  · intro u hu v hv huv
    have := congrArg List.toFinset huv
    simpa using this

theorem lowerRosserBoundaryChains_exists_unique_depth
    {D q : ℕ} {P : Finset ℕ} {l : List ℕ}
    (hl : l ∈ lowerRosserBoundaryChains D q P) :
    ∃! k : ℕ, l.length = 2 * k + 1 := by
  have hodd : ¬Even l.length := by
    unfold lowerRosserBoundaryChains at hl
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hl
    simpa using (Finset.mem_filter.mp hs).2.1
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
  refine ⟨k, hk, ?_⟩
  intro j hj
  omega

noncomputable def lowerRosserBoundaryChainsFixedPairDepth0Density
    (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ l ∈ (lowerRosserBoundaryChains D q P).filter
      (fun l => l.length = 2 * k + 1),
    (l.map nu).prod

theorem lowerRosserBoundaryChainsFixedPairDepth0Density_zero
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ}
    (hqs : q ∉ P) (hqprime : q.Prime) (hqmin : ∀ p ∈ P, q ≤ p) :
    lowerRosserBoundaryChainsFixedPairDepth0Density nu D q P 0 =
      ∑ p ∈ P.filter (fun p => p < D ∧ D ≤ p * q ^ 3), nu p := by
  classical
  have hcarrier :
      (lowerRosserBoundaryChains D q P).filter
          (fun l => l.length = 2 * 0 + 1) =
        (P.filter (fun p => p < D ∧ D ≤ p * q ^ 3)).image
          (fun p => [p]) := by
    ext l
    constructor
    · intro hl
      have hparts := Finset.mem_filter.mp hl
      have hlen : l.length = 1 := by simpa using hparts.2
      have hshape : ∃ p, l = [p] := by
        cases l with
        | nil => simp at hlen
        | cons p tail =>
            cases tail with
            | nil => exact ⟨p, rfl⟩
            | cons p' tail' => simp at hlen
      obtain ⟨p, rfl⟩ := hshape
      have hmem := (mem_lowerRosserBoundaryChains_iff hqs hqprime hqmin).1 hparts.1
      apply Finset.mem_image.mpr
      refine ⟨p, ?_, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨hmem.2.2.1 (by simp), ?_⟩
      exact lowerRosserBoundaryChain_singleton_iff.mp hmem.2.2.2
    · intro hl
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
      have hp' := Finset.mem_filter.mp hp
      apply Finset.mem_filter.mpr
      refine ⟨(mem_lowerRosserBoundaryChains_iff hqs hqprime hqmin).2 ?_, by simp⟩
      have hchain := lowerRosserBoundaryChain_singleton_iff.mpr hp'.2
      refine ⟨by simp, hchain.1, ?_, hchain⟩
      simpa using hp'.1
  rw [lowerRosserBoundaryChainsFixedPairDepth0Density, hcarrier,
    Finset.sum_image]
  · simp
  · intro p hp r hr hpr
    simpa using hpr

theorem mem_lowerRosserBoundaryChains_fixedPairDepth0_succ_iff
    {D q : ℕ} {P : Finset ℕ} (hqs : q ∉ P)
    (hqprime : q.Prime) (hprime : ∀ p ∈ P, p.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p) {l : List ℕ} (k : ℕ) :
    l ∈ (lowerRosserBoundaryChains D q P).filter
          (fun l => l.length = 2 * (k + 1) + 1) ↔
      ∃ p₀ ∈ P, ∃ p₁ ∈ P, p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D ∧
        ∃ xs, l = p₀ :: p₁ :: xs ∧
          xs ∈ (lowerRosserBoundaryChains (D ⌈/⌉ (p₀ * p₁)) q
            (P.filter (fun p => p < p₁))).filter
              (fun xs => xs.length = 2 * k + 1) := by
  constructor
  · intro hl
    have hmem := (mem_lowerRosserBoundaryChains_iff hqs hqprime hqmin).1
      (Finset.mem_filter.mp hl).1
    have hlen := (Finset.mem_filter.mp hl).2
    cases l with
    | nil => simp at hlen
    | cons p₀ tail =>
        cases tail with
        | nil =>
            simp only [List.length_cons, List.length_nil] at hlen
            omega
        | cons p₁ xs =>
            have hp₀P : p₀ ∈ P := hmem.2.2.1 (by simp)
            have hp₁P : p₁ ∈ P := hmem.2.2.1 (by simp)
            have hrec := (lowerRosserBoundaryChain_cons_cons_iff
              (hprime p₀ hp₀P).pos (hprime p₁ hp₁P).pos).1 hmem.2.2.2
            refine ⟨p₀, hp₀P, p₁, hp₁P, hrec.1, hrec.2.2.1, xs, rfl, ?_⟩
            apply Finset.mem_filter.mpr
            refine ⟨(mem_lowerRosserBoundaryChains_iff ?_ hqprime ?_).2 ?_, ?_⟩
            · intro hq
              exact hqs (Finset.mem_filter.mp hq).1
            · intro p hp
              exact hqmin p (Finset.mem_filter.mp hp).1
            · refine ⟨hmem.1.of_cons.of_cons, hrec.2.2.2.1, ?_, hrec.2.2.2⟩
              intro p hp
              exact Finset.mem_filter.mpr
                ⟨hmem.2.2.1 (by simp [hp]), hrec.2.1 p (by simpa using hp)⟩
            · simp only [List.length_cons] at hlen
              omega
  · rintro ⟨p₀, hp₀P, p₁, hp₁P, h10, hhead, xs, rfl, hxs⟩
    have hxsMem := (mem_lowerRosserBoundaryChains_iff
      (by
        intro hq
        exact hqs (Finset.mem_filter.mp hq).1)
      hqprime
      (fun p hp => hqmin p (Finset.mem_filter.mp hp).1)).1
        (Finset.mem_filter.mp hxs).1
    have hxslt : ∀ p ∈ xs, p < p₁ := by
      intro p hp
      exact (Finset.mem_filter.mp (hxsMem.2.2.1 (by simpa using hp))).2
    have hchain : LowerRosserBoundaryChain D q (p₀ :: p₁ :: xs) :=
      (lowerRosserBoundaryChain_cons_cons_iff
        (hprime p₀ hp₀P).pos (hprime p₁ hp₁P).pos).2
          ⟨h10, hxslt, hhead, hxsMem.2.2.2⟩
    apply Finset.mem_filter.mpr
    refine ⟨(mem_lowerRosserBoundaryChains_iff hqs hqprime hqmin).2 ?_, ?_⟩
    · refine ⟨?_, hchain.1, ?_, hchain⟩
      · simp only [List.nodup_cons]
        constructor
        · intro hp₀
          simp only [List.mem_cons] at hp₀
          rcases hp₀ with rfl | hp₀
          · exact (Nat.ne_of_gt h10) rfl
          · exact (Nat.ne_of_gt ((hxslt p₀ hp₀).trans h10)) rfl
        · constructor
          · exact fun hp₁ => (Nat.ne_of_gt (hxslt p₁ hp₁)) rfl
          · exact hxsMem.1
      · intro p hp
        simp only [List.mem_toFinset, List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · exact hp₀P
        · exact hp₁P
        · exact (Finset.mem_filter.mp (hxsMem.2.2.1 (by simpa using hp))).1
    · have hlen := (Finset.mem_filter.mp hxs).2
      simp only [List.length_cons]
      omega

theorem lowerRosserBoundaryChainsFixedPairDepth0Density_succ
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ} (hqs : q ∉ P)
    (hqprime : q.Prime) (hprime : ∀ p ∈ P, p.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p) (k : ℕ) :
    lowerRosserBoundaryChainsFixedPairDepth0Density nu D q P (k + 1) =
      ∑ p₀ ∈ P,
        ∑ p₁ ∈ P.filter (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
          nu p₀ * nu p₁ *
            lowerRosserBoundaryChainsFixedPairDepth0Density nu
              (D ⌈/⌉ (p₀ * p₁)) q (P.filter (fun p => p < p₁)) k := by
  classical
  let A := (lowerRosserBoundaryChains D q P).filter
    (fun l => l.length = 2 * (k + 1) + 1)
  let B : Finset (Σ _p₀ : ℕ, Σ _p₁ : ℕ, List ℕ) :=
    P.sigma fun p₀ =>
      (P.filter (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D)).sigma fun p₁ =>
        (lowerRosserBoundaryChains (D ⌈/⌉ (p₀ * p₁)) q
          (P.filter (fun p => p < p₁))).filter
            (fun xs => xs.length = 2 * k + 1)
  let encode : List ℕ → (Σ _p₀ : ℕ, Σ _p₁ : ℕ, List ℕ) := fun l =>
    match l with
    | p₀ :: p₁ :: xs => ⟨p₀, ⟨p₁, xs⟩⟩
    | _ => ⟨0, ⟨0, []⟩⟩
  let decode : (Σ _p₀ : ℕ, Σ _p₁ : ℕ, List ℕ) → List ℕ := fun b =>
    b.1 :: b.2.1 :: b.2.2
  have hsum :
      ∑ l ∈ A, (l.map nu).prod =
        ∑ b ∈ B, nu b.1 * nu b.2.1 * (b.2.2.map nu).prod := by
    apply Finset.sum_bij' (fun l _ => encode l) (fun b _ => decode b)
    · intro l hl
      have hdecomp := (mem_lowerRosserBoundaryChains_fixedPairDepth0_succ_iff
        hqs hqprime hprime hqmin k).1 (by simpa [A] using hl)
      rcases hdecomp with ⟨p₀, hp₀, p₁, hp₁, h10, hhead, xs, rfl, hxs⟩
      simpa [encode, B, h10, hhead, hp₀, hp₁] using hxs
    · rintro ⟨p₀, p₁, xs⟩ hb
      simp only [B, Finset.mem_sigma, Finset.mem_filter] at hb
      exact (mem_lowerRosserBoundaryChains_fixedPairDepth0_succ_iff
        hqs hqprime hprime hqmin k).2
          ⟨p₀, hb.1, p₁, hb.2.1.1, hb.2.1.2.1, hb.2.1.2.2,
            xs, rfl, Finset.mem_filter.mpr hb.2.2⟩
    · intro l hl
      have hdecomp := (mem_lowerRosserBoundaryChains_fixedPairDepth0_succ_iff
        hqs hqprime hprime hqmin k).1 (by simpa [A] using hl)
      rcases hdecomp with ⟨p₀, hp₀, p₁, hp₁, h10, hhead, xs, rfl, hxs⟩
      rfl
    · rintro ⟨p₀, p₁, xs⟩ hb
      rfl
    · intro l hl
      have hdecomp := (mem_lowerRosserBoundaryChains_fixedPairDepth0_succ_iff
        hqs hqprime hprime hqmin k).1 (by simpa [A] using hl)
      rcases hdecomp with ⟨p₀, hp₀, p₁, hp₁, h10, hhead, xs, rfl, hxs⟩
      simp [encode, mul_assoc]
  rw [lowerRosserBoundaryChainsFixedPairDepth0Density]
  change ∑ l ∈ A, (l.map nu).prod = _
  rw [hsum]
  simp only [B, Finset.sum_sigma]
  simp_rw [lowerRosserBoundaryChainsFixedPairDepth0Density, Finset.mul_sum]

theorem upperRosserBoundaryChain_cons_cons_iff
    {D q p₀ p₁ : ℕ} {xs : List ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) :
    UpperRosserBoundaryChain D q (p₀ :: p₁ :: xs) ↔
      p₁ < p₀ ∧ (∀ p ∈ xs, p < p₁) ∧ p₀ ^ 3 < D ∧
        UpperRosserBoundaryChain (D ⌈/⌉ (p₀ * p₁)) q xs := by
  have hc : 0 < p₀ * p₁ := Nat.mul_pos hp₀ hp₁
  constructor
  · rintro ⟨hsorted, heven, hprod, hprefix, hterminal⟩
    have hpw := List.sortedGT_iff_pairwise.mp hsorted
    simp only [List.pairwise_cons] at hpw
    refine ⟨hpw.1 p₁ (by simp), hpw.2.1, ?_, ?_⟩
    · have h := hprefix ⟨0, by simp⟩ (by simp)
      simpa using h
    · refine ⟨List.sortedGT_iff_pairwise.mpr hpw.2.2, ?_, ?_, ?_, ?_⟩
      · simpa [Nat.even_add] using heven
      · apply (wu207_lt_ceilDiv_iff_mul_lt_nat hc).2
        simpa [mul_assoc] using hprod
      · intro i hiEven
        let j : Fin (p₀ :: p₁ :: xs).length :=
          ⟨i.val + 2, by simp⟩
        have hjEven : Even j.val := hiEven.add (by norm_num)
        have h := hprefix j hjEven
        apply (wu207_lt_ceilDiv_iff_mul_lt_nat hc).2
        simpa [j, mul_assoc] using h
      · apply (ceilDiv_le_iff_le_mul hc).2
        simpa [mul_assoc] using hterminal
  · rintro ⟨h10, hxs1, hhead, hsorted, heven, hprod, hprefix, hterminal⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.sortedGT_iff_pairwise, List.pairwise_cons, List.pairwise_cons,
        ← List.sortedGT_iff_pairwise]
      constructor
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact h10
        · exact (hxs1 p hp).trans h10
      · exact ⟨hxs1, hsorted⟩
    · simpa [Nat.even_add] using heven
    · have h := (wu207_lt_ceilDiv_iff_mul_lt_nat hc).1 hprod
      simpa [mul_assoc] using h
    · intro i hiEven
      rcases i with ⟨i, hi⟩
      cases i with
      | zero => simpa using hhead
      | succ i =>
          cases i with
          | zero => simp at hiEven
          | succ i =>
              let j : Fin xs.length := ⟨i, by simp at hi; omega⟩
              have hjEven : Even j.val := by
                simpa [j, Nat.even_add] using hiEven
              have h := (wu207_lt_ceilDiv_iff_mul_lt_nat hc).1 (hprefix j hjEven)
              simpa [j, mul_assoc] using h
    · have h := (ceilDiv_le_iff_le_mul hc).1 hterminal
      simpa [mul_assoc] using h

end MathlibNt.SieveTheory.LinearSieve

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.BoundaryMass

namespace MathlibNt.SieveTheory.LinearSieve

open Real BoundingSieve

open scoped Classical

noncomputable def upperRosserBoundaryMassAux : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, s, a, _ => if 0 ≤ s ∧ s < 3 * a then 1 else 0
  | k + 1, s, a, b =>
      ∫ x₀ in Set.Ioo a (min b (s / 3)),
        x₀⁻¹ * ∫ x₁ in Set.Ioo a x₀,
          x₁⁻¹ * upperRosserBoundaryMassAux k (s - x₀ - x₁) a x₁

end MathlibNt.SieveTheory.LinearSieve

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.UpperRosserDensity

namespace MathlibNt.SieveTheory.LinearSieve

open Real BoundingSieve

open scoped Classical

noncomputable def upperRosserSetDensitySum
    (nu : ℕ → ℝ) (D : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ s ∈ P.powerset, upperRosserSetWeight D s * ∏ p ∈ s, nu p

theorem upperRosserSetDensitySum_empty
    (nu : ℕ → ℝ) {D : ℕ} (hD : 1 < D) :
    upperRosserSetDensitySum nu D ∅ = 1 := by
  simp [upperRosserSetDensitySum, upperRosserSetWeight,
    UpperRosserAdmissibleSet, hD]

theorem upperRosserSetDensitySum_insert
    (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) (hq : q ∉ P) :
    upperRosserSetDensitySum nu D (insert q P) =
      ∑ s ∈ P.powerset,
        (upperRosserSetWeight D s +
            nu q * upperRosserSetWeight D (insert q s)) *
          ∏ p ∈ s, nu p := by
  have hdis :
      Disjoint P.powerset (P.powerset.image (insert q)) := by
    rw [Finset.disjoint_left]
    intro s hs hsi
    have hqs : q ∉ s :=
      fun h ↦ hq (Finset.mem_powerset.mp hs h)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hsi
    exact hqs (Finset.mem_insert_self q u)
  have hinj :
      Set.InjOn (insert q) (↑P.powerset : Set (Finset ℕ)) := by
    intro s hs u hu hsu
    have hqs : q ∉ s :=
      fun h ↦ hq (Finset.mem_powerset.mp hs h)
    have hqu : q ∉ u :=
      fun h ↦ hq (Finset.mem_powerset.mp hu h)
    have heq := congrArg (fun v : Finset ℕ ↦ v.erase q) hsu
    simpa [Finset.erase_insert, hqs, hqu] using heq
  unfold upperRosserSetDensitySum
  rw [Finset.powerset_insert, Finset.sum_union hdis,
    Finset.sum_image hinj, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have hqs : q ∉ s :=
    fun h ↦ hq (Finset.mem_powerset.mp hs h)
  rw [Finset.prod_insert hqs]
  ring

private theorem wu209_upperRosserAdmissibleSet_insert_min_of_odd
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : UpperRosserAdmissibleSet D s)
    (hodd : ¬Even s.card) :
    UpperRosserAdmissibleSet D (insert q s) := by
  intro p hp hcard
  obtain hp_eq | hp_s := Finset.mem_insert.mp hp
  · subst p
    have hfilter : (insert q s).filter (fun r ↦ q ≤ r) = insert q s :=
      Finset.filter_eq_self.mpr fun r hr ↦ by
        obtain rfl | hr_s := Finset.mem_insert.mp hr
        · exact le_rfl
        · exact hqmin r hr_s
    have hinsEven : Even (insert q s).card := by
      rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
      exact hodd
    rw [hfilter] at hcard
    exact (hcard hinsEven).elim
  · have hpq : ¬p ≤ q := by
      rw [not_le]
      exact lt_of_le_of_ne (hqmin p hp_s) (Ne.symm fun h ↦ hqs (h ▸ hp_s))
    have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
        s.filter (fun r ↦ p ≤ r) := by
      simp [Finset.filter_insert, hpq]
    rw [hfilter] at hcard ⊢
    exact hs p hp_s hcard

private theorem wu209_upperRosserAdmissibleSet_of_insert_min
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : UpperRosserAdmissibleSet D (insert q s)) :
    UpperRosserAdmissibleSet D s := by
  intro p hp hcard
  have hpq : ¬p ≤ q := by
    rw [not_le]
    exact lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h ↦ hqs (h ▸ hp))
  have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
      s.filter (fun r ↦ p ≤ r) := by
    simp [Finset.filter_insert, hpq]
  rw [← hfilter] at hcard ⊢
  exact hs p (Finset.mem_insert_of_mem hp) hcard

private theorem wu209_prod_insert_min_lt_of_upperRosserAdmissibleSet_odd
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : UpperRosserAdmissibleSet D s) (hodd : ¬Even s.card) :
    (insert q s).prod id < D := by
  by_cases hs0 : s = ∅
  · subst s
    simpa using hqD
  · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    let p := s.min' hsne
    have hp : p ∈ s := Finset.min'_mem s hsne
    have hpmin : ∀ r ∈ s, p ≤ r := fun r hr ↦ Finset.min'_le s r hr
    have hfilter : s.filter (fun r ↦ p ≤ r) = s :=
      Finset.filter_eq_self.mpr hpmin
    have htest := hs p hp (by simpa [hfilter] using hodd)
    rw [hfilter] at htest
    have hqp2 : q ≤ p ^ 2 := by
      calc
        q ≤ p := hqmin p hp
        _ ≤ p * p := Nat.le_mul_of_pos_right p
          (lt_of_lt_of_le hqprime.pos (hqmin p hp))
        _ = p ^ 2 := by ring
    rw [Finset.prod_insert hqs]
    exact lt_of_le_of_lt (by
      simpa [mul_comm] using Nat.mul_le_mul_right (s.prod id) hqp2) htest

theorem upperRosser_insert_min_active_iff_cube_lt
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ s, q ≤ p) (heven : Even s.card)
    (hs : s.prod id < D ∧ UpperRosserAdmissibleSet D s) :
    (insert q s).prod id < D ∧
        UpperRosserAdmissibleSet D (insert q s) ↔
      s.prod id * q ^ 3 < D := by
  have hfilterq :
      (insert q s).filter (fun r ↦ q ≤ r) = insert q s :=
    Finset.filter_eq_self.mpr fun r hr ↦ by
      obtain rfl | hr_s := Finset.mem_insert.mp hr
      · exact le_rfl
      · exact hqmin r hr_s
  have hodd : ¬Even (insert q s).card := by
    rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
    exact not_not_intro heven
  constructor
  · intro hins
    have htest := hins.2 q (Finset.mem_insert_self q s) (by
      simpa [hfilterq] using hodd)
    rw [hfilterq, Finset.prod_insert hqs] at htest
    simpa only [id_eq, pow_succ, mul_assoc, mul_comm, mul_left_comm] using htest
  · intro hcube
    constructor
    · rw [Finset.prod_insert hqs]
      have hqle : q ≤ q ^ 3 := by
        exact Nat.le_pow (by norm_num)
      exact lt_of_le_of_lt
        (by simpa [mul_comm] using Nat.mul_le_mul_left (s.prod id) hqle)
        (by simpa [mul_comm] using hcube)
    · intro p hp hcard
      obtain rfl | hp_s := Finset.mem_insert.mp hp
      · rw [hfilterq, Finset.prod_insert hqs]
        simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hcube
      · have hpq : ¬p ≤ q := by
          rw [not_le]
          exact lt_of_le_of_ne (hqmin p hp_s)
            (Ne.symm fun h ↦ hqs (h ▸ hp_s))
        have hfilter :
            (insert q s).filter (fun r ↦ p ≤ r) =
              s.filter (fun r ↦ p ≤ r) := by
          simp [Finset.filter_insert, hpq]
        rw [hfilter] at hcard ⊢
        exact hs.2 p hp_s hcard

theorem upperRosserBoundarySet_iff_cube_le
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ s, q ≤ p) :
    UpperRosserBoundarySet D q s ↔
      Even s.card ∧
        s.prod id < D ∧ UpperRosserAdmissibleSet D s ∧
        D ≤ s.prod id * q ^ 3 := by
  constructor
  · rintro ⟨heven, hsD, hsAdmissible, hins⟩
    refine ⟨heven, hsD, hsAdmissible, ?_⟩
    rw [← not_lt]
    exact fun hcube ↦ hins
      ((upperRosser_insert_min_active_iff_cube_lt hqs hqprime hqmin heven
        ⟨hsD, hsAdmissible⟩).mpr hcube)
  · rintro ⟨heven, hsD, hsAdmissible, hcube⟩
    refine ⟨heven, hsD, hsAdmissible, ?_⟩
    intro hins
    have hlt :=
      (upperRosser_insert_min_active_iff_cube_lt hqs hqprime hqmin heven
        ⟨hsD, hsAdmissible⟩).mp hins
    omega

theorem upperRosserBoundarySet_iff_sorted_chain
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ s, q ≤ p) :
    UpperRosserBoundarySet D q s ↔
      UpperRosserBoundaryChain D q (s.sort (· ≥ ·)) := by
  rw [upperRosserBoundarySet_iff_cube_le hqs hqprime hqmin]
  have hprod : (s.sort (· ≥ ·)).prod = s.prod id := by
    simpa using
      (List.prod_toFinset id (Finset.sort_nodup s (· ≥ ·))).symm
  constructor
  · rintro ⟨heven, hprodD, hadm, hcube⟩
    refine ⟨Finset.sortedGT_sort s, ?_, ?_, ?_, ?_⟩
    · simpa using heven
    · simpa [hprod] using hprodD
    · intro i hi
      exact upperRosserAdmissibleSet_iff_sorted_prefix_cube_lt.mp hadm
        i.val i.isLt hi
    · simpa [hprod] using hcube
  · rintro ⟨hsorted, heven, hprodD, hadm, hcube⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using heven
    · simpa [hprod] using hprodD
    · apply upperRosserAdmissibleSet_iff_sorted_prefix_cube_lt.mpr
      intro i hi hiEven
      exact hadm ⟨i, hi⟩ hiEven
    · simpa [hprod] using hcube

noncomputable def upperRosserBoundaryChains
    (D q : ℕ) (P : Finset ℕ) : Finset (List ℕ) :=
  (P.powerset.filter (UpperRosserBoundarySet D q)).image
    (fun s => s.sort (· ≥ ·))

theorem mem_upperRosserBoundaryChains_iff
    {D q : ℕ} {P : Finset ℕ} (hqs : q ∉ P) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p) {l : List ℕ} :
    l ∈ upperRosserBoundaryChains D q P ↔
      l.Nodup ∧ l.SortedGT ∧ l.toFinset ⊆ P ∧
        UpperRosserBoundaryChain D q l := by
  constructor
  · intro hl
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hl
    have hup := Finset.mem_filter.mp hu
    refine ⟨Finset.sort_nodup u (· ≥ ·), Finset.sortedGT_sort u, ?_, ?_⟩
    · simpa using Finset.mem_powerset.mp hup.1
    · exact (upperRosserBoundarySet_iff_sorted_chain
        (fun hqu => hqs (Finset.mem_powerset.mp hup.1 hqu)) hqprime
        (fun p hp => hqmin p (Finset.mem_powerset.mp hup.1 hp))).mp hup.2
  · rintro ⟨hnodup, hsorted, hsub, hchain⟩
    let u := l.toFinset
    have hsort : u.sort (· ≥ ·) = l :=
      (List.toFinset_sort (r := (· ≥ ·)) hnodup).mpr
        hsorted.sortedGE.pairwise
    apply Finset.mem_image.mpr
    refine ⟨u, ?_, hsort⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hsub, ?_⟩
    apply (upperRosserBoundarySet_iff_sorted_chain
      (fun hqu => hqs (hsub hqu)) hqprime
      (fun p hp => hqmin p (hsub hp))).mpr
    rw [hsort]
    exact hchain

noncomputable def upperRosserBoundaryChainsFixedDepthDensity
    (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ l ∈ (upperRosserBoundaryChains D q P).filter
      (fun l => l.length = 2 * k),
    (l.map nu).prod

noncomputable def upperRosserBoundaryChainsFixedDepthRelativeDensity
    (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) (k : ℕ) : ℝ :=
  upperRosserBoundaryChainsFixedDepthDensity nu D q P k /
    ∏ p ∈ P, (1 - nu p)

theorem mem_upperRosserBoundaryChains_fixedDepth_succ_iff
    {D q : ℕ} {P : Finset ℕ} (hqs : q ∉ P)
    (hqprime : q.Prime) (hprime : ∀ p ∈ P, p.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p) {l : List ℕ} (k : ℕ) :
    l ∈ (upperRosserBoundaryChains D q P).filter
          (fun l => l.length = 2 * (k + 1)) ↔
      ∃ p₀ ∈ P, ∃ p₁ ∈ P, p₁ < p₀ ∧ p₀ ^ 3 < D ∧
        ∃ xs, l = p₀ :: p₁ :: xs ∧
          xs ∈ (upperRosserBoundaryChains (D ⌈/⌉ (p₀ * p₁)) q
            (P.filter (fun p => p < p₁))).filter
              (fun xs => xs.length = 2 * k) := by
  constructor
  · intro hl
    have hmem := (mem_upperRosserBoundaryChains_iff hqs hqprime hqmin).1
      (Finset.mem_filter.mp hl).1
    have hlen := (Finset.mem_filter.mp hl).2
    cases l with
    | nil => simp at hlen
    | cons p₀ tail =>
        cases tail with
        | nil =>
            simp only [List.length_cons, List.length_nil] at hlen
            omega
        | cons p₁ xs =>
            have hp₀P : p₀ ∈ P := hmem.2.2.1 (by simp)
            have hp₁P : p₁ ∈ P := hmem.2.2.1 (by simp)
            have hrec := (upperRosserBoundaryChain_cons_cons_iff
              (hprime p₀ hp₀P).pos (hprime p₁ hp₁P).pos).1 hmem.2.2.2
            refine ⟨p₀, hp₀P, p₁, hp₁P, hrec.1, hrec.2.2.1, xs, rfl, ?_⟩
            apply Finset.mem_filter.mpr
            refine ⟨(mem_upperRosserBoundaryChains_iff ?_ hqprime ?_).2 ?_, ?_⟩
            · intro hq
              exact hqs (Finset.mem_filter.mp hq).1
            · intro p hp
              exact hqmin p (Finset.mem_filter.mp hp).1
            · refine ⟨hmem.1.of_cons.of_cons, hrec.2.2.2.1, ?_, hrec.2.2.2⟩
              intro p hp
              exact Finset.mem_filter.mpr
                ⟨hmem.2.2.1 (by simp [hp]), hrec.2.1 p (by simpa using hp)⟩
            · simp only [List.length_cons] at hlen
              omega
  · rintro ⟨p₀, hp₀P, p₁, hp₁P, h10, hhead, xs, rfl, hxs⟩
    have hxsMem := (mem_upperRosserBoundaryChains_iff
      (by
        intro hq
        exact hqs (Finset.mem_filter.mp hq).1)
      hqprime
      (fun p hp => hqmin p (Finset.mem_filter.mp hp).1)).1
        (Finset.mem_filter.mp hxs).1
    have hxslt : ∀ p ∈ xs, p < p₁ := by
      intro p hp
      exact (Finset.mem_filter.mp (hxsMem.2.2.1 (by simpa using hp))).2
    have hchain : UpperRosserBoundaryChain D q (p₀ :: p₁ :: xs) :=
      (upperRosserBoundaryChain_cons_cons_iff
        (hprime p₀ hp₀P).pos (hprime p₁ hp₁P).pos).2
          ⟨h10, hxslt, hhead, hxsMem.2.2.2⟩
    apply Finset.mem_filter.mpr
    refine ⟨(mem_upperRosserBoundaryChains_iff hqs hqprime hqmin).2 ?_, ?_⟩
    · refine ⟨?_, hchain.1, ?_, hchain⟩
      · simp only [List.nodup_cons]
        constructor
        · intro hp₀
          simp only [List.mem_cons] at hp₀
          rcases hp₀ with rfl | hp₀
          · exact (Nat.ne_of_gt h10) rfl
          · exact (Nat.ne_of_gt ((hxslt p₀ hp₀).trans h10)) rfl
        · constructor
          · exact fun hp₁ => (Nat.ne_of_gt (hxslt p₁ hp₁)) rfl
          · exact hxsMem.1
      · intro p hp
        simp only [List.mem_toFinset, List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · exact hp₀P
        · exact hp₁P
        · exact (Finset.mem_filter.mp (hxsMem.2.2.1 (by simpa using hp))).1
    · have hlen := (Finset.mem_filter.mp hxs).2
      simp only [List.length_cons]
      omega

theorem upperRosserBoundaryChainsFixedDepthDensity_succ
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ} (hqs : q ∉ P)
    (hqprime : q.Prime) (hprime : ∀ p ∈ P, p.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p) (k : ℕ) :
    upperRosserBoundaryChainsFixedDepthDensity nu D q P (k + 1) =
      ∑ p₀ ∈ P, ∑ p₁ ∈ P.filter (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D),
        nu p₀ * nu p₁ *
          upperRosserBoundaryChainsFixedDepthDensity nu
            (D ⌈/⌉ (p₀ * p₁)) q (P.filter (fun p => p < p₁)) k := by
  classical
  let A := (upperRosserBoundaryChains D q P).filter
    (fun l => l.length = 2 * (k + 1))
  let B : Finset (Σ _p₀ : ℕ, Σ _p₁ : ℕ, List ℕ) :=
    P.sigma fun p₀ =>
      (P.filter (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D)).sigma fun p₁ =>
        (upperRosserBoundaryChains (D ⌈/⌉ (p₀ * p₁)) q
          (P.filter (fun p => p < p₁))).filter
            (fun xs => xs.length = 2 * k)
  let encode : List ℕ → (Σ _p₀ : ℕ, Σ _p₁ : ℕ, List ℕ) := fun l =>
    match l with
    | p₀ :: p₁ :: xs => ⟨p₀, ⟨p₁, xs⟩⟩
    | _ => ⟨0, ⟨0, []⟩⟩
  let decode : (Σ _p₀ : ℕ, Σ _p₁ : ℕ, List ℕ) → List ℕ := fun b =>
    b.1 :: b.2.1 :: b.2.2
  have hsum :
      ∑ l ∈ A, (l.map nu).prod =
        ∑ b ∈ B, nu b.1 * nu b.2.1 * (b.2.2.map nu).prod := by
    apply Finset.sum_bij' (fun l _ => encode l) (fun b _ => decode b)
    · intro l hl
      have hdecomp := (mem_upperRosserBoundaryChains_fixedDepth_succ_iff
        hqs hqprime hprime hqmin k).1 (by simpa [A] using hl)
      rcases hdecomp with ⟨p₀, hp₀, p₁, hp₁, h10, hhead, xs, rfl, hxs⟩
      simpa [encode, B, h10, hhead, hp₀, hp₁] using hxs
    · rintro ⟨p₀, p₁, xs⟩ hb
      simp only [B, Finset.mem_sigma, Finset.mem_filter] at hb
      exact (mem_upperRosserBoundaryChains_fixedDepth_succ_iff
        hqs hqprime hprime hqmin k).2
          ⟨p₀, hb.1, p₁, hb.2.1.1, hb.2.1.2.1, hb.2.1.2.2,
            xs, rfl, Finset.mem_filter.mpr hb.2.2⟩
    · intro l hl
      have hdecomp := (mem_upperRosserBoundaryChains_fixedDepth_succ_iff
        hqs hqprime hprime hqmin k).1 (by simpa [A] using hl)
      rcases hdecomp with ⟨p₀, hp₀, p₁, hp₁, h10, hhead, xs, rfl, hxs⟩
      rfl
    · rintro ⟨p₀, p₁, xs⟩ hb
      rfl
    · intro l hl
      have hdecomp := (mem_upperRosserBoundaryChains_fixedDepth_succ_iff
        hqs hqprime hprime hqmin k).1 (by simpa [A] using hl)
      rcases hdecomp with ⟨p₀, hp₀, p₁, hp₁, h10, hhead, xs, rfl, hxs⟩
      simp [encode, mul_assoc]
  rw [upperRosserBoundaryChainsFixedDepthDensity]
  change ∑ l ∈ A, (l.map nu).prod = _
  rw [hsum]
  simp only [B, Finset.sum_sigma]
  simp_rw [upperRosserBoundaryChainsFixedDepthDensity, Finset.mul_sum]

theorem upperRosserBoundaryChainsFixedDepthDensity_zero
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ}
    (hD : 1 < D) (hqs : q ∉ P) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p) :
    upperRosserBoundaryChainsFixedDepthDensity nu D q P 0 =
      if D ≤ q ^ 3 then 1 else 0 := by
  have hcarrier :
      (upperRosserBoundaryChains D q P).filter
          (fun l => l.length = 2 * 0) =
        if D ≤ q ^ 3 then {[]} else ∅ := by
    ext l
    rw [Finset.mem_filter]
    by_cases hcube : D ≤ q ^ 3
    · rw [ite_eq_left hcube]
      constructor
      · rintro ⟨hl, hlen⟩
        have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
        subst l
        simp
      · intro hl
        have hl0 : l = [] := by simpa using hl
        subst l
        refine ⟨(mem_upperRosserBoundaryChains_iff hqs hqprime hqmin).2 ?_,
          by simp⟩
        refine ⟨by simp, ?_, by simp, ?_⟩
        · intro i
          exact Fin.elim0 i
        · refine ⟨?_, by simp, by simpa using hD, ?_, by simpa using hcube⟩
          · intro i
            exact Fin.elim0 i
          · intro i
            exact Fin.elim0 i
    · rw [ite_eq_right hcube]
      constructor
      · rintro ⟨hl, hlen⟩
        have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
        subst l
        have hmem :=
          (mem_upperRosserBoundaryChains_iff hqs hqprime hqmin).1 hl
        have hterminal := (hmem.2.2.2).2.2.2.2
        exact (hcube (by simpa using hterminal)).elim
      · simp
  rw [upperRosserBoundaryChainsFixedDepthDensity, hcarrier]
  split_ifs <;> simp

theorem sum_upperRosserBoundary_eq_sum_chains
    (D q : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) :
    ∑ u ∈ P.powerset.filter (UpperRosserBoundarySet D q),
        ∏ p ∈ u, w p =
      ∑ l ∈ upperRosserBoundaryChains D q P, (l.map w).prod := by
  rw [upperRosserBoundaryChains, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro u hu
    simpa using List.prod_toFinset w (Finset.sort_nodup u (· ≥ ·))
  · intro u hu v hv huv
    have := congrArg List.toFinset huv
    simpa using this

theorem upperRosserBoundaryChains_length_le
    {D q : ℕ} {P : Finset ℕ} {l : List ℕ}
    (hl : l ∈ upperRosserBoundaryChains D q P) :
    l.length ≤ P.card := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hl
  rw [Finset.length_sort]
  exact Finset.card_le_card
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1)

theorem upperRosserBoundaryChains_length_even
    {D q : ℕ} {P : Finset ℕ} {l : List ℕ}
    (hl : l ∈ upperRosserBoundaryChains D q P) :
    Even l.length := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hl
  simpa using (Finset.mem_filter.mp hu).2.1

theorem upperRosserBoundaryChainsFixedDepthDensity_eq_zero_of_card_lt
    (nu : ℕ → ℝ) {D q k : ℕ} {P : Finset ℕ} (hk : P.card < 2 * k) :
    upperRosserBoundaryChainsFixedDepthDensity nu D q P k = 0 := by
  unfold upperRosserBoundaryChainsFixedDepthDensity
  apply Finset.sum_eq_zero
  intro l hl
  have hchain := Finset.mem_filter.mp hl
  have hlen := upperRosserBoundaryChains_length_le hchain.1
  omega

theorem sum_upperRosserBoundaryChains_by_depth
   (D q : ℕ) (P : Finset ℕ) (f : List ℕ → ℝ) :
   ∑ l ∈ upperRosserBoundaryChains D q P, f l =
     ∑ k ∈ Finset.range (P.card + 1),
     ∑ l ∈ (upperRosserBoundaryChains D q P).filter
       (fun l => l.length = 2 * k), f l := by
  calc
   _ = ∑ k ∈ Finset.range (P.card + 1),
       ∑ l ∈ (upperRosserBoundaryChains D q P).filter
         (fun l => l.length / 2 = k), f l := by
     rw [Finset.sum_fiberwise_eq_sum_filter]
     congr 1
     ext l
     simp only [Finset.mem_filter, Finset.mem_range]
     constructor
     · intro hl
       refine ⟨hl, ?_⟩
       have hlen := upperRosserBoundaryChains_length_le hl
       have hdiv : l.length / 2 ≤ l.length := Nat.div_le_self _ _
       omega
     · exact fun hl => hl.1
   _ = _ := by
     apply Finset.sum_congr rfl
     intro k hk
     apply Finset.sum_congr
     · ext l
       simp only [Finset.mem_filter]
       constructor
       · rintro ⟨hl, hdiv⟩
         refine ⟨hl, ?_⟩
         obtain ⟨j, hj⟩ := upperRosserBoundaryChains_length_even hl
         omega
       · rintro ⟨hl, hlen⟩
         exact ⟨hl, by omega⟩
     · intro l hl
       rfl

theorem sum_upperRosserBoundary_eq_sum_fixedDepthDensity
   (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) :
   ∑ u ∈ P.powerset.filter (UpperRosserBoundarySet D q),
     ∏ p ∈ u, nu p =
     ∑ k ∈ Finset.range (P.card + 1),
     upperRosserBoundaryChainsFixedDepthDensity nu D q P k := by
  rw [sum_upperRosserBoundary_eq_sum_chains,
   sum_upperRosserBoundaryChains_by_depth]
  rfl

theorem upperRosserBoundaryDensity_div_eulerProduct_eq_sum_fixedDepthRelativeDensity
    (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) :
    (∑ u ∈ P.powerset.filter (UpperRosserBoundarySet D q),
        ∏ p ∈ u, nu p) /
        ∏ p ∈ P, (1 - nu p) =
      ∑ k ∈ Finset.range (P.card + 1),
        upperRosserBoundaryChainsFixedDepthRelativeDensity nu D q P k := by
  rw [sum_upperRosserBoundary_eq_sum_fixedDepthDensity, Finset.sum_div]
  rfl

theorem factorial_mul_sum_powersetCard_prod_le_pow_sum
    {α : Type*} [DecidableEq α] (P : Finset α) (w : α → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (ell : ℕ) :
    (ell.factorial : ℝ) * (∑ u ∈ P.powersetCard ell, ∏ p ∈ u, w p) ≤
     (∑ p ∈ P, w p) ^ ell := by
  induction P using Finset.induction generalizing ell with
  | empty =>
     cases ell with
     | zero => simp
     | succ n => rw [Finset.powersetCard_eq_empty.mpr (by simp)]; simp
  | @insert a P ha ih =>
     have hwa : 0 ≤ w a := hw a (by simp)
     have hwP : ∀ p ∈ P, 0 ≤ w p := fun p hp => hw p (by simp [hp])
     cases ell with
     | zero => simp
     | succ n =>
         rw [Finset.powersetCard_succ_insert ha]
         have hdisj : Disjoint (P.powersetCard n.succ)
             ((P.powersetCard n).image (insert a)) := by
           rw [Finset.disjoint_left]
           intro u hu hu'
           obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu'
           have hva : a ∈ insert a v := Finset.mem_insert_self a v
           exact ha ((Finset.mem_powersetCard.mp hu).1 hva)
         rw [Finset.sum_union hdisj]
         have himage :
             ∑ u ∈ (P.powersetCard n).image (insert a), ∏ p ∈ u, w p =
               w a * ∑ u ∈ P.powersetCard n, ∏ p ∈ u, w p := by
           rw [Finset.sum_image]
           · rw [Finset.mul_sum]
             apply Finset.sum_congr rfl
             intro u hu
             have hau : a ∉ u :=
               fun hau => ha ((Finset.mem_powersetCard.mp hu).1 hau)
             rw [Finset.prod_insert hau]
           · intro u hu v hv huv
             have hau : a ∉ u :=
               fun hau => ha ((Finset.mem_powersetCard.mp hu).1 hau)
             have hav : a ∉ v :=
               fun hav => ha ((Finset.mem_powersetCard.mp hv).1 hav)
             have h := congrArg (fun t => t.erase a) huv
             simpa [hau, hav] using h
         rw [himage]
         have ih_succ := ih hwP n.succ
         have ih_n := ih hwP n
         have hsum_nonneg : 0 ≤ ∑ p ∈ P, w p := Finset.sum_nonneg hwP
         calc
           (n.succ.factorial : ℝ) *
               ((∑ u ∈ P.powersetCard n.succ, ∏ p ∈ u, w p) +
                 w a * ∑ u ∈ P.powersetCard n, ∏ p ∈ u, w p)
               = (n.succ.factorial : ℝ) *
                   (∑ u ∈ P.powersetCard n.succ, ∏ p ∈ u, w p) +
                 (n.succ : ℝ) * w a *
                   ((n.factorial : ℝ) *
                     ∑ u ∈ P.powersetCard n, ∏ p ∈ u, w p) := by
                   rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
                   ring
           _ ≤ (∑ p ∈ P, w p) ^ n.succ +
                 (n.succ : ℝ) * w a * (∑ p ∈ P, w p) ^ n := by
                   exact add_le_add ih_succ
                     (mul_le_mul_of_nonneg_left ih_n
                       (mul_nonneg (Nat.cast_nonneg _) hwa))
           _ ≤ ((∑ p ∈ P, w p) + w a) ^ n.succ := by
                   have hpow := pow_add_mul_le_add_pow hsum_nonneg
                     (add_nonneg (mul_nonneg (by norm_num) hsum_nonneg) hwa) n.succ
                   rw [Nat.succ_sub_one] at hpow
                   simpa [mul_assoc, mul_left_comm, mul_comm] using hpow
           _ = (∑ p ∈ insert a P, w p) ^ n.succ := by
                   rw [Finset.sum_insert ha, add_comm]

theorem upperRosserSetWeight_pair_eq_euler_add_boundary
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p) (nuq : ℝ) :
    upperRosserSetWeight D s +
        nuq * upperRosserSetWeight D (insert q s) =
      (1 - nuq) * upperRosserSetWeight D s +
        if UpperRosserBoundarySet D q s then nuq else 0 := by
  have hcard : (insert q s).card = s.card + 1 :=
    Finset.card_insert_of_notMem hqs
  by_cases hbase :
      s.prod id < D ∧ UpperRosserAdmissibleSet D s
  · by_cases heven : Even s.card
    · have hodd : ¬Even (insert q s).card := by
        rw [hcard, Nat.even_add_one]
        exact not_not_intro heven
      have hsD : (∏ p ∈ s, p) < D := by
        simpa only [id_eq] using hbase.1
      by_cases hins :
          (insert q s).prod id < D ∧
            UpperRosserAdmissibleSet D (insert q s)
      · have hinsD : (∏ p ∈ insert q s, p) < D := by
          simpa only [id_eq] using hins.1
        simp [upperRosserSetWeight, UpperRosserBoundarySet, hsD, hbase.2,
          heven, hinsD, hins.2, hodd]
        ring
      · have hins' :
            ¬((∏ p ∈ insert q s, p) < D ∧
              UpperRosserAdmissibleSet D (insert q s)) := by
          simpa only [id_eq] using hins
        simp [upperRosserSetWeight, UpperRosserBoundarySet, hsD, hbase.2,
          heven, hins']
    · have hinsEven : Even (insert q s).card := by
        rw [hcard, Nat.even_add_one]
        exact heven
      have hins :
          (insert q s).prod id < D ∧
            UpperRosserAdmissibleSet D (insert q s) :=
        ⟨wu209_prod_insert_min_lt_of_upperRosserAdmissibleSet_odd
            hqs hqprime hqD hqmin hbase.2 heven,
          wu209_upperRosserAdmissibleSet_insert_min_of_odd
            hqs hqmin hbase.2 heven⟩
      have hsD : (∏ p ∈ s, p) < D := by
        simpa only [id_eq] using hbase.1
      have hinsD : (∏ p ∈ insert q s, p) < D := by
        simpa only [id_eq] using hins.1
      simp [upperRosserSetWeight, UpperRosserBoundarySet, hsD, hbase.2,
        heven, hinsD, hins.2, hinsEven]
      ring
  · have hins :
        ¬((insert q s).prod id < D ∧
          UpperRosserAdmissibleSet D (insert q s)) := by
      intro hins
      apply hbase
      refine ⟨?_, wu209_upperRosserAdmissibleSet_of_insert_min hqs hqmin hins.2⟩
      exact lt_of_le_of_lt (by
        rw [Finset.prod_insert hqs]
        exact Nat.le_mul_of_pos_left (s.prod id) hqprime.pos) hins.1
    have hbase' :
        ¬((∏ p ∈ s, p) < D ∧ UpperRosserAdmissibleSet D s) := by
      simpa only [id_eq] using hbase
    have hins' :
        ¬((∏ p ∈ insert q s, p) < D ∧
          UpperRosserAdmissibleSet D (insert q s)) := by
      simpa only [id_eq] using hins
    simp [upperRosserSetWeight, UpperRosserBoundarySet, hbase', hins']

theorem upperRosserSetDensitySum_insert_eq_euler_add_boundary
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ} (hq : q ∉ P)
    (hqprime : q.Prime) (hqD : q < D) (hqmin : ∀ p ∈ P, q ≤ p) :
    upperRosserSetDensitySum nu D (insert q P) =
      (1 - nu q) * upperRosserSetDensitySum nu D P +
        nu q * ∑ s ∈ P.powerset.filter (UpperRosserBoundarySet D q),
          ∏ p ∈ s, nu p := by
  rw [upperRosserSetDensitySum_insert nu D q P hq]
  unfold upperRosserSetDensitySum
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rw [upperRosserSetWeight_pair_eq_euler_add_boundary
    (fun h ↦ hq (Finset.mem_powerset.mp hs h)) hqprime hqD
    (fun p hp ↦ hqmin p (Finset.mem_powerset.mp hs hp)) (nu q)]
  by_cases hboundary : UpperRosserBoundarySet D q s
  · simp [hboundary]
    ring
  · simp [hboundary]
    ring

theorem upperRosserSetDensityRatio_insert
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ} (hq : q ∉ P)
    (hqprime : q.Prime) (hqD : q < D) (hqmin : ∀ p ∈ P, q ≤ p)
    (hqFactor : 1 - nu q ≠ 0)
    (hPFactor : (∏ p ∈ P, (1 - nu p)) ≠ 0) :
    upperRosserSetDensitySum nu D (insert q P) /
          ∏ p ∈ insert q P, (1 - nu p) =
      upperRosserSetDensitySum nu D P / ∏ p ∈ P, (1 - nu p) +
        (nu q / (1 - nu q)) *
          ((∑ s ∈ P.powerset.filter (UpperRosserBoundarySet D q),
              ∏ p ∈ s, nu p) /
            ∏ p ∈ P, (1 - nu p)) := by
  rw [upperRosserSetDensitySum_insert_eq_euler_add_boundary nu hq
      hqprime hqD hqmin,
    Finset.prod_insert hq]
  field_simp

theorem upperRosserSetDensityRatio_eq_one_add_sum_boundary
    (nu : ℕ → ℝ) {D : ℕ} (P : Finset ℕ) (hD : 1 < D)
    (hprime : ∀ p ∈ P, p.Prime) (hpD : ∀ p ∈ P, p < D)
    (hfactor : ∀ p ∈ P, 1 - nu p ≠ 0) :
    upperRosserSetDensitySum nu D P / ∏ p ∈ P, (1 - nu p) =
      1 + ∑ q ∈ P,
        (nu q / (1 - nu q)) *
          ((∑ s ∈ (P.filter (fun p => q < p)).powerset.filter
                (UpperRosserBoundarySet D q),
              ∏ p ∈ s, nu p) /
            ∏ p ∈ P.filter (fun p => q < p), (1 - nu p)) := by
  induction P using Finset.induction_on_min with
  | empty => simp [upperRosserSetDensitySum_empty nu hD]
  | @insert q P hqmin ih =>
      have hq : q ∉ P := by
        intro hqP
        have := hqmin q hqP
        omega
      have htail : (insert q P).filter (fun p => q < p) = P := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hp, hlt⟩
          · omega
          · exact hp
        · intro hp
          exact ⟨Or.inr hp, hqmin p hp⟩
      have hfilter (r : ℕ) (hr : r ∈ P) :
          (insert q P).filter (fun p => r < p) =
            P.filter (fun p => r < p) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hp, hlt⟩
          · have := hqmin r hr
            omega
          · exact ⟨hp, hlt⟩
        · rintro ⟨hp, hlt⟩
          exact ⟨Or.inr hp, hlt⟩
      have hrec := upperRosserSetDensityRatio_insert nu hq
        (hprime q (Finset.mem_insert_self q P))
        (hpD q (Finset.mem_insert_self q P))
        (fun p hp => Nat.le_of_lt (hqmin p hp))
        (hfactor q (Finset.mem_insert_self q P))
        (Finset.prod_ne_zero_iff.mpr (fun p hp =>
          hfactor p (Finset.mem_insert_of_mem hp)))
      rw [hrec]
      rw [ih (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
        (fun p hp => hpD p (Finset.mem_insert_of_mem hp))
        (fun p hp => hfactor p (Finset.mem_insert_of_mem hp))]
      rw [Finset.sum_insert hq, htail]
      have hsum :
          (∑ r ∈ P,
            nu r / (1 - nu r) *
              ((∑ s ∈ ((insert q P).filter (fun p => r < p)).powerset.filter
                    (UpperRosserBoundarySet D r),
                  ∏ p ∈ s, nu p) /
                ∏ p ∈ (insert q P).filter (fun p => r < p), (1 - nu p))) =
          ∑ r ∈ P,
            nu r / (1 - nu r) *
              ((∑ s ∈ (P.filter (fun p => r < p)).powerset.filter
                    (UpperRosserBoundarySet D r),
                  ∏ p ∈ s, nu p) /
                ∏ p ∈ P.filter (fun p => r < p), (1 - nu p)) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [hfilter r hr]
      rw [hsum]
      ring

theorem upperRosserSetDensityRatio_eq_one_add_sum_relativeBoundaryDepths
    (nu : ℕ → ℝ) {D : ℕ} (P : Finset ℕ) (hD : 1 < D)
    (hprime : ∀ p ∈ P, p.Prime) (hpD : ∀ p ∈ P, p < D)
    (hfactor : ∀ p ∈ P, 1 - nu p ≠ 0) :
    upperRosserSetDensitySum nu D P / ∏ p ∈ P, (1 - nu p) =
      1 + ∑ q ∈ P,
        (nu q / (1 - nu q)) *
          ∑ k ∈ Finset.range ((P.filter (fun p => q < p)).card + 1),
            upperRosserBoundaryChainsFixedDepthRelativeDensity nu D q
              (P.filter (fun p => q < p)) k := by
  rw [upperRosserSetDensityRatio_eq_one_add_sum_boundary
    nu P hD hprime hpD hfactor]
  apply congrArg (fun x : ℝ => 1 + x)
  apply Finset.sum_congr rfl
  intro q hq
  congr 1
  exact upperRosserBoundaryDensity_div_eulerProduct_eq_sum_fixedDepthRelativeDensity
    nu D q (P.filter (fun p => q < p))

private theorem wu209_upperRosserSetWeight_pair_nonneg
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p) :
    0 ≤ upperRosserSetWeight D s + upperRosserSetWeight D (insert q s) := by

  have hpair := upperRosserSetWeight_pair_eq_euler_add_boundary
    hqs hqprime hqD hqmin (1 : ℝ)
  simp only [one_mul, sub_self, zero_mul, zero_add] at hpair
  rw [hpair]
  split_ifs <;> norm_num

private theorem wu209_sum_upperRosserSetWeight_nonneg
    {D : ℕ} {S : Finset ℕ} (hS : S.Nonempty)
    (hprime : ∀ p ∈ S, p.Prime) (hD : ∀ p ∈ S, p < D) :
    0 ≤ ∑ s ∈ S.powerset, upperRosserSetWeight D s := by
  let q := S.min' hS
  let T := S.erase q
  have hqS : q ∈ S := Finset.min'_mem S hS
  have hqT : q ∉ T := by simp [T]
  have hST : insert q T = S := Finset.insert_erase hqS
  have hdis : Disjoint T.powerset (T.powerset.image (insert q)) := by
    rw [Finset.disjoint_left]
    intro s hs hsi
    have hqnot : q ∉ s :=
      fun hqs ↦ hqT (Finset.mem_powerset.mp hs hqs)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hsi
    exact hqnot (Finset.mem_insert_self q u)
  have hinj :
      Set.InjOn (insert q) (↑T.powerset : Set (Finset ℕ)) := by
    intro s hs u hu hsu
    have hqs : q ∉ s :=
      fun h ↦ hqT (Finset.mem_powerset.mp hs h)
    have hqu : q ∉ u :=
      fun h ↦ hqT (Finset.mem_powerset.mp hu h)
    have heq := congrArg (fun v : Finset ℕ ↦ v.erase q) hsu
    simpa [Finset.erase_insert, hqs, hqu] using heq
  rw [← hST, Finset.powerset_insert, Finset.sum_union hdis,
    Finset.sum_image hinj, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro s hs
  have hsubT : s ⊆ T := Finset.mem_powerset.mp hs
  have hqs : q ∉ s := fun h ↦ hqT (hsubT h)
  apply wu209_upperRosserSetWeight_pair_nonneg hqs (hprime q hqS) (hD q hqS)
  intro p hp
  exact Finset.min'_le S p (Finset.erase_subset q S (hsubT hp))

noncomputable def upperRosserWeight (P D d : ℕ) : ℝ :=
  if d ∈ P.divisors ∧ d < D ∧ UpperRosserAdmissible D d then
    if Even d.primeFactors.card then 1 else -1
  else 0

private theorem wu209_upperRosserWeight_prod_eq_setWeight {P D : ℕ}
    (hP : Squarefree P) {s : Finset ℕ} (hsub : s ⊆ P.primeFactors) :
    upperRosserWeight P D (s.prod id) = upperRosserSetWeight D s := by
  have hprime : ∀ p ∈ s, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∈ P.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hP.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hP]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s P.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  unfold upperRosserWeight upperRosserSetWeight UpperRosserAdmissible
  rw [hpf]
  simp only [hdiv, true_and]

theorem mainSum_upperRosserWeight_eq_setDensitySum
    (S : BoundingSieve) (D : ℕ) :
    S.mainSum (upperRosserWeight S.prodPrimes D) =
      upperRosserSetDensitySum S.nu D S.prodPrimes.primeFactors := by
  unfold BoundingSieve.mainSum upperRosserSetDensitySum
  rw [Internal.sum_divisors_eq_sum_primeFactors_powerset S.prodPrimes_squarefree]
  apply Finset.sum_congr rfl
  intro s hs
  have hsub : s ⊆ S.prodPrimes.primeFactors :=
    Finset.mem_powerset.mp hs
  have hprime : ∀ p ∈ s, p.Prime :=
    fun p hp ↦ Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∣ S.prodPrimes := by
    rw [← Nat.prod_primeFactors_of_squarefree S.prodPrimes_squarefree]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s S.prodPrimes.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  rw [wu209_upperRosserWeight_prod_eq_setWeight S.prodPrimes_squarefree hsub,
    ← S.prod_primeFactors_nu hdiv, hpf]

theorem abs_upperRosserWeight_le_one (P D d : ℕ) :
    |upperRosserWeight P D d| ≤ 1 := by
  unfold upperRosserWeight
  split
  · split <;> norm_num
  · norm_num

theorem upperRosserWeight_dvd {P D d : ℕ}
    (h : upperRosserWeight P D d ≠ 0) : d ∣ P := by
  unfold upperRosserWeight at h
  split at h
  · exact (Nat.mem_divisors.mp
      ‹d ∈ P.divisors ∧ d < D ∧ UpperRosserAdmissible D d›.1).1
  · simp at h

theorem upperRosserWeight_lt_level {P D d : ℕ}
    (h : upperRosserWeight P D d ≠ 0) : d < D := by
  unfold upperRosserWeight at h
  split at h
  · exact ‹d ∈ P.divisors ∧ d < D ∧ UpperRosserAdmissible D d›.2.1
  · simp at h

theorem upperRosserWeight_hasUpperLevelSupport (P D : ℕ) :
    HasUpperLevelSupport P D (upperRosserWeight P D) := by
  intro d hd hD
  unfold upperRosserWeight
  simp [hD]

def IsUpperRosserCertificate (P D : ℕ) : Prop :=
  IsUpperMoebiusOn P (upperRosserWeight P D)

theorem upperRosserWeight_certificate {P D : ℕ} (hP : Squarefree P)
    (hP0 : P ≠ 0) (hD1 : 1 < D) (hD : ∀ p ∈ P.primeFactors, p < D) :
    IsUpperRosserCertificate P D := by
  intro n hn
  have hnSquarefree : Squarefree n := Squarefree.squarefree_of_dvd hn hP
  rw [Internal.sum_divisors_eq_sum_primeFactors_powerset hnSquarefree]
  by_cases hn1 : n = 1
  · subst n
    simp [upperRosserWeight, UpperRosserAdmissible,
      UpperRosserAdmissibleSet, hP0, hD1]
  · rw [ite_eq_right hn1]
    have hnFactors : n.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rcases Nat.primeFactors_eq_empty.mp hempty with hn0 | hn_one
      · exact hnSquarefree.ne_zero hn0
      · exact hn1 hn_one
    have hsub : n.primeFactors ⊆ P.primeFactors :=
      Nat.primeFactors_mono hn hP0
    calc
      0 ≤ ∑ s ∈ n.primeFactors.powerset, upperRosserSetWeight D s :=
        wu209_sum_upperRosserSetWeight_nonneg hnFactors
          (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
          (fun p hp ↦ hD p (hsub hp))
      _ = ∑ s ∈ n.primeFactors.powerset,
          upperRosserWeight P D (s.prod id) := by
        apply Finset.sum_congr rfl
        intro s hs
        symm
        exact wu209_upperRosserWeight_prod_eq_setWeight hP
          ((Finset.mem_powerset.mp hs).trans hsub)

theorem upperRosserWeight_divisor_sum {P D n : ℕ}
    (hcert : IsUpperRosserCertificate P D) (hn : n ∣ P) :
    (if n = 1 then 1 else 0) ≤
      ∑ d ∈ n.divisors, upperRosserWeight P D d :=
  hcert n hn

theorem siftedSum_le_mainSum_add_upperErrSum_upperRosser
    {S : BoundingSieve} (D : ℕ)
    (hcert : IsUpperRosserCertificate S.prodPrimes D) :
    S.siftedSum ≤
      S.totalMass * S.mainSum (upperRosserWeight S.prodPrimes D) +
        upperErrSum S D (upperRosserWeight S.prodPrimes D) :=
  siftedSum_le_mainSum_add_upperErrSum_of_upperMoebiusOn D
    (upperRosserWeight S.prodPrimes D) hcert
    (upperRosserWeight_hasUpperLevelSupport S.prodPrimes D)

end MathlibNt.SieveTheory.LinearSieve

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCanonicalXiConstruction

open Set Filter Topology MeasureTheory intervalIntegral

open scoped Interval

namespace Section10CanonicalXi

set_option maxHeartbeats 800000 in

noncomputable def eta (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, Real.exp (t * x)

set_option maxHeartbeats 800000 in

lemma eta_eq_div {x : ℝ} (hx : x ≠ 0) : eta x = (Real.exp x - 1) / x := by
  rw [eta]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => Real.exp (u * x) / x) (Real.exp (t * x)) t := by
    intro t _
    have h := ((hasDerivAt_id t).mul_const x).exp.div_const x
    have h' : HasDerivAt (fun u : ℝ => Real.exp (u * x) / x)
        (Real.exp (t * x) * x / x) t := by
      simpa only [id_eq, one_mul] using h
    apply h'.congr_deriv
    field_simp [hx]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1)]
  norm_num only [one_mul, zero_mul, Real.exp_zero]
  field_simp [hx]

set_option maxHeartbeats 800000 in

@[simp] lemma eta_zero : eta 0 = 1 := by
  simp [eta, intervalIntegral.integral_const]

set_option maxHeartbeats 800000 in

lemma eta_continuous : Continuous eta := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    rw [continuousAt_iff_punctured_nhds, eta_zero]
    have h := (Real.hasDerivAt_exp 0).tendsto_slope_zero
    have ht : Tendsto eta (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
      apply tendsto_congr' _ |>.mpr
        (show Tendsto (fun y : ℝ => y⁻¹ * (Real.exp y - 1)) (𝓝[≠] 0) (𝓝 1) by
          simpa only [zero_add, Real.exp_zero, inv_smul_eq_iff₀, smul_eq_mul] using h)
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [eta_eq_div hy]
      simp only [div_eq_mul_inv, mul_comm]
    exact ht
  · have hevent : eta =ᶠ[𝓝 x] (fun y : ℝ => (Real.exp y - 1) / y) := by
      filter_upwards [eventually_ne_nhds hx] with y hy
      exact eta_eq_div hy
    exact ((Real.continuous_exp.sub continuous_const).continuousAt.div continuousAt_id hx).congr_of_eventuallyEq
      hevent

set_option maxHeartbeats 800000 in

lemma eta_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt eta (eta x - (eta x - 1) / x) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hevent : eta =ᶠ[𝓝 x] (fun y : ℝ => (Real.exp y - 1) / y) := by
    filter_upwards [eventually_ne_nhds hx0] with y hy
    exact eta_eq_div hy
  have hd := (Real.hasDerivAt_exp x).sub_const 1 |>.div (hasDerivAt_id x) hx0
  apply (hd.congr_of_eventuallyEq hevent).congr_deriv
  rw [eta_eq_div hx0]
  simp only [id_eq]
  field_simp [hx0]
  ring

set_option maxHeartbeats 800000 in

lemma eta_slope_gt_half {x : ℝ} (hx : 0 < x) :
    (1 / 2 : ℝ) < eta x - (eta x - 1) / x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  let F : ℝ → ℝ := fun t => Real.exp (t * x) * (t * x - 1) / x ^ 2
  have hF : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (t * Real.exp (t * x)) t := by
    intro t _
    dsimp [F]
    have h := ((((hasDerivAt_id t).mul_const x).exp.mul
      (((hasDerivAt_id t).mul_const x).sub_const 1)).div_const (x ^ 2))
    have h' : HasDerivAt F
        ((Real.exp (t * x) * x * (t * x - 1) + Real.exp (t * x) * x) / x ^ 2) t := by
      simpa only [F, Pi.mul_apply, id_eq, one_mul] using h
    apply h'.congr_deriv
    field_simp [hx0]
    ring
  have hint : (∫ t in (0 : ℝ)..1, t * Real.exp (t * x)) =
      eta x - (eta x - 1) / x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuous_id.mul (Real.continuous_exp.comp
        (continuous_id.mul continuous_const))).intervalIntegrable 0 1)]
    rw [eta_eq_div hx0]
    dsimp [F]
    norm_num only [one_mul, zero_mul, Real.exp_zero]
    field_simp [hx0]
    ring
  rw [← hint]
  have hpos : 0 < ∫ t in (0 : ℝ)..1, t * (Real.exp (t * x) - 1) := by
    apply intervalIntegral.integral_pos (by norm_num)
    · fun_prop
    · intro t ht
      exact mul_nonneg ht.1.le
        (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg ht.1.le hx.le)))
    · refine ⟨1, by simp, ?_⟩
      simpa using Real.one_lt_exp_iff.mpr hx
  have hid : (∫ t in (0 : ℝ)..1, t) = (1 / 2 : ℝ) := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => t * t / 2) (f' := fun t : ℝ => t)
      (fun t _ => by
        have h := ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2
        simpa [Pi.mul_apply] using h)
      (continuous_id.intervalIntegrable 0 1)
    norm_num at hi ⊢ <;> exact hi
  rw [← hid]
  have hdecomp : (∫ t in (0 : ℝ)..1, t * Real.exp (t * x)) -
      (∫ t in (0 : ℝ)..1, t) =
      ∫ t in (0 : ℝ)..1, t * (Real.exp (t * x) - 1) := by
    have hi := intervalIntegral.integral_sub
      (f := fun t : ℝ => t * Real.exp (t * x)) (g := fun t : ℝ => t)
      ((continuous_id.mul (Real.continuous_exp.comp
        (continuous_id.mul continuous_const))).intervalIntegrable (μ := volume) 0 1)
      (continuous_id.intervalIntegrable (μ := volume) 0 1)
    rw [← hi]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  linarith

set_option maxHeartbeats 800000 in

lemma eta_strictMonoOn : StrictMonoOn eta (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) eta_continuous.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(eta_hasDerivAt hx).deriv]
  linarith [eta_slope_gt_half hx]

set_option maxHeartbeats 800000 in

lemma eta_tendsto_atTop : Tendsto eta atTop atTop := by
  have hquot := Real.tendsto_exp_div_pow_atTop 1
  have hbase : Tendsto (fun x : ℝ => Real.exp x / x ^ 1 - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) hquot)
  apply tendsto_atTop_mono' atTop ?_ hbase
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : x ≠ 0 := by linarith
  rw [eta_eq_div hx0]
  have hxinv : 1 / x ≤ 1 := by
    rw [div_le_one (by linarith : 0 < x)]
    exact hx
  simp only [pow_one]
  calc
    Real.exp x / x - 1 ≤ Real.exp x / x - 1 / x := sub_le_sub_left hxinv _
    _ = (Real.exp x - 1) / x := by ring

set_option maxHeartbeats 800000 in

lemma eta_image_Ici : eta '' Ici (0 : ℝ) = Ici 1 := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    simpa using eta_strictMonoOn.monotoneOn (by simp : (0 : ℝ) ∈ Ici 0) hx hx
  · intro y hy
    obtain ⟨b, hb⟩ : ∃ b : ℝ, 0 ≤ b ∧ y ≤ eta b := by
      have he := (tendsto_atTop.1 eta_tendsto_atTop y).and (eventually_ge_atTop (0 : ℝ))
      rcases he.exists with ⟨b, hby, hb0⟩
      exact ⟨b, hb0, hby⟩
    rcases hb with ⟨hb0, hby⟩
    have hy' : y ∈ Icc (eta 0) (eta b) := by simpa using ⟨hy, hby⟩
    rcases intermediate_value_Icc hb0 eta_continuous.continuousOn hy' with ⟨x, hx, hxy⟩
    exact ⟨x, hx.1, hxy⟩

set_option maxHeartbeats 800000 in

noncomputable def etaOrderIso : (Ici (0 : ℝ)) ≃o (Ici (1 : ℝ)) :=
  (eta_strictMonoOn.orderIso eta (Ici 0)).trans
    (Set.orderIsoOfEq (eta '' Ici (0 : ℝ)) (Ici 1) eta_image_Ici)

set_option maxHeartbeats 800000 in

noncomputable def xi (s : ℝ) : ℝ :=
  ((etaOrderIso.symm ⟨max s 1, le_max_right s 1⟩ : Ici (0 : ℝ)) : ℝ)

set_option maxHeartbeats 800000 in

lemma xi_continuous : Continuous xi := by
  exact continuous_subtype_val.comp
    (etaOrderIso.symm.continuous.comp
      ((continuous_id.max continuous_const).subtype_mk _))

set_option maxHeartbeats 800000 in

lemma eta_xi (s : ℝ) : eta (xi s) = max s 1 := by
  change (etaOrderIso (etaOrderIso.symm ⟨max s 1, le_max_right s 1⟩) : ℝ) = _
  rw [etaOrderIso.apply_symm_apply]

set_option maxHeartbeats 800000 in

lemma xi_pos {s : ℝ} (hs : 1 < s) : 0 < xi s := by
  have hmono := eta_strictMonoOn
  have hxi0 : 0 ≤ xi s := (etaOrderIso.symm ⟨max s 1, le_max_right s 1⟩).property
  refine lt_of_le_of_ne hxi0 ?_
  intro hzero
  have hxiz : xi s = 0 := hzero.symm
  have : eta (xi s) = 1 := by rw [hxiz, eta_zero]
  rw [eta_xi, max_eq_left hs.le] at this
  linarith

set_option maxHeartbeats 800000 in

lemma xi_equation {s : ℝ} (hs : 1 < s) :
    Real.exp (xi s) - 1 = s * xi s := by
  have hxp := xi_pos hs
  have h := eta_xi s
  rw [max_eq_left hs.le, eta_eq_div (ne_of_gt hxp)] at h
  field_simp [ne_of_gt hxp] at h
  linarith

set_option maxHeartbeats 800000 in

lemma xi_differentiableAt {s : ℝ} (hs : 1 < s) : DifferentiableAt ℝ xi s := by
  have hxp := xi_pos hs
  have hd := eta_hasDerivAt hxp
  apply (hd.of_local_left_inverse xi_continuous.continuousAt ?_ ?_).differentiableAt
  · linarith [eta_slope_gt_half hxp]
  · filter_upwards [Ioi_mem_nhds hs] with y hy
    rw [eta_xi, max_eq_left hy.le]

set_option maxHeartbeats 800000 in

lemma xi_etaSlopeLower {s : ℝ} (hs : 1 < s) :
    (1 / 2 : ℝ) < s - (s - 1) / xi s := by
  have hxp := xi_pos hs
  have heta : eta (xi s) = s := by rw [eta_xi, max_eq_left hs.le]
  have h := eta_slope_gt_half hxp
  rw [heta] at h
  exact h

set_option maxHeartbeats 800000 in

theorem canonicalXi_proposition1020 : Section10Lemma1028.Proposition1020Xi xi where
  continuous := xi_continuous
  positive := fun s hs => @xi_pos s hs
  equation := fun s hs => @xi_equation s hs
  differentiableAt := fun s hs => @xi_differentiableAt s hs
  etaSlopeLower := fun s hs => @xi_etaSlopeLower s hs

end Section10CanonicalXi

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEquation1056ScalarAbsorption

open Set Filter Topology MeasureTheory intervalIntegral

open scoped Interval

namespace Section10Equation1056ScalarAbsorption

open Section10Lemma1028

open Section10Equation1053

open Section10Equation1053NonCircular

open Section10Equation1053KernelExpansion

open Section10CanonicalXi

set_option maxHeartbeats 1600000 in

lemma kappaOneLogSlope_antitoneOn :
    AntitoneOn kappaOneLogSlope (Ici 2) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 2)
    (fun x hx => (kappaOneLogSlope_hasDerivAt (by change 2 ≤ x at hx; linarith)).continuousAt.continuousWithinAt)
  · intro x hx
    rw [interior_Ici] at hx
    change 2 < x at hx
    exact (kappaOneLogSlope_hasDerivAt (by linarith [hx])).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 2 < x at hx
    have hnum : 0 ≤ 2 * x ^ 2 + 1 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hnum) (sq_nonneg _)

set_option maxHeartbeats 1600000 in

lemma psiMinus_kappaOne_hasDerivAt_local
    {c s : ℝ} (hs : 1 ≤ s) :
    HasDerivAt (psiMinus explicitKappaOneAdjointPlus xi c)
      (xi s - c - kappaOneLogSlope s) s := by
  have hpos : 0 < explicitKappaOneAdjointPlus (s + 1) :=
    explicitKappaOneAdjointPlus_pos (by linarith)
  have hadj0 : HasDerivAt explicitKappaOneAdjointPlus (2 * (s + 1) - 2) (s + 1) := by
    have hp :=
      ((hasDerivAt_pow 2 (s + 1)).sub
        ((hasDerivAt_id (s + 1)).const_mul 2) |>.add_const (1 / 2))
    exact hp.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl)) |>.congr_deriv (by norm_num)
  have hadj := hadj0.comp s ((hasDerivAt_id s).add_const 1)
  have hlog := hadj.log (ne_of_gt hpos)
  have hphase := (xiPhase_hasDerivAt canonicalXi_proposition1020 s).sub
    (by simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul c)
  have hout := hphase.sub hlog
  have hden : 2 * s ^ 2 - 1 ≠ 0 := by nlinarith [sq_nonneg s]
  have hadjNe : explicitKappaOneAdjointPlus (s + 1) ≠ 0 := ne_of_gt hpos
  have hslope : (2 * (s + 1) - 2) * 1 /
      (explicitKappaOneAdjointPlus ∘ fun x => id x + 1) s = kappaOneLogSlope s := by
    simp only [Function.comp_apply, id_eq]
    dsimp [explicitKappaOneAdjointPlus, kappaOneLogSlope]
    apply (div_eq_div_iff hadjNe hden).2
    dsimp [explicitKappaOneAdjointPlus]
    ring
  apply (hout.congr_deriv (by rw [hslope])).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun _ => rfl)

set_option maxHeartbeats 1600000 in

lemma psiMinus_secant_lower
    {c s t : ℝ} (hs : 3 ≤ s) (ht : t ∈ Icc (s - 1) s) :
    (xi (s - 1) - c - kappaOneLogSlope (s - 1)) * (t - (s - 1)) ≤
      psiMinus explicitKappaOneAdjointPlus xi c t -
        psiMinus explicitKappaOneAdjointPlus xi c (s - 1) := by
  let m := xi (s - 1) - c - kappaOneLogSlope (s - 1)
  let g : ℝ → ℝ := fun u => psiMinus explicitKappaOneAdjointPlus xi c u - m * u
  have hgcont : ContinuousOn g (Icc (s - 1) s) := by
    intro u hu
    have hd := psiMinus_kappaOne_hasDerivAt_local
      (c := c) (s := u) (by linarith [hu.1])
    exact (hd.sub ((hasDerivAt_id u).const_mul m)).continuousAt.continuousWithinAt
  have hgmono : MonotoneOn g (Icc (s - 1) s) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (s - 1) s) hgcont
    · intro u hu
      have huI : u ∈ Icc (s - 1) s := by
        rw [interior_Icc] at hu
        exact ⟨hu.1.le, hu.2.le⟩
      exact (psiMinus_kappaOne_hasDerivAt_local
        (c := c) (s := u) (by linarith [huI.1])).sub
          ((hasDerivAt_id u).const_mul m) |>.hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hxi : xi (s - 1) ≤ xi u := by
        have hsec := proposition1020_secant_nonneg canonicalXi_proposition1020
          (t := s - 1) (s := u) (by linarith) hu.1.le
        linarith
      have hk : kappaOneLogSlope u ≤ kappaOneLogSlope (s - 1) :=
        kappaOneLogSlope_antitoneOn (by change 2 ≤ s - 1; linarith)
          (by change 2 ≤ u; linarith [hu.1])
          hu.1.le
      dsimp [m]
      linarith
  have hmono := hgmono (by exact ⟨le_rfl, by linarith⟩) ht ht.1
  dsimp [g, m] at hmono ⊢
  linarith

set_option maxHeartbeats 1600000 in

lemma normalized_kernel_le
    {c s : ℝ} (hs : 3 ≤ s)
    (hm : 0 < xi (s - 1) - c - kappaOneLogSlope (s - 1)) :
    (∫ t in s - 1..s,
      Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t)) /
        Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c (s - 1)) ≤
      (1 - Real.exp (-(xi (s - 1) - c - kappaOneLogSlope (s - 1)))) /
        (xi (s - 1) - c - kappaOneLogSlope (s - 1)) := by
  let m := xi (s - 1) - c - kappaOneLogSlope (s - 1)
  let q := psiMinus explicitKappaOneAdjointPlus xi c (s - 1)
  have hm' : 0 < m := hm
  have hcontL : ContinuousOn
      (fun t => Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))
      (Icc (s - 1) s) := by
    intro t ht
    exact (Real.continuous_exp.continuousAt.comp_of_eq
      (psiMinus_kappaOne_hasDerivAt_local
        (c := c) (s := t) (by linarith [ht.1])).continuousAt.neg rfl).continuousWithinAt
  have hcontR : ContinuousOn
      (fun t => Real.exp (-q) * Real.exp (-m * (t - (s - 1))))
      (Icc (s - 1) s) := by fun_prop
  have hint :
      (∫ t in s - 1..s,
        Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t)) ≤
      ∫ t in s - 1..s,
        Real.exp (-q) * Real.exp (-m * (t - (s - 1))) := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact hcontL.intervalIntegrable_of_Icc (by linarith)
    · exact hcontR.intervalIntegrable_of_Icc (by linarith)
    · intro t ht
      have hsec := psiMinus_secant_lower (c := c) hs ht
      dsimp [m, q]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
  have hcalc :
      (∫ t in s - 1..s,
        Real.exp (-q) * Real.exp (-m * (t - (s - 1)))) =
      Real.exp (-q) * ((1 - Real.exp (-m)) / m) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hderiv : ∀ t ∈ uIcc (s - 1) s,
        HasDerivAt (fun u : ℝ => Real.exp (-m * (u - (s - 1))) / (-m))
          (Real.exp (-m * (t - (s - 1)))) t := by
      intro t _
      have h := (((hasDerivAt_id t).sub_const (s - 1)).const_mul (-m)).exp
      have hh := h.div_const (-m)
      have hc : (Real.exp (-m * (t - (s - 1))) * (-m * 1)) / (-m) =
          Real.exp (-m * (t - (s - 1))) := by
        rw [mul_one, mul_div_cancel_right₀ _ (neg_ne_zero.mpr (ne_of_gt hm'))]
      simpa only [id_eq] using hh.congr_deriv hc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _)]
    rw [show s - (s - 1) = 1 by ring]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    have hm0 : m ≠ 0 := ne_of_gt hm'
    field_simp [hm0]
    ring
  rw [hcalc] at hint
  have hqpos : 0 < Real.exp (-q) := Real.exp_pos _
  have hdiv :
      (∫ t in s - 1..s, Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t)) /
          Real.exp (-q) ≤ (1 - Real.exp (-m)) / m := by
    apply (div_le_iff₀ hqpos).2
    calc
      (∫ t in s - 1..s, Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t)) ≤
          Real.exp (-q) * ((1 - Real.exp (-m)) / m) := hint
      _ = ((1 - Real.exp (-m)) / m) * Real.exp (-q) := mul_comm _ _
  simpa [q, m] using hdiv

set_option maxHeartbeats 1600000 in

lemma scalar_absorption_of_elementary_bounds
    {c s : ℝ} (hs : 3 ≤ s)
    (hm : 0 < xi (s - 1) - c - kappaOneLogSlope (s - 1))
    (hA : 0 < xi s - c - 2 / s)
    (hgap :
      (xi s - c - 2 / s) -
          (xi (s - 1) - c - kappaOneLogSlope (s - 1)) <
        (xi s - c - 2 / s) *
          Real.exp (-(xi (s - 1) - c - kappaOneLogSlope (s - 1)))) :
    Equation1053EarliestScalarInequality xi c s := by
  let A := xi s - c - 2 / s
  let m := xi (s - 1) - c - kappaOneLogSlope (s - 1)
  have hm' : 0 < m := hm
  have hK := normalized_kernel_le (c := c) hs hm
  have hfactor : A * ((1 - Real.exp (-m)) / m) < 1 := by
    have hh : A * (1 - Real.exp (-m)) / m < 1 := by
      apply (div_lt_iff₀ hm').2
      dsimp [A, m] at hgap ⊢
      nlinarith
    convert hh using 1; ring
  unfold Equation1053EarliestScalarInequality equation1056ScalarRatio
  have hmul := mul_le_mul_of_nonneg_left hK hA.le
  apply lt_of_le_of_lt _ hfactor
  dsimp [A, m] at hmul ⊢
  convert hmul using 1; ring

set_option maxHeartbeats 1600000 in

lemma xi_unit_increment_le
    {s : ℝ} (hs : 4 ≤ s) (hx : 2 ≤ xi (s - 1)) :
    xi s - xi (s - 1) ≤ 2 / (s - 1) := by
  have hlt : s - 1 < s := by linarith
  obtain ⟨u, hu, hdu⟩ := exists_hasDerivAt_eq_slope
    xi (deriv xi) hlt xi_continuous.continuousOn
    (fun v hv => (xi_differentiableAt (by linarith [hv.1, hs])).hasDerivAt)
  have hmono : xi (s - 1) ≤ xi u := by
    have hsec := proposition1020_secant_nonneg canonicalXi_proposition1020
      (t := s - 1) (s := u) (by linarith) hu.1.le
    linarith
  have hxu : 2 ≤ xi u := hx.trans hmono
  have hu0 : 0 < u := by linarith [hu.1, hs]
  have hden : u / 2 ≤ u - (u - 1) / xi u := by
    have hxupos : 0 < xi u := by linarith
    have hq : (u - 1) / xi u ≤ u / 2 := by
      apply (div_le_iff₀ hxupos).2
      nlinarith
    linarith
  have hdenpos : 0 < u - (u - 1) / xi u := by linarith
  have hdle : deriv xi u ≤ 2 / u := by
    rw [(canonicalXi_proposition1020.hasDerivAt (by linarith [hu.1, hs])).deriv]
    apply (div_le_div_iff₀ hdenpos hu0).2
    nlinarith
  have hfrac : 2 / u ≤ 2 / (s - 1) := by
    exact div_le_div_of_nonneg_left (by norm_num)
      (sub_pos.mpr (lt_of_lt_of_le (by norm_num) hs)) hu.1.le
  rw [hdu] at hdle
  have hslope := hdle.trans hfrac
  have hpos : 0 < s - (s - 1) := by linarith
  have hout := (div_le_iff₀ hpos).1 hslope
  have hone : s - (s - 1) = 1 := by ring
  rw [hone, mul_one] at hout
  exact hout

set_option maxHeartbeats 1600000 in

lemma kappaOneLogSlope_nonneg {u : ℝ} (hu : 2 ≤ u) :
    0 ≤ kappaOneLogSlope u := by
  have hden : 0 < 2 * u ^ 2 - 1 := by nlinarith [sq_nonneg u]
  exact div_nonneg (by positivity) hden.le

set_option maxHeartbeats 1600000 in

lemma kappaOneLogSlope_le_three_div {u : ℝ} (hu : 2 ≤ u) :
    kappaOneLogSlope u ≤ 3 / u := by
  have hu0 : 0 < u := by linarith
  have hden : 0 < 2 * u ^ 2 - 1 := by nlinarith [sq_nonneg u]
  dsimp [kappaOneLogSlope]
  apply (div_le_div_iff₀ hden hu0).2
  nlinarith [sq_nonneg (u - 2)]

end Section10Equation1056ScalarAbsorption

end
