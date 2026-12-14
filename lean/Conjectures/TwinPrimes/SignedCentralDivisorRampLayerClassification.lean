import Mathlib

namespace SignedCentralDivisorRampAux

open Finset

private lemma max_sub_max_neg (x : ℝ) : max 0 x - max 0 (-x) = x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
  · rw [max_eq_left h, max_eq_right (by linarith), zero_sub, neg_neg]

private lemma sum_powerset_alt {α : Type*} [DecidableEq α] (P : Finset α) (hP : 1 ≤ P.card) :
    ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card = 0 := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  let Q := P.erase p
  have hPeq : P = insert p Q := (Finset.insert_erase hp).symm
  have hpQ : p ∉ Q := Finset.notMem_erase p P
  rw [hPeq, Finset.powerset_insert]
  have hdisj : Disjoint Q.powerset (Q.powerset.image (insert p)) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
    exact hpQ (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self p T))
  rw [Finset.sum_union hdisj, Finset.sum_image]
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hpT : p ∉ T := fun h => hpQ (Finset.mem_powerset.mp hT h)
    rw [Finset.card_insert_of_notMem hpT, pow_succ]
    ring
  · intro T₁ hT₁ T₂ hT₂ heq
    have hp1 : p ∉ T₁ := fun h => hpQ (Finset.mem_powerset.mp hT₁ h)
    have hp2 : p ∉ T₂ := fun h => hpQ (Finset.mem_powerset.mp hT₂ h)
    have := congrArg (fun S => S.erase p) heq
    simpa [Finset.erase_insert hp1, Finset.erase_insert hp2] using this

private lemma sum_powerset_alt_linear {α : Type*} [DecidableEq α] (P : Finset α)
    (hP : 2 ≤ P.card) (a : α → ℝ) :
    ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * (∑ x ∈ S, a x) = 0 := by
  have hswap : (∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * (∑ x ∈ S, a x)) =
      ∑ x ∈ P, a x * (∑ S ∈ P.powerset.filter (fun S => x ∈ S), (-1 : ℝ) ^ S.card) := by
    simp_rw [Finset.mul_sum]
    have h1 : ∀ S ∈ P.powerset,
        (∑ x ∈ S, (-1 : ℝ) ^ S.card * a x) =
        ∑ x ∈ P, if x ∈ S then (-1 : ℝ) ^ S.card * a x else 0 := by
      intro S hS
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hS)]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> ring
  rw [hswap]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hinner : (∑ S ∈ P.powerset.filter (fun S => x ∈ S), (-1 : ℝ) ^ S.card) = 0 := by
    let Q := P.erase x
    have hxQ : x ∉ Q := Finset.notMem_erase x P
    have hQcard : 1 ≤ Q.card := by
      have hcard : Q.card = P.card - 1 := Finset.card_erase_of_mem hx
      omega
    have hbij : P.powerset.filter (fun S => x ∈ S) = Q.powerset.image (insert x) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
      constructor
      · rintro ⟨hSP, hxS⟩
        refine ⟨S.erase x, ?_, Finset.insert_erase hxS⟩
        intro y hy
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, hSP (Finset.mem_erase.mp hy).2⟩
      · rintro ⟨T, hTQ, rfl⟩
        refine ⟨?_, Finset.mem_insert_self x T⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyT
        · exact hx
        · exact (Finset.mem_erase.mp (hTQ hyT)).2
    rw [hbij, Finset.sum_image]
    · have hterm : ∀ T ∈ Q.powerset, (-1 : ℝ) ^ (insert x T).card = -((-1 : ℝ) ^ T.card) := by
        intro T hT
        have hxT : x ∉ T := fun h => hxQ (Finset.mem_powerset.mp hT h)
        rw [Finset.card_insert_of_notMem hxT, pow_succ]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, sum_powerset_alt Q hQcard, neg_zero]
    · intro T₁ hT₁ T₂ hT₂ heq
      have hx1 : x ∉ T₁ := fun h => hxQ (Finset.mem_powerset.mp hT₁ h)
      have hx2 : x ∉ T₂ := fun h => hxQ (Finset.mem_powerset.mp hT₂ h)
      have := congrArg (fun S => S.erase x) heq
      simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this
  rw [hinner, mul_zero]

private lemma sum_powerset_alt_aff {α : Type*} [DecidableEq α] (P : Finset α)
    (hP : 2 ≤ P.card) (a : α → ℝ) :
    ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * (1 - 2 * ∑ x ∈ S, a x) = 0 := by
  have hsplit : (∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * (1 - 2 * ∑ x ∈ S, a x)) =
      (∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card) -
      2 * (∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * (∑ x ∈ S, a x)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    ring
  rw [hsplit, sum_powerset_alt P (by omega), sum_powerset_alt_linear P hP a]
  ring

private lemma prod_subset_squarefree {m : ℕ} (hsq : Squarefree m) {S : Finset ℕ}
    (hS : S ⊆ m.primeFactors) :
    Squarefree (∏ p ∈ S, p) ∧ (∏ p ∈ S, p) ∣ m ∧ (∏ p ∈ S, p) ≠ 0 := by
  have hprod_m : ∏ p ∈ m.primeFactors, p = m :=
    Nat.prod_primeFactors_of_squarefree hsq
  have hdvd : (∏ p ∈ S, p) ∣ m := by
    rw [← hprod_m]
    exact Finset.prod_dvd_prod_of_subset S m.primeFactors id hS
  have hsqS : Squarefree (∏ p ∈ S, p) := hsq.squarefree_of_dvd hdvd
  have hne : (∏ p ∈ S, p) ≠ 0 := hsqS.ne_zero
  exact ⟨hsqS, hdvd, hne⟩

private lemma primeFactors_prod_subset {m : ℕ} {S : Finset ℕ}
    (hS : S ⊆ m.primeFactors) :
    (∏ p ∈ S, p).primeFactors = S := by
  have hprime : ∀ p ∈ S, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp (hS hp)).1
  exact Nat.primeFactors_prod hprime

private lemma cardFactors_prod_primes {S : Finset ℕ} (hprime : ∀ p ∈ S, Nat.Prime p) :
    ArithmeticFunction.cardFactors (∏ p ∈ S, p) = S.card := by
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert p S hpS ih =>
    have hp : Nat.Prime p := hprime p (Finset.mem_insert_self p S)
    have hS : ∀ q ∈ S, Nat.Prime q := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
    have hprod_ne : (∏ q ∈ S, q) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      exact fun q hq => (hS q hq).ne_zero
    rw [Finset.prod_insert hpS, ArithmeticFunction.cardFactors_mul hp.ne_zero hprod_ne,
      ArithmeticFunction.cardFactors_apply_prime hp, ih hS, Finset.card_insert_of_notMem hpS]
    omega

private lemma moebius_prod_subset {m : ℕ} (hsq : Squarefree m) {S : Finset ℕ}
    (hS : S ⊆ m.primeFactors) :
    (ArithmeticFunction.moebius (∏ p ∈ S, p) : ℝ) = (-1 : ℝ) ^ S.card := by
  have h1 := prod_subset_squarefree hsq hS
  have hprime : ∀ p ∈ S, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp (hS hp)).1
  rw [ArithmeticFunction.moebius_apply_of_squarefree h1.1, cardFactors_prod_primes hprime]
  push_cast
  rfl

private lemma log_prod_subset {m : ℕ} {S : Finset ℕ} (hS : S ⊆ m.primeFactors) :
    Real.log ((∏ p ∈ S, p : ℕ) : ℝ) = ∑ p ∈ S, Real.log (p : ℝ) := by
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp (hS hp)).1
  exact_mod_cast hp_prime.ne_zero

private lemma Z_eq_powerset {m : ℕ} (hm : 1 < m) (hsq : Squarefree m) :
    let a := fun p : ℕ => Real.log (p : ℝ) / Real.log (m : ℝ)
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) *
      max 0 (1 - 2 * Real.log (d : ℝ) / Real.log (m : ℝ))) =
    ∑ S ∈ m.primeFactors.powerset,
      (-1 : ℝ) ^ S.card * max 0 (1 - 2 * ∑ p ∈ S, a p) := by
  intro a
  symm
  refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
  · intro S hS
    have h1 := prod_subset_squarefree hsq (Finset.mem_powerset.mp hS)
    exact Nat.mem_divisors.mpr ⟨h1.2.1, by omega⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have h1 := primeFactors_prod_subset (Finset.mem_powerset.mp hS₁)
    have h2 := primeFactors_prod_subset (Finset.mem_powerset.mp hS₂)
    rw [← h1, ← h2, heq]
  · intro d hd
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
    have hd_sq : Squarefree d := hsq.squarefree_of_dvd hdvd
    have hsub : d.primeFactors ⊆ m.primeFactors := Nat.primeFactors_mono hdvd (by omega)
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr hsub,
      Nat.prod_primeFactors_of_squarefree hd_sq⟩
  · intro S hS
    have hsub : S ⊆ m.primeFactors := Finset.mem_powerset.mp hS
    rw [moebius_prod_subset hsq hsub, log_prod_subset hsub]
    dsimp only [a]
    rw [← Finset.sum_div, mul_div_assoc]

private lemma sum_a_eq_one {m : ℕ} (hm : 1 < m) (hsq : Squarefree m) :
    (∑ p ∈ m.primeFactors, Real.log (p : ℝ) / Real.log (m : ℝ)) = 1 := by
  have hL : Real.log (m : ℝ) ≠ 0 := by
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    exact (Real.log_pos hm1).ne'
  rw [← Finset.sum_div, ← log_prod_subset (Finset.Subset.refl _),
    Nat.prod_primeFactors_of_squarefree hsq, div_self hL]

private lemma a_pos {m p : ℕ} (hm : 1 < m) (hp : p ∈ m.primeFactors) :
    0 < Real.log (p : ℝ) / Real.log (m : ℝ) := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  exact div_pos (Real.log_pos hp1) (Real.log_pos hm1)

private lemma a_lt_of_lt {m p q : ℕ} (hm : 1 < m) (hp : 0 < p) (hpq : p < q) :
    Real.log (p : ℝ) / Real.log (m : ℝ) < Real.log (q : ℝ) / Real.log (m : ℝ) := by
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hL : 0 < Real.log (m : ℝ) := Real.log_pos hm1
  exact div_lt_div_of_pos_right (Real.log_lt_log (by exact_mod_cast hp) (by exact_mod_cast hpq)) hL

private lemma sum_powerset_insert_ramp {α : Type*} [DecidableEq α] {x : α} {Q : Finset α}
    (hx : x ∉ Q) (a : α → ℝ) (c : ℝ) :
    (∑ S ∈ (insert x Q).powerset, (-1 : ℝ) ^ S.card * max 0 (c - 2 * ∑ y ∈ S, a y)) =
    (∑ S ∈ Q.powerset, (-1 : ℝ) ^ S.card * max 0 (c - 2 * ∑ y ∈ S, a y)) -
    (∑ S ∈ Q.powerset, (-1 : ℝ) ^ S.card * max 0 ((c - 2 * a x) - 2 * ∑ y ∈ S, a y)) := by
  rw [Finset.powerset_insert]
  have hdisj : Disjoint Q.powerset (Q.powerset.image (insert x)) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
    exact hx (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self x T))
  rw [Finset.sum_union hdisj, Finset.sum_image]
  · rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun T hT => ?_
    have hxT : x ∉ T := fun h => hx (Finset.mem_powerset.mp hT h)
    rw [Finset.card_insert_of_notMem hxT, pow_succ, Finset.sum_insert hxT]
    have harg : c - 2 * (a x + ∑ y ∈ T, a y) = (c - 2 * a x) - 2 * ∑ y ∈ T, a y := by ring
    rw [harg]
    ring
  · intro T₁ hT₁ T₂ hT₂ heq
    have hx1 : x ∉ T₁ := fun h => hx (Finset.mem_powerset.mp hT₁ h)
    have hx2 : x ∉ T₂ := fun h => hx (Finset.mem_powerset.mp hT₂ h)
    have := congrArg (fun S => S.erase x) heq
    simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this

private lemma sum_powerset_singleton_ramp {α : Type*} [DecidableEq α] (x : α) (a : α → ℝ) (c : ℝ) :
    (∑ S ∈ ({x} : Finset α).powerset, (-1 : ℝ) ^ S.card * max 0 (c - 2 * ∑ y ∈ S, a y)) =
    max 0 c - max 0 (c - 2 * a x) := by
  have hpow : ({x} : Finset α).powerset = {∅, {x}} := by
    ext S
    simp [Finset.subset_singleton_iff]
  rw [hpow, Finset.sum_pair (by simp)]
  simp only [Finset.card_empty, pow_zero, Finset.sum_empty, mul_zero, sub_zero, one_mul,
    Finset.card_singleton, pow_one, Finset.sum_singleton]
  ring

private lemma ramp4_eval (ap aq ar as : ℝ)
    (hsum : ap + aq + ar + as = 1)
    (hpq : ap < aq) (hqr : aq < ar) (hrs : ar < as) (has : as < 1 / 2) :
    (((max 0 1 - max 0 (1 - 2 * as)) -
      (max 0 (1 - 2 * ar) - max 0 (1 - 2 * ar - 2 * as))) -
     ((max 0 (1 - 2 * aq) - max 0 (1 - 2 * aq - 2 * as)) -
      (max 0 (1 - 2 * aq - 2 * ar) - max 0 (1 - 2 * aq - 2 * ar - 2 * as)))) -
    (((max 0 (1 - 2 * ap) - max 0 (1 - 2 * ap - 2 * as)) -
      (max 0 (1 - 2 * ap - 2 * ar) - max 0 (1 - 2 * ap - 2 * ar - 2 * as))) -
     ((max 0 (1 - 2 * ap - 2 * aq) - max 0 (1 - 2 * ap - 2 * aq - 2 * as)) -
      (max 0 (1 - 2 * ap - 2 * aq - 2 * ar) -
        max 0 (1 - 2 * ap - 2 * aq - 2 * ar - 2 * as)))) =
    -4 * min ap (1 / 2 - as) := by
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1),
    max_eq_right (by linarith : (0 : ℝ) ≤ 1 - 2 * ap),
    max_eq_right (by linarith : (0 : ℝ) ≤ 1 - 2 * aq),
    max_eq_right (by linarith : (0 : ℝ) ≤ 1 - 2 * ar),
    max_eq_right (by linarith : (0 : ℝ) ≤ 1 - 2 * as),
    max_eq_right (by linarith : (0 : ℝ) ≤ 1 - 2 * ap - 2 * aq),
    max_eq_right (by linarith : (0 : ℝ) ≤ 1 - 2 * ap - 2 * ar),
    max_eq_left (by linarith : 1 - 2 * aq - 2 * as ≤ 0),
    max_eq_left (by linarith : 1 - 2 * ar - 2 * as ≤ 0),
    max_eq_left (by linarith : 1 - 2 * ap - 2 * aq - 2 * ar ≤ 0),
    max_eq_left (by linarith : 1 - 2 * ap - 2 * aq - 2 * as ≤ 0),
    max_eq_left (by linarith : 1 - 2 * ap - 2 * ar - 2 * as ≤ 0),
    max_eq_left (by linarith : 1 - 2 * aq - 2 * ar - 2 * as ≤ 0),
    max_eq_left (by linarith : 1 - 2 * ap - 2 * aq - 2 * ar - 2 * as ≤ 0)]
  rcases le_total ap (1 / 2 - as) with hle | hle
  · rw [min_eq_left hle, max_eq_right (by linarith : (0 : ℝ) ≤ 1 - 2 * ap - 2 * as),
      max_eq_left (by linarith : 1 - 2 * aq - 2 * ar ≤ 0)]
    linarith
  · rw [min_eq_right hle, max_eq_left (by linarith : 1 - 2 * ap - 2 * as ≤ 0),
      max_eq_right (by linarith : (0 : ℝ) ≤ 1 - 2 * aq - 2 * ar)]
    linarith

end SignedCentralDivisorRampAux

theorem Conjectures.TwinPrimes.SignedCentralDivisorRampLayerClassification : (by
  classical
  exact
    ∀ m : ℕ, 1 < m → Squarefree m →
    let Z := ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) *
     max 0 (1-2*Real.log (d:ℝ)/Real.log (m:ℝ))
    let k := m.primeFactors.card
    let a := fun p : ℕ => Real.log (p:ℝ)/Real.log (m:ℝ)
    (m.Prime → Z = 1) ∧ (Odd k → ¬m.Prime → Z = 0) ∧
    (k = 2 → Z = 2*a m.minFac) ∧
    (4 ≤ k → (∃ p ∈ m.primeFactors, m ≤ p^2) → Z = 0) ∧
    (∀ p q r s : ℕ, p.Prime → q.Prime → r.Prime → s.Prime → p < q → q < r → r < s →
     m=p*q*r*s → s^2 < m → Z = -4*min (a p) (1/2-a s))) := by
  classical
  intro m hm hsq Z k a
  let P := m.primeFactors
  let f : Finset ℕ → ℝ := fun S => 1 - 2 * ∑ p ∈ S, a p
  have hZ : Z = ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * max 0 (f S) :=
    SignedCentralDivisorRampAux.Z_eq_powerset hm hsq
  have hsum_all : ∑ p ∈ P, a p = 1 := SignedCentralDivisorRampAux.sum_a_eq_one hm hsq
  have hf_comp : ∀ S ∈ P.powerset, f (P \ S) = -f S := by
    intro S hS
    have hsub : S ⊆ P := Finset.mem_powerset.mp hS
    have hadd : (∑ p ∈ P \ S, a p) + (∑ p ∈ S, a p) = 1 := by
      rw [Finset.sum_sdiff hsub, hsum_all]
    dsimp only [f]
    linarith
  have hm_pos : (0 : ℝ) < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hprime
    have hPeq : P = {m} := hprime.primeFactors
    have ham : a m = 1 := by
      dsimp only [a]
      exact div_self hm_pos.ne'
    rw [hZ, hPeq]
    have hpow : ({m} : Finset ℕ).powerset = {∅, {m}} := by
      ext S
      simp [Finset.subset_singleton_iff]
    rw [hpow, Finset.sum_pair (by simp)]
    simp only [f, Finset.card_empty, pow_zero, Finset.sum_empty, mul_zero, sub_zero,
      Finset.card_singleton, pow_one, Finset.sum_singleton, ham]
    norm_num
  · intro hodd hnotprime
    have hk_ne0 : k ≠ 0 := by
      intro h0
      have hPe : P = ∅ := Finset.card_eq_zero.mp h0
      have hprod := Nat.prod_primeFactors_of_squarefree hsq
      change ∏ p ∈ P, p = m at hprod
      rw [hPe, Finset.prod_empty] at hprod
      omega
    have hk_ne1 : k ≠ 1 := by
      intro h1
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
      have hPeq : P = {p} := hp
      have hprod := Nat.prod_primeFactors_of_squarefree hsq
      change ∏ q ∈ P, q = m at hprod
      rw [hPeq, Finset.prod_singleton] at hprod
      have hp_prime : Nat.Prime p := by
        have : p ∈ m.primeFactors := by change p ∈ P; rw [hPeq]; exact Finset.mem_singleton_self p
        exact (Nat.mem_primeFactors.mp this).1
      rw [← hprod] at hnotprime
      exact hnotprime hp_prime
    have hk_ge2 : 2 ≤ P.card := by
      change 2 ≤ k
      omega
    have hZ_comp : Z = ∑ S ∈ P.powerset, (-1 : ℝ) ^ (P \ S).card * max 0 (f (P \ S)) := by
      rw [hZ]
      symm
      refine Finset.sum_bij (fun S _ => P \ S) ?_ ?_ ?_ ?_
      · intro S _
        exact Finset.mem_powerset.mpr Finset.sdiff_subset
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS₁)
        have h2 := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS₂)
        rw [← h1, ← h2, heq]
      · intro S hS
        exact ⟨P \ S, Finset.mem_powerset.mpr Finset.sdiff_subset,
          Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)⟩
      · intro _ _; rfl
    have h2Z : 2 * Z = 0 := by
      have hsum_add : Z + Z =
          (∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * max 0 (f S)) +
          (∑ S ∈ P.powerset, (-1 : ℝ) ^ (P \ S).card * max 0 (f (P \ S))) :=
        congrArg₂ (· + ·) hZ hZ_comp
      calc
        2 * Z = Z + Z := by ring
        _ = (∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * max 0 (f S)) +
            (∑ S ∈ P.powerset, (-1 : ℝ) ^ (P \ S).card * max 0 (f (P \ S))) := hsum_add
        _ = ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * f S := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun S hS => ?_
            have hsub : S ⊆ P := Finset.mem_powerset.mp hS
            have hcard : (P \ S).card + S.card = k := by
              rw [Finset.card_sdiff_add_card_eq_card hsub]
            obtain ⟨t, ht⟩ := hodd
            have hsign : (-1 : ℝ) ^ (P \ S).card = -((-1 : ℝ) ^ S.card) := by
              have hmul : (-1 : ℝ) ^ (P \ S).card * (-1 : ℝ) ^ S.card = -1 := by
                rw [← pow_add, hcard, ht, pow_add, pow_mul]
                norm_num
              have hsq1 : (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card = 1 := by
                rw [← pow_add, ← two_mul, pow_mul]
                norm_num
              calc
                (-1 : ℝ) ^ (P \ S).card = ((-1 : ℝ) ^ (P \ S).card * (-1 : ℝ) ^ S.card) *
                    (-1 : ℝ) ^ S.card := by rw [mul_assoc, hsq1, mul_one]
                _ = (-1) * (-1 : ℝ) ^ S.card := by rw [hmul]
                _ = -((-1 : ℝ) ^ S.card) := by ring
            rw [hsign, hf_comp S hS]
            calc
              (-1 : ℝ) ^ S.card * max 0 (f S) + -((-1 : ℝ) ^ S.card) * max 0 (-f S) =
                  (-1 : ℝ) ^ S.card * (max 0 (f S) - max 0 (-f S)) := by ring
              _ = (-1 : ℝ) ^ S.card * f S := by
                  rw [SignedCentralDivisorRampAux.max_sub_max_neg]
        _ = 0 := SignedCentralDivisorRampAux.sum_powerset_alt_aff P hk_ge2 a
    linarith
  · intro hk2
    obtain ⟨p, q, hpq_ne, hPeq0⟩ := Finset.card_eq_two.mp hk2
    have hPeq : P = {p, q} := hPeq0
    have hp_mem : p ∈ m.primeFactors := by change p ∈ P; rw [hPeq]; simp
    have hq_mem : q ∈ m.primeFactors := by change q ∈ P; rw [hPeq]; simp
    have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp_mem).1
    have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hq_mem).1
    have hm_eq : p * q = m := by
      have hprod := Nat.prod_primeFactors_of_squarefree hsq
      change ∏ x ∈ P, x = m at hprod
      rw [hPeq, Finset.prod_pair hpq_ne] at hprod
      exact hprod
    have hsum_pq : a p + a q = 1 := by
      rw [← hsum_all, hPeq, Finset.sum_pair hpq_ne]
    have hpow : ({p, q} : Finset ℕ).powerset = {∅, {p}, {q}, {p, q}} := by
      ext S
      simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hS
        by_cases hpS : p ∈ S <;> by_cases hqS : q ∈ S
        · right; right; right; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hx => by simpa using hS hx, fun hx => hx.elim (· ▸ hpS) (· ▸ hqS)⟩
        · right; left; ext x; simp only [Finset.mem_singleton]
          refine ⟨fun hx => ?_, fun hx => hx ▸ hpS⟩
          rcases Finset.mem_insert.mp (hS hx) with rfl | hxq
          · rfl
          · exact absurd (Finset.mem_singleton.mp hxq ▸ hx) hqS
        · right; right; left; ext x; simp only [Finset.mem_singleton]
          refine ⟨fun hx => ?_, fun hx => hx ▸ hqS⟩
          rcases Finset.mem_insert.mp (hS hx) with hxp | hxq
          · exact absurd (hxp ▸ hx) hpS
          · exact Finset.mem_singleton.mp hxq
        · left; ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx
          rcases Finset.mem_insert.mp (hS hx) with rfl | hxq
          · exact hpS hx
          · exact hqS (Finset.mem_singleton.mp hxq ▸ hx)
      · rintro (rfl | rfl | rfl | rfl) <;> intro x hx <;> simp_all
    have hZ4 : Z = 1 - max 0 (1 - 2 * a p) - max 0 (1 - 2 * a q) := by
      rw [hZ, hPeq, hpow]
      have h1 : (∅ : Finset ℕ) ∉ ({({p} : Finset ℕ), {q}, {p, q}} : Finset (Finset ℕ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(Finset.singleton_ne_empty p).symm, (Finset.singleton_ne_empty q).symm,
          (Finset.insert_ne_empty p {q}).symm⟩
      have h2 : ({p} : Finset ℕ) ∉ ({({q} : Finset ℕ), {p, q}} : Finset (Finset ℕ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => hpq_ne (Finset.singleton_injective h), fun h => hpq_ne ?_⟩
        have : q ∈ ({p} : Finset ℕ) := h ▸ (by simp)
        exact (Finset.mem_singleton.mp this).symm
      have h3 : ({q} : Finset ℕ) ≠ ({p, q} : Finset ℕ) := by
        intro h
        have : p ∈ ({q} : Finset ℕ) := h ▸ (by simp)
        exact hpq_ne (Finset.mem_singleton.mp this)
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair h3]
      simp only [f, Finset.card_empty, pow_zero, Finset.sum_empty, mul_zero, sub_zero,
        Finset.card_singleton, pow_one, Finset.sum_singleton, Finset.card_pair hpq_ne,
        Finset.sum_pair hpq_ne, hsum_pq]
      have hmax1 : max (0 : ℝ) 1 = 1 := by norm_num
      have hmaxneg : max (0 : ℝ) (1 - 2 * 1) = 0 := by norm_num
      rw [hmax1, hmaxneg]
      ring
    have hmin_cases : (p < q ∧ m.minFac = p) ∨ (q < p ∧ m.minFac = q) := by
      have hmin_mem : m.minFac ∈ P := Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m, by omega⟩
      rw [hPeq] at hmin_mem
      have hle_p : m.minFac ≤ p := Nat.minFac_le_of_dvd hp_prime.two_le (hm_eq ▸ dvd_mul_right p q)
      have hle_q : m.minFac ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le (hm_eq ▸ dvd_mul_left q p)
      rcases Finset.mem_insert.mp hmin_mem with hm_p | hm_q
      · left; exact ⟨by omega, hm_p⟩
      · right; have := Finset.mem_singleton.mp hm_q; exact ⟨by omega, this⟩
    rcases hmin_cases with ⟨hlt, hmin⟩ | ⟨hlt, hmin⟩
    · have ha_lt : a p < a q := SignedCentralDivisorRampAux.a_lt_of_lt hm hp_prime.pos hlt
      rw [hZ4, hmin, max_eq_right (by linarith : 0 ≤ 1 - 2 * a p),
        max_eq_left (by linarith : 1 - 2 * a q ≤ 0)]
      ring
    · have ha_lt : a q < a p := SignedCentralDivisorRampAux.a_lt_of_lt hm hq_prime.pos hlt
      rw [hZ4, hmin, max_eq_left (by linarith : 1 - 2 * a p ≤ 0),
        max_eq_right (by linarith : 0 ≤ 1 - 2 * a q)]
      ring
  · intro hk4 ⟨p, hpP, hmp2⟩
    have hap_ge : 1 / 2 ≤ a p := by
      have hm_le : (m : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hmp2
      have hlog : Real.log (m : ℝ) ≤ 2 * Real.log (p : ℝ) := by
        have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (m : ℝ)) hm_le
        rwa [Real.log_pow, Nat.cast_ofNat] at h1
      dsimp only [a]
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hm_pos]
      linarith
    have ha_nn : ∀ x ∈ P, 0 ≤ a x := fun x hx => (SignedCentralDivisorRampAux.a_pos hm hx).le
    let Q := P.erase p
    have hQcard : 2 ≤ Q.card := by
      have hcard : Q.card = P.card - 1 := Finset.card_erase_of_mem hpP
      change 4 ≤ P.card at hk4
      omega
    have hZ_filt : Z = ∑ S ∈ Q.powerset, (-1 : ℝ) ^ S.card * f S := by
      rw [hZ]
      have hsplit : (∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * max 0 (f S)) =
          ∑ S ∈ P.powerset.filter (fun S => p ∉ S), (-1 : ℝ) ^ S.card * max 0 (f S) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun S hS hnot => ?_
        have hpS : p ∈ S := by
          simp only [Finset.mem_filter, not_and, not_not] at hnot
          exact hnot hS
        have hsum_ge : a p ≤ ∑ x ∈ S, a x :=
          Finset.single_le_sum (fun x hx => ha_nn x (Finset.mem_powerset.mp hS hx)) hpS
        have hf_le : f S ≤ 0 := by dsimp only [f]; linarith
        rw [max_eq_left hf_le, mul_zero]
      have hfilt_eq : P.powerset.filter (fun S => p ∉ S) = Q.powerset := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨hSP, hpS⟩ x hx
          exact Finset.mem_erase.mpr ⟨fun h => hpS (h ▸ hx), hSP hx⟩
        · intro hSQ
          exact ⟨fun x hx => (Finset.mem_erase.mp (hSQ hx)).2,
            fun h => (Finset.mem_erase.mp (hSQ h)).1 rfl⟩
      rw [hsplit, hfilt_eq]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hsubQ : S ⊆ Q := Finset.mem_powerset.mp hS
      have hsum_le : ∑ x ∈ S, a x ≤ ∑ x ∈ Q, a x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubQ (fun x hx _ => ha_nn x (Finset.mem_erase.mp hx).2)
      have hQ_sum : (∑ x ∈ Q, a x) + a p = 1 := by
        rw [Finset.sum_erase_add _ _ hpP, hsum_all]
      have hf_ge : 0 ≤ f S := by dsimp only [f]; linarith
      rw [max_eq_right hf_ge]
    rw [hZ_filt]
    exact SignedCentralDivisorRampAux.sum_powerset_alt_aff Q hQcard a
  · intro p q r s hp hq hr hs hpq hqr hrs hm_eq hs2
    have hPeq : P = {p, q, r, s} := by
      have hpne : p ≠ 0 := hp.ne_zero
      have hqne : q ≠ 0 := hq.ne_zero
      have hrne : r ≠ 0 := hr.ne_zero
      have hsne : s ≠ 0 := hs.ne_zero
      change m.primeFactors = _
      rw [hm_eq, Nat.primeFactors_mul (mul_ne_zero (mul_ne_zero hpne hqne) hrne) hsne,
        Nat.primeFactors_mul (mul_ne_zero hpne hqne) hrne,
        Nat.primeFactors_mul hpne hqne,
        hp.primeFactors, hq.primeFactors, hr.primeFactors, hs.primeFactors]
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hsum4 : a p + a q + a r + a s = 1 := by
      have h1 : p ∉ ({q, r, s} : Finset ℕ) := by simp; omega
      have h2 : q ∉ ({r, s} : Finset ℕ) := by simp; omega
      have h3 : r ≠ s := by omega
      rw [← hsum_all, hPeq, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair h3]
      ring
    have hpq_a : a p < a q := SignedCentralDivisorRampAux.a_lt_of_lt hm hp.pos hpq
    have hqr_a : a q < a r := SignedCentralDivisorRampAux.a_lt_of_lt hm hq.pos hqr
    have hrs_a : a r < a s := SignedCentralDivisorRampAux.a_lt_of_lt hm hr.pos hrs
    have has_lt : a s < 1 / 2 := by
      have hs2' : (s : ℝ) ^ 2 < (m : ℝ) := by exact_mod_cast hs2
      have hs2_pos : (0 : ℝ) < (s : ℝ) ^ 2 := by exact_mod_cast pow_pos hs.pos 2
      have hlog : 2 * Real.log (s : ℝ) < Real.log (m : ℝ) := by
        have h1 := Real.log_lt_log hs2_pos hs2'
        rwa [Real.log_pow, Nat.cast_ofNat] at h1
      dsimp only [a]
      rw [div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hp_nmem : p ∉ ({q, r, s} : Finset ℕ) := by simp; omega
    have hq_nmem : q ∉ ({r, s} : Finset ℕ) := by simp; omega
    have hr_nmem : r ∉ ({s} : Finset ℕ) := by simp; omega
    have hs_nmem : s ∉ (∅ : Finset ℕ) := Finset.notMem_empty s
    rw [hZ, hPeq]
    dsimp only [f]
    rw [SignedCentralDivisorRampAux.sum_powerset_insert_ramp hp_nmem a,
      SignedCentralDivisorRampAux.sum_powerset_insert_ramp hq_nmem a,
      SignedCentralDivisorRampAux.sum_powerset_insert_ramp hq_nmem a,
      SignedCentralDivisorRampAux.sum_powerset_insert_ramp hr_nmem a,
      SignedCentralDivisorRampAux.sum_powerset_insert_ramp hr_nmem a,
      SignedCentralDivisorRampAux.sum_powerset_insert_ramp hr_nmem a,
      SignedCentralDivisorRampAux.sum_powerset_insert_ramp hr_nmem a]
    simp only [SignedCentralDivisorRampAux.sum_powerset_singleton_ramp]
    exact SignedCentralDivisorRampAux.ramp4_eval (a p) (a q) (a r) (a s)
      hsum4 hpq_a hqr_a hrs_a has_lt
