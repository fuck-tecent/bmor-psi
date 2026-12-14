import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part3WideBV

/-!
`Part2Factor`: Smooth-number triple factorization `n = u * v * m` for `n ∈ smoothSet x y`
(`(log x)^{C_exp} ≤ y ≤ x^{1/C_exp}`), exact injectivity and disjoint partition into
`(1 + Δ)`-adic trilinear boxes, tail bounds via `CanfieldErdosPomerance1983SmoothNumbersUniform`
and `Part3Aux.ap_discrepancy_subset_bound`, and GRH character-sum power saving on each
interior `u`-box via `SmoothGrh.smooth_char_sum_bound_polylog`.
-/

namespace MaynardPascadi.Part2Factor

open Finset Filter Real
open scoped BigOperators Classical
open MaynardPascadi

noncomputable section

/-! ### 1. Exact head split of sorted prime-factor lists -/

/-- Split a list of positive integers `L` at the first element pushing `acc * init.prod`
to `≥ T`. Returns `(init, pivot, tail)`. -/
def listSplitAcc : List ℕ → ℕ → ℕ → List ℕ × ℕ × List ℕ
  | [], _, _ => ([], 1, [])
  | p :: rest, acc, T =>
      if T ≤ acc * p then ([], p, rest)
      else
        let res := listSplitAcc rest (acc * p) T
        (p :: res.1, res.2.1, res.2.2)

theorem listSplitAcc_spec :
    ∀ (L : List ℕ) (acc T : ℕ),
      acc < T → T ≤ acc * L.prod →
      let res := listSplitAcc L acc T
      L = res.1 ++ res.2.1 :: res.2.2 ∧
      acc * res.1.prod < T ∧
      T ≤ acc * res.1.prod * res.2.1
  | [], acc, T, hlt, hle => by
      simp only [List.prod_nil, mul_one] at hle
      omega
  | p :: rest, acc, T, hlt, hle => by
      simp only [listSplitAcc]
      by_cases h : T ≤ acc * p
      · rw [ite_eq_left h]
        refine ⟨rfl, by simpa using hlt, by simpa using h⟩
      · rw [ite_eq_right h]
        have hlt' : acc * p < T := by omega
        have hle' : T ≤ (acc * p) * rest.prod := by
          simpa [List.prod_cons, mul_assoc] using hle
        have ih := listSplitAcc_spec rest (acc * p) T hlt' hle'
        rcases ih with ⟨hL, h1, h2⟩
        refine ⟨?_, ?_, ?_⟩
        · dsimp only; rw [List.cons_append, ← hL]
        · rw [List.prod_cons, ← mul_assoc]; exact h1
        · rw [List.prod_cons, ← mul_assoc]; exact h2

theorem listSplitAcc_unique :
    ∀ (A B : List ℕ) (p acc T : ℕ),
      acc * A.prod < T → T ≤ acc * A.prod * p →
      (∀ q ∈ A, 1 ≤ q) →
      listSplitAcc (A ++ p :: B) acc T = (A, p, B)
  | [], B, p, acc, T, hlt, hle, _ => by
      simp only [List.nil_append, listSplitAcc]
      simp only [List.prod_nil, mul_one] at hle
      rw [ite_eq_left hle]
  | a :: A, B, p, acc, T, hlt, hle, hpos => by
      simp only [List.cons_append, listSplitAcc]
      have hAprod : 1 ≤ A.prod := List.one_le_prod (fun q hq => hpos q (List.mem_cons_of_mem a hq))
      have h1 : acc * a < T := by
        have hprod : acc * a ≤ acc * (a :: A).prod := by
          rw [List.prod_cons, ← mul_assoc]
          exact Nat.le_mul_of_pos_right _ hAprod
        omega
      rw [ite_eq_right (by omega : ¬ T ≤ acc * a)]
      have hlt' : (acc * a) * A.prod < T := by simpa [List.prod_cons, mul_assoc] using hlt
      have hle' : T ≤ (acc * a) * A.prod * p := by simpa [List.prod_cons, mul_assoc] using hle
      have ih := listSplitAcc_unique A B p (acc * a) T hlt' hle'
        (fun q hq => hpos q (List.mem_cons_of_mem a hq))
      rw [ih]

/-- Concatenation of sorted prime lists equals `primeFactorsList` of the product. -/
theorem primeFactorsList_eq_of_sorted_primes {L : List ℕ} {n : ℕ}
    (hprod : L.prod = n) (hprime : ∀ p ∈ L, p.Prime) (hsorted : L.Pairwise (· ≤ ·)) :
    n.primeFactorsList = L := by
  have hn0 : n ≠ 0 := by
    rw [← hprod]
    exact List.prod_ne_zero (fun h0 => (hprime 0 h0).ne_zero rfl)
  have hperm : n.primeFactorsList.Perm L :=
    (Nat.primeFactorsList_unique hprod hprime).symm
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Nat.primeFactorsList_sorted n).pairwise hsorted

/-- Single smooth split: for `n ≥ T ≥ 2`, uniquely factors `n = u₀ * p * r` with
`u₀ < T ≤ u₀ * p`, `p.Prime`, `P⁺(u₀) ≤ p ≤ P⁻(r)`. -/
def natSplit (n T : ℕ) : ℕ × ℕ × ℕ :=
  let res := listSplitAcc n.primeFactorsList 1 T
  (res.1.prod, res.2.1, res.2.2.prod)

theorem natSplit_spec {n T : ℕ} (hT : 2 ≤ T) (hn : T ≤ n) :
    let (u₀, p, r) := natSplit n T
    u₀ * p * r = n ∧
    1 ≤ u₀ ∧ 1 ≤ r ∧
    u₀ < T ∧ T ≤ u₀ * p ∧
    p.Prime ∧
    (∀ q ∈ u₀.primeFactors, q ≤ p) ∧
    (∀ q ∈ r.primeFactors, p ≤ q) ∧
    (∀ q ∈ u₀.primeFactors, q ∈ n.primeFactors) ∧
    p ∈ n.primeFactors ∧
    (∀ q ∈ r.primeFactors, q ∈ n.primeFactors) := by
  have hn0 : n ≠ 0 := by omega
  have hprod_n : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList hn0
  have hspec := listSplitAcc_spec n.primeFactorsList 1 T (by omega) (by rw [one_mul, hprod_n]; exact hn)
  dsimp only [natSplit]
  set res := listSplitAcc n.primeFactorsList 1 T
  rcases hspec with ⟨hL, hlt, hle⟩
  have hsorted : (res.1 ++ res.2.1 :: res.2.2).Pairwise (· ≤ ·) := by
    rw [← hL]; exact (Nat.primeFactorsList_sorted n).pairwise
  have hmem_all : ∀ q ∈ res.1 ++ res.2.1 :: res.2.2, q.Prime := fun q hq => by
    rw [← hL] at hq; exact Nat.prime_of_mem_primeFactorsList hq
  have hp_prime : res.2.1.Prime := hmem_all res.2.1 (by simp)
  have hmul : res.1.prod * res.2.1 * res.2.2.prod = n := by
    rw [← hprod_n, hL, List.prod_append, List.prod_cons, mul_assoc]
  have hu0_pos : 1 ≤ res.1.prod := List.one_le_prod fun q hq => (hmem_all q (by simp [hq])).one_le
  have hr_pos : 1 ≤ res.2.2.prod := List.one_le_prod fun q hq => (hmem_all q (by simp [hq])).one_le
  have hpw := List.pairwise_append.mp hsorted
  have hpw_cons := List.pairwise_cons.mp hpw.2.1
  have hu0_pfl : res.1.prod.primeFactorsList = res.1 :=
    primeFactorsList_eq_of_sorted_primes rfl (fun q hq => hmem_all q (by simp [hq])) hpw.1
  have hr_pfl : res.2.2.prod.primeFactorsList = res.2.2 :=
    primeFactorsList_eq_of_sorted_primes rfl (fun q hq => hmem_all q (by simp [hq])) hpw_cons.2
  refine ⟨hmul, hu0_pos, hr_pos, by simpa using hlt, by simpa using hle, hp_prime, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [Nat.mem_primeFactors_of_ne_zero (by omega)] at hq
    have hq' : q ∈ res.1 := by rw [← hu0_pfl]; exact (Nat.mem_primeFactorsList (by omega)).mpr hq
    exact hpw.2.2 q hq' res.2.1 (by simp)
  · intro q hq
    rw [Nat.mem_primeFactors_of_ne_zero (by omega)] at hq
    have hq' : q ∈ res.2.2 := by rw [← hr_pfl]; exact (Nat.mem_primeFactorsList (by omega)).mpr hq
    exact hpw_cons.1 q hq'
  · intro q hq
    rw [Nat.mem_primeFactors_of_ne_zero (by omega)] at hq
    have hq' : q ∈ res.1 := by rw [← hu0_pfl]; exact (Nat.mem_primeFactorsList (by omega)).mpr hq
    have hqn : q ∈ n.primeFactorsList := by rw [hL]; simp [hq']
    exact (Nat.mem_primeFactors_of_ne_zero hn0).mpr ((Nat.mem_primeFactorsList hn0).mp hqn)
  · have hpn : res.2.1 ∈ n.primeFactorsList := by rw [hL]; simp
    exact (Nat.mem_primeFactors_of_ne_zero hn0).mpr ((Nat.mem_primeFactorsList hn0).mp hpn)
  · intro q hq
    rw [Nat.mem_primeFactors_of_ne_zero (by omega)] at hq
    have hq' : q ∈ res.2.2 := by rw [← hr_pfl]; exact (Nat.mem_primeFactorsList (by omega)).mpr hq
    have hqn : q ∈ n.primeFactorsList := by rw [hL]; simp [hq']
    exact (Nat.mem_primeFactors_of_ne_zero hn0).mpr ((Nat.mem_primeFactorsList hn0).mp hqn)

theorem natSplit_unique {u₀ p r T : ℕ} (hu₀ : 1 ≤ u₀) (hr : 1 ≤ r) (hp : p.Prime)
    (hlt : u₀ < T) (hle : T ≤ u₀ * p)
    (hle_p : ∀ q ∈ u₀.primeFactors, q ≤ p) (hge_p : ∀ q ∈ r.primeFactors, p ≤ q) :
    natSplit (u₀ * p * r) T = (u₀, p, r) := by
  have hu0_ne : u₀ ≠ 0 := by omega
  have hr_ne : r ≠ 0 := by omega
  set A := u₀.primeFactorsList
  set B := r.primeFactorsList
  have hprod : (A ++ p :: B).prod = u₀ * p * r := by
    rw [List.prod_append, List.prod_cons, Nat.prod_primeFactorsList hu0_ne,
      Nat.prod_primeFactorsList hr_ne, mul_assoc]
  have hprime : ∀ q ∈ A ++ p :: B, q.Prime := by
    intro q hq
    rcases List.mem_append.mp hq with hA | hB
    · exact Nat.prime_of_mem_primeFactorsList hA
    · rcases List.mem_cons.mp hB with rfl | hB'
      · exact hp
      · exact Nat.prime_of_mem_primeFactorsList hB'
  have hsorted : (A ++ p :: B).Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨(Nat.primeFactorsList_sorted u₀).pairwise, ?_, ?_⟩
    · refine List.pairwise_cons.mpr ⟨?_, (Nat.primeFactorsList_sorted r).pairwise⟩
      intro q hq
      exact hge_p q ((Nat.mem_primeFactors_of_ne_zero hr_ne).mpr ((Nat.mem_primeFactorsList hr_ne).mp hq))
    · intro a ha b hb
      have ha_le : a ≤ p := hle_p a ((Nat.mem_primeFactors_of_ne_zero hu0_ne).mpr ((Nat.mem_primeFactorsList hu0_ne).mp ha))
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ha_le
      · exact ha_le.trans (hge_p b ((Nat.mem_primeFactors_of_ne_zero hr_ne).mpr ((Nat.mem_primeFactorsList hr_ne).mp hb')))
  have hpfl : (u₀ * p * r).primeFactorsList = A ++ p :: B :=
    primeFactorsList_eq_of_sorted_primes hprod hprime hsorted
  unfold natSplit
  rw [hpfl]
  have hu_pos : ∀ q ∈ A, 1 ≤ q := fun q hq => (Nat.prime_of_mem_primeFactorsList hq).one_le
  have hAprod : A.prod = u₀ := Nat.prod_primeFactorsList hu0_ne
  rw [listSplitAcc_unique A B p 1 T (by rw [one_mul, hAprod]; exact hlt)
    (by rw [one_mul, hAprod]; exact hle) hu_pos]
  simp [A, B, Nat.prod_primeFactorsList hu0_ne, Nat.prod_primeFactorsList hr_ne]

/-! ### 2. Exact triple smooth factorization `n = u * v * m` -/

/-- Valid triple-factorization predicate for `(p₁, p₂, u, v, m)` at thresholds `(U_thr, V_thr)`
with smoothness `Y` and 2-adic valuation cap `k₂`. -/
def ValidTriple (Y U_thr V_thr k₂ p₁ p₂ u v m : ℕ) : Prop :=
  p₁.Prime ∧ p₂.Prime ∧ p₁ ≤ p₂ ∧ p₂ ≤ Y ∧
  p₁ ∣ u ∧ p₂ ∣ v ∧ 1 ≤ m ∧
  1 ≤ u / p₁ ∧ u / p₁ < U_thr ∧ U_thr ≤ u ∧
  1 ≤ v / p₂ ∧ v / p₂ < V_thr ∧ V_thr ≤ v ∧
  (∀ q ∈ (u / p₁).primeFactors, q ≤ p₁) ∧
  (∀ q ∈ (v / p₂).primeFactors, p₁ ≤ q ∧ q ≤ p₂) ∧
  (∀ q ∈ m.primeFactors, p₂ ≤ q ∧ q ≤ Y) ∧
  ¬ (2 ^ k₂ ∣ u * v * m)

/-- Uniqueness of `(p₁, p₂, u, v, m)` from the product `n = u * v * m`. -/
theorem validTriple_inj {Y U_thr V_thr k₂ : ℕ}
    {p₁ p₂ u v m p₁' p₂' u' v' m' : ℕ}
    (h : ValidTriple Y U_thr V_thr k₂ p₁ p₂ u v m)
    (h' : ValidTriple Y U_thr V_thr k₂ p₁' p₂' u' v' m')
    (heq : u * v * m = u' * v' * m') :
    p₁ = p₁' ∧ p₂ = p₂' ∧ u = u' ∧ v = v' ∧ m = m' := by
  rcases h with ⟨hp1, hp2, hp12, _, hdu, hdv, hm1, hu0_1, hu0_lt, hU_le, hv0_1, hv0_lt, hV_le,
    hu_le, hv_rng, hm_rng, _⟩
  rcases h' with ⟨hp1', hp2', hp12', _, hdu', hdv', hm1', hu0_1', hu0_lt', hU_le', hv0_1', hv0_lt', hV_le',
    hu_le', hv_rng', hm_rng', _⟩
  have hu_eq : (u / p₁) * p₁ = u := Nat.div_mul_cancel hdu
  have hv_eq : (v / p₂) * p₂ = v := Nat.div_mul_cancel hdv
  have hu_eq' : (u' / p₁') * p₁' = u' := Nat.div_mul_cancel hdu'
  have hv_eq' : (v' / p₂') * p₂' = v' := Nat.div_mul_cancel hdv'
  have hprod1 : (u / p₁) * p₁ * (v * m) = u * v * m := by rw [hu_eq, mul_assoc]
  have hprod1' : (u' / p₁') * p₁' * (v' * m') = u' * v' * m' := by rw [hu_eq', mul_assoc]
  have hvm_ge : ∀ q ∈ (v * m).primeFactors, p₁ ≤ q := by
    intro q hq
    have hv_ne : v ≠ 0 := by have := hp2.pos; nlinarith
    rw [Nat.primeFactors_mul hv_ne (by omega)] at hq
    rcases Finset.mem_union.mp hq with hqv | hqm
    · rw [← hv_eq, Nat.primeFactors_mul (by omega) hp2.ne_zero] at hqv
      rcases Finset.mem_union.mp hqv with hq0 | hqp2
      · exact (hv_rng q hq0).1
      · rw [hp2.primeFactors, Finset.mem_singleton] at hqp2; omega
    · exact hp12.trans (hm_rng q hqm).1
  have hvm_ge' : ∀ q ∈ (v' * m').primeFactors, p₁' ≤ q := by
    intro q hq
    have hv_ne' : v' ≠ 0 := by have := hp2'.pos; nlinarith
    rw [Nat.primeFactors_mul hv_ne' (by omega)] at hq
    rcases Finset.mem_union.mp hq with hqv | hqm
    · rw [← hv_eq', Nat.primeFactors_mul (by omega) hp2'.ne_zero] at hqv
      rcases Finset.mem_union.mp hqv with hq0 | hqp2
      · exact (hv_rng' q hq0).1
      · rw [hp2'.primeFactors, Finset.mem_singleton] at hqp2; omega
    · exact hp12'.trans (hm_rng' q hqm).1
  have hv_pos : 1 ≤ v := by have := hp2.pos; nlinarith
  have hv_pos' : 1 ≤ v' := by have := hp2'.pos; nlinarith
  have hs1 := natSplit_unique hu0_1 (Nat.mul_pos hv_pos hm1) hp1 hu0_lt (by rwa [hu_eq]) hu_le hvm_ge
  have hs1' := natSplit_unique hu0_1' (Nat.mul_pos hv_pos' hm1') hp1' hu0_lt' (by rwa [hu_eq']) hu_le' hvm_ge'
  rw [hprod1, heq, ← hprod1'] at hs1
  rw [hs1'] at hs1
  have h_u0 : u / p₁ = u' / p₁' := (congrArg Prod.fst hs1).symm
  have h_p1 : p₁ = p₁' := (congrArg (fun t => t.2.1) hs1).symm
  have h_vm : v * m = v' * m' := (congrArg (fun t => t.2.2) hs1).symm
  have h_u : u = u' := by rw [← hu_eq, ← hu_eq', h_u0, h_p1]
  have hs2 := natSplit_unique hv0_1 hm1 hp2 hv0_lt (by rwa [hv_eq])
    (fun q hq => (hv_rng q hq).2) (fun q hq => (hm_rng q hq).1)
  have hs2' := natSplit_unique hv0_1' hm1' hp2' hv0_lt' (by rwa [hv_eq'])
    (fun q hq => (hv_rng' q hq).2) (fun q hq => (hm_rng' q hq).1)
  rw [hv_eq] at hs2; rw [hv_eq'] at hs2'
  rw [h_vm] at hs2; rw [hs2'] at hs2
  have h_v0 : v / p₂ = v' / p₂' := (congrArg Prod.fst hs2).symm
  have h_p2 : p₂ = p₂' := (congrArg (fun t => t.2.1) hs2).symm
  have h_m : m = m' := (congrArg (fun t => t.2.2) hs2).symm
  have h_v : v = v' := by rw [← hv_eq, ← hv_eq', h_v0, h_p2]
  exact ⟨h_p1, h_p2, h_u, h_v, h_m⟩

/-- Every `Y`-smooth integer `n ≥ U_thr * Y * V_thr` with `¬ 2^k₂ ∣ n` admits a valid triple
factorization `n = u * v * m`. -/
theorem exists_validTriple {n Y U_thr V_thr k₂ : ℕ}
    (hY : 2 ≤ Y) (hU : 2 ≤ U_thr) (hV : 2 ≤ V_thr)
    (hn_sm : ∀ p ∈ n.primeFactors, p ≤ Y)
    (hn_ge : U_thr * Y * V_thr ≤ n) (hn_2 : ¬ 2 ^ k₂ ∣ n) :
    ∃ p₁ p₂ u v m, ValidTriple Y U_thr V_thr k₂ p₁ p₂ u v m ∧ u * v * m = n := by
  have hn_U : U_thr ≤ n := by
    have h1 : 1 ≤ Y * V_thr := Nat.mul_pos (by omega) (by omega)
    calc U_thr = U_thr * 1 := (mul_one _).symm
      _ ≤ U_thr * (Y * V_thr) := Nat.mul_le_mul_left _ h1
      _ = U_thr * Y * V_thr := by ring
      _ ≤ n := hn_ge
  have hs1 := natSplit_spec hU hn_U
  set t1 := natSplit n U_thr
  set u₀ := t1.1; set p₁ := t1.2.1; set r₁ := t1.2.2
  change u₀ * p₁ * r₁ = n ∧ 1 ≤ u₀ ∧ 1 ≤ r₁ ∧ u₀ < U_thr ∧ U_thr ≤ u₀ * p₁ ∧
    p₁.Prime ∧ (∀ q ∈ u₀.primeFactors, q ≤ p₁) ∧ (∀ q ∈ r₁.primeFactors, p₁ ≤ q) ∧
    (∀ q ∈ u₀.primeFactors, q ∈ n.primeFactors) ∧ p₁ ∈ n.primeFactors ∧
    (∀ q ∈ r₁.primeFactors, q ∈ n.primeFactors) at hs1
  rcases hs1 with ⟨hmul1, hu0_1, hr1_1, hu0_lt, hU_le, hp1, hu_le, hr1_ge, hu_sub, hp1_mem, hr1_sub⟩
  have hp1_leY : p₁ ≤ Y := hn_sm p₁ hp1_mem
  have hr1_geV : V_thr ≤ r₁ := by
    have hu_ltY : u₀ * p₁ ≤ U_thr * Y := Nat.mul_le_mul hu0_lt.le hp1_leY
    have hprod : U_thr * Y * V_thr ≤ U_thr * Y * r₁ := by
      calc U_thr * Y * V_thr ≤ n := hn_ge
        _ = (u₀ * p₁) * r₁ := hmul1.symm
        _ ≤ (U_thr * Y) * r₁ := Nat.mul_le_mul_right r₁ hu_ltY
    exact Nat.le_of_mul_le_mul_left hprod (Nat.mul_pos (by omega) (by omega))
  have hs2 := natSplit_spec hV hr1_geV
  set t2 := natSplit r₁ V_thr
  set v₀ := t2.1; set p₂ := t2.2.1; set m := t2.2.2
  change v₀ * p₂ * m = r₁ ∧ 1 ≤ v₀ ∧ 1 ≤ m ∧ v₀ < V_thr ∧ V_thr ≤ v₀ * p₂ ∧
    p₂.Prime ∧ (∀ q ∈ v₀.primeFactors, q ≤ p₂) ∧ (∀ q ∈ m.primeFactors, p₂ ≤ q) ∧
    (∀ q ∈ v₀.primeFactors, q ∈ r₁.primeFactors) ∧ p₂ ∈ r₁.primeFactors ∧
    (∀ q ∈ m.primeFactors, q ∈ r₁.primeFactors) at hs2
  rcases hs2 with ⟨hmul2, hv0_1, hm_1, hv0_lt, hV_le, hp2, hv_le, hm_ge, hv_sub, hp2_mem, hm_sub⟩
  have hp12 : p₁ ≤ p₂ := hr1_ge p₂ hp2_mem
  have hp2_leY : p₂ ≤ Y := hn_sm p₂ (hr1_sub p₂ hp2_mem)
  set u := u₀ * p₁
  set v := v₀ * p₂
  have huvm : u * v * m = n := by
    calc u * v * m = u₀ * p₁ * (v₀ * p₂ * m) := by dsimp only [u, v]; ring
      _ = u₀ * p₁ * r₁ := by rw [hmul2]
      _ = n := hmul1
  refine ⟨p₁, p₂, u, v, m, ?_, huvm⟩
  have hu_div : u / p₁ = u₀ := Nat.mul_div_cancel u₀ hp1.pos
  have hv_div : v / p₂ = v₀ := Nat.mul_div_cancel v₀ hp2.pos
  refine ⟨hp1, hp2, hp12, hp2_leY, dvd_mul_left p₁ u₀, dvd_mul_left p₂ v₀, hm_1,
    by rw [hu_div]; exact hu0_1, by rw [hu_div]; exact hu0_lt, hU_le,
    by rw [hv_div]; exact hv0_1, by rw [hv_div]; exact hv0_lt, hV_le,
    by rw [hu_div]; exact hu_le,
    fun q hq => by
      rw [hv_div] at hq
      exact ⟨hr1_ge q (hv_sub q hq), hv_le q hq⟩,
    fun q hq => ⟨hm_ge q hq, hn_sm q (hr1_sub q (hm_sub q hq))⟩,
    by rwa [huvm]⟩

/-! ### 3. CEP upper bound on the small-`p₁` tail -/

/-- Upper bound on `#{n ≤ x : ∃ d ∣ n, d ∈ [U_thr, U_thr * Y_low], P⁺(d) ≤ Y_low}`
when `Y_low = ⌊(log x)^250⌋₊` and `x^(1/4) ≤ U_thr ≤ x^(1/2)`:
for large `x`, at most `x^(1 - 1 / 1500)`. -/
theorem small_p1_tail_card_bound :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ (x : ℝ) (U_thr : ℕ), X₀ ≤ x →
        x ^ ((1 : ℝ) / 4) ≤ (U_thr : ℝ) → (U_thr : ℝ) ≤ x ^ ((1 : ℝ) / 2) →
        let Y_low : ℕ := ⌊(Real.log x) ^ (250 : ℝ)⌋₊
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n =>
          ∃ d ∈ (Finset.Icc U_thr (U_thr * Y_low)).filter
            (fun d => ∀ p ∈ d.primeFactors, p ≤ Y_low), d ∣ n)).card : ℝ) ≤
          x ^ ((1 : ℝ) - 1 / 1500) := by
  have hcep := Conjectures.Goldbach.CanfieldErdosPomerance1983SmoothNumbersUniform
  dsimp only at hcep
  obtain ⟨X_cep, hXcep16, U₀, hU03, hCEP⟩ := hcep (1 / 4 : ℝ) (by norm_num) (by norm_num)
  have hlog_ev : ∀ᶠ x : ℝ in atTop,
      (16 : ℝ) ≤ x ∧
      (X_cep : ℝ) ≤ x ^ ((1 : ℝ) / 4) ∧
      (4 : ℝ) ≤ (Real.log x) ^ (250 : ℝ) ∧
      Real.log (2 * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ (250 : ℝ)) ^ ((5 : ℝ) / 4) ≤
        (Real.log x) ^ (250 : ℝ) - 1 ∧
      U₀ ≤ Real.log (x ^ ((1 : ℝ) / 4)) / Real.log ((Real.log x) ^ (250 : ℝ)) ∧
      (1 / 1400 : ℝ) * Real.log x ≤
        (3 / 4 : ℝ) * (Real.log (x ^ ((1 : ℝ) / 4)) / Real.log ((Real.log x) ^ (250 : ℝ))) *
          Real.log (Real.log (x ^ ((1 : ℝ) / 4)) / Real.log ((Real.log x) ^ (250 : ℝ))) ∧
      (Real.log x) ^ (250 : ℝ) ≤ x ^ ((1 : ℝ) / 25000) := by
    have h1 := eventually_ge_atTop (16 : ℝ)
    have h2 : ∀ᶠ x : ℝ in atTop, (X_cep : ℝ) ≤ x ^ ((1 : ℝ) / 4) :=
      (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 4)).eventually_ge_atTop _
    have h3 : ∀ᶠ x : ℝ in atTop, (4 : ℝ) ≤ (Real.log x) ^ (250 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 250)).comp Real.tendsto_log_atTop).eventually_ge_atTop 4
    have h7 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (250 : ℝ) ≤ x ^ ((1 : ℝ) / 25000) := by
      have hl := isLittleO_log_rpow_rpow_atTop (250 : ℝ) (by positivity : (0 : ℝ) < 1 / 25000)
      filter_upwards [hl.bound (show (0 : ℝ) < 1 by norm_num), eventually_gt_atTop (1 : ℝ)] with x hx hx1
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1.le) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hx
      exact hx
    have h4 : ∀ᶠ x : ℝ in atTop,
        Real.log (2 * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ (250 : ℝ)) ^ ((5 : ℝ) / 4) ≤
          (Real.log x) ^ (250 : ℝ) - 1 := by
      filter_upwards [h7, h3, eventually_ge_atTop (Real.exp 4)] with x hx7 hx3 hxe
      have hx16_e : (16 : ℝ) ≤ x := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hpow : (2 : ℝ) ^ (4 : ℕ) ≤ Real.exp 1 ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 4
        have hexp4 : Real.exp 1 ^ (4 : ℕ) = Real.exp 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        linarith
      have hx1 : 1 < x := by linarith
      have hlogx_ge4 : 4 ≤ Real.log x := by
        rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hxe
      have harg_le : 2 * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ (250 : ℝ) ≤ x := by
        have h2le : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
          calc (2 : ℝ) = ((16 : ℝ)) ^ ((1 : ℝ) / 4) := by
                rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ x ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hx16_e (by positivity)
        have h6 : x ^ ((1 : ℝ) / 25000) ≤ x ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
        calc 2 * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ (250 : ℝ)
            ≤ x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 4) := by
              have h1 := hx7.trans h6; gcongr
          _ = x ^ ((1 : ℝ) / 4 + 1 / 2 + 1 / 4) := by
              rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
          _ = x := by norm_num
      have hlog_le : Real.log (2 * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ (250 : ℝ)) ≤ Real.log x :=
        Real.log_le_log (by positivity) harg_le
      have hlog_nn : 0 ≤ Real.log (2 * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ (250 : ℝ)) := by
        apply Real.log_nonneg
        have h1 : 1 ≤ x ^ ((1 : ℝ) / 2) := Real.one_le_rpow hx1.le (by norm_num)
        nlinarith
      have hrp : Real.log (2 * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ (250 : ℝ)) ^ ((5 : ℝ) / 4) ≤
          (Real.log x) ^ ((5 : ℝ) / 4) := Real.rpow_le_rpow hlog_nn hlog_le (by positivity)
      have h250 : (Real.log x) ^ ((5 : ℝ) / 4) + 1 ≤ (Real.log x) ^ (250 : ℝ) := by
        have hsq : (Real.log x) ^ ((5 : ℝ) / 4) ≤ (Real.log x) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hbig : (Real.log x) ^ (2 : ℝ) + (Real.log x) ^ (2 : ℝ) ≤ (Real.log x) ^ (250 : ℝ) := by
          have h4_le : 2 ≤ (Real.log x) ^ (248 : ℝ) := by
            calc (2 : ℝ) ≤ 4 := by norm_num
              _ ≤ (Real.log x) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hlogx_ge4
              _ ≤ (Real.log x) ^ (248 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          calc (Real.log x) ^ (2 : ℝ) + (Real.log x) ^ (2 : ℝ)
              = 2 * (Real.log x) ^ (2 : ℝ) := by ring
            _ ≤ (Real.log x) ^ (248 : ℝ) * (Real.log x) ^ (2 : ℝ) := by gcongr
            _ = (Real.log x) ^ ((248 : ℝ) + 2) := (Real.rpow_add (by linarith) 248 2).symm
            _ = (Real.log x) ^ (250 : ℝ) := by norm_num
        have h1le : (1 : ℝ) ≤ (Real.log x) ^ (2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        linarith
      linarith
    have hu_tend : Tendsto (fun x : ℝ => Real.log (x ^ ((1 : ℝ) / 4)) / Real.log ((Real.log x) ^ (250 : ℝ)))
        atTop atTop := by
      have hrew : (fun x : ℝ => Real.log (x ^ ((1 : ℝ) / 4)) / Real.log ((Real.log x) ^ (250 : ℝ))) =ᶠ[atTop]
          (fun x : ℝ => (1 / 1000 : ℝ) * (Real.log x / Real.log (Real.log x))) := by
        filter_upwards [eventually_gt_atTop (Real.exp 1)] with x hx
        have hx0 : 0 < x := lt_trans (Real.exp_pos 1) hx
        have hlogx1 : 1 < Real.log x := by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hx
        rw [Real.log_rpow hx0, Real.log_rpow (by linarith)]
        field_simp [(Real.log_pos hlogx1).ne']; ring
      refine Tendsto.congr' hrew.symm ?_
      have hdiv : Tendsto (fun t : ℝ => t / Real.log t) atTop atTop := by
        have h0 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
        rw [tendsto_atTop_atTop]
        intro B
        obtain ⟨M, hM⟩ := (h0.bound (show (0 : ℝ) < 1 by norm_num)).exists_forall_of_atTop
        refine ⟨max (max M (Real.exp 1)) ((max B 1) ^ 2), fun t ht => ?_⟩
        have htM : M ≤ t := (le_max_left M (Real.exp 1)).trans ((le_max_left _ _).trans ht)
        have hte : Real.exp 1 ≤ t := (le_max_right M (Real.exp 1)).trans ((le_max_left _ _).trans ht)
        have htB : (max B 1) ^ 2 ≤ t := (le_max_right _ _).trans ht
        have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) hte
        have hlog_pos : 0 < Real.log t := by
          have : 1 ≤ Real.log t := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hte
          linarith
        have hbd := hM t htM
        rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), one_mul] at hbd
        have hsqrt : max B 1 ≤ t ^ ((1 : ℝ) / 2) := by
          calc max B 1 = ((max B 1) ^ 2) ^ ((1 : ℝ) / 2) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
            _ ≤ t ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) htB (by norm_num)
        have hdiv_ge : t ^ ((1 : ℝ) / 2) ≤ t / Real.log t := by
          rw [le_div_iff₀ hlog_pos]
          calc t ^ ((1 : ℝ) / 2) * Real.log t
              ≤ t ^ ((1 : ℝ) / 2) * t ^ ((1 : ℝ) / 2) := by gcongr
            _ = t ^ ((1 : ℝ) / 2 + 1 / 2) := (Real.rpow_add ht0 (1 / 2) (1 / 2)).symm
            _ = t := by norm_num
        exact (le_max_left B 1).trans (hsqrt.trans hdiv_ge)
      exact (hdiv.comp Real.tendsto_log_atTop).const_mul_atTop (by norm_num)
    have h5 : ∀ᶠ x : ℝ in atTop,
        U₀ ≤ Real.log (x ^ ((1 : ℝ) / 4)) / Real.log ((Real.log x) ^ (250 : ℝ)) :=
      hu_tend.eventually_ge_atTop U₀
    have h6 : ∀ᶠ x : ℝ in atTop,
        (1 / 1400 : ℝ) * Real.log x ≤
          (3 / 4 : ℝ) * (Real.log (x ^ ((1 : ℝ) / 4)) / Real.log ((Real.log x) ^ (250 : ℝ))) *
            Real.log (Real.log (x ^ ((1 : ℝ) / 4)) / Real.log ((Real.log x) ^ (250 : ℝ))) := by
      have hll : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
        Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
      have hdiv_ll : Tendsto (fun x : ℝ => Real.log (Real.log x / (1000 * Real.log (Real.log x))) / Real.log (Real.log x))
          atTop (nhds 1) := by
        have hrew : (fun x : ℝ => Real.log (Real.log x / (1000 * Real.log (Real.log x))) / Real.log (Real.log x)) =ᶠ[atTop]
            (fun x : ℝ => 1 - Real.log (1000 * Real.log (Real.log x)) / Real.log (Real.log x)) := by
          filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with x hx
          have hlogx_gt : Real.exp 1 < Real.log x := by
            rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hx
          have hll_gt : 1 < Real.log (Real.log x) := by
            rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hlogx_gt
          rw [Real.log_div (by linarith [Real.exp_pos 1]) (by positivity), sub_div,
            div_self (by linarith)]
        refine Tendsto.congr' hrew.symm ?_
        have hzero : Tendsto (fun t : ℝ => Real.log (1000 * t) / t) atTop (nhds 0) := by
          have hrew2 : (fun t : ℝ => Real.log (1000 * t) / t) =ᶠ[atTop]
              (fun t : ℝ => Real.log 1000 / t + Real.log t / t) := by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
            rw [Real.log_mul (by norm_num) ht.ne', add_div]
          refine Tendsto.congr' hrew2.symm ?_
          have hlog_div0 : Tendsto (fun t : ℝ => Real.log t / t) atTop (nhds 0) := by
            have h0 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
            refine Tendsto.congr' ?_ h0
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
            rw [Real.rpow_one]
          simpa using (tendsto_const_nhds.div_atTop tendsto_id).add hlog_div0
        simpa using tendsto_const_nhds.sub (hzero.comp hll)
      filter_upwards [hdiv_ll.eventually (Ioi_mem_nhds (show (20 / 21 : ℝ) < 1 by norm_num)),
        eventually_gt_atTop (Real.exp (Real.exp 1))] with x hrat hx
      have hx0 : 0 < x := lt_trans (Real.exp_pos _) hx
      have hlogx_gt : Real.exp 1 < Real.log x := by
        rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hx
      have hll_gt : 1 < Real.log (Real.log x) := by
        rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hlogx_gt
      have hu_eq : Real.log (x ^ ((1 : ℝ) / 4)) / Real.log ((Real.log x) ^ (250 : ℝ)) =
          Real.log x / (1000 * Real.log (Real.log x)) := by
        rw [Real.log_rpow hx0, Real.log_rpow (by linarith [Real.exp_pos 1])]
        field_simp [(by linarith : (0 : ℝ) < Real.log (Real.log x)).ne']; ring
      rw [hu_eq]
      have hlog_ge : (20 / 21 : ℝ) * Real.log (Real.log x) ≤
          Real.log (Real.log x / (1000 * Real.log (Real.log x))) :=
        ((lt_div_iff₀ (by linarith)).mp hrat).le
      have hmul := mul_le_mul_of_nonneg_left hlog_ge
        (show 0 ≤ (3 / 4 : ℝ) * (Real.log x / (1000 * Real.log (Real.log x))) by
          have h1 : 0 < Real.log x := lt_trans (Real.exp_pos 1) hlogx_gt
          have h2 : 0 < Real.log (Real.log x) := by linarith
          positivity)
      have hsimp : (3 / 4 : ℝ) * (Real.log x / (1000 * Real.log (Real.log x))) *
          ((20 / 21 : ℝ) * Real.log (Real.log x)) = (1 / 1400 : ℝ) * Real.log x := by
        field_simp [(by linarith : (0 : ℝ) < Real.log (Real.log x)).ne']; ring
      linarith
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with x a1 a2 a3 a4 a5 a6 a7
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  obtain ⟨X₀, hX₀⟩ := hlog_ev.exists_forall_of_atTop
  refine ⟨max X₀ 16, le_max_right _ _, ?_⟩
  intro x U_thr hx hU_lo hU_hi Y_low
  obtain ⟨hx16, hXcep, hY4, hscale_ev, hU0_ev, hlog_bd, hY_rpow⟩ := hX₀ x ((le_max_left _ _).trans hx)
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set D_set : Finset ℕ := (Finset.Icc U_thr (U_thr * Y_low)).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ Y_low)
  have hY_ge3 : 3 ≤ Y_low := by
    have : (3 : ℝ) ≤ (Real.log x) ^ (250 : ℝ) - 1 := by linarith
    have h1 := (Nat.lt_floor_add_one ((Real.log x) ^ (250 : ℝ)))
    have : (3 : ℝ) < (Y_low : ℝ) + 1 := lt_of_le_of_lt (by linarith) h1
    have : 2 < Y_low := by exact_mod_cast (show (2 : ℝ) < (Y_low : ℝ) by linarith)
    omega
  have hY_cast_le : (Y_low : ℝ) ≤ (Real.log x) ^ (250 : ℝ) := Nat.floor_le (by positivity)
  have hY_cast_ge : (Real.log x) ^ (250 : ℝ) - 1 ≤ (Y_low : ℝ) := by
    have := Nat.lt_floor_add_one ((Real.log x) ^ (250 : ℝ)); linarith
  have hU_pos : 1 ≤ U_thr := by
    have h1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := Real.one_le_rpow hx1 (by norm_num)
    exact_mod_cast (h1.trans hU_lo)
  have hU_real_pos : (0 : ℝ) < (U_thr : ℝ) := Nat.cast_pos.mpr hU_pos
  -- Count by fiber over `d ∈ D_set`: each `d` has at most `⌊x⌋₊ / d ≤ x / U_thr` multiples in `Icc 1 ⌊x⌋₊`
  have hsub_bi :
      (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ∃ d ∈ D_set, d ∣ n) ⊆
        D_set.biUnion (fun d => (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n)) := by
    intro n hn
    obtain ⟨hnI, d, hd, hdn⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨hnI, hdn⟩⟩
  have hcard_le_sum :
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n => ∃ d ∈ D_set, d ∣ n)).card : ℝ) ≤
        (x / (U_thr : ℝ)) * (D_set.card : ℝ) := by
    have h1 : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n => ∃ d ∈ D_set, d ∣ n)).card : ℝ) ≤
        ∑ d ∈ D_set, (((Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_bi).trans Finset.card_biUnion_le
    refine h1.trans ?_
    calc ∑ d ∈ D_set, (((Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n)).card : ℝ)
        ≤ ∑ _d ∈ D_set, (x / (U_thr : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_lo : U_thr ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
          have hd_pos : 1 ≤ d := hU_pos.trans hd_lo
          rw [filter_dvd_Icc_eq_image ⌊x⌋₊ d hd_pos, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega)),
            Nat.card_Icc]
          have hdiv : ((⌊x⌋₊ / d : ℕ) : ℝ) ≤ x / (d : ℝ) := by
            rw [le_div_iff₀ (by positivity)]
            have hnat : ((⌊x⌋₊ / d * d : ℕ) : ℝ) ≤ x :=
              (Nat.cast_le.mpr (Nat.div_mul_le_self ⌊x⌋₊ d)).trans (Nat.floor_le hx0.le)
            simpa [Nat.cast_mul] using hnat
          set qd : ℕ := ⌊x⌋₊ / d
          have hsub : qd + 1 - 1 = qd := Nat.add_sub_cancel qd 1
          rw [hsub]
          exact hdiv.trans (div_le_div_of_nonneg_left hx0.le hU_real_pos (by exact_mod_cast hd_lo))
      _ = (D_set.card : ℝ) * (x / (U_thr : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (x / (U_thr : ℝ)) * (D_set.card : ℝ) := mul_comm _ _
  -- Bound `D_set.card` using CEP at `N = U_thr * Y_low`, `Y = Y_low`
  set N : ℕ := U_thr * Y_low
  have hD_sub : D_set ⊆ (Finset.Icc 1 N).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ Y_low) := by
    intro d hd
    obtain ⟨hdI, hsm⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hU_pos.trans (Finset.mem_Icc.mp hdI).1, (Finset.mem_Icc.mp hdI).2⟩, hsm⟩
  have hN_ge_Xcep : X_cep ≤ N := by
    have h1 : (X_cep : ℝ) ≤ (U_thr : ℝ) := hXcep.trans hU_lo
    have h2 : (U_thr : ℝ) ≤ (N : ℝ) := by
      unfold N; push_cast; exact le_mul_of_one_le_right hU_real_pos.le (by exact_mod_cast (by omega : 1 ≤ Y_low))
    exact_mod_cast h1.trans h2
  have hN_cast_ge : x ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
    unfold N; push_cast
    exact hU_lo.trans (le_mul_of_one_le_right hU_real_pos.le (by exact_mod_cast (by omega : 1 ≤ Y_low)))
  have hN_cast_le : (N : ℝ) ≤ 2 * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ (250 : ℝ) := by
    unfold N; push_cast
    calc (U_thr : ℝ) * (Y_low : ℝ) ≤ x ^ ((1 : ℝ) / 2) * (Real.log x) ^ (250 : ℝ) := by gcongr
      _ ≤ 2 * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ (250 : ℝ) := by nlinarith [Real.rpow_pos_of_pos hx0 ((1 : ℝ) / 2)]
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hN_cast_ge
  have hlogY_pos : 0 < Real.log (Y_low : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y_low))
  have hlogY_le : Real.log (Y_low : ℝ) ≤ Real.log ((Real.log x) ^ (250 : ℝ)) :=
    Real.log_le_log (by positivity) hY_cast_le
  have hlogN_ge : Real.log (x ^ ((1 : ℝ) / 4)) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hN_cast_ge
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log (2 * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ (250 : ℝ)) :=
    Real.log_le_log hN_pos hN_cast_le
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hscale_N : (Real.log (N : ℝ)) ^ (1 + (1 / 4 : ℝ)) ≤ (Y_low : ℝ) := by
    have h1 : (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) ≤
        Real.log (2 * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ (250 : ℝ)) ^ ((5 : ℝ) / 4) :=
      Real.rpow_le_rpow hlogN_nn hlogN_le (by norm_num)
    have h54 : (1 : ℝ) + 1 / 4 = 5 / 4 := by norm_num
    rw [h54]; linarith
  set u_base : ℝ := Real.log (x ^ ((1 : ℝ) / 4)) / Real.log ((Real.log x) ^ (250 : ℝ))
  set u_N : ℝ := Real.log (N : ℝ) / Real.log (Y_low : ℝ)
  have hu_ge : u_base ≤ u_N := by
    have hnum_nn : 0 ≤ Real.log (x ^ ((1 : ℝ) / 4)) := Real.log_nonneg (Real.one_le_rpow hx1 (by norm_num))
    have hden_pos : 0 < Real.log ((Real.log x) ^ (250 : ℝ)) :=
      Real.log_pos (by linarith)
    calc u_base = Real.log (x ^ ((1 : ℝ) / 4)) / Real.log ((Real.log x) ^ (250 : ℝ)) := rfl
      _ ≤ Real.log (N : ℝ) / Real.log ((Real.log x) ^ (250 : ℝ)) :=
          div_le_div_of_nonneg_right hlogN_ge hden_pos.le
      _ ≤ Real.log (N : ℝ) / Real.log (Y_low : ℝ) :=
          div_le_div_of_nonneg_left hlogN_nn hlogY_pos hlogY_le
  have hU0_N : U₀ ≤ u_N := hU0_ev.trans hu_ge
  have hCEP_N := (hCEP N Y_low hN_ge_Xcep (by omega) hscale_N hU0_N).2
  have hu_base_ge3 : 3 ≤ u_base := hU03.trans hU0_ev
  have hu_N_ge3 : 3 ≤ u_N := hu_base_ge3.trans hu_ge
  -- `u_N ^ (-(3/4) * u_N) ≤ u_base ^ (-(3/4) * u_base) ≤ x ^ (-1/1400)`
  have hu_pow_le : u_N ^ (-(1 - (1 / 4 : ℝ)) * u_N) ≤ x ^ (-(1 / 1400 : ℝ)) := by
    have h1 : -(1 - (1 / 4 : ℝ)) * u_N = -((3 / 4 : ℝ) * u_N) := by ring
    rw [h1, Real.rpow_def_of_pos (by linarith : 0 < u_N), Real.rpow_def_of_pos hx0]
    apply Real.exp_le_exp.mpr
    have hlog_u : Real.log u_base ≤ Real.log u_N := Real.log_le_log (by linarith) hu_ge
    have hlog_ub_nn : 0 ≤ Real.log u_base := Real.log_nonneg (by linarith)
    have hprod : (3 / 4 : ℝ) * u_base * Real.log u_base ≤ (3 / 4 : ℝ) * u_N * Real.log u_N := by gcongr
    have hmain : (1 / 1400 : ℝ) * Real.log x ≤ (3 / 4 : ℝ) * u_N * Real.log u_N := hlog_bd.trans hprod
    linarith
  have hD_card_le : (D_set.card : ℝ) ≤ (N : ℝ) * x ^ (-(1 / 1400 : ℝ)) := by
    have h1 : (D_set.card : ℝ) ≤ (((Finset.Icc 1 N).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ Y_low)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hD_sub
    have hCEP_N' : (((Finset.Icc 1 N).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ Y_low)).card : ℝ) ≤
        (N : ℝ) * u_N ^ (-(1 - (1 / 4 : ℝ)) * u_N) := by
      refine le_trans (le_of_eq ?_) hCEP_N
      congr 2
      ext d; simp only [Finset.mem_filter]
    exact h1.trans (hCEP_N'.trans (mul_le_mul_of_nonneg_left hu_pow_le hN_pos.le))
  refine hcard_le_sum.trans ?_
  calc (x / (U_thr : ℝ)) * (D_set.card : ℝ)
      ≤ (x / (U_thr : ℝ)) * ((N : ℝ) * x ^ (-(1 / 1400 : ℝ))) := by gcongr
    _ = x * (Y_low : ℝ) * x ^ (-(1 / 1400 : ℝ)) := by
        unfold N; push_cast; field_simp [hU_real_pos.ne']
    _ ≤ x * x ^ ((1 : ℝ) / 25000) * x ^ (-(1 / 1400 : ℝ)) := by
        have hY_le := hY_cast_le.trans hY_rpow; gcongr
    _ = x ^ ((1 : ℝ) + (1 : ℝ) / 25000 + -(1 / 1400 : ℝ)) := by
        rw [Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_one]
    _ ≤ x ^ ((1 : ℝ) - 1 / 1500) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)

/-! ### 4. GRH character-sum bound on a `u`-box `u = p₁ * u₀` with `P⁺(u₀) ≤ p₁` and `¬ 2^k₂ ∣ u` -/

/-- For an odd prime `p₁ ≥ (log R)^250` and `1 ≤ L ≤ R`, `k₂ ≥ 1`, `2 ≤ f ≤ R / 2^k₂`,
every non-principal Dirichlet character `χ (mod f)` satisfies a power-saving bound
`‖∑_{u ∈ B_U} χ(u)‖ ≤ C * R^(5/8)` on `B_U = {p₁ * u₀ : u₀ ∈ [L, R], P⁺(u₀) ≤ p₁, ¬ 2^k₂ ∣ p₁ * u₀}`. -/
theorem uBox_char_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧
      ∀ (p₁ L R k₂ f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
        p₁.Prime → 3 ≤ p₁ → 1 ≤ L → L ≤ R → 1 ≤ k₂ →
        X₀ ≤ R → (Real.log (R : ℝ)) ^ (250 : ℝ) ≤ (p₁ : ℝ) →
        (p₁ : ℝ) ≤ (R : ℝ) ^ ((5 : ℝ) / 8) →
        (f : ℝ) ≤ (R : ℝ) ^ ((5 : ℝ) / 8) → χ ≠ 1 →
        ‖∑ u₀ ∈ (Finset.Icc L R).filter (fun u₀ => (∀ q ∈ u₀.primeFactors, q ≤ p₁) ∧ ¬ 2 ^ k₂ ∣ p₁ * u₀),
            χ ((p₁ * u₀ : ℕ) : ZMod f)‖ ≤ C * (R : ℝ) ^ ((5 : ℝ) / 8) := by
  obtain ⟨C₀, hC₀, X₀, hX₀, hgrh⟩ :=
    smooth_char_sum_bound_polylog (250 : ℝ) (1 / 4 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨4 * (C₀ + (X₀ : ℝ) + 2), by positivity, X₀, hX₀, ?_⟩
  intro p₁ L R k₂ f _ χ hp1 hp1_ge3 hL1 hLR hk2 hRX0 hp1_lo hp1_hi hfR hchi
  have hp1_odd : Nat.Coprime (2 ^ k₂) p₁ := by
    refine Nat.Coprime.pow_left k₂ ?_
    exact ((Nat.Prime.coprime_iff_not_dvd hp1).mpr (fun hdvd => by
      have : p₁ ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      omega)).symm
  have hdvd_iff : ∀ u₀ : ℕ, (2 ^ k₂ ∣ p₁ * u₀) ↔ (2 ^ k₂ ∣ u₀) := fun u₀ =>
    hp1_odd.dvd_mul_left
  have hχ_norm_le : ∀ n : ℕ, ‖χ (n : ZMod f)‖ ≤ 1 := fun n => by
    by_cases h0 : χ (n : ZMod f) = 0
    · rw [h0, norm_zero]; exact zero_le_one
    · have hu : IsUnit ((n : ZMod f)) := by
        by_contra hnu; exact h0 (MulChar.map_nonunit χ hnu)
      refine le_of_eq (Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card (ZMod f)ˣ) ?_ Fintype.card_ne_zero)
      rw [← map_pow, ← hu.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  have hfac :
      (∑ u₀ ∈ (Finset.Icc L R).filter (fun u₀ => (∀ q ∈ u₀.primeFactors, q ≤ p₁) ∧ ¬ 2 ^ k₂ ∣ p₁ * u₀),
          χ ((p₁ * u₀ : ℕ) : ZMod f)) =
      χ (p₁ : ZMod f) *
        ∑ u₀ ∈ (Finset.Icc L R).filter (fun u₀ => (∀ q ∈ u₀.primeFactors, q ≤ p₁) ∧ ¬ 2 ^ k₂ ∣ u₀),
          χ (u₀ : ZMod f) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr ?_ (fun u₀ _ => by push_cast; rw [map_mul])
    ext u₀; simp only [Finset.mem_filter, hdvd_iff]
  rw [hfac, norm_mul]
  refine (mul_le_mul_of_nonneg_right (hχ_norm_le p₁) (norm_nonneg _)).trans ?_
  rw [one_mul]
  let Psm : ℕ → Prop := fun u₀ => ∀ q ∈ u₀.primeFactors, q ≤ p₁
  let S_all : Finset ℕ := (Finset.Icc L R).filter Psm
  let S_div : Finset ℕ := (Finset.Icc L R).filter (fun u₀ => Psm u₀ ∧ 2 ^ k₂ ∣ u₀)
  let S_ndiv : Finset ℕ := (Finset.Icc L R).filter (fun u₀ => Psm u₀ ∧ ¬ 2 ^ k₂ ∣ u₀)
  have hsplit_2 : (∑ u₀ ∈ S_ndiv, χ (u₀ : ZMod f)) =
      (∑ u₀ ∈ S_all, χ (u₀ : ZMod f)) - (∑ u₀ ∈ S_div, χ (u₀ : ZMod f)) := by
    have hunion : S_all = S_ndiv ∪ S_div := by
      ext u₀; simp only [S_all, S_ndiv, S_div, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint S_ndiv S_div := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1.2 h2.2)
    rw [hunion, Finset.sum_union hdisj]; ring
  have hinit (M : ℕ) (hMR : M ≤ R) :
      ‖∑ u₀ ∈ (Finset.Icc 1 M).filter Psm, χ (u₀ : ZMod f)‖ ≤
        (C₀ + (X₀ : ℝ) + 2) * (R : ℝ) ^ ((5 : ℝ) / 8) := by
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
    have hR58_ge1 : (1 : ℝ) ≤ (R : ℝ) ^ ((5 : ℝ) / 8) := Real.one_le_rpow hR1 (by norm_num)
    by_cases hM_big : max X₀ (max p₁ f) ≤ M
    · have hMX : X₀ ≤ M := (le_max_left _ _).trans hM_big
      have hMp : p₁ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM_big)
      have hMf : f ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hM_big)
      have hlog_le : (Real.log (M : ℝ)) ^ (250 : ℝ) ≤ (p₁ : ℝ) := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
        have h1 : Real.log (M : ℝ) ≤ Real.log (R : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hMR)
        exact (Real.rpow_le_rpow (Real.log_nonneg hM1) h1 (by norm_num)).trans hp1_lo
      have hbd := hgrh M p₁ f χ hMX hlog_le hMp hMf hchi
      refine hbd.trans ?_
      have hexp : (1 : ℝ) / 2 + (1 / 4 : ℝ) / 2 = 5 / 8 := by norm_num
      rw [hexp]
      have hMR_rpow : (M : ℝ) ^ ((5 : ℝ) / 8) ≤ (R : ℝ) ^ ((5 : ℝ) / 8) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hMR) (by norm_num)
      calc C₀ * (M : ℝ) ^ ((5 : ℝ) / 8) ≤ C₀ * (R : ℝ) ^ ((5 : ℝ) / 8) := by gcongr
        _ ≤ (C₀ + (X₀ : ℝ) + 2) * (R : ℝ) ^ ((5 : ℝ) / 8) := by
            gcongr; linarith [Nat.cast_nonneg (α := ℝ) X₀]
    · -- `M < max X₀ (max p₁ f)`, so `(M : ℝ) ≤ (X₀ : ℝ) + (p₁ : ℝ) + (f : ℝ) ≤ (X₀ + 2) * R^(5/8)`!
      have hM_le : (M : ℝ) ≤ ((X₀ : ℝ) + 2) * (R : ℝ) ^ ((5 : ℝ) / 8) := by
        have hlt : M < max X₀ (max p₁ f) := Nat.lt_of_not_le hM_big
        have h1 : (M : ℝ) ≤ (X₀ : ℝ) + (p₁ : ℝ) + (f : ℝ) := by
          rcases lt_max_iff.mp hlt with hX | hpf
          · have : (M : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast hX.le
            linarith [Nat.cast_nonneg (α := ℝ) p₁, Nat.cast_nonneg (α := ℝ) f]
          · rcases lt_max_iff.mp hpf with hp | hf
            · have : (M : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp.le
              linarith [Nat.cast_nonneg (α := ℝ) X₀, Nat.cast_nonneg (α := ℝ) f]
            · have : (M : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf.le
              linarith [Nat.cast_nonneg (α := ℝ) X₀, Nat.cast_nonneg (α := ℝ) p₁]
        have hX_le : (X₀ : ℝ) ≤ (X₀ : ℝ) * (R : ℝ) ^ ((5 : ℝ) / 8) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) hR58_ge1
        linarith
      calc ‖∑ u₀ ∈ (Finset.Icc 1 M).filter Psm, χ (u₀ : ZMod f)‖
          ≤ ∑ u₀ ∈ (Finset.Icc 1 M).filter Psm, ‖χ (u₀ : ZMod f)‖ := norm_sum_le _ _
        _ ≤ ∑ _u₀ ∈ (Finset.Icc 1 M).filter Psm, (1 : ℝ) := Finset.sum_le_sum fun u₀ _ => hχ_norm_le u₀
        _ = (((Finset.Icc 1 M).filter Psm).card : ℝ) := by simp
        _ ≤ ((Finset.Icc 1 M).card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ = (M : ℝ) := by rw [Nat.card_Icc]; simp
        _ ≤ ((X₀ : ℝ) + 2) * (R : ℝ) ^ ((5 : ℝ) / 8) := hM_le
        _ ≤ (C₀ + (X₀ : ℝ) + 2) * (R : ℝ) ^ ((5 : ℝ) / 8) := by gcongr; linarith
  -- Bound `∑_{u₀ ∈ Icc A B, Psm u₀} χ(u₀)` for any `1 ≤ A ≤ B ≤ R` as difference of two initial sums
  have hinterval (A B : ℕ) (hA1 : 1 ≤ A) (hAB : A ≤ B) (hBR : B ≤ R) :
      ‖∑ u₀ ∈ (Finset.Icc A B).filter Psm, χ (u₀ : ZMod f)‖ ≤
        2 * (C₀ + (X₀ : ℝ) + 2) * (R : ℝ) ^ ((5 : ℝ) / 8) := by
    have hsplit : (Finset.Icc 1 B).filter Psm =
        ((Finset.Icc 1 (A - 1)).filter Psm) ∪ ((Finset.Icc A B).filter Psm) := by
      ext u₀; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hP⟩
        by_cases hlt : u₀ < A
        · exact Or.inl ⟨⟨h1, by omega⟩, hP⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hP⟩
      · rintro (⟨⟨h1, h2⟩, hP⟩ | ⟨⟨h1, h2⟩, hP⟩)
        · exact ⟨⟨h1, by omega⟩, hP⟩
        · exact ⟨⟨by omega, h2⟩, hP⟩
    have hdisj : Disjoint ((Finset.Icc 1 (A - 1)).filter Psm) ((Finset.Icc A B).filter Psm) := by
      rw [Finset.disjoint_left]
      intro u₀ h1 h2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
      omega
    have heq : (∑ u₀ ∈ (Finset.Icc A B).filter Psm, χ (u₀ : ZMod f)) =
        (∑ u₀ ∈ (Finset.Icc 1 B).filter Psm, χ (u₀ : ZMod f)) -
        (∑ u₀ ∈ (Finset.Icc 1 (A - 1)).filter Psm, χ (u₀ : ZMod f)) := by
      rw [hsplit, Finset.sum_union hdisj]; ring
    rw [heq]
    calc ‖(∑ u₀ ∈ (Finset.Icc 1 B).filter Psm, χ (u₀ : ZMod f)) -
            (∑ u₀ ∈ (Finset.Icc 1 (A - 1)).filter Psm, χ (u₀ : ZMod f))‖
        ≤ ‖∑ u₀ ∈ (Finset.Icc 1 B).filter Psm, χ (u₀ : ZMod f)‖ +
          ‖∑ u₀ ∈ (Finset.Icc 1 (A - 1)).filter Psm, χ (u₀ : ZMod f)‖ := norm_sub_le _ _
      _ ≤ (C₀ + (X₀ : ℝ) + 2) * (R : ℝ) ^ ((5 : ℝ) / 8) +
          (C₀ + (X₀ : ℝ) + 2) * (R : ℝ) ^ ((5 : ℝ) / 8) := by
          exact add_le_add (hinit B hBR) (hinit (A - 1) (by omega))
      _ = 2 * (C₀ + (X₀ : ℝ) + 2) * (R : ℝ) ^ ((5 : ℝ) / 8) := by ring
  -- Bound `S_all` directly by `hinterval L R`
  have hSall : ‖∑ u₀ ∈ S_all, χ (u₀ : ZMod f)‖ ≤ 2 * (C₀ + (X₀ : ℝ) + 2) * (R : ℝ) ^ ((5 : ℝ) / 8) :=
    hinterval L R hL1 hLR le_rfl
  -- Bound `S_div`: rewrite `u₀ = 2^k₂ * t` with `Psm t` (since `2 ≤ p₁` so `Psm (2^k₂ * t) ↔ Psm t`!)
  have hSdiv : ‖∑ u₀ ∈ S_div, χ (u₀ : ZMod f)‖ ≤ 2 * (C₀ + (X₀ : ℝ) + 2) * (R : ℝ) ^ ((5 : ℝ) / 8) := by
    set d₂ : ℕ := 2 ^ k₂
    have hd₂_pos : 1 ≤ d₂ := Nat.one_le_pow k₂ 2 (by norm_num)
    set L' : ℕ := (L + d₂ - 1) / d₂
    set R' : ℕ := R / d₂
    have hPsm_mul : ∀ t : ℕ, 1 ≤ t → (Psm (d₂ * t) ↔ Psm t) := fun t ht => by
      dsimp only [Psm]
      rw [Nat.primeFactors_mul (by omega) (by omega)]
      constructor
      · intro h q hq; exact h q (Finset.mem_union_right _ hq)
      · intro h q hq
        rcases Finset.mem_union.mp hq with hq2 | hqt
        · have hq_eq : q = 2 := by
            have := (Nat.mem_primeFactors.mp hq2).2.1
            have hpq := (Nat.mem_primeFactors.mp hq2).1
            exact (Nat.prime_dvd_prime_iff_eq hpq Nat.prime_two).mp (Nat.Prime.dvd_of_dvd_pow hpq this)
          omega
        · exact h q hqt
    have himg : S_div = ((Finset.Icc L' R').filter Psm).image (fun t => d₂ * t) := by
      ext u₀
      simp only [S_div, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨huL, huR⟩, hP, ⟨t, rfl⟩⟩
        have huL' : L ≤ d₂ * t := huL
        have huR' : d₂ * t ≤ R := huR
        have ht1 : 1 ≤ t := by
          by_contra h0; have ht0 : t = 0 := by omega
          rw [ht0, mul_zero] at huL'; omega
        refine ⟨t, ⟨⟨?_, ?_⟩, (hPsm_mul t ht1).mp hP⟩, rfl⟩
        · exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact huR')
      · rintro ⟨t, ⟨⟨htL, htR⟩, hPt⟩, rfl⟩
        have hL'_pos : 1 ≤ L' := Nat.div_pos (by omega) (by omega)
        have ht1 : 1 ≤ t := hL'_pos.trans htL
        refine ⟨⟨?_, ?_⟩, (hPsm_mul t ht1).mpr hPt, ⟨t, rfl⟩⟩
        · have hdiv := (Nat.div_le_iff_le_mul_add_pred (by omega)).mp htL
          show L ≤ d₂ * t
          omega
        · have h1 := (Nat.le_div_iff_mul_le (by omega)).mp htR
          rw [mul_comm] at h1
          exact h1
    rw [himg, Finset.sum_image (fun a _ b _ h => mul_left_cancel₀ (by omega) h)]
    have hfac2 : (∑ t ∈ (Finset.Icc L' R').filter Psm, χ ((d₂ * t : ℕ) : ZMod f)) =
        χ (d₂ : ZMod f) * ∑ t ∈ (Finset.Icc L' R').filter Psm, χ (t : ZMod f) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by push_cast; rw [map_mul]
    rw [hfac2, norm_mul]
    refine (mul_le_mul_of_nonneg_right (hχ_norm_le d₂) (norm_nonneg _)).trans ?_
    rw [one_mul]
    by_cases hLR' : L' ≤ R'
    · exact hinterval L' R' (Nat.div_pos (by omega) (by omega)) hLR' (Nat.div_le_self R d₂)
    · have hempty : Finset.Icc L' R' = ∅ := Finset.Icc_eq_empty hLR'
      rw [hempty, Finset.filter_empty, Finset.sum_empty, norm_zero]
      positivity
  rw [hsplit_2]
  calc ‖(∑ u₀ ∈ S_all, χ (u₀ : ZMod f)) - (∑ u₀ ∈ S_div, χ (u₀ : ZMod f))‖
      ≤ ‖∑ u₀ ∈ S_all, χ (u₀ : ZMod f)‖ + ‖∑ u₀ ∈ S_div, χ (u₀ : ZMod f)‖ := norm_sub_le _ _
    _ ≤ 2 * (C₀ + (X₀ : ℝ) + 2) * (R : ℝ) ^ ((5 : ℝ) / 8) +
        2 * (C₀ + (X₀ : ℝ) + 2) * (R : ℝ) ^ ((5 : ℝ) / 8) := add_le_add hSall hSdiv
    _ = 4 * (C₀ + (X₀ : ℝ) + 2) * (R : ℝ) ^ ((5 : ℝ) / 8) := by ring

/-! ### 5. `(1 + Δ)`-adic box grid & interior/boundary decomposition -/

/-- The `j`-th `(1 + Δ)`-adic integer interval `[⌈B * (1+Δ)^j⌉₊, ⌈B * (1+Δ)^(j+1)⌉₊ - 1]`
clipped to `[1, Hi]`. Disjoint across `j` and covers `[⌈B⌉₊, Hi]` once `B * (1+Δ)^J > Hi`. -/
def boxLo (B Δ : ℝ) (j : ℕ) : ℕ := ⌈B * (1 + Δ) ^ j⌉₊
def boxHi (B Δ : ℝ) (j : ℕ) : ℕ := ⌈B * (1 + Δ) ^ (j + 1)⌉₊ - 1

theorem box_disjoint {B Δ : ℝ} (hB : 0 < B) (hΔ : 0 < Δ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Finset.Icc (boxLo B Δ i) (boxHi B Δ i))
      (Finset.Icc (boxLo B Δ j) (boxHi B Δ j)) := by
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (by omega)).symm
  rw [Finset.disjoint_left]
  intro n hi hj
  have h1 : n ≤ boxHi B Δ i := (Finset.mem_Icc.mp hi).2
  have h2 : boxLo B Δ j ≤ n := (Finset.mem_Icc.mp hj).1
  have hmono : boxLo B Δ (i + 1) ≤ boxLo B Δ j := by
    unfold boxLo
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith) (by omega)) hB.le)
  have hpos : 1 ≤ ⌈B * (1 + Δ) ^ (i + 1)⌉₊ := by
    have : 0 < B * (1 + Δ) ^ (i + 1) := by positivity
    exact Nat.ceil_pos.mpr this
  unfold boxHi at h1
  unfold boxLo at h2 hmono
  omega

theorem mem_box_exists {B Δ : ℝ} {J n : ℕ}
    (hn_lo : boxLo B Δ 0 ≤ n) (hn_hi : (n : ℝ) < B * (1 + Δ) ^ J) :
    ∃ j < J, n ∈ Finset.Icc (boxLo B Δ j) (boxHi B Δ j) := by
  have h1 : ∃ j, j ≤ J ∧ (n : ℝ) < B * (1 + Δ) ^ j := ⟨J, le_rfl, hn_hi⟩
  classical
  set k := Nat.find h1
  have hk_spec : k ≤ J ∧ (n : ℝ) < B * (1 + Δ) ^ k := Nat.find_spec h1
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    have hlt0 := hk_spec.2
    rw [hk0', pow_zero, mul_one] at hlt0
    have hge0 : B ≤ (n : ℝ) := by
      have := Nat.le_ceil B
      have hn0 : (⌈B⌉₊ : ℝ) ≤ (n : ℝ) := by
        simpa [boxLo, pow_zero, mul_one] using (Nat.cast_le (α := ℝ)).mpr hn_lo
      linarith
    linarith
  refine ⟨k - 1, by omega, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
  · unfold boxLo
    have hnot : ¬ (k - 1 ≤ J ∧ (n : ℝ) < B * (1 + Δ) ^ (k - 1)) := Nat.find_min h1 (by omega)
    have hge : B * (1 + Δ) ^ (k - 1) ≤ (n : ℝ) := by
      by_contra hlt'
      exact hnot ⟨by omega, not_le.mp hlt'⟩
    exact Nat.ceil_le.mpr hge
  · unfold boxHi
    rw [Nat.sub_add_cancel hk_pos]
    have hlt_ceil : n < ⌈B * (1 + Δ) ^ k⌉₊ := Nat.lt_ceil.mpr hk_spec.2
    omega

/-- Number of `(1 + Δ)`-adic steps needed to cover `[B, Hi]` is `≤ ⌈2 * log(Hi / B) / Δ⌉₊ + 1`
for `0 < Δ ≤ 1` (since `log(1 + Δ) ≥ Δ / 2`). -/
theorem pow_one_add_gt_of_steps {B Hi Δ : ℝ} (hB : 0 < B) (hHi : B ≤ Hi) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) :
    let J : ℕ := ⌈2 * Real.log (Hi / B) / Δ⌉₊ + 1
    Hi < B * (1 + Δ) ^ J := by
  intro J
  have hlog_ge : Δ / 2 ≤ Real.log (1 + Δ) := by
    have h1 : (1 : ℝ) - (1 + Δ)⁻¹ ≤ Real.log (1 + Δ) := Real.one_sub_inv_le_log_of_pos (by linarith)
    have h2 : Δ / 2 ≤ 1 - (1 + Δ)⁻¹ := by
      have hpos : 0 < 1 + Δ := by linarith
      have hmul : (Δ / 2) * (1 + Δ) ≤ (1 - (1 + Δ)⁻¹) * (1 + Δ) := by
        rw [sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
        nlinarith
      exact le_of_mul_le_mul_right hmul hpos
    linarith
  have hJ_gt : 2 * Real.log (Hi / B) / Δ < (J : ℝ) := by
    unfold J; push_cast
    linarith [Nat.le_ceil (2 * Real.log (Hi / B) / Δ)]
  have hlog_lt : Real.log (Hi / B) < (J : ℝ) * Real.log (1 + Δ) := by
    have h1 : Real.log (Hi / B) < (J : ℝ) * (Δ / 2) := by
      have := (div_lt_iff₀ hΔ0).mp hJ_gt; linarith
    have hJ_nn : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg _
    exact h1.trans_le (mul_le_mul_of_nonneg_left hlog_ge hJ_nn)
  have hexp := Real.exp_lt_exp.mpr hlog_lt
  rw [Real.exp_log (div_pos (lt_of_lt_of_le hB hHi) hB), mul_comm (J : ℝ),
    ← Real.rpow_def_of_pos (by linarith), Real.rpow_natCast] at hexp
  exact (div_lt_iff₀ hB).mp hexp |>.trans_eq (mul_comm _ _)

/-! ### 6. Powerful part `powPart n` and tail bound `#{n ≤ N : powPart n > W} ≤ 8 * N / √W` -/

/-- The squarefull (powerful) part of `n`: product of `p^(v_p n)` over primes with `v_p n ≥ 2`. -/
def powPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p), p ^ (n.factorization p)

/-- The squarefree coprime cofactor `sqfPart n = n / powPart n`. -/
def sqfPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p

theorem powPart_pos (n : ℕ) : 1 ≤ powPart n := by
  unfold powPart
  refine Finset.one_le_prod fun p hp => ?_
  exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le

theorem sqfPart_pos (n : ℕ) : 1 ≤ sqfPart n := by
  unfold sqfPart
  refine Finset.one_le_prod fun p hp => ?_
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le

theorem powPart_mul_sqfPart {n : ℕ} (hn : n ≠ 0) : powPart n * sqfPart n = n := by
  unfold powPart sqfPart
  have h1 : (∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p) =
      ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p ^ (n.factorization p) :=
    Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2, pow_one]
  rw [h1, ← Finset.prod_union]
  · have hunion : n.primeFactors.filter (fun p => 2 ≤ n.factorization p) ∪
        n.primeFactors.filter (fun p => n.factorization p = 1) = n.primeFactors := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hp
        have hpos : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp))
        by_cases h2 : 2 ≤ n.factorization p
        · exact Or.inl ⟨hp, h2⟩
        · exact Or.inr ⟨hp, by omega⟩
    rw [hunion]
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega

theorem powPart_coprime_sqfPart (n : ℕ) : (powPart n).Coprime (sqfPart n) := by
  unfold powPart sqfPart
  refine Nat.coprime_prod_left_iff.mpr fun p hp => Nat.coprime_prod_right_iff.mpr fun q hq => ?_
  refine Nat.Coprime.pow_left _ ?_
  have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hne : p ≠ q := by
    rintro rfl
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hq).2
    omega
  exact (Nat.coprime_primes hpp hqp).mpr hne

private theorem prime_dvd_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty] at hdvd
      exact absurd (Nat.le_of_dvd Nat.zero_lt_one hdvd) (by have := hp.two_le; omega)
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact ⟨a, Finset.mem_insert_self a t, h1⟩
      · obtain ⟨i, hi, hid⟩ := ih h2
        exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

theorem sqfPart_squarefree (n : ℕ) : Squarefree (sqfPart n) := by
  unfold sqfPart
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hmem : ∀ q ∈ n.primeFactors.filter (fun r => n.factorization r = 1), q.Prime :=
    fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hmul : p * p ∣ ∏ q ∈ n.primeFactors.filter (fun r => n.factorization r = 1), q := by
    simpa [sq] using hdvd
  by_cases hp_mem : p ∈ n.primeFactors.filter (fun r => n.factorization r = 1)
  · rw [← Finset.mul_prod_erase _ _ hp_mem] at hmul
    have hd2 : p ∣ ∏ q ∈ (n.primeFactors.filter (fun r => n.factorization r = 1)).erase p, q :=
      (Nat.mul_dvd_mul_iff_left hp.pos).mp hmul
    obtain ⟨q, hq_er, hqp⟩ := prime_dvd_finset_prod hp hd2
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq_er).1
    have hqp_pr : q.Prime := hmem q (Finset.mem_erase.mp hq_er).2
    exact hq_ne ((Nat.prime_dvd_prime_iff_eq hp hqp_pr).mp hqp).symm
  · have hd1 : p ∣ ∏ q ∈ n.primeFactors.filter (fun r => n.factorization r = 1), q :=
      (dvd_mul_right p p).trans hmul
    obtain ⟨q, hq_m, hqp⟩ := prime_dvd_finset_prod hp hd1
    have hqp_pr : q.Prime := hmem q hq_m
    have heq := (Nat.prime_dvd_prime_iff_eq hp hqp_pr).mp hqp
    exact hp_mem (heq ▸ hq_m)

theorem powPart_dvd_of_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) : powPart a ∣ powPart b := by
  have ha : a ≠ 0 := ne_zero_of_dvd_ne_zero hb hab
  unfold powPart
  have hsub : a.primeFactors.filter (fun p => 2 ≤ a.factorization p) ⊆
      b.primeFactors.filter (fun p => 2 ≤ b.factorization p) := by
    intro p hp
    obtain ⟨hpa, h2⟩ := Finset.mem_filter.mp hp
    have hle := (Nat.factorization_le_iff_dvd ha hb).mpr hab p
    exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hab hb hpa, h2.trans hle⟩
  refine (Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
    Nat.pow_dvd_pow p ((Nat.factorization_le_iff_dvd ha hb).mpr hab p)).trans ?_
  exact Finset.prod_dvd_prod_of_subset _ _ _ hsub

/-- Every powerful number `w = powPart n` can be written `w = a^2 * b^3` with `1 ≤ a, b`
(taking `b = ∏_{e odd} p`, `a = ∏ p^{(e - 3 * 1_{e odd})/2}`). -/
theorem exists_sq_cube_powPart (n : ℕ) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ powPart n = a ^ 2 * b ^ 3 := by
  set S := n.primeFactors.filter (fun p => 2 ≤ n.factorization p)
  set b : ℕ := ∏ p ∈ S.filter (fun p => Odd (n.factorization p)), p
  set a : ℕ := ∏ p ∈ S, p ^ ((n.factorization p - if Odd (n.factorization p) then 3 else 0) / 2)
  have ha1 : 1 ≤ a := Finset.one_le_prod fun p hp =>
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le
  have hb1 : 1 ≤ b := Finset.one_le_prod fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).one_le
  refine ⟨a, b, ha1, hb1, ?_⟩
  have hb3 : b ^ 3 = ∏ p ∈ S, p ^ (if Odd (n.factorization p) then 3 else 0) := by
    dsimp only [b]; rw [← Finset.prod_pow, Finset.prod_filter]
    refine Finset.prod_congr rfl fun p _ => by split_ifs <;> simp
  have ha2 : a ^ 2 = ∏ p ∈ S, p ^ (2 * ((n.factorization p - if Odd (n.factorization p) then 3 else 0) / 2)) := by
    dsimp only [a]; rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => by rw [← pow_mul, mul_comm]
  rw [ha2, hb3, ← Finset.prod_mul_distrib]
  unfold powPart
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← pow_add]
  congr 1
  have h2 : 2 ≤ n.factorization p := (Finset.mem_filter.mp hp).2
  by_cases hodd : Odd (n.factorization p)
  · rw [ite_eq_left hodd]
    rcases hodd with ⟨k, hk⟩
    omega
  · rw [ite_eq_right hodd]
    have hev : Even (n.factorization p) := Nat.not_odd_iff_even.mp hodd
    rcases hev with ⟨k, hk⟩
    omega

/-- Elementary tail bound on integers `n ≤ N` whose powerful part exceeds `W ≥ 1`:
`#{n ∈ [1, N] : W < powPart n} ≤ 16 * N / √W`! -/
theorem card_powPart_gt_le (N W : ℕ) (hN : 1 ≤ N) (hW : 1 ≤ W) :
    (((Finset.Icc 1 N).filter (fun n => W < powPart n)).card : ℝ) ≤
      16 * (N : ℝ) / Real.sqrt (W : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  set A_max := Nat.sqrt N
  set B_max := N
  -- Every `n ∈ Icc 1 N` with `W < powPart n` is divisible by `a^2 * b^3 > W` with `a^2 * b^3 ≤ N`
  have hsub :
      (Finset.Icc 1 N).filter (fun n => W < powPart n) ⊆
        ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun ab => W < ab.1 ^ 2 * ab.2 ^ 3 ∧ ab.1 ^ 2 * ab.2 ^ 3 ≤ N)).biUnion
          (fun ab => (Finset.Icc 1 N).filter (fun n => ab.1 ^ 2 * ab.2 ^ 3 ∣ n)) := by
    intro n hn
    obtain ⟨hnI, hgt⟩ := Finset.mem_filter.mp hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hnI).2
    obtain ⟨a, b, ha1, hb1, hab⟩ := exists_sq_cube_powPart n
    have hdvd : a ^ 2 * b ^ 3 ∣ n := by
      rw [← hab]; exact ⟨sqfPart n, (powPart_mul_sqfPart (by omega)).symm⟩
    have hleN : a ^ 2 * b ^ 3 ≤ N := (Nat.le_of_dvd (by omega) hdvd).trans hnN
    have haN : a ≤ N := by
      have h1 : a ≤ a ^ 2 := by nlinarith
      have h2 : a ^ 2 ≤ a ^ 2 * b ^ 3 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hb1)
      omega
    have hbN : b ≤ N := by
      have h1 : b ≤ b ^ 3 := by nlinarith [sq_nonneg b]
      have h2 : b ^ 3 ≤ a ^ 2 * b ^ 3 := Nat.le_mul_of_pos_left _ (Nat.pow_pos ha1)
      omega
    exact Finset.mem_biUnion.mpr ⟨(a, b),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, Finset.mem_Icc.mpr ⟨hb1, hbN⟩⟩,
        hab ▸ hgt, hleN⟩,
      Finset.mem_filter.mpr ⟨hnI, hdvd⟩⟩
  have hcard1 :
      (((Finset.Icc 1 N).filter (fun n => W < powPart n)).card : ℝ) ≤
        ∑ ab ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun ab => W < ab.1 ^ 2 * ab.2 ^ 3 ∧ ab.1 ^ 2 * ab.2 ^ 3 ≤ N),
          (N : ℝ) / ((ab.1 ^ 2 * ab.2 ^ 3 : ℕ) : ℝ) := by
    have h1 : (((Finset.Icc 1 N).filter (fun n => W < powPart n)).card : ℝ) ≤
        ∑ ab ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun ab => W < ab.1 ^ 2 * ab.2 ^ 3 ∧ ab.1 ^ 2 * ab.2 ^ 3 ≤ N),
          (((Finset.Icc 1 N).filter (fun n => ab.1 ^ 2 * ab.2 ^ 3 ∣ n)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine h1.trans (Finset.sum_le_sum fun ab hab => ?_)
    have hd_pos : 1 ≤ ab.1 ^ 2 * ab.2 ^ 3 := by
      have hgt := (Finset.mem_filter.mp hab).2.1; omega
    rw [filter_dvd_Icc_eq_image N (ab.1 ^ 2 * ab.2 ^ 3) hd_pos,
      Finset.card_image_of_injective _ (mul_right_injective₀ (by omega)), Nat.card_Icc]
    set qd := N / (ab.1 ^ 2 * ab.2 ^ 3)
    have hsub1 : qd + 1 - 1 = qd := Nat.add_sub_cancel qd 1
    rw [hsub1, le_div_iff₀ (by exact_mod_cast hd_pos)]
    exact_mod_cast Nat.div_mul_le_self N (ab.1 ^ 2 * ab.2 ^ 3)
  -- For `W < a^2 * b^3`, use `1 / (a^2 * b^3) ≤ (1 / √W) * (1 / (a * b^(3/2)))`? No, `1/a` diverges!
  -- Instead use `(a^2 * b^3)^(-1/2) < W^(-1/2)` ONLY via `b`:
  -- Better: `1 / (a^2 * b^3) = (1 / (a^2 * b^3)^(1/2)) * ...` — wait: `∑_{a ≥ 1, b ≥ 1, a^2 b^3 > W} 1/(a^2 b^3)`:
  -- Split into `b ≤ W^(1/3)` (then `a > √(W / b^3)`, so `∑_{a > √(W/b^3)} 1/a^2 ≤ 2 / √(W/b^3) = 2 b^(3/2) / √W`,
  -- times `1 / b^3` gives `2 / (√W * b^(3/2))` whose sum over `b ≥ 1` is `≤ 8 / √W`!)
  -- and `b > W^(1/3)` (then `∑_{a ≥ 1} 1/a^2 ≤ 2` and `∑_{b > W^(1/3)} 1/b^3 ≤ 2 / W^(2/3) ≤ 2 / √W`!)!
  have hsum_bd :
      (∑ ab ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun ab => W < ab.1 ^ 2 * ab.2 ^ 3 ∧ ab.1 ^ 2 * ab.2 ^ 3 ≤ N),
        (N : ℝ) / ((ab.1 ^ 2 * ab.2 ^ 3 : ℕ) : ℝ)) ≤
      (N : ℝ) * ∑ b ∈ Finset.Icc 1 N, (1 / ((b : ℝ) ^ 3)) *
        ∑ a ∈ (Finset.Icc 1 N).filter (fun a => W < a ^ 2 * b ^ 3), (1 / ((a : ℝ) ^ 2)) := by
    rw [Finset.mul_sum]
    have hsub2 :
        (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun ab => W < ab.1 ^ 2 * ab.2 ^ 3 ∧ ab.1 ^ 2 * ab.2 ^ 3 ≤ N) ⊆
        (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun ab => W < ab.1 ^ 2 * ab.2 ^ 3) :=
      fun ab hab => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hab).1, (Finset.mem_filter.mp hab).2.1⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)).trans ?_
    rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs
    · push_cast; ring_nf; exact le_rfl
    · simp
  -- Bound the inner `a`-sum for each `b ∈ Icc 1 N` by `4 / √(max 1 (W / b^3))`!
  have hinner (b : ℕ) (hb : b ∈ Finset.Icc 1 N) :
      (1 / ((b : ℝ) ^ 3)) *
        (∑ a ∈ (Finset.Icc 1 N).filter (fun a => W < a ^ 2 * b ^ 3), (1 / ((a : ℝ) ^ 2))) ≤
      4 / (Real.sqrt (W : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2)) := by
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
    set t : ℝ := Real.sqrt ((W : ℝ) / (b : ℝ) ^ 3)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    -- Every `a` in the filtered set satisfies `t < a`, so `⌊t⌋₊ + 1 ≤ a`!
    by_cases ht1 : 1 ≤ t
    · set A₀ : ℕ := ⌊t⌋₊
      have hA0_pos : 1 ≤ A₀ := Nat.le_floor ht1
      have hA0_ge : t / 2 ≤ (A₀ : ℝ) := by
        have hlt : t < (A₀ : ℝ) + 1 := Nat.lt_floor_add_one t
        have hA1 : (1 : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA0_pos
        linarith
      have hsub_a : (Finset.Icc 1 N).filter (fun a => W < a ^ 2 * b ^ 3) ⊆ Finset.Icc (A₀ + 1) N := by
        intro a ha
        obtain ⟨haI, hgt⟩ := Finset.mem_filter.mp ha
        refine Finset.mem_Icc.mpr ⟨?_, (Finset.mem_Icc.mp haI).2⟩
        have ha_gt_t : t < (a : ℝ) := by
          unfold t
          rw [Real.sqrt_lt' (by exact_mod_cast (Finset.mem_Icc.mp haI).1)]
          rw [div_lt_iff₀ (by positivity)]
          exact_mod_cast hgt
        have : A₀ < a := (Nat.floor_lt ht_pos.le).mpr ha_gt_t
        omega
      -- Telescope `1 / a^2 ≤ 1 / (a - 1) - 1 / a` for `a ≥ A₀ + 1 ≥ 2`!
      have hsum_tail : ∑ a ∈ Finset.Icc (A₀ + 1) N, (1 / ((a : ℝ) ^ 2)) ≤ 1 / (A₀ : ℝ) := by
        by_cases hAN : A₀ + 1 ≤ N
        · have htele : ∀ K : ℕ, ∑ a ∈ Finset.Icc (A₀ + 1) (A₀ + K), (1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ)) =
              1 / (A₀ : ℝ) - 1 / ((A₀ + K : ℕ) : ℝ) := by
            intro K
            induction K with
            | zero => simp
            | succ k ih =>
              have hsubI : Finset.Icc (A₀ + 1) (A₀ + (k + 1)) =
                  insert (A₀ + k + 1) (Finset.Icc (A₀ + 1) (A₀ + k)) := by
                ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hsubI, Finset.sum_insert (by simp), ih]
              have hsubm : A₀ + k + 1 - 1 = A₀ + k := by omega
              rw [hsubm]; push_cast; ring
          have hle_tele : ∑ a ∈ Finset.Icc (A₀ + 1) N, (1 / ((a : ℝ) ^ 2)) ≤
              ∑ a ∈ Finset.Icc (A₀ + 1) N, (1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ)) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have ha2 : 2 ≤ a := by have := (Finset.mem_Icc.mp ha).1; omega
            have ha1 : (1 : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ a - 1 by omega)
            have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ a)
            rw [hcast]
            have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
            have ha1_pos : (0 : ℝ) < (a : ℝ) - 1 := by linarith
            have hdiff : 1 / ((a : ℝ) - 1) - 1 / (a : ℝ) = 1 / (((a : ℝ) - 1) * (a : ℝ)) := by
              field_simp [ha1_pos.ne', ha_pos.ne']; ring
            rw [hdiff]
            refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
            nlinarith
          refine hle_tele.trans ?_
          have hNeq : N = A₀ + (N - A₀) := by omega
          conv_lhs => rw [hNeq]
          rw [htele (N - A₀)]
          linarith [show (0 : ℝ) ≤ 1 / ((A₀ + (N - A₀) : ℕ) : ℝ) by positivity]
        · rw [Finset.Icc_eq_empty hAN, Finset.sum_empty]; positivity
      have h1 : (∑ a ∈ (Finset.Icc 1 N).filter (fun a => W < a ^ 2 * b ^ 3), (1 / ((a : ℝ) ^ 2))) ≤ 2 / t := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_a (fun _ _ _ => by positivity)).trans ?_
        refine hsum_tail.trans ?_
        rw [div_le_div_iff₀ (by exact_mod_cast hA0_pos) ht_pos]; linarith
      have ht_eq : (b : ℝ) ^ 3 * t = Real.sqrt (W : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2) := by
        unfold t
        rw [Real.sqrt_div hWpos.le, Real.sqrt_eq_rpow ((b : ℝ) ^ 3), ← Real.rpow_natCast (b : ℝ) 3,
          ← Real.rpow_mul hbpos.le]
        have h32 : ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) = (3 : ℝ) / 2 := by push_cast; norm_num
        rw [h32]
        have h3_split : (b : ℝ) ^ ((3 : ℕ) : ℝ) = (b : ℝ) ^ ((3 : ℝ) / 2) * (b : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_add hbpos]; push_cast; norm_num
        rw [h3_split]
        field_simp [(Real.rpow_pos_of_pos hbpos _).ne']
      calc (1 / ((b : ℝ) ^ 3)) *
              (∑ a ∈ (Finset.Icc 1 N).filter (fun a => W < a ^ 2 * b ^ 3), (1 / ((a : ℝ) ^ 2)))
          ≤ (1 / ((b : ℝ) ^ 3)) * (2 / t) := by gcongr
        _ = 2 / ((b : ℝ) ^ 3 * t) := by ring
        _ = 2 / (Real.sqrt (W : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2)) := by rw [ht_eq]
        _ ≤ 4 / (Real.sqrt (W : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2)) := by gcongr; norm_num
    · push Not at ht1
      -- Here `t < 1`, i.e., `√W < b^(3/2)`! Sum `1 / a^2 ≤ 2` and `1 / b^3 = (1 / b^(3/2)) * (1 / b^(3/2)) ≤ 1 / (√W * b^(3/2))`!
      have hsqrtW_lt : Real.sqrt (W : ℝ) ≤ (b : ℝ) ^ ((3 : ℝ) / 2) := by
        have hsq : (W : ℝ) / (b : ℝ) ^ 3 ≤ 1 := by
          by_contra hgt
          push Not at hgt
          have : 1 < t := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hgt
          linarith
        have hWle : (W : ℝ) ≤ (b : ℝ) ^ 3 := (div_le_one (by positivity)).mp hsq
        rw [Real.sqrt_eq_rpow]
        calc (W : ℝ) ^ ((1 : ℝ) / 2) ≤ ((b : ℝ) ^ 3) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow hWpos.le hWle (by norm_num)
          _ = (b : ℝ) ^ ((3 : ℝ) / 2) := by
              rw [← Real.rpow_natCast (b : ℝ) 3, ← Real.rpow_mul hbpos.le]; norm_num
      have hsum_a : (∑ a ∈ (Finset.Icc 1 N).filter (fun a => W < a ^ 2 * b ^ 3), (1 / ((a : ℝ) ^ 2))) ≤ 2 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans ?_
        simpa [one_div] using sum_inv_sq_Icc_le N
      have hb3_eq : (b : ℝ) ^ 3 = (b : ℝ) ^ ((3 : ℝ) / 2) * (b : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_natCast (b : ℝ) 3, ← Real.rpow_add hbpos]; norm_num
      calc (1 / ((b : ℝ) ^ 3)) *
              (∑ a ∈ (Finset.Icc 1 N).filter (fun a => W < a ^ 2 * b ^ 3), (1 / ((a : ℝ) ^ 2)))
          ≤ (1 / ((b : ℝ) ^ 3)) * 2 := by gcongr
        _ = 2 / ((b : ℝ) ^ ((3 : ℝ) / 2) * (b : ℝ) ^ ((3 : ℝ) / 2)) := by rw [hb3_eq]; ring
        _ ≤ 2 / (Real.sqrt (W : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2)) := by gcongr
        _ ≤ 4 / (Real.sqrt (W : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2)) := by gcongr; norm_num
  -- Finally bound `∑_{b ∈ Icc 1 N} 1 / b^(3/2) ≤ 4` by telescoping `1 / b^(3/2) ≤ 2 / √(b - 1) - 2 / √b` for `b ≥ 2`!
  have hsum_b32 : ∑ b ∈ Finset.Icc 1 N, (1 / ((b : ℝ) ^ ((3 : ℝ) / 2))) ≤ 4 := by
    have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) = 1 := by simp
    rw [h1]
    have htele2 : ∑ b ∈ Finset.Icc 2 N, (1 / ((b : ℝ) ^ ((3 : ℝ) / 2))) ≤ 2 := by
      by_cases hN2 : 2 ≤ N
      · have htele : ∀ K : ℕ, ∑ b ∈ Finset.Icc 2 (1 + K), (2 / Real.sqrt ((b - 1 : ℕ) : ℝ) - 2 / Real.sqrt (b : ℝ)) =
            2 - 2 / Real.sqrt ((1 + K : ℕ) : ℝ) := by
          intro K
          induction K with
          | zero => simp
          | succ k ih =>
            have hsubI : Finset.Icc 2 (1 + (k + 1)) = insert (1 + k + 1) (Finset.Icc 2 (1 + k)) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsubI, Finset.sum_insert (by simp), ih]
            have hsubm : 1 + k + 1 - 1 = 1 + k := by omega
            rw [hsubm]; ring
        have hstep : ∑ b ∈ Finset.Icc 2 N, (1 / ((b : ℝ) ^ ((3 : ℝ) / 2))) ≤
            ∑ b ∈ Finset.Icc 2 N, (2 / Real.sqrt ((b - 1 : ℕ) : ℝ) - 2 / Real.sqrt (b : ℝ)) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hb2 : 2 ≤ b := (Finset.mem_Icc.mp hb).1
          have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
          have hbm1 : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - 1 by omega)
          have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ b)
          rw [hcast]
          have hsb : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr hbpos
          have hsb1 : 0 < Real.sqrt ((b : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
          have hdiff : 2 / Real.sqrt ((b : ℝ) - 1) - 2 / Real.sqrt (b : ℝ) =
              2 / (Real.sqrt ((b : ℝ) - 1) * Real.sqrt (b : ℝ) * (Real.sqrt (b : ℝ) + Real.sqrt ((b : ℝ) - 1))) := by
            have hsq_diff : Real.sqrt (b : ℝ) ^ 2 - Real.sqrt ((b : ℝ) - 1) ^ 2 = 1 := by
              rw [Real.sq_sqrt hbpos.le, Real.sq_sqrt (by linarith)]; ring
            have hsum_pos : 0 < Real.sqrt (b : ℝ) + Real.sqrt ((b : ℝ) - 1) := by positivity
            field_simp [hsb.ne', hsb1.ne', hsum_pos.ne']
            nlinarith [hsq_diff]
          rw [hdiff]
          have hb32 : (b : ℝ) ^ ((3 : ℝ) / 2) = (b : ℝ) * Real.sqrt (b : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hbpos.le (by norm_num)]; norm_num
          rw [hb32]
          have hle_den : Real.sqrt ((b : ℝ) - 1) * Real.sqrt (b : ℝ) *
              (Real.sqrt (b : ℝ) + Real.sqrt ((b : ℝ) - 1)) ≤ 2 * ((b : ℝ) * Real.sqrt (b : ℝ)) := by
            have hs_le : Real.sqrt ((b : ℝ) - 1) ≤ Real.sqrt (b : ℝ) := Real.sqrt_le_sqrt (by linarith)
            have hsq : Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) = (b : ℝ) := Real.mul_self_sqrt hbpos.le
            have hstep1 : Real.sqrt ((b : ℝ) - 1) * Real.sqrt (b : ℝ) *
                (Real.sqrt (b : ℝ) + Real.sqrt ((b : ℝ) - 1)) ≤
                Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) * (Real.sqrt (b : ℝ) + Real.sqrt (b : ℝ)) := by gcongr
            rw [hsq] at hstep1
            linarith
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        refine hstep.trans ?_
        have hNeq : N = 1 + (N - 1) := by omega
        conv_lhs => rw [hNeq]
        rw [htele (N - 1)]
        linarith [show (0 : ℝ) ≤ 2 / Real.sqrt ((1 + (N - 1) : ℕ) : ℝ) by positivity]
      · rw [Finset.Icc_eq_empty hN2, Finset.sum_empty]; norm_num
    linarith
  refine hcard1.trans (hsum_bd.trans ?_)
  calc (N : ℝ) * ∑ b ∈ Finset.Icc 1 N, (1 / ((b : ℝ) ^ 3)) *
          (∑ a ∈ (Finset.Icc 1 N).filter (fun a => W < a ^ 2 * b ^ 3), (1 / ((a : ℝ) ^ 2)))
      ≤ (N : ℝ) * ∑ b ∈ Finset.Icc 1 N, (4 / (Real.sqrt (W : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) hNpos.le
    _ = (4 * (N : ℝ) / Real.sqrt (W : ℝ)) * ∑ b ∈ Finset.Icc 1 N, (1 / ((b : ℝ) ^ ((3 : ℝ) / 2))) := by
        rw [Finset.mul_sum]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
    _ ≤ (4 * (N : ℝ) / Real.sqrt (W : ℝ)) * 4 := by gcongr
    _ = 16 * (N : ℝ) / Real.sqrt (W : ℝ) := by ring

/-- Coprime odd-core decomposition of `k₁ = g_k * k₁'`:
writes `k₁ = M_g * c` with `Odd c`, `M_g.Coprime c`, `c ∣ k₁'`, `c.Coprime g_k`,
and `M_g ≤ g_k * powPart k₁ * 2^(k₁.factorization 2)`! -/
theorem odd_core_split {k₁ g_k : ℕ} (hk1 : k₁ ≠ 0) (hg : g_k ∣ k₁) :
    ∃ M_g c : ℕ, 1 ≤ M_g ∧ 1 ≤ c ∧ M_g * c = k₁ ∧ Odd c ∧ M_g.Coprime c ∧
      c ∣ (k₁ / g_k) ∧ c.Coprime g_k ∧
      M_g ≤ g_k * powPart k₁ * 2 ^ (k₁.factorization 2) := by
  have hg_pos : 1 ≤ g_k := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hk1 hg)
  set S_c : Finset ℕ := k₁.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ p ∣ g_k)
  set S_m : Finset ℕ := k₁.primeFactors.filter (fun p => p = 2 ∨ p ∣ g_k)
  set c : ℕ := ∏ p ∈ S_c, p ^ (k₁.factorization p)
  set M_g : ℕ := ∏ p ∈ S_m, p ^ (k₁.factorization p)
  have hc_pos : 1 ≤ c := Finset.one_le_prod fun p hp =>
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le
  have hM_pos : 1 ≤ M_g := Finset.one_le_prod fun p hp =>
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le
  have hdisj : Disjoint S_m S_c := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by tauto
  have hunion : S_m ∪ S_c = k₁.primeFactors := by
    ext p; simp only [S_m, S_c, Finset.mem_union, Finset.mem_filter]; tauto
  have hmul : M_g * c = k₁ := by
    dsimp only [M_g, c]
    rw [← Finset.prod_union hdisj, hunion]
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hk1
  have hodd_c : Odd c := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2
    obtain ⟨p, hp, h2p⟩ := prime_dvd_finset_prod Nat.prime_two h2
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have h2p' : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2p
    have heq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp h2p'
    exact (Finset.mem_filter.mp hp).2.1 heq.symm
  have hcop_Mc : M_g.Coprime c := by
    dsimp only [M_g, c]
    refine Nat.coprime_prod_left_iff.mpr fun p hp => Nat.coprime_prod_right_iff.mpr fun q hq => ?_
    refine (Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ ?_))
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hne : p ≠ q := fun h => Finset.disjoint_left.mp hdisj hp (h ▸ hq)
    exact (Nat.coprime_primes hpp hqp).mpr hne
  have hcop_cg : c.Coprime g_k := by
    dsimp only [c]
    refine Nat.coprime_prod_left_iff.mpr fun p hp => Nat.Coprime.pow_left _ ?_
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    exact (Nat.Prime.coprime_iff_not_dvd hpp).mpr (Finset.mem_filter.mp hp).2.2
  have hc_dvd_div : c ∣ k₁ / g_k := by
    have hc_dvd_k1 : c ∣ k₁ := ⟨M_g, by linarith⟩
    have hc_dvd : c ∣ g_k * (k₁ / g_k) := by rwa [Nat.mul_div_cancel' hg]
    exact hcop_cg.dvd_of_dvd_mul_left hc_dvd
  -- Bound `M_g ∣ g_k * powPart k₁ * 2 ^ (k₁.factorization 2)`!
  have hM_dvd : M_g ∣ g_k * powPart k₁ * 2 ^ (k₁.factorization 2) := by
    -- Split `S_m` into: (a) `p = 2`, (b) `p ≠ 2, 2 ≤ v_p(k₁)`, (c) `p ≠ 2, v_p(k₁) = 1, p ∣ g_k`!
    set S_2 := S_m.filter (fun p => p = 2)
    set S_pw := S_m.filter (fun p => p ≠ 2 ∧ 2 ≤ k₁.factorization p)
    set S_g1 := S_m.filter (fun p => p ≠ 2 ∧ k₁.factorization p = 1)
    have hM_split : M_g = (∏ p ∈ S_g1, p ^ (k₁.factorization p)) *
        (∏ p ∈ S_pw, p ^ (k₁.factorization p)) * (∏ p ∈ S_2, p ^ (k₁.factorization p)) := by
      have hd1 : Disjoint S_g1 S_pw := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hd2 : Disjoint (S_g1 ∪ S_pw) S_2 := Finset.disjoint_left.mpr fun p hp1 hp2 => by
        have h2 := (Finset.mem_filter.mp hp2).2
        rcases Finset.mem_union.mp hp1 with h | h
        · exact (Finset.mem_filter.mp h).2.1 h2
        · exact (Finset.mem_filter.mp h).2.1 h2
      have hu : (S_g1 ∪ S_pw) ∪ S_2 = S_m := by
        ext p; simp only [S_g1, S_pw, S_2, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hp
          have hpos : 1 ≤ k₁.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
            (by simpa [Nat.support_factorization] using (Finset.mem_filter.mp hp).1))
          by_cases h2 : p = 2
          · exact Or.inr ⟨hp, h2⟩
          · by_cases hv : 2 ≤ k₁.factorization p
            · exact Or.inl (Or.inr ⟨hp, h2, hv⟩)
            · exact Or.inl (Or.inl ⟨hp, h2, by omega⟩)
      dsimp only [M_g]
      rw [← hu, Finset.prod_union hd2, Finset.prod_union hd1]
    rw [hM_split]
    refine mul_dvd_mul (mul_dvd_mul ?_ ?_) ?_
    · -- `∏_{S_g1} p^1 ∣ g_k`
      have h1 : (∏ p ∈ S_g1, p ^ (k₁.factorization p)) = ∏ p ∈ S_g1, p :=
        Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
      rw [h1]
      have hsub : S_g1 ⊆ g_k.primeFactors := by
        intro p hp
        have hpm := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
        have hne2 := (Finset.mem_filter.mp hp).2.1
        have hpdvd : p ∣ g_k := hpm.2.resolve_left hne2
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpm.1, hpdvd, by omega⟩
      exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd g_k)
    · -- `∏_{S_pw} p^v ∣ powPart k₁`
      unfold powPart
      refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2.2⟩
    · -- `∏_{S_2} p^v ∣ 2^(k₁.factorization 2)`
      by_cases h2m : 2 ∈ S_m
      · have heq : S_2 = {2} := by
          ext p; simp only [S_2, Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ h2m, h⟩⟩
        rw [heq, Finset.prod_singleton]
      · have hem : S_2 = ∅ := by
          ext p; simp only [S_2, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨h, rfl⟩; exact h2m h
        rw [hem, Finset.prod_empty]; exact one_dvd _
  have hM_le : M_g ≤ g_k * powPart k₁ * 2 ^ (k₁.factorization 2) :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hg_pos (powPart_pos k₁)) (Nat.one_le_pow _ _ (by norm_num))) hM_dvd
  exact ⟨M_g, c, hM_pos, hc_pos, hmul, hodd_c, hcop_Mc, hc_dvd_div, hcop_cg, hM_le⟩

end
end MaynardPascadi.Part2Factor


