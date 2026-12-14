import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPositivityMertens

/-!
# Exact Combinatorial Recurrences for Rosser-Iwaniec Linear Sieve Main Terms

This module connects `rosserMainTerm b D z M_X` (from `HarmanSieveCore`) to
`sieveProd z` (from `RoughFIPositivityMertens`) via the exact list recurrences:
1. `rosserSum b D ps` and `sieveProdList ps`
2. Exact nonnegative error terms `rosserErrPlus D ps = rosserSum true D ps - sieveProdList ps`
   and `rosserErrMinus D ps = sieveProdList ps - rosserSum false D ps`
3. `rosserErr_eq_zero_of_large_D`: when `(ps.prod)^2 < D`, both error terms vanish identically
4. Exact prime-sum identities for `ps = (oddPrimesLt z).sort (· >= ·)`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

section RosserListSums

/-- Exact Rosser-Iwaniec main-term factor evaluated on a list of divisor lists. -/
noncomputable def rosserSum (b : Bool) (D : ℕ) (ps : List ℕ) : ℝ :=
  ((rosserList b D ps).map (fun T =>
    (-1 : ℝ) ^ T.length * ((rho T.prod : ℝ) / (T.prod : ℝ)))).sum

/-- Product `prod_{p in ps} (1 - rho(p) / p)` over a list of primes. -/
noncomputable def sieveProdList (ps : List ℕ) : ℝ :=
  (ps.map (fun p => 1 - (rho p : ℝ) / (p : ℝ))).prod

lemma sieveProdList_nil : sieveProdList [] = 1 := rfl

lemma sieveProdList_cons (p : ℕ) (rest : List ℕ) :
    sieveProdList (p :: rest) = (1 - (rho p : ℝ) / (p : ℝ)) * sieveProdList rest := rfl

lemma sieveProdList_pos {ps : List ℕ} (hps : ∀ p ∈ ps, Nat.Prime p ∧ 3 ≤ p) :
    0 < sieveProdList ps := by
  induction ps with
  | nil => simp [sieveProdList]
  | cons p rest ih =>
    rw [sieveProdList_cons]
    have hp := hps p List.mem_cons_self
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hrho : (rho p : ℝ) ≤ 2 := by exact_mod_cast rho_prime_le_two hp.1
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
    have hfac : 0 < 1 - (rho p : ℝ) / (p : ℝ) := by
      have hdiv : (rho p : ℝ) / (p : ℝ) ≤ 2 / 3 := by
        rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 3)]
        linarith
      linarith
    exact mul_pos hfac (ih (fun q hq => hps q (List.mem_cons_of_mem p hq)))

lemma sieveProdList_sort_eq (z : ℕ) :
    sieveProdList ((oddPrimesLt z).sort (· ≥ ·)) = sieveProd z := by
  unfold sieveProdList sieveProd
  have hnd : ((oddPrimesLt z).sort (· ≥ ·)).Nodup := Finset.sort_nodup _ _
  have htoFinset : ((oddPrimesLt z).sort (· ≥ ·)).toFinset = oddPrimesLt z := by
    ext p; simp
  rw [← List.prod_toFinset _ hnd, htoFinset]

lemma rosserMainTerm_eq_mul_rosserSum (b : Bool) (D z : ℕ) (M_X : ℝ) :
    rosserMainTerm b D z M_X = M_X * rosserSum b D ((oddPrimesLt z).sort (· ≥ ·)) := by
  unfold rosserMainTerm rosserSum rosserFinset
  congr 1
  set ps := (oddPrimesLt z).sort (· ≥ ·)
  have hnd_ps : ps.Nodup := Finset.sort_nodup _ _
  have hnd_L : (rosserList b D ps).Nodup := rosserList_nodup ps b D hnd_ps
  have hsub_L : ∀ T ∈ rosserList b D ps, T.Sublist ps := fun T hT => rosserList_sublist ps b D T hT
  have hmap_nd : ((rosserList b D ps).map List.toFinset).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd_L]
    intro T₁ hT₁ T₂ hT₂ heq
    have h1 := hsub_L T₁ hT₁
    have h2 := hsub_L T₂ hT₂
    have hsort : ps.Pairwise (· ≥ ·) := Finset.pairwise_sort (oddPrimesLt z) (· ≥ ·)
    have hp1 : T₁.Pairwise (· ≥ ·) := hsort.sublist h1
    have hp2 : T₂.Pairwise (· ≥ ·) := hsort.sublist h2
    have hnd1 : T₁.Nodup := hnd_ps.sublist h1
    have hnd2 : T₂.Nodup := hnd_ps.sublist h2
    -- Two strictly decreasing lists with the same toFinset are equal
    have hstrict : ∀ (l₁ l₂ : List ℕ), l₁.Nodup → l₂.Nodup →
        l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) → l₁.toFinset = l₂.toFinset → l₁ = l₂ := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ _ _ _ _ heq'
        cases l₂ with
        | nil => rfl
        | cons x xs =>
          have hx : x ∈ (x :: xs).toFinset := List.mem_toFinset.mpr List.mem_cons_self
          rw [← heq'] at hx; simp at hx
      | cons x xs ih =>
        intro l₂ hnd1' hnd2' hp1' hp2' heq'
        cases l₂ with
        | nil =>
          have hx : x ∈ (x :: xs).toFinset := List.mem_toFinset.mpr List.mem_cons_self
          rw [heq'] at hx; simp at hx
        | cons y ys =>
          have hx_in : x ∈ y :: ys := List.mem_toFinset.mp (heq' ▸ List.mem_toFinset.mpr List.mem_cons_self)
          have hy_in : y ∈ x :: xs := List.mem_toFinset.mp (heq'.symm ▸ List.mem_toFinset.mpr List.mem_cons_self)
          have hxy : y ≥ x := by
            rcases List.mem_cons.mp hx_in with rfl | hx_ys
            · exact le_rfl
            · exact (List.pairwise_cons.mp hp2').1 x hx_ys
          have hyx : x ≥ y := by
            rcases List.mem_cons.mp hy_in with rfl | hy_xs
            · exact le_rfl
            · exact (List.pairwise_cons.mp hp1').1 y hy_xs
          have hxy_eq : x = y := le_antisymm hxy hyx
          subst hxy_eq
          congr 1
          have hnd_x := List.nodup_cons.mp hnd1'
          have hnd_y := List.nodup_cons.mp hnd2'
          have hset_eq : xs.toFinset = ys.toFinset := by
            ext z
            simp only [List.mem_toFinset]
            have hz_iff : z ∈ x :: xs ↔ z ∈ x :: ys := by
              rw [← List.mem_toFinset, ← List.mem_toFinset, heq']
            by_cases hzx : z = x
            · subst hzx; exact ⟨fun h => absurd h hnd_x.1, fun h => absurd h hnd_y.1⟩
            · simp only [List.mem_cons, hzx, false_or] at hz_iff
              exact hz_iff
          exact ih ys hnd_x.2 hnd_y.2 (List.pairwise_cons.mp hp1').2 (List.pairwise_cons.mp hp2').2 hset_eq
    exact hstrict T₁ T₂ hnd1 hnd2 hp1 hp2 heq
  rw [List.sum_toFinset _ hmap_nd, List.map_map]
  congr 1
  apply List.map_congr_left
  intro T hT
  have hndT : T.Nodup := hnd_ps.sublist (hsub_L T hT)
  have hcard : T.toFinset.card = T.length := List.toFinset_card_of_nodup hndT
  have hprod : ∏ p ∈ T.toFinset, p = T.prod := by
    simpa using List.prod_toFinset (fun p => p) hndT
  simp only [Function.comp_apply, hcard, hprod]

private lemma coprime_of_prime_not_mem {p : ℕ} {T : List ℕ}
    (hp : Nat.Prime p) (hnot : p ∉ T) (hT : ∀ q ∈ T, Nat.Prime q) :
    Nat.Coprime p T.prod := by
  induction T with
  | nil => simp
  | cons q qs ih =>
    rw [List.prod_cons]
    have hq : Nat.Prime q := hT q List.mem_cons_self
    have hne : p ≠ q := fun h => hnot (h ▸ List.mem_cons_self)
    have hcop_pq : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr (fun hd =>
      hne ((hq.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one))
    exact hcop_pq.mul_right (ih (fun h => hnot (List.mem_cons_of_mem q h))
      (fun r hr => hT r (List.mem_cons_of_mem q hr)))

lemma rosserSum_nil_true (D : ℕ) : rosserSum true D [] = 1 := by
  unfold rosserSum rosserList
  simp [rho_one]

lemma rosserSum_nil_false (D : ℕ) : rosserSum false D [] = if 1 ≤ D then 1 else 0 := by
  unfold rosserSum rosserList
  split_ifs <;> simp [rho_one]

private lemma map_cons_rosserSum {p : ℕ} {L : List (List ℕ)}
    (hp : Nat.Prime p) (hL : ∀ T ∈ L, p ∉ T ∧ ∀ q ∈ T, Nat.Prime q) :
    ((L.map (p :: ·)).map (fun T =>
      (-1 : ℝ) ^ T.length * ((rho T.prod : ℝ) / (T.prod : ℝ)))).sum =
    -(((rho p : ℝ) / (p : ℝ)) *
      (L.map (fun T => (-1 : ℝ) ^ T.length * ((rho T.prod : ℝ) / (T.prod : ℝ)))).sum) := by
  induction L with
  | nil => simp
  | cons T rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hT := hL T List.mem_cons_self
    have hcop : Nat.Coprime p T.prod := coprime_of_prime_not_mem hp hT.1 hT.2
    have hterm : (-1 : ℝ) ^ (p :: T).length * ((rho (p :: T).prod : ℝ) / ((p :: T).prod : ℝ)) =
        -(((rho p : ℝ) / (p : ℝ)) * ((-1 : ℝ) ^ T.length * ((rho T.prod : ℝ) / (T.prod : ℝ)))) := by
      simp only [List.length_cons, List.prod_cons, pow_succ, rho_mul_of_coprime hcop, Nat.cast_mul]
      ring
    rw [hterm, ih (fun U hU => hL U (List.mem_cons_of_mem T hU))]
    ring

lemma rosserSum_cons_true {p D : ℕ} {rest : List ℕ}
    (hnd : (p :: rest).Nodup) (hpr : ∀ q ∈ p :: rest, Nat.Prime q) :
    rosserSum true D (p :: rest) =
      if p ≤ D then
        rosserSum true D rest - ((rho p : ℝ) / (p : ℝ)) * rosserSum false (D / p) rest
      else
        rosserSum true D rest := by
  unfold rosserSum
  simp only [rosserList]
  split_ifs with hpD
  · rw [List.map_append, List.sum_append]
    have hnd' := List.nodup_cons.mp hnd
    have hp_pr : Nat.Prime p := hpr p List.mem_cons_self
    have hL : ∀ T ∈ rosserList false (D / p) rest, p ∉ T ∧ ∀ q ∈ T, Nat.Prime q := by
      intro T hT
      have hsub := rosserList_sublist rest false (D / p) T hT
      exact ⟨fun hm => hnd'.1 (hsub.subset hm),
             fun q hq => hpr q (List.mem_cons_of_mem p (hsub.subset hq))⟩
    rw [map_cons_rosserSum hp_pr hL]
    ring
  · rfl

lemma rosserSum_cons_false {p D : ℕ} {rest : List ℕ}
    (hnd : (p :: rest).Nodup) (hpr : ∀ q ∈ p :: rest, Nat.Prime q) :
    rosserSum false D (p :: rest) =
      if p ^ 2 < D then
        rosserSum false D rest - ((rho p : ℝ) / (p : ℝ)) * rosserSum true (D / p) rest
      else
        0 := by
  unfold rosserSum
  simp only [rosserList]
  split_ifs with hpD
  · rw [List.map_append, List.sum_append]
    have hnd' := List.nodup_cons.mp hnd
    have hp_pr : Nat.Prime p := hpr p List.mem_cons_self
    have hL : ∀ T ∈ rosserList true (D / p) rest, p ∉ T ∧ ∀ q ∈ T, Nat.Prime q := by
      intro T hT
      have hsub := rosserList_sublist rest true (D / p) T hT
      exact ⟨fun hm => hnd'.1 (hsub.subset hm),
             fun q hq => hpr q (List.mem_cons_of_mem p (hsub.subset hq))⟩
    rw [map_cons_rosserSum hp_pr hL]
    ring
  · simp

end RosserListSums

section RosserErrorRecurrences

/-- Upper-bound sieve excess `rosserSum true D ps - sieveProdList ps`. -/
noncomputable def rosserErrPlus (D : ℕ) (ps : List ℕ) : ℝ :=
  rosserSum true D ps - sieveProdList ps

/-- Lower-bound sieve deficit `sieveProdList ps - rosserSum false D ps`. -/
noncomputable def rosserErrMinus (D : ℕ) (ps : List ℕ) : ℝ :=
  sieveProdList ps - rosserSum false D ps

lemma rosserErrPlus_nil (D : ℕ) : rosserErrPlus D [] = 0 := by
  unfold rosserErrPlus
  rw [rosserSum_nil_true, sieveProdList_nil, sub_self]

lemma rosserErrMinus_nil (D : ℕ) : rosserErrMinus D [] = if 1 ≤ D then 0 else 1 := by
  unfold rosserErrMinus
  rw [rosserSum_nil_false, sieveProdList_nil]
  split_ifs <;> ring

lemma rosserErrPlus_cons {p D : ℕ} {rest : List ℕ}
    (hnd : (p :: rest).Nodup) (hpr : ∀ q ∈ p :: rest, Nat.Prime q) :
    rosserErrPlus D (p :: rest) =
      if p ≤ D then
        rosserErrPlus D rest + ((rho p : ℝ) / (p : ℝ)) * rosserErrMinus (D / p) rest
      else
        rosserErrPlus D rest + ((rho p : ℝ) / (p : ℝ)) * sieveProdList rest := by
  unfold rosserErrPlus rosserErrMinus
  rw [rosserSum_cons_true hnd hpr, sieveProdList_cons]
  split_ifs <;> ring

lemma rosserErrMinus_cons {p D : ℕ} {rest : List ℕ}
    (hnd : (p :: rest).Nodup) (hpr : ∀ q ∈ p :: rest, Nat.Prime q) :
    rosserErrMinus D (p :: rest) =
      if p ^ 2 < D then
        rosserErrMinus D rest + ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) rest
      else
        sieveProdList (p :: rest) := by
  unfold rosserErrPlus rosserErrMinus
  rw [rosserSum_cons_false hnd hpr]
  split_ifs
  · rw [sieveProdList_cons]; ring
  · ring

/-- Both Rosser-Iwaniec error terms are always nonnegative on lists of distinct odd primes. -/
theorem rosserErr_nonneg :
    ∀ (ps : List ℕ) (D : ℕ), ps.Nodup → (∀ q ∈ ps, Nat.Prime q ∧ 3 ≤ q) →
      0 ≤ rosserErrPlus D ps ∧ 0 ≤ rosserErrMinus D ps
  | [], D, _, _ => by
      rw [rosserErrPlus_nil, rosserErrMinus_nil]
      constructor
      · exact le_rfl
      · split_ifs <;> norm_num
  | p :: rest, D, hnd, hpr => by
      have hnd' := List.nodup_cons.mp hnd
      have hpr_all : ∀ q ∈ p :: rest, Nat.Prime q := fun q hq => (hpr q hq).1
      have hpr_rest : ∀ q ∈ rest, Nat.Prime q ∧ 3 ≤ q := fun q hq => hpr q (List.mem_cons_of_mem p hq)
      have ihD := rosserErr_nonneg rest D hnd'.2 hpr_rest
      have ihDp := rosserErr_nonneg rest (D / p) hnd'.2 hpr_rest
      have hfac_nn : 0 ≤ (rho p : ℝ) / (p : ℝ) := by positivity
      have hV_pos : 0 < sieveProdList rest := sieveProdList_pos hpr_rest
      have hV_cons_pos : 0 < sieveProdList (p :: rest) := sieveProdList_pos hpr
      constructor
      · rw [rosserErrPlus_cons hnd hpr_all]
        split_ifs
        · exact add_nonneg ihD.1 (mul_nonneg hfac_nn ihDp.2)
        · exact add_nonneg ihD.1 (mul_nonneg hfac_nn hV_pos.le)
      · rw [rosserErrMinus_cons hnd hpr_all]
        split_ifs
        · exact add_nonneg ihD.2 (mul_nonneg hfac_nn ihDp.1)
        · exact hV_cons_pos.le

/-- When `D > (ps.prod)^2`, the Rosser-Iwaniec sieve is exact and both error terms vanish. -/
theorem rosserErr_eq_zero_of_large_D :
    ∀ (ps : List ℕ) (D : ℕ), ps.Nodup → (∀ q ∈ ps, Nat.Prime q ∧ 3 ≤ q) →
      ps.prod ^ 2 < D →
      rosserErrPlus D ps = 0 ∧ rosserErrMinus D ps = 0
  | [], D, _, _, hD => by
      have hD1 : 1 ≤ D := by simp at hD; omega
      rw [rosserErrPlus_nil, rosserErrMinus_nil, if_pos hD1]
      exact ⟨rfl, rfl⟩
  | p :: rest, D, hnd, hpr, hD => by
      have hnd' := List.nodup_cons.mp hnd
      have hpr_all : ∀ q ∈ p :: rest, Nat.Prime q := fun q hq => (hpr q hq).1
      have hpr_rest : ∀ q ∈ rest, Nat.Prime q ∧ 3 ≤ q := fun q hq => hpr q (List.mem_cons_of_mem p hq)
      have hp3 : 3 ≤ p := (hpr p List.mem_cons_self).2
      have hrest_pos : 1 ≤ rest.prod := by
        have : ∀ l : List ℕ, (∀ q ∈ l, Nat.Prime q ∧ 3 ≤ q) → 1 ≤ l.prod := by
          intro l; induction l with
          | nil => intro _; simp
          | cons a t ihl =>
            intro h
            rw [List.prod_cons]
            have ha := (h a List.mem_cons_self).2
            have ht := ihl (fun q hq => h q (List.mem_cons_of_mem a hq))
            nlinarith
        exact this rest hpr_rest
      rw [List.prod_cons] at hD
      have hp2_lt : p ^ 2 < D := by
        have h1 : p ^ 2 ≤ (p * rest.prod) ^ 2 := by
          rw [mul_pow]
          have : 1 ≤ rest.prod ^ 2 := by nlinarith
          nlinarith
        omega
      have hp_le : p ≤ D := by nlinarith
      have hrest_lt_D : rest.prod ^ 2 < D := by
        have h1 : rest.prod ^ 2 ≤ (p * rest.prod) ^ 2 := by
          rw [mul_pow]
          have : 1 ≤ p ^ 2 := by nlinarith
          nlinarith
        omega
      have hrest_lt_Dp : rest.prod ^ 2 < D / p := by
        apply Nat.lt_of_succ_le
        rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
        have h1 : (rest.prod ^ 2 + 1) * p ≤ (p * rest.prod) ^ 2 := by
          rw [mul_pow]
          have hsq : 1 ≤ rest.prod ^ 2 := by nlinarith
          nlinarith
        exact le_trans h1 (le_of_lt hD)
      have ihD := rosserErr_eq_zero_of_large_D rest D hnd'.2 hpr_rest hrest_lt_D
      have ihDp := rosserErr_eq_zero_of_large_D rest (D / p) hnd'.2 hpr_rest hrest_lt_Dp
      constructor
      · rw [rosserErrPlus_cons hnd hpr_all, if_pos hp_le, ihD.1, ihDp.2]; ring
      · rw [rosserErrMinus_cons hnd hpr_all, if_pos hp2_lt, ihD.2, ihDp.1]; ring

end RosserErrorRecurrences

section OddPrimesLtRecurrences

/-- Sorted descending list of odd primes strictly less than `z`. -/
def oddPrimesList (z : ℕ) : List ℕ :=
  (oddPrimesLt z).sort (· ≥ ·)

lemma oddPrimesList_nodup (z : ℕ) : (oddPrimesList z).Nodup :=
  Finset.sort_nodup _ _

lemma oddPrimesList_props {z p : ℕ} (hp : p ∈ oddPrimesList z) :
    Nat.Prime p ∧ 3 ≤ p ∧ p < z := by
  have hmem := (Finset.mem_sort (· ≥ ·)).mp hp
  simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at hmem
  exact ⟨hmem.2, hmem.1.1, by omega⟩

lemma oddPrimesList_zero : oddPrimesList 0 = [] := by
  unfold oddPrimesList oddPrimesLt; simp

lemma oddPrimesList_le_three {z : ℕ} (hz : z ≤ 3) : oddPrimesList z = [] := by
  unfold oddPrimesList
  have hempty : oddPrimesLt z = ∅ := by
    ext p; simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
    omega
  rw [hempty]; simp

lemma oddPrimesList_succ_of_not_prime {z : ℕ} (h : ¬ (Nat.Prime z ∧ 3 ≤ z)) :
    oddPrimesList (z + 1) = oddPrimesList z := by
  unfold oddPrimesList
  congr 1
  ext p
  simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hp3, hpz⟩, hpr⟩
    have hne : p ≠ z := by rintro rfl; exact h ⟨hpr, hp3⟩
    exact ⟨⟨hp3, by omega⟩, hpr⟩
  · rintro ⟨⟨hp3, hpz⟩, hpr⟩
    exact ⟨⟨hp3, by omega⟩, hpr⟩

lemma oddPrimesList_succ_of_prime {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    oddPrimesList (p + 1) = p :: oddPrimesList p := by
  unfold oddPrimesList
  have hins : oddPrimesLt (p + 1) = insert p (oddPrimesLt p) := by
    ext q
    simp only [oddPrimesLt, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hq3, hqp⟩, hqpr⟩
      by_cases hqp_eq : q = p
      · exact Or.inl hqp_eq
      · exact Or.inr ⟨⟨hq3, by omega⟩, hqpr⟩
    · rintro (rfl | ⟨⟨hq3, hqp⟩, hqpr⟩)
      · exact ⟨⟨hp3, by omega⟩, hp⟩
      · exact ⟨⟨hq3, by omega⟩, hqpr⟩
  rw [hins]
  have hgt : ∀ q ∈ oddPrimesLt p, p ≥ q := by
    intro q hq
    simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at hq
    omega
  have hnot : p ∉ oddPrimesLt p := by
    simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc]; omega
  -- Prove by uniqueness of sorted nodup list with the same toFinset
  have hnd1 : (insert p (oddPrimesLt p)).sort (· ≥ ·) |>.Nodup := Finset.sort_nodup _ _
  have hnd2 : (p :: (oddPrimesLt p).sort (· ≥ ·)).Nodup := by
    rw [List.nodup_cons]
    exact ⟨fun hm => hnot ((Finset.mem_sort (· ≥ ·)).mp hm), Finset.sort_nodup _ _⟩
  have hp1 : ((insert p (oddPrimesLt p)).sort (· ≥ ·)).Pairwise (· ≥ ·) := Finset.pairwise_sort _ _
  have hp2 : (p :: (oddPrimesLt p).sort (· ≥ ·)).Pairwise (· ≥ ·) := by
    rw [List.pairwise_cons]
    exact ⟨fun q hq => hgt q ((Finset.mem_sort (· ≥ ·)).mp hq), Finset.pairwise_sort _ _⟩
  have hset : ((insert p (oddPrimesLt p)).sort (· ≥ ·)).toFinset =
      (p :: (oddPrimesLt p).sort (· ≥ ·)).toFinset := by
    ext q; simp [Finset.mem_sort]
  have hstrict : ∀ (l₁ l₂ : List ℕ), l₁.Nodup → l₂.Nodup →
      l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) → l₁.toFinset = l₂.toFinset → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ _ _ heq'
      cases l₂ with
      | nil => rfl
      | cons x xs =>
        have hx : x ∈ (x :: xs).toFinset := List.mem_toFinset.mpr List.mem_cons_self
        rw [← heq'] at hx; simp at hx
    | cons x xs ih =>
      intro l₂ hnd1' hnd2' hp1' hp2' heq'
      cases l₂ with
      | nil =>
        have hx : x ∈ (x :: xs).toFinset := List.mem_toFinset.mpr List.mem_cons_self
        rw [heq'] at hx; simp at hx
      | cons y ys =>
        have hx_in : x ∈ y :: ys := List.mem_toFinset.mp (heq' ▸ List.mem_toFinset.mpr List.mem_cons_self)
        have hy_in : y ∈ x :: xs := List.mem_toFinset.mp (heq'.symm ▸ List.mem_toFinset.mpr List.mem_cons_self)
        have hxy : y ≥ x := by
          rcases List.mem_cons.mp hx_in with rfl | hx_ys
          · exact le_rfl
          · exact (List.pairwise_cons.mp hp2').1 x hx_ys
        have hyx : x ≥ y := by
          rcases List.mem_cons.mp hy_in with rfl | hy_xs
          · exact le_rfl
          · exact (List.pairwise_cons.mp hp1').1 y hy_xs
        have hxy_eq : x = y := le_antisymm hxy hyx
        subst hxy_eq
        congr 1
        have hnd_x := List.nodup_cons.mp hnd1'
        have hnd_y := List.nodup_cons.mp hnd2'
        have hset_eq : xs.toFinset = ys.toFinset := by
          ext z'
          simp only [List.mem_toFinset]
          have hz_iff : z' ∈ x :: xs ↔ z' ∈ x :: ys := by
            rw [← List.mem_toFinset, ← List.mem_toFinset, heq']
          by_cases hzx : z' = x
          · subst hzx; exact ⟨fun h => absurd h hnd_x.1, fun h => absurd h hnd_y.1⟩
          · simp only [List.mem_cons, hzx, false_or] at hz_iff
            exact hz_iff
        exact ih ys hnd_x.2 hnd_y.2 (List.pairwise_cons.mp hp1').2 (List.pairwise_cons.mp hp2').2 hset_eq
  exact hstrict _ _ hnd1 hnd2 hp1 hp2 hset

/-- Exact sum identity for `rosserErrPlus D (oddPrimesList z)` when `z <= D + 1`. -/
theorem rosserErrPlus_oddPrimesList_eq_sum {D z : ℕ} (hzD : z ≤ D + 1) :
    rosserErrPlus D (oddPrimesList z) =
      ∑ p ∈ oddPrimesLt z, ((rho p : ℝ) / (p : ℝ)) * rosserErrMinus (D / p) (oddPrimesList p) := by
  induction z with
  | zero =>
    rw [oddPrimesList_zero, rosserErrPlus_nil]
    have : oddPrimesLt 0 = ∅ := by ext p; simp [oddPrimesLt]
    rw [this, Finset.sum_empty]
  | succ m ih =>
    by_cases hm : Nat.Prime m ∧ 3 ≤ m
    · rw [oddPrimesList_succ_of_prime hm.1 hm.2]
      have hnd : (m :: oddPrimesList m).Nodup := by
        rw [← oddPrimesList_succ_of_prime hm.1 hm.2]; exact oddPrimesList_nodup (m + 1)
      have hpr : ∀ q ∈ m :: oddPrimesList m, Nat.Prime q := by
        intro q hq
        rw [← oddPrimesList_succ_of_prime hm.1 hm.2] at hq
        exact (oddPrimesList_props hq).1
      rw [rosserErrPlus_cons hnd hpr, if_pos (by omega : m ≤ D), ih (by omega)]
      have hins : oddPrimesLt (m + 1) = insert m (oddPrimesLt m) := by
        ext q
        simp only [oddPrimesLt, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hq3, hqm⟩, hqpr⟩
          by_cases hqe : q = m
          · exact Or.inl hqe
          · exact Or.inr ⟨⟨hq3, by omega⟩, hqpr⟩
        · rintro (rfl | ⟨⟨hq3, hqm⟩, hqpr⟩)
          · exact ⟨⟨hm.2, by omega⟩, hm.1⟩
          · exact ⟨⟨hq3, by omega⟩, hqpr⟩
      have hnot : m ∉ oddPrimesLt m := by simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hins, Finset.sum_insert hnot]; ring
    · rw [oddPrimesList_succ_of_not_prime hm, ih (by omega)]
      have heq : oddPrimesLt (m + 1) = oddPrimesLt m := by
        ext q
        simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hq3, hqm⟩, hqpr⟩
          have hne : q ≠ m := by rintro rfl; exact hm ⟨hqpr, hq3⟩
          exact ⟨⟨hq3, by omega⟩, hqpr⟩
        · rintro ⟨⟨hq3, hqm⟩, hqpr⟩
          exact ⟨⟨hq3, by omega⟩, hqpr⟩
      rw [heq]

/-- Exact sum identity for `rosserErrMinus D (oddPrimesList z)` when `1 <= D` and all `p < z`
satisfy `p^2 < D`. -/
theorem rosserErrMinus_oddPrimesList_eq_sum {D z : ℕ} (hD : 1 ≤ D)
    (hsq : ∀ p ∈ oddPrimesLt z, p ^ 2 < D) :
    rosserErrMinus D (oddPrimesList z) =
      ∑ p ∈ oddPrimesLt z, ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesList p) := by
  induction z with
  | zero =>
    rw [oddPrimesList_zero, rosserErrMinus_nil, if_pos hD]
    have : oddPrimesLt 0 = ∅ := by ext p; simp [oddPrimesLt]
    rw [this, Finset.sum_empty]
  | succ m ih =>
    by_cases hm : Nat.Prime m ∧ 3 ≤ m
    · rw [oddPrimesList_succ_of_prime hm.1 hm.2]
      have hnd : (m :: oddPrimesList m).Nodup := by
        rw [← oddPrimesList_succ_of_prime hm.1 hm.2]; exact oddPrimesList_nodup (m + 1)
      have hpr : ∀ q ∈ m :: oddPrimesList m, Nat.Prime q := by
        intro q hq
        rw [← oddPrimesList_succ_of_prime hm.1 hm.2] at hq
        exact (oddPrimesList_props hq).1
      have hm_mem : m ∈ oddPrimesLt (m + 1) := by
        simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hm.2, by omega⟩, hm.1⟩
      have hm_sq : m ^ 2 < D := hsq m hm_mem
      have hsq_m : ∀ p ∈ oddPrimesLt m, p ^ 2 < D := by
        intro p hp
        apply hsq p
        simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
      rw [rosserErrMinus_cons hnd hpr, if_pos hm_sq, ih hsq_m]
      have hins : oddPrimesLt (m + 1) = insert m (oddPrimesLt m) := by
        ext q
        simp only [oddPrimesLt, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hq3, hqm⟩, hqpr⟩
          by_cases hqe : q = m
          · exact Or.inl hqe
          · exact Or.inr ⟨⟨hq3, by omega⟩, hqpr⟩
        · rintro (rfl | ⟨⟨hq3, hqm⟩, hqpr⟩)
          · exact ⟨⟨hm.2, by omega⟩, hm.1⟩
          · exact ⟨⟨hq3, by omega⟩, hqpr⟩
      have hnot : m ∉ oddPrimesLt m := by simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hins, Finset.sum_insert hnot]; ring
    · rw [oddPrimesList_succ_of_not_prime hm]
      have heq : oddPrimesLt (m + 1) = oddPrimesLt m := by
        ext q
        simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hq3, hqm⟩, hqpr⟩
          have hne : q ≠ m := by rintro rfl; exact hm ⟨hqpr, hq3⟩
          exact ⟨⟨hq3, by omega⟩, hqpr⟩
        · rintro ⟨⟨hq3, hqm⟩, hqpr⟩
          exact ⟨⟨hq3, by omega⟩, hqpr⟩
      rw [heq]
      exact ih (fun p hp => hsq p (heq ▸ hp))

/-- If there exists `p in oddPrimesLt z` with `D <= p^2`, then the descending head of
`oddPrimesList z` also satisfies `D <= p^2`, so `rosserErrMinus D (oddPrimesList z) = sieveProd z`. -/
theorem rosserErrMinus_oddPrimesList_eq_sieveProd {D z : ℕ}
    (hex : ∃ p ∈ oddPrimesLt z, D ≤ p ^ 2) :
    rosserErrMinus D (oddPrimesList z) = sieveProd z := by
  rcases hex with ⟨p₀, hp₀, hDp₀⟩
  have hne : oddPrimesList z ≠ [] := by
    intro h
    have hm : p₀ ∈ oddPrimesList z := (Finset.mem_sort (· ≥ ·)).mpr hp₀
    rw [h] at hm; simp at hm
  cases hlist : oddPrimesList z with
  | nil => exact absurd hlist hne
  | cons p rest =>
    have hnd : (p :: rest).Nodup := hlist ▸ oddPrimesList_nodup z
    have hpr : ∀ q ∈ p :: rest, Nat.Prime q := fun q hq =>
      (oddPrimesList_props (hlist.symm ▸ hq)).1
    have hp_ge : p ≥ p₀ := by
      have hp0_mem : p₀ ∈ p :: rest := hlist ▸ (Finset.mem_sort (· ≥ ·)).mpr hp₀
      rcases List.mem_cons.mp hp0_mem with rfl | hrest
      · exact le_rfl
      · have hpw : (p :: rest).Pairwise (· ≥ ·) := hlist ▸ Finset.pairwise_sort (oddPrimesLt z) (· ≥ ·)
        exact (List.pairwise_cons.mp hpw).1 p₀ hrest
    have hDp : D ≤ p ^ 2 := hDp₀.trans (Nat.pow_le_pow_left hp_ge 2)
    rw [rosserErrMinus_cons hnd hpr, if_neg (by omega : ¬ p ^ 2 < D)]
    rw [← hlist]
    exact sieveProdList_sort_eq z

end OddPrimesLtRecurrences

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

/-!
# Two-Stage Rosser-Iwaniec Sieve and Abel Summation Integral Bound

This module develops two foundational tools for the analytic Rosser-Iwaniec bounds:
1. A two-stage Rosser-Iwaniec sieve (`two_stage_rosser_sift_sum_bounds`) that sieves
   small odd primes `p < y₀` by exact inclusion-exclusion and primes `y₀ <= p < z`
   by Rosser-Iwaniec weights of level `D / P₀`, where `P₀ = (oddPrimesList y₀).prod`.
   This preserves the exact Type I error sum over `oddSqfModuli D` while eliminating
   all small primes `p < y₀` from the Rosser error recurrence.
2. Exact sum recurrences for `rosserErrPlus` / `rosserErrMinus` on `oddPrimesListBetween y₀ z`
   and an Abel summation by parts integral upper bound using `sieveProd_ratio_bounds`.
-/

section OddPrimesBetween

/-- Odd primes in the half-open interval `[y, z)`. -/
def oddPrimesBetween (y z : ℕ) : Finset ℕ :=
  (Finset.Icc y (z - 1)).filter (fun p => Nat.Prime p ∧ 3 ≤ p)

/-- Sorted descending list of odd primes in `[y, z)`. -/
def oddPrimesListBetween (y z : ℕ) : List ℕ :=
  (oddPrimesBetween y z).sort (· ≥ ·)

/-- Partial sieve product over odd primes in `[y, z)`. -/
noncomputable def sieveProdBetween (y z : ℕ) : ℝ :=
  sieveProdList (oddPrimesListBetween y z)

lemma mem_oddPrimesBetween {y z p : ℕ} :
    p ∈ oddPrimesBetween y z ↔ y ≤ p ∧ p < z ∧ Nat.Prime p ∧ 3 ≤ p := by
  unfold oddPrimesBetween
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hyp, hpz⟩, hpr, hp3⟩
    exact ⟨hyp, by omega, hpr, hp3⟩
  · rintro ⟨hyp, hpz, hpr, hp3⟩
    exact ⟨⟨hyp, by omega⟩, hpr, hp3⟩

lemma oddPrimesListBetween_nodup (y z : ℕ) : (oddPrimesListBetween y z).Nodup :=
  Finset.sort_nodup _ _

lemma oddPrimesListBetween_props {y z p : ℕ} (hp : p ∈ oddPrimesListBetween y z) :
    y ≤ p ∧ p < z ∧ Nat.Prime p ∧ 3 ≤ p :=
  mem_oddPrimesBetween.mp ((Finset.mem_sort (· ≥ ·)).mp hp)

lemma oddPrimesBetween_empty_of_le {y z : ℕ} (hzy : z ≤ y) :
    oddPrimesBetween y z = ∅ := by
  ext p
  rw [mem_oddPrimesBetween]
  simp only [Finset.notMem_empty, iff_false]
  omega

lemma oddPrimesListBetween_nil_of_le {y z : ℕ} (hzy : z ≤ y) :
    oddPrimesListBetween y z = [] := by
  unfold oddPrimesListBetween
  rw [oddPrimesBetween_empty_of_le hzy]
  simp

lemma sieveProdBetween_eq_finset_prod (y z : ℕ) :
    sieveProdBetween y z = ∏ p ∈ oddPrimesBetween y z, (1 - (rho p : ℝ) / (p : ℝ)) := by
  unfold sieveProdBetween sieveProdList oddPrimesListBetween
  have hnd : ((oddPrimesBetween y z).sort (· ≥ ·)).Nodup := Finset.sort_nodup _ _
  have htoFinset : ((oddPrimesBetween y z).sort (· ≥ ·)).toFinset = oddPrimesBetween y z := by
    ext p; simp
  rw [← List.prod_toFinset _ hnd, htoFinset]

lemma sieveProdBetween_pos (y z : ℕ) : 0 < sieveProdBetween y z := by
  unfold sieveProdBetween
  exact sieveProdList_pos (fun p hp => by
    have h := oddPrimesListBetween_props hp
    exact ⟨h.2.2.1, h.2.2.2⟩)

lemma sieveProdBetween_self (y : ℕ) : sieveProdBetween y y = 1 := by
  unfold sieveProdBetween
  rw [oddPrimesListBetween_nil_of_le le_rfl]
  rfl

lemma sieveProd_eq_mul_sieveProdBetween {y z : ℕ} (hy : 3 ≤ y) (hyz : y ≤ z) :
    sieveProd z = sieveProd y * sieveProdBetween y z := by
  rw [sieveProdBetween_eq_finset_prod]
  unfold sieveProd
  have hdisj : Disjoint (oddPrimesLt y) (oddPrimesBetween y z) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at hp1
    have h2 := mem_oddPrimesBetween.mp hp2
    omega
  have hunion : oddPrimesLt z = oddPrimesLt y ∪ oddPrimesBetween y z := by
    ext p
    simp only [oddPrimesLt, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
      mem_oddPrimesBetween]
    constructor
    · rintro ⟨⟨hp3, hpz⟩, hpr⟩
      by_cases hpy : p < y
      · exact Or.inl ⟨⟨hp3, by omega⟩, hpr⟩
      · exact Or.inr ⟨by omega, by omega, hpr, hp3⟩
    · rintro (⟨⟨hp3, hpy⟩, hpr⟩ | ⟨hyp, hpz, hpr, hp3⟩)
      · exact ⟨⟨hp3, by omega⟩, hpr⟩
      · exact ⟨⟨hp3, by omega⟩, hpr⟩
  rw [hunion, Finset.prod_union hdisj]

lemma sieveProdBetween_eq_div {y z : ℕ} (hy : 3 ≤ y) (hyz : y ≤ z) :
    sieveProdBetween y z = sieveProd z / sieveProd y := by
  rw [sieveProd_eq_mul_sieveProdBetween hy hyz, mul_div_cancel_left₀ _ (ne_of_gt (sieveProd_pos y))]

lemma sieveProdBetween_ratio {y₀ y z : ℕ} (hy₀ : 3 ≤ y₀) (hy₀y : y₀ ≤ y) (hyz : y ≤ z) :
    sieveProdBetween y₀ y / sieveProdBetween y₀ z = sieveProd y / sieveProd z := by
  rw [sieveProdBetween_eq_div hy₀ hy₀y, sieveProdBetween_eq_div hy₀ (hy₀y.trans hyz)]
  have hpos := ne_of_gt (sieveProd_pos y₀)
  field_simp

lemma sieveProdBetween_succ {y₀ n : ℕ} (hy₀ : 3 ≤ y₀) (hn : y₀ ≤ n) :
    sieveProdBetween y₀ n - sieveProdBetween y₀ (n + 1) =
      if Nat.Prime n then ((rho n : ℝ) / (n : ℝ)) * sieveProdBetween y₀ n else 0 := by
  rw [sieveProdBetween_eq_finset_prod, sieveProdBetween_eq_finset_prod]
  by_cases hpr : Nat.Prime n
  · rw [if_pos hpr]
    have hins : oddPrimesBetween y₀ (n + 1) = insert n (oddPrimesBetween y₀ n) := by
      ext p
      simp only [Finset.mem_insert, mem_oddPrimesBetween]
      constructor
      · rintro ⟨hyp, hpn, hppr, hp3⟩
        by_cases hpe : p = n
        · exact Or.inl hpe
        · exact Or.inr ⟨hyp, by omega, hppr, hp3⟩
      · rintro (rfl | ⟨hyp, hpn, hppr, hp3⟩)
        · exact ⟨hn, by omega, hpr, by omega⟩
        · exact ⟨hyp, by omega, hppr, hp3⟩
    have hnot : n ∉ oddPrimesBetween y₀ n := by
      rw [mem_oddPrimesBetween]; omega
    rw [hins, Finset.prod_insert hnot]
    ring
  · rw [if_neg hpr]
    have heq : oddPrimesBetween y₀ (n + 1) = oddPrimesBetween y₀ n := by
      ext p
      simp only [mem_oddPrimesBetween]
      constructor
      · rintro ⟨hyp, hpn, hppr, hp3⟩
        have hne : p ≠ n := by rintro rfl; exact hpr hppr
        exact ⟨hyp, by omega, hppr, hp3⟩
      · rintro ⟨hyp, hpn, hppr, hp3⟩
        exact ⟨hyp, by omega, hppr, hp3⟩
    rw [heq, sub_self]

lemma oddPrimesListBetween_succ_of_prime {y₀ m : ℕ} (hy₀ : 3 ≤ y₀) (hm : y₀ ≤ m) (hpr : Nat.Prime m) :
    oddPrimesListBetween y₀ (m + 1) = m :: oddPrimesListBetween y₀ m := by
  have hnd1 : (oddPrimesListBetween y₀ (m + 1)).Nodup := oddPrimesListBetween_nodup y₀ (m + 1)
  have hnd2 : (m :: oddPrimesListBetween y₀ m).Nodup := by
    rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, oddPrimesListBetween_nodup y₀ m⟩
    have := (oddPrimesListBetween_props hmem).2.1
    omega
  have hp1 : (oddPrimesListBetween y₀ (m + 1)).Pairwise (· ≥ ·) :=
    Finset.pairwise_sort (oddPrimesBetween y₀ (m + 1)) (· ≥ ·)
  have hp2 : (m :: oddPrimesListBetween y₀ m).Pairwise (· ≥ ·) := by
    rw [List.pairwise_cons]
    refine ⟨fun q hq => ?_, Finset.pairwise_sort (oddPrimesBetween y₀ m) (· ≥ ·)⟩
    have := (oddPrimesListBetween_props hq).2.1
    omega
  have hset : (oddPrimesListBetween y₀ (m + 1)).toFinset = (m :: oddPrimesListBetween y₀ m).toFinset := by
    ext q
    simp only [oddPrimesListBetween, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset,
      Finset.mem_sort, mem_oddPrimesBetween]
    constructor
    · rintro ⟨hyq, hqm, hqpr, hq3⟩
      by_cases hqe : q = m
      · exact Or.inl hqe
      · exact Or.inr ⟨hyq, by omega, hqpr, hq3⟩
    · rintro (rfl | ⟨hyq, hqm, hqpr, hq3⟩)
      · exact ⟨hm, by omega, hpr, by omega⟩
      · exact ⟨hyq, by omega, hqpr, hq3⟩
  have hstrict : ∀ (l₁ l₂ : List ℕ), l₁.Nodup → l₂.Nodup →
      l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) → l₁.toFinset = l₂.toFinset → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ _ _ heq'
      cases l₂ with
      | nil => rfl
      | cons x xs =>
        have hx : x ∈ (x :: xs).toFinset := List.mem_toFinset.mpr List.mem_cons_self
        rw [← heq'] at hx; simp at hx
    | cons x xs ih =>
      intro l₂ hnd1' hnd2' hp1' hp2' heq'
      cases l₂ with
      | nil =>
        have hx : x ∈ (x :: xs).toFinset := List.mem_toFinset.mpr List.mem_cons_self
        rw [heq'] at hx; simp at hx
      | cons y ys =>
        have hx_in : x ∈ y :: ys := List.mem_toFinset.mp (heq' ▸ List.mem_toFinset.mpr List.mem_cons_self)
        have hy_in : y ∈ x :: xs := List.mem_toFinset.mp (heq'.symm ▸ List.mem_toFinset.mpr List.mem_cons_self)
        have hxy : y ≥ x := by
          rcases List.mem_cons.mp hx_in with rfl | hx_ys
          · exact le_rfl
          · exact (List.pairwise_cons.mp hp2').1 x hx_ys
        have hyx : x ≥ y := by
          rcases List.mem_cons.mp hy_in with rfl | hy_xs
          · exact le_rfl
          · exact (List.pairwise_cons.mp hp1').1 y hy_xs
        have hxy_eq : x = y := le_antisymm hxy hyx
        subst hxy_eq
        congr 1
        have hnd_x := List.nodup_cons.mp hnd1'
        have hnd_y := List.nodup_cons.mp hnd2'
        have hset_eq : xs.toFinset = ys.toFinset := by
          ext z'
          simp only [List.mem_toFinset]
          have hz_iff : z' ∈ x :: xs ↔ z' ∈ x :: ys := by
            rw [← List.mem_toFinset, ← List.mem_toFinset, heq']
          by_cases hzx : z' = x
          · subst hzx; exact ⟨fun h => absurd h hnd_x.1, fun h => absurd h hnd_y.1⟩
          · simp only [List.mem_cons, hzx, false_or] at hz_iff
            exact hz_iff
        exact ih ys hnd_x.2 hnd_y.2 (List.pairwise_cons.mp hp1').2 (List.pairwise_cons.mp hp2').2 hset_eq
  exact hstrict _ _ hnd1 hnd2 hp1 hp2 hset

lemma oddPrimesListBetween_succ_of_not_prime {y₀ m : ℕ} (h : ¬ (y₀ ≤ m ∧ Nat.Prime m ∧ 3 ≤ m)) :
    oddPrimesListBetween y₀ (m + 1) = oddPrimesListBetween y₀ m := by
  unfold oddPrimesListBetween
  congr 1
  ext p
  simp only [mem_oddPrimesBetween]
  constructor
  · rintro ⟨hyp, hpm, hpr, hp3⟩
    have hne : p ≠ m := by rintro rfl; exact h ⟨hyp, hpr, hp3⟩
    exact ⟨hyp, by omega, hpr, hp3⟩
  · rintro ⟨hyp, hpm, hpr, hp3⟩
    exact ⟨hyp, by omega, hpr, hp3⟩

/-- Exact sum identity for `rosserErrPlus D (oddPrimesListBetween y₀ z)` when `z <= D + 1`. -/
theorem rosserErrPlus_between_eq_sum {y₀ D z : ℕ} (hy₀ : 3 ≤ y₀) (hzD : z ≤ D + 1) :
    rosserErrPlus D (oddPrimesListBetween y₀ z) =
      ∑ p ∈ oddPrimesBetween y₀ z,
        ((rho p : ℝ) / (p : ℝ)) * rosserErrMinus (D / p) (oddPrimesListBetween y₀ p) := by
  induction z with
  | zero =>
    rw [oddPrimesListBetween_nil_of_le (by omega), rosserErrPlus_nil,
      oddPrimesBetween_empty_of_le (by omega), Finset.sum_empty]
  | succ m ih =>
    by_cases hm : y₀ ≤ m ∧ Nat.Prime m ∧ 3 ≤ m
    · rw [oddPrimesListBetween_succ_of_prime hy₀ hm.1 hm.2.1]
      have hnd : (m :: oddPrimesListBetween y₀ m).Nodup := by
        rw [← oddPrimesListBetween_succ_of_prime hy₀ hm.1 hm.2.1]
        exact oddPrimesListBetween_nodup y₀ (m + 1)
      have hpr : ∀ q ∈ m :: oddPrimesListBetween y₀ m, Nat.Prime q := by
        intro q hq
        rw [← oddPrimesListBetween_succ_of_prime hy₀ hm.1 hm.2.1] at hq
        exact (oddPrimesListBetween_props hq).2.2.1
      rw [rosserErrPlus_cons hnd hpr, if_pos (by omega : m ≤ D), ih (by omega)]
      have hins : oddPrimesBetween y₀ (m + 1) = insert m (oddPrimesBetween y₀ m) := by
        ext q
        simp only [Finset.mem_insert, mem_oddPrimesBetween]
        constructor
        · rintro ⟨hyq, hqm, hqpr, hq3⟩
          by_cases hqe : q = m
          · exact Or.inl hqe
          · exact Or.inr ⟨hyq, by omega, hqpr, hq3⟩
        · rintro (rfl | ⟨hyq, hqm, hqpr, hq3⟩)
          · exact ⟨hm.1, by omega, hm.2.1, hm.2.2⟩
          · exact ⟨hyq, by omega, hqpr, hq3⟩
      have hnot : m ∉ oddPrimesBetween y₀ m := by rw [mem_oddPrimesBetween]; omega
      rw [hins, Finset.sum_insert hnot]; ring
    · rw [oddPrimesListBetween_succ_of_not_prime hm, ih (by omega)]
      have heq : oddPrimesBetween y₀ (m + 1) = oddPrimesBetween y₀ m := by
        ext q
        simp only [mem_oddPrimesBetween]
        constructor
        · rintro ⟨hyq, hqm, hqpr, hq3⟩
          have hne : q ≠ m := by rintro rfl; exact hm ⟨hyq, hqpr, hq3⟩
          exact ⟨hyq, by omega, hqpr, hq3⟩
        · rintro ⟨hyq, hqm, hqpr, hq3⟩
          exact ⟨hyq, by omega, hqpr, hq3⟩
      rw [heq]

/-- Exact sum identity for `rosserErrMinus D (oddPrimesListBetween y₀ z)` when `1 <= D`
and all `p in oddPrimesBetween y₀ z` satisfy `p^2 < D`. -/
theorem rosserErrMinus_between_eq_sum {y₀ D z : ℕ} (hy₀ : 3 ≤ y₀) (hD : 1 ≤ D)
    (hsq : ∀ p ∈ oddPrimesBetween y₀ z, p ^ 2 < D) :
    rosserErrMinus D (oddPrimesListBetween y₀ z) =
      ∑ p ∈ oddPrimesBetween y₀ z,
        ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesListBetween y₀ p) := by
  induction z with
  | zero =>
    rw [oddPrimesListBetween_nil_of_le (by omega), rosserErrMinus_nil, if_pos hD,
      oddPrimesBetween_empty_of_le (by omega), Finset.sum_empty]
  | succ m ih =>
    by_cases hm : y₀ ≤ m ∧ Nat.Prime m ∧ 3 ≤ m
    · rw [oddPrimesListBetween_succ_of_prime hy₀ hm.1 hm.2.1]
      have hnd : (m :: oddPrimesListBetween y₀ m).Nodup := by
        rw [← oddPrimesListBetween_succ_of_prime hy₀ hm.1 hm.2.1]
        exact oddPrimesListBetween_nodup y₀ (m + 1)
      have hpr : ∀ q ∈ m :: oddPrimesListBetween y₀ m, Nat.Prime q := by
        intro q hq
        rw [← oddPrimesListBetween_succ_of_prime hy₀ hm.1 hm.2.1] at hq
        exact (oddPrimesListBetween_props hq).2.2.1
      have hm_mem : m ∈ oddPrimesBetween y₀ (m + 1) :=
        mem_oddPrimesBetween.mpr ⟨hm.1, by omega, hm.2.1, hm.2.2⟩
      have hm_sq : m ^ 2 < D := hsq m hm_mem
      have hsq_m : ∀ p ∈ oddPrimesBetween y₀ m, p ^ 2 < D := by
        intro p hp
        apply hsq p
        have h := mem_oddPrimesBetween.mp hp
        exact mem_oddPrimesBetween.mpr ⟨h.1, by omega, h.2.2.1, h.2.2.2⟩
      rw [rosserErrMinus_cons hnd hpr, if_pos hm_sq, ih hsq_m]
      have hins : oddPrimesBetween y₀ (m + 1) = insert m (oddPrimesBetween y₀ m) := by
        ext q
        simp only [Finset.mem_insert, mem_oddPrimesBetween]
        constructor
        · rintro ⟨hyq, hqm, hqpr, hq3⟩
          by_cases hqe : q = m
          · exact Or.inl hqe
          · exact Or.inr ⟨hyq, by omega, hqpr, hq3⟩
        · rintro (rfl | ⟨hyq, hqm, hqpr, hq3⟩)
          · exact ⟨hm.1, by omega, hm.2.1, hm.2.2⟩
          · exact ⟨hyq, by omega, hqpr, hq3⟩
      have hnot : m ∉ oddPrimesBetween y₀ m := by rw [mem_oddPrimesBetween]; omega
      rw [hins, Finset.sum_insert hnot]; ring
    · rw [oddPrimesListBetween_succ_of_not_prime hm]
      have heq : oddPrimesBetween y₀ (m + 1) = oddPrimesBetween y₀ m := by
        ext q
        simp only [mem_oddPrimesBetween]
        constructor
        · rintro ⟨hyq, hqm, hqpr, hq3⟩
          have hne : q ≠ m := by rintro rfl; exact hm ⟨hyq, hqpr, hq3⟩
          exact ⟨hyq, by omega, hqpr, hq3⟩
        · rintro ⟨hyq, hqm, hqpr, hq3⟩
          exact ⟨hyq, by omega, hqpr, hq3⟩
      rw [heq]
      exact ih (fun p hp => hsq p (heq ▸ hp))

/-- If there exists `p in oddPrimesBetween y₀ z` with `D <= p^2`, then
`rosserErrMinus D (oddPrimesListBetween y₀ z) = sieveProdBetween y₀ z`. -/
theorem rosserErrMinus_between_eq_sieveProd {y₀ D z : ℕ}
    (hex : ∃ p ∈ oddPrimesBetween y₀ z, D ≤ p ^ 2) :
    rosserErrMinus D (oddPrimesListBetween y₀ z) = sieveProdBetween y₀ z := by
  rcases hex with ⟨p₀, hp₀, hDp₀⟩
  have hne : oddPrimesListBetween y₀ z ≠ [] := by
    intro h
    have hm : p₀ ∈ oddPrimesListBetween y₀ z := (Finset.mem_sort (· ≥ ·)).mpr hp₀
    rw [h] at hm; simp at hm
  cases hlist : oddPrimesListBetween y₀ z with
  | nil => exact absurd hlist hne
  | cons p rest =>
    have hnd : (p :: rest).Nodup := hlist ▸ oddPrimesListBetween_nodup y₀ z
    have hpr : ∀ q ∈ p :: rest, Nat.Prime q := fun q hq =>
      (oddPrimesListBetween_props (hlist.symm ▸ hq)).2.2.1
    have hp_ge : p ≥ p₀ := by
      have hp0_mem : p₀ ∈ p :: rest := hlist ▸ (Finset.mem_sort (· ≥ ·)).mpr hp₀
      rcases List.mem_cons.mp hp0_mem with rfl | hrest
      · exact le_rfl
      · have hpw : (p :: rest).Pairwise (· ≥ ·) :=
          hlist ▸ Finset.pairwise_sort (oddPrimesBetween y₀ z) (· ≥ ·)
        exact (List.pairwise_cons.mp hpw).1 p₀ hrest
    have hDp : D ≤ p ^ 2 := hDp₀.trans (Nat.pow_le_pow_left hp_ge 2)
    rw [rosserErrMinus_cons hnd hpr, if_neg (by omega : ¬ p ^ 2 < D), ← hlist]
    rfl

end OddPrimesBetween

section TwoStageRosserSieve

/-- Exact inclusion-exclusion expansion of `indCoprimeList ps n` as a sum over all subsets
of `ps.toFinset`. -/
lemma indCoprimeList_eq_powerset_sum (ps : List ℕ) (hnd : ps.Nodup)
    (hpr : ∀ q ∈ ps, Nat.Prime q) (n : ℕ) :
    indCoprimeList ps n =
      ∑ S ∈ ps.toFinset.powerset,
        if (∏ p ∈ S, p) ∣ n then (-1 : ℝ) ^ S.card else 0 := by
  induction ps with
  | nil =>
    simp [indCoprimeList]
  | cons p rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hpr_p : Nat.Prime p := hpr p List.mem_cons_self
    have hpr_rest : ∀ q ∈ rest, Nat.Prime q := fun q hq => hpr q (List.mem_cons_of_mem p hq)
    have hp_not : p ∉ rest.toFinset := by
      rw [List.mem_toFinset]; exact hnd'.1
    have hpow : (p :: rest).toFinset.powerset =
        rest.toFinset.powerset ∪ rest.toFinset.powerset.image (insert p) := by
      rw [List.toFinset_cons, Finset.powerset_insert]
    have hdisj : Disjoint rest.toFinset.powerset (rest.toFinset.powerset.image (insert p)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact hp_not (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self p T))
    rw [hpow, Finset.sum_union hdisj]
    have hinj : Set.InjOn (insert p) (rest.toFinset.powerset : Set (Finset ℕ)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have hp1 : p ∉ S₁ := fun h => hp_not (Finset.mem_powerset.mp hS₁ h)
      have hp2 : p ∉ S₂ := fun h => hp_not (Finset.mem_powerset.mp hS₂ h)
      ext x
      by_cases hxp : x = p
      · subst hxp; exact ⟨fun h => absurd h hp1, fun h => absurd h hp2⟩
      · have hmem : x ∈ insert p S₁ ↔ x ∈ insert p S₂ := by rw [heq]
        simp only [Finset.mem_insert, hxp, false_or] at hmem
        exact hmem
    rw [Finset.sum_image hinj]
    have himg : ∑ S ∈ rest.toFinset.powerset,
        (if (∏ q ∈ insert p S, q) ∣ n then (-1 : ℝ) ^ (insert p S).card else 0) =
        -(if p ∣ n then indCoprimeList rest n else 0) := by
      have hterm : ∀ S ∈ rest.toFinset.powerset,
          (if (∏ q ∈ insert p S, q) ∣ n then (-1 : ℝ) ^ (insert p S).card else 0) =
          -(if p ∣ n then (if (∏ q ∈ S, q) ∣ n then (-1 : ℝ) ^ S.card else 0) else 0) := by
        intro S hS
        have hpS : p ∉ S := fun h => hp_not (Finset.mem_powerset.mp hS h)
        rw [Finset.prod_insert hpS, Finset.card_insert_of_notMem hpS, pow_succ]
        have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
          apply Nat.Coprime.prod_right
          intro q hq
          have hq_rest : q ∈ rest := List.mem_toFinset.mp (Finset.mem_powerset.mp hS hq)
          have hq_pr : Nat.Prime q := hpr_rest q hq_rest
          have hne : p ≠ q := fun h => hpS (h ▸ hq)
          exact (Nat.coprime_primes hpr_p hq_pr).mpr hne
        have hdvd_iff : (p * ∏ q ∈ S, q) ∣ n ↔ p ∣ n ∧ (∏ q ∈ S, q) ∣ n :=
          ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
           fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
        simp only [hdvd_iff]
        by_cases hpn : p ∣ n
        · by_cases hSn : (∏ q ∈ S, q) ∣ n <;> simp [hpn, hSn]
        · simp [hpn]
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
      congr 1
      by_cases hpn : p ∣ n
      · simp only [if_pos hpn]; exact (ih hnd'.2 hpr_rest).symm
      · simp [hpn]
    rw [← ih hnd'.2 hpr_rest, himg]
    unfold indCoprimeList
    by_cases hpn : p ∣ n
    · rw [if_pos hpn]
      have hnot : ¬ ∀ q ∈ p :: rest, ¬ q ∣ n := fun h => h p List.mem_cons_self hpn
      rw [if_neg hnot]; ring
    · rw [if_neg hpn, neg_zero, add_zero]
      by_cases hrest : ∀ q ∈ rest, ¬ q ∣ n
      · have hall : ∀ q ∈ p :: rest, ¬ q ∣ n := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hqr
          · exact hpn
          · exact hrest q hqr
        rw [if_pos hall, if_pos hrest]
      · have hnot : ¬ ∀ q ∈ p :: rest, ¬ q ∣ n := fun h =>
          hrest (fun q hq => h q (List.mem_cons_of_mem p hq))
        rw [if_neg hnot, if_neg hrest]

/-- Exact sum over powerset of `oddPrimesLt y₀` equals `sieveProd y₀`. -/
lemma powerset_sum_rho_eq_sieveProd (y₀ : ℕ) :
    ∑ S ∈ (oddPrimesLt y₀).powerset,
      (-1 : ℝ) ^ S.card * ((rho (∏ p ∈ S, p) : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) =
    sieveProd y₀ := by
  unfold sieveProd
  have hgen : ∀ (F : Finset ℕ), (∀ p ∈ F, Nat.Prime p ∧ 3 ≤ p) →
      ∑ S ∈ F.powerset,
        (-1 : ℝ) ^ S.card * ((rho (∏ p ∈ S, p) : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) =
      ∏ p ∈ F, (1 - (rho p : ℝ) / (p : ℝ)) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _; simp [rho_one]
    | @insert p s hp ih =>
      intro hpr
      have hp_pr := (hpr p (Finset.mem_insert_self p s)).1
      have hs_pr : ∀ q ∈ s, Nat.Prime q ∧ 3 ≤ q := fun q hq => hpr q (Finset.mem_insert_of_mem hq)
      rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert hp]
      · have hinj : Set.InjOn (insert p) (s.powerset : Set (Finset ℕ)) := by
          intro S₁ hS₁ S₂ hS₂ heq
          have hp1 : p ∉ S₁ := fun h => hp (Finset.mem_powerset.mp hS₁ h)
          have hp2 : p ∉ S₂ := fun h => hp (Finset.mem_powerset.mp hS₂ h)
          ext x
          by_cases hxp : x = p
          · subst hxp; exact ⟨fun h => absurd h hp1, fun h => absurd h hp2⟩
          · have hmem : x ∈ insert p S₁ ↔ x ∈ insert p S₂ := by rw [heq]
            simp only [Finset.mem_insert, hxp, false_or] at hmem
            exact hmem
        rw [Finset.sum_image hinj]
        have himg : ∑ S ∈ s.powerset,
            (-1 : ℝ) ^ (insert p S).card *
              ((rho (∏ q ∈ insert p S, q) : ℝ) / ((∏ q ∈ insert p S, q : ℕ) : ℝ)) =
            -((rho p : ℝ) / (p : ℝ)) *
              ∑ S ∈ s.powerset,
                (-1 : ℝ) ^ S.card * ((rho (∏ q ∈ S, q) : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro S hS
          have hpS : p ∉ S := fun h => hp (Finset.mem_powerset.mp hS h)
          have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
            apply Nat.Coprime.prod_right
            intro q hq
            have hq_pr := (hs_pr q (Finset.mem_powerset.mp hS hq)).1
            have hne : p ≠ q := fun h => hpS (h ▸ hq)
            exact (Nat.coprime_primes hp_pr hq_pr).mpr hne
          rw [Finset.prod_insert hpS, Finset.card_insert_of_notMem hpS,
            rho_mul_of_coprime hcop, Nat.cast_mul, Nat.cast_mul, pow_succ]
          ring
        rw [himg, ih hs_pr]; ring
      · rw [Finset.disjoint_left]
        intro S hS1 hS2
        rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
        exact hp (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self p T))
  exact hgen (oddPrimesLt y₀) (fun p hp => by
    simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at hp
    exact ⟨hp.2, hp.1.1⟩)

/-- Product of distinct primes uniquely determines the finite set of primes. -/
lemma finset_primes_inj_on_prod {S₁ S₂ : Finset ℕ}
    (h1 : ∀ p ∈ S₁, Nat.Prime p) (h2 : ∀ p ∈ S₂, Nat.Prime p)
    (heq : ∏ p ∈ S₁, p = ∏ p ∈ S₂, p) : S₁ = S₂ := by
  have hdvd_mem : ∀ (p : ℕ) (S : Finset ℕ), Nat.Prime p → (∀ q ∈ S, Nat.Prime q) →
      p ∣ (∏ q ∈ S, q) → p ∈ S := by
    intro p S hpr
    induction S using Finset.induction_on with
    | empty =>
      intro _ hdvd
      simp only [Finset.prod_empty] at hdvd
      exact absurd hdvd hpr.not_dvd_one
    | @insert x t hx ih =>
      intro hS hdvd
      rw [Finset.prod_insert hx] at hdvd
      rcases hpr.dvd_mul.mp hdvd with hpx | hpt
      · have hxeq : p = x := (Nat.prime_dvd_prime_iff_eq hpr (hS x (Finset.mem_insert_self x t))).mp hpx
        exact hxeq ▸ Finset.mem_insert_self x t
      · exact Finset.mem_insert_of_mem (ih (fun q hq => hS q (Finset.mem_insert_of_mem hq)) hpt)
  ext p
  constructor
  · intro hp
    exact hdvd_mem p S₂ (h1 p hp) h2 (heq ▸ Finset.dvd_prod_of_mem _ hp)
  · intro hp
    exact hdvd_mem p S₁ (h2 p hp) h1 (heq.symm ▸ Finset.dvd_prod_of_mem _ hp)

/-- Two-stage Rosser-Iwaniec linear sieve upper and lower bounds on `∑ n ∈ siftSet X z, f n`.
Sieves primes `< y₀` by exact inclusion-exclusion and primes in `[y₀, z)` by Rosser-Iwaniec
weights of level `D / P₀` where `P₀ = (oddPrimesList y₀).prod`. -/
theorem two_stage_rosser_sift_sum_bounds {X y₀ z D : ℕ}
    (hy₀ : 3 ≤ y₀) (hz : y₀ ≤ z) (hDP₀ : (oddPrimesList y₀).prod ≤ D)
    (f : ℕ → ℝ) (hf_nn : ∀ n, 0 ≤ f n) (hf_even : ∀ n, 2 ∣ n → f n = 0)
    (M_X : ℝ) :
    M_X * sieveProd y₀ * rosserSum false (D / (oddPrimesList y₀).prod) (oddPrimesListBetween y₀ z) -
      (∑ d ∈ oddSqfModuli D,
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f n) -
          ((rho d : ℝ) / (d : ℝ)) * M_X|) ≤
      (∑ n ∈ siftSet X z, f n) ∧
    (∑ n ∈ siftSet X z, f n) ≤
      M_X * sieveProd y₀ * rosserSum true (D / (oddPrimesList y₀).prod) (oddPrimesListBetween y₀ z) +
      (∑ d ∈ oddSqfModuli D,
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f n) -
          ((rho d : ℝ) / (d : ℝ)) * M_X|) := by
  set ps_lo := oddPrimesList y₀
  set ps_hi := oddPrimesListBetween y₀ z
  set P₀ := ps_lo.prod
  set D' := D / P₀
  have hP₀_pos : 0 < P₀ := by
    have hpos : ∀ l : List ℕ, (∀ q ∈ l, 0 < q) → 0 < l.prod := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro h
        rw [List.prod_cons]
        exact Nat.mul_pos (h a List.mem_cons_self) (ih (fun q hq => h q (List.mem_cons_of_mem a hq)))
    exact hpos ps_lo (fun q hq => (oddPrimesList_props hq).1.pos)
  have hD'_pos : 1 ≤ D' := Nat.div_pos hDP₀ hP₀_pos
  have hnd_lo : ps_lo.Nodup := oddPrimesList_nodup y₀
  have hnd_hi : ps_hi.Nodup := oddPrimesListBetween_nodup y₀ z
  have hpr_lo : ∀ q ∈ ps_lo, Nat.Prime q := fun q hq => (oddPrimesList_props hq).1
  have hpr_hi : ∀ q ∈ ps_hi, Nat.Prime q := fun q hq => (oddPrimesListBetween_props hq).2.2.1
  have htoF_lo : ps_lo.toFinset = oddPrimesLt y₀ := by
    ext q; simp [ps_lo, oddPrimesList]
  have htoF_hi : ps_hi.toFinset = oddPrimesBetween y₀ z := by
    ext q; simp [ps_hi, oddPrimesListBetween]
  -- Rewrite sift sum via product of indicators
  have hsift_eq : ∑ n ∈ siftSet X z, f n =
      ∑ n ∈ Finset.Icc 2 X, f n * (indCoprimeList ps_hi n * indCoprimeList ps_lo n) := by
    have hmem_sift : ∀ n, n ∈ siftSet X z ↔
        n ∈ Finset.Icc 2 X ∧ ∀ q : ℕ, Nat.Prime q → q < z → ¬ q ∣ n := by
      intro n; unfold siftSet; simp only [Finset.mem_filter]
    have hsub : siftSet X z ⊆ Finset.Icc 2 X := fun n hn => (hmem_sift n).mp hn |>.1
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro n hn
      have hn' := (hmem_sift n).mp hn
      have hcop_hi : ∀ q ∈ ps_hi, ¬ q ∣ n := fun q hq =>
        hn'.2 q (oddPrimesListBetween_props hq).2.2.1 (oddPrimesListBetween_props hq).2.1
      have hcop_lo : ∀ q ∈ ps_lo, ¬ q ∣ n := fun q hq =>
        hn'.2 q (oddPrimesList_props hq).1 (by have := (oddPrimesList_props hq).2.2; omega)
      unfold indCoprimeList
      rw [if_pos hcop_hi, if_pos hcop_lo, mul_one, mul_one]
    · intro n hn hnot
      by_cases h2n : 2 ∣ n
      · rw [hf_even n h2n, zero_mul]
      · have hnot_both : ¬ ((∀ q ∈ ps_hi, ¬ q ∣ n) ∧ (∀ q ∈ ps_lo, ¬ q ∣ n)) := by
          rintro ⟨hhi, hlo⟩
          apply hnot
          rw [hmem_sift]
          refine ⟨hn, fun q hq hqz hqn => ?_⟩
          by_cases hq2 : q = 2
          · subst hq2; exact h2n hqn
          · have hq3 : 3 ≤ q := by have := hq.two_le; omega
            by_cases hqy : q < y₀
            · have hq_mem : q ∈ ps_lo := by
                rw [← List.mem_toFinset, htoF_lo]
                simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc]
                exact ⟨⟨hq3, by omega⟩, hq⟩
              exact hlo q hq_mem hqn
            · have hq_mem : q ∈ ps_hi := by
                rw [← List.mem_toFinset, htoF_hi, mem_oddPrimesBetween]
                exact ⟨by omega, hqz, hq, hq3⟩
              exact hhi q hq_mem hqn
        unfold indCoprimeList
        by_cases hhi : ∀ q ∈ ps_hi, ¬ q ∣ n
        · have hlo : ¬ ∀ q ∈ ps_lo, ¬ q ∣ n := fun h => hnot_both ⟨hhi, h⟩
          rw [if_pos hhi, if_neg hlo, mul_zero, mul_zero]
        · rw [if_neg hhi, zero_mul, mul_zero]
  -- For any b : Bool, build the combined Finset of Rosser subsets T from ps_hi and S from ps_lo
  have hmain_and_err : ∀ (b : Bool),
      |(∑ n ∈ Finset.Icc 2 X,
          f n * (evalRosserList (rosserList b D' ps_hi) n * indCoprimeList ps_lo n)) -
        M_X * sieveProd y₀ * rosserSum b D' ps_hi| ≤
      ∑ d ∈ oddSqfModuli D,
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f n) -
          ((rho d : ℝ) / (d : ℝ)) * M_X| := by
    intro b
    set F_hi : Finset (Finset ℕ) := ((rosserList b D' ps_hi).map List.toFinset).toFinset
    set F_lo : Finset (Finset ℕ) := (oddPrimesLt y₀).powerset
    -- Show rosserList b D' ps_hi maps injectively to F_hi
    have hnd_L : (rosserList b D' ps_hi).Nodup := rosserList_nodup ps_hi b D' hnd_hi
    have hsub_L : ∀ T ∈ rosserList b D' ps_hi, T.Sublist ps_hi :=
      fun T hT => rosserList_sublist ps_hi b D' T hT
    have hmap_nd : ((rosserList b D' ps_hi).map List.toFinset).Nodup := by
      rw [List.nodup_map_iff_inj_on hnd_L]
      intro T₁ hT₁ T₂ hT₂ heq
      have h1 := hsub_L T₁ hT₁
      have h2 := hsub_L T₂ hT₂
      have hsort : ps_hi.Pairwise (· ≥ ·) := Finset.pairwise_sort (oddPrimesBetween y₀ z) (· ≥ ·)
      have hstrict : ∀ (l₁ l₂ : List ℕ), l₁.Nodup → l₂.Nodup →
          l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) → l₁.toFinset = l₂.toFinset → l₁ = l₂ := by
        intro l₁
        induction l₁ with
        | nil =>
          intro l₂ _ _ _ _ heq'
          cases l₂ with
          | nil => rfl
          | cons x xs =>
            have hx : x ∈ (x :: xs).toFinset := List.mem_toFinset.mpr List.mem_cons_self
            rw [← heq'] at hx; simp at hx
        | cons x xs ih =>
          intro l₂ hnd1' hnd2' hp1' hp2' heq'
          cases l₂ with
          | nil =>
            have hx : x ∈ (x :: xs).toFinset := List.mem_toFinset.mpr List.mem_cons_self
            rw [heq'] at hx; simp at hx
          | cons y ys =>
            have hx_in : x ∈ y :: ys := List.mem_toFinset.mp (heq' ▸ List.mem_toFinset.mpr List.mem_cons_self)
            have hy_in : y ∈ x :: xs := List.mem_toFinset.mp (heq'.symm ▸ List.mem_toFinset.mpr List.mem_cons_self)
            have hxy : y ≥ x := by
              rcases List.mem_cons.mp hx_in with rfl | hx_ys
              · exact le_rfl
              · exact (List.pairwise_cons.mp hp2').1 x hx_ys
            have hyx : x ≥ y := by
              rcases List.mem_cons.mp hy_in with rfl | hy_xs
              · exact le_rfl
              · exact (List.pairwise_cons.mp hp1').1 y hy_xs
            have hxy_eq : x = y := le_antisymm hxy hyx
            subst hxy_eq
            congr 1
            have hnd_x := List.nodup_cons.mp hnd1'
            have hnd_y := List.nodup_cons.mp hnd2'
            have hset_eq : xs.toFinset = ys.toFinset := by
              ext z'
              simp only [List.mem_toFinset]
              have hz_iff : z' ∈ x :: xs ↔ z' ∈ x :: ys := by
                rw [← List.mem_toFinset, ← List.mem_toFinset, heq']
              by_cases hzx : z' = x
              · subst hzx; exact ⟨fun h => absurd h hnd_x.1, fun h => absurd h hnd_y.1⟩
              · simp only [List.mem_cons, hzx, false_or] at hz_iff
                exact hz_iff
            exact ih ys hnd_x.2 hnd_y.2 (List.pairwise_cons.mp hp1').2 (List.pairwise_cons.mp hp2').2 hset_eq
      exact hstrict T₁ T₂ (hnd_hi.sublist h1) (hnd_hi.sublist h2) (hsort.sublist h1) (hsort.sublist h2) heq
    -- Express evalRosserList on ps_hi as Finset sum over F_hi
    have heval_hi : ∀ n, evalRosserList (rosserList b D' ps_hi) n =
        ∑ T ∈ F_hi, if (∏ p ∈ T, p) ∣ n then (-1 : ℝ) ^ T.card else 0 := by
      intro n
      symm
      unfold evalRosserList F_hi
      rw [List.sum_toFinset _ hmap_nd, List.map_map]
      congr 1
      apply List.map_congr_left
      intro T hT
      have hndT : T.Nodup := hnd_hi.sublist (hsub_L T hT)
      have hcard : T.toFinset.card = T.length := List.toFinset_card_of_nodup hndT
      have hprod : ∏ p ∈ T.toFinset, p = T.prod := by
        simpa using List.prod_toFinset (fun p => p) hndT
      simp only [Function.comp_apply, hcard, hprod]
      split_ifs <;> rfl
    -- Express rosserSum b D' ps_hi as Finset sum over F_hi
    have hsum_hi : rosserSum b D' ps_hi =
        ∑ T ∈ F_hi, (-1 : ℝ) ^ T.card * ((rho (∏ p ∈ T, p) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) := by
      symm
      unfold rosserSum F_hi
      rw [List.sum_toFinset _ hmap_nd, List.map_map]
      congr 1
      apply List.map_congr_left
      intro T hT
      have hndT : T.Nodup := hnd_hi.sublist (hsub_L T hT)
      have hcard : T.toFinset.card = T.length := List.toFinset_card_of_nodup hndT
      have hprod : ∏ p ∈ T.toFinset, p = T.prod := by
        simpa using List.prod_toFinset (fun p => p) hndT
      simp only [Function.comp_apply, hcard, hprod]
    -- Properties of pairs (T, S) in F_hi ×ˢ F_lo
    have hpair_cop : ∀ T ∈ F_hi, ∀ S ∈ F_lo,
        Disjoint T S ∧ Nat.Coprime (∏ p ∈ T, p) (∏ q ∈ S, q) := by
      intro T hT S hS
      rcases List.mem_map.mp (List.mem_toFinset.mp hT) with ⟨L, hL, rfl⟩
      have hL_sub := hsub_L L hL
      have hdisj : Disjoint L.toFinset S := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := oddPrimesListBetween_props (hL_sub.subset (List.mem_toFinset.mp hp1))
        have h2 := Finset.mem_powerset.mp hS hp2
        simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at h2
        omega
      refine ⟨hdisj, ?_⟩
      apply Nat.Coprime.prod_left
      intro p hp
      apply Nat.Coprime.prod_right
      intro q hq
      have hp_pr := (oddPrimesListBetween_props (hL_sub.subset (List.mem_toFinset.mp hp))).2.2.1
      have hq_mem := Finset.mem_powerset.mp hS hq
      simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at hq_mem
      have hne : p ≠ q := fun h => Finset.disjoint_left.mp hdisj hp (h ▸ hq)
      exact (Nat.coprime_primes hp_pr hq_mem.2).mpr hne
    -- Swap sums for the weighted sifted sum
    have hswap :
        (∑ n ∈ Finset.Icc 2 X,
          f n * (evalRosserList (rosserList b D' ps_hi) n * indCoprimeList ps_lo n)) =
        ∑ p ∈ F_hi ×ˢ F_lo,
          (-1 : ℝ) ^ (p.1.card + p.2.card) *
            ∑ n ∈ (Finset.Icc 2 X).filter (fun n => ((∏ q ∈ p.1, q) * (∏ q ∈ p.2, q)) ∣ n), f n := by
      trans ∑ n ∈ Finset.Icc 2 X, ∑ p ∈ F_hi ×ˢ F_lo,
          if ((∏ q ∈ p.1, q) * (∏ q ∈ p.2, q)) ∣ n then
            (-1 : ℝ) ^ (p.1.card + p.2.card) * f n
          else 0
      · apply Finset.sum_congr rfl
        intro n _
        rw [heval_hi n, indCoprimeList_eq_powerset_sum ps_lo hnd_lo hpr_lo n, htoF_lo,
          Finset.sum_mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        apply Finset.sum_congr rfl
        intro p hp
        rcases Finset.mem_product.mp hp with ⟨hT, hS⟩
        have hcop := (hpair_cop p.1 hT p.2 hS).2
        have hdvd_iff : ((∏ q ∈ p.1, q) * (∏ q ∈ p.2, q)) ∣ n ↔
            (∏ q ∈ p.1, q) ∣ n ∧ (∏ q ∈ p.2, q) ∣ n :=
          ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
           fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
        simp only [hdvd_iff, pow_add]
        by_cases h1 : (∏ q ∈ p.1, q) ∣ n
        · by_cases h2 : (∏ q ∈ p.2, q) ∣ n <;> simp [h1, h2] <;> ring
        · simp [h1]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum, Finset.sum_filter]
    -- Express main term as sum over F_hi ×ˢ F_lo
    have hmain_eq :
        M_X * sieveProd y₀ * rosserSum b D' ps_hi =
        ∑ p ∈ F_hi ×ˢ F_lo,
          (-1 : ℝ) ^ (p.1.card + p.2.card) *
            (((rho ((∏ q ∈ p.1, q) * (∏ q ∈ p.2, q)) : ℝ) /
              (((∏ q ∈ p.1, q) * (∏ q ∈ p.2, q) : ℕ) : ℝ)) * M_X) := by
      rw [hsum_hi, ← powerset_sum_rho_eq_sieveProd y₀]
      have hprod_sum :
          (∑ T ∈ F_hi, (-1 : ℝ) ^ T.card * ((rho (∏ q ∈ T, q) : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ))) *
          (∑ S ∈ F_lo, (-1 : ℝ) ^ S.card * ((rho (∏ q ∈ S, q) : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ))) =
          ∑ p ∈ F_hi ×ˢ F_lo,
            (-1 : ℝ) ^ (p.1.card + p.2.card) *
              ((rho ((∏ q ∈ p.1, q) * (∏ q ∈ p.2, q)) : ℝ) /
                (((∏ q ∈ p.1, q) * (∏ q ∈ p.2, q) : ℕ) : ℝ)) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        apply Finset.sum_congr rfl
        intro p hp
        rcases Finset.mem_product.mp hp with ⟨hT, hS⟩
        have hcop := (hpair_cop p.1 hT p.2 hS).2
        rw [rho_mul_of_coprime hcop, Nat.cast_mul, Nat.cast_mul, pow_add]
        ring
      calc M_X * (∑ S ∈ F_lo, (-1 : ℝ) ^ S.card * ((rho (∏ q ∈ S, q) : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ))) *
            (∑ T ∈ F_hi, (-1 : ℝ) ^ T.card * ((rho (∏ q ∈ T, q) : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ)))
          = M_X * ((∑ T ∈ F_hi, (-1 : ℝ) ^ T.card * ((rho (∏ q ∈ T, q) : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ))) *
              (∑ S ∈ F_lo, (-1 : ℝ) ^ S.card * ((rho (∏ q ∈ S, q) : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ)))) := by ring
        _ = M_X * ∑ p ∈ F_hi ×ˢ F_lo,
              (-1 : ℝ) ^ (p.1.card + p.2.card) *
                ((rho ((∏ q ∈ p.1, q) * (∏ q ∈ p.2, q)) : ℝ) /
                  (((∏ q ∈ p.1, q) * (∏ q ∈ p.2, q) : ℕ) : ℝ)) := by rw [hprod_sum]
        _ = ∑ p ∈ F_hi ×ˢ F_lo,
              (-1 : ℝ) ^ (p.1.card + p.2.card) *
                (((rho ((∏ q ∈ p.1, q) * (∏ q ∈ p.2, q)) : ℝ) /
                  (((∏ q ∈ p.1, q) * (∏ q ∈ p.2, q) : ℕ) : ℝ)) * M_X) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro p _; ring
    -- Map (T, S) ↦ (∏ T) * (∏ S) injectively into oddSqfModuli D
    let prodMap : Finset ℕ × Finset ℕ → ℕ := fun p => (∏ q ∈ p.1, q) * (∏ q ∈ p.2, q)
    have hmap_mem : ∀ p ∈ F_hi ×ˢ F_lo, prodMap p ∈ oddSqfModuli D := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hT, hS⟩
      rcases List.mem_map.mp (List.mem_toFinset.mp hT) with ⟨L, hL, hLT⟩
      have hL_sub := hsub_L L hL
      have hL_nd : L.Nodup := hnd_hi.sublist hL_sub
      have hT_prod : ∏ q ∈ p.1, q = L.prod := by
        rw [← hLT]; simpa using List.prod_toFinset (fun q => q) hL_nd
      have hT_le : ∏ q ∈ p.1, q ≤ D' := hT_prod ▸ rosserList_prod_le ps_hi b D' hD'_pos L hL
      have hS_le : ∏ q ∈ p.2, q ≤ P₀ := by
        have hP₀_eq : P₀ = ∏ q ∈ oddPrimesLt y₀, q := by
          dsimp only [P₀]
          rw [← htoF_lo]; simpa using (List.prod_toFinset (fun q => q) hnd_lo).symm
        rw [hP₀_eq]
        exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.mem_powerset.mp hS)
          (fun q hq _ => by
            simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at hq; omega)
      have hprod_le : prodMap p ≤ D := by
        calc prodMap p = (∏ q ∈ p.1, q) * (∏ q ∈ p.2, q) := rfl
          _ ≤ D' * P₀ := Nat.mul_le_mul hT_le hS_le
          _ ≤ D := Nat.div_mul_le_self D P₀
      have hdisj := (hpair_cop p.1 hT p.2 hS).1
      have hunion_prod : prodMap p = ∏ q ∈ p.1 ∪ p.2, q := (Finset.prod_union hdisj).symm
      have hall_pr : ∀ q ∈ p.1 ∪ p.2, Nat.Prime q ∧ 3 ≤ q := by
        intro q hq
        rcases Finset.mem_union.mp hq with hq1 | hq2
        · rw [← hLT, List.mem_toFinset] at hq1
          have h := oddPrimesListBetween_props (hL_sub.subset hq1)
          exact ⟨h.2.2.1, h.2.2.2⟩
        · have h := Finset.mem_powerset.mp hS hq2
          simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at h
          exact ⟨h.2, h.1.1⟩
      have hprod_pos : 1 ≤ prodMap p := by
        rw [hunion_prod]
        exact Finset.one_le_prod' (fun q hq => (hall_pr q hq).1.one_le)
      have hodd : Odd (prodMap p) := by
        rw [hunion_prod]
        have hgen : ∀ (U : Finset ℕ), (∀ q ∈ U, Odd q) → Odd (∏ q ∈ U, q) := by
          intro U
          induction U using Finset.induction_on with
          | empty => intro _; simp
          | @insert x t hx ih =>
            intro h
            rw [Finset.prod_insert hx]
            exact (h x (Finset.mem_insert_self x t)).mul (ih (fun q hq => h q (Finset.mem_insert_of_mem hq)))
        exact hgen _ (fun q hq => (hall_pr q hq).1.odd_of_ne_two (by have := (hall_pr q hq).2; omega))
      have hsqf : Squarefree (prodMap p) := by
        rw [hunion_prod]
        have hgen : ∀ (U : Finset ℕ), (∀ q ∈ U, Nat.Prime q) → Squarefree (∏ q ∈ U, q) := by
          intro U
          induction U using Finset.induction_on with
          | empty => intro _; simp
          | @insert x t hx ih =>
            intro h
            rw [Finset.prod_insert hx]
            have hx_pr := h x (Finset.mem_insert_self x t)
            have hcop : Nat.Coprime x (∏ q ∈ t, q) := by
              apply Nat.Coprime.prod_right
              intro q hq
              exact (Nat.coprime_primes hx_pr (h q (Finset.mem_insert_of_mem hq))).mpr
                (fun heq => hx (heq ▸ hq))
            exact (Nat.squarefree_mul hcop).mpr ⟨hx_pr.squarefree, ih (fun q hq => h q (Finset.mem_insert_of_mem hq))⟩
        exact hgen _ (fun q hq => (hall_pr q hq).1)
      unfold oddSqfModuli
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hprod_pos, hprod_le⟩, hodd, hsqf⟩
    have hmap_inj : ∀ p₁ ∈ F_hi ×ˢ F_lo, ∀ p₂ ∈ F_hi ×ˢ F_lo,
        prodMap p₁ = prodMap p₂ → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨hT₁, hS₁⟩
      rcases Finset.mem_product.mp hp₂ with ⟨hT₂, hS₂⟩
      have hd1 := (hpair_cop p₁.1 hT₁ p₁.2 hS₁).1
      have hd2 := (hpair_cop p₂.1 hT₂ p₂.2 hS₂).1
      have hprod_eq : ∏ q ∈ p₁.1 ∪ p₁.2, q = ∏ q ∈ p₂.1 ∪ p₂.2, q := by
        rw [Finset.prod_union hd1, Finset.prod_union hd2]; exact heq
      have hpr1 : ∀ q ∈ p₁.1 ∪ p₁.2, Nat.Prime q := by
        intro q hq
        rcases Finset.mem_union.mp hq with hq1 | hq2
        · rcases List.mem_map.mp (List.mem_toFinset.mp hT₁) with ⟨L, hL, hLT⟩
          rw [← hLT, List.mem_toFinset] at hq1
          exact (oddPrimesListBetween_props ((hsub_L L hL).subset hq1)).2.2.1
        · have h := Finset.mem_powerset.mp hS₁ hq2
          simp only [oddPrimesLt, Finset.mem_filter] at h; exact h.2
      have hpr2 : ∀ q ∈ p₂.1 ∪ p₂.2, Nat.Prime q := by
        intro q hq
        rcases Finset.mem_union.mp hq with hq1 | hq2
        · rcases List.mem_map.mp (List.mem_toFinset.mp hT₂) with ⟨L, hL, hLT⟩
          rw [← hLT, List.mem_toFinset] at hq1
          exact (oddPrimesListBetween_props ((hsub_L L hL).subset hq1)).2.2.1
        · have h := Finset.mem_powerset.mp hS₂ hq2
          simp only [oddPrimesLt, Finset.mem_filter] at h; exact h.2
      have hunion_eq : p₁.1 ∪ p₁.2 = p₂.1 ∪ p₂.2 := finset_primes_inj_on_prod hpr1 hpr2 hprod_eq
      have hhi1 : ∀ q ∈ p₁.1, y₀ ≤ q := by
        intro q hq
        rcases List.mem_map.mp (List.mem_toFinset.mp hT₁) with ⟨L, hL, hLT⟩
        rw [← hLT, List.mem_toFinset] at hq
        exact (oddPrimesListBetween_props ((hsub_L L hL).subset hq)).1
      have hhi2 : ∀ q ∈ p₂.1, y₀ ≤ q := by
        intro q hq
        rcases List.mem_map.mp (List.mem_toFinset.mp hT₂) with ⟨L, hL, hLT⟩
        rw [← hLT, List.mem_toFinset] at hq
        exact (oddPrimesListBetween_props ((hsub_L L hL).subset hq)).1
      have hlo1 : ∀ q ∈ p₁.2, q < y₀ := by
        intro q hq
        have h := Finset.mem_powerset.mp hS₁ hq
        simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at h; omega
      have hlo2 : ∀ q ∈ p₂.2, q < y₀ := by
        intro q hq
        have h := Finset.mem_powerset.mp hS₂ hq
        simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at h; omega
      have h1_eq : p₁.1 = p₂.1 := by
        ext q
        constructor
        · intro hq
          have hmem : q ∈ p₂.1 ∪ p₂.2 := hunion_eq ▸ Finset.mem_union_left _ hq
          rcases Finset.mem_union.mp hmem with h | h
          · exact h
          · exact absurd (hhi1 q hq) (not_le.mpr (hlo2 q h))
        · intro hq
          have hmem : q ∈ p₁.1 ∪ p₁.2 := hunion_eq.symm ▸ Finset.mem_union_left _ hq
          rcases Finset.mem_union.mp hmem with h | h
          · exact h
          · exact absurd (hhi2 q hq) (not_le.mpr (hlo1 q h))
      have h2_eq : p₁.2 = p₂.2 := by
        ext q
        constructor
        · intro hq
          have hmem : q ∈ p₂.1 ∪ p₂.2 := hunion_eq ▸ Finset.mem_union_right _ hq
          rcases Finset.mem_union.mp hmem with h | h
          · exact absurd (hhi2 q h) (not_le.mpr (hlo1 q hq))
          · exact h
        · intro hq
          have hmem : q ∈ p₁.1 ∪ p₁.2 := hunion_eq.symm ▸ Finset.mem_union_right _ hq
          rcases Finset.mem_union.mp hmem with h | h
          · exact absurd (hhi1 q h) (not_le.mpr (hlo2 q hq))
          · exact h
      exact Prod.ext h1_eq h2_eq
    rw [hswap, hmain_eq, ← Finset.sum_sub_distrib]
    calc |∑ p ∈ F_hi ×ˢ F_lo,
            ((-1 : ℝ) ^ (p.1.card + p.2.card) *
              ∑ n ∈ (Finset.Icc 2 X).filter (fun n => prodMap p ∣ n), f n -
             (-1 : ℝ) ^ (p.1.card + p.2.card) *
              (((rho (prodMap p) : ℝ) / ((prodMap p : ℕ) : ℝ)) * M_X))|
        ≤ ∑ p ∈ F_hi ×ˢ F_lo,
            |(-1 : ℝ) ^ (p.1.card + p.2.card) *
              ((∑ n ∈ (Finset.Icc 2 X).filter (fun n => prodMap p ∣ n), f n) -
               ((rho (prodMap p) : ℝ) / ((prodMap p : ℕ) : ℝ)) * M_X)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
          rw [← mul_sub]
      _ = ∑ p ∈ F_hi ×ˢ F_lo,
            |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => prodMap p ∣ n), f n) -
             ((rho (prodMap p) : ℝ) / ((prodMap p : ℕ) : ℝ)) * M_X| := by
          apply Finset.sum_congr rfl; intro p _
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ = ∑ d ∈ (F_hi ×ˢ F_lo).image prodMap,
            |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f n) -
             ((rho d : ℝ) / (d : ℝ)) * M_X| := by
          symm
          exact Finset.sum_image (f := fun d =>
            |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f n) -
             ((rho d : ℝ) / (d : ℝ)) * M_X|) (fun p₁ hp₁ p₂ hp₂ h => hmap_inj p₁ hp₁ p₂ hp₂ h)
      _ ≤ ∑ d ∈ oddSqfModuli D,
            |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f n) -
             ((rho d : ℝ) / (d : ℝ)) * M_X| := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro d hd
            rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
            exact hmap_mem p hp
          · intro _ _ _; exact abs_nonneg _
  -- Combine with pointwise Rosser upper and lower bounds on ps_hi
  have hlo_pt :
      ∑ n ∈ Finset.Icc 2 X,
        f n * (evalRosserList (rosserList false D' ps_hi) n * indCoprimeList ps_lo n) ≤
      ∑ n ∈ siftSet X z, f n := by
    rw [hsift_eq]
    apply Finset.sum_le_sum
    intro n _
    have hnn_lo : 0 ≤ indCoprimeList ps_lo n := by
      unfold indCoprimeList; split_ifs <;> norm_num
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (rosser_pointwise_bounds ps_hi hnd_hi hpr_hi D' n).1 hnn_lo) (hf_nn n)
  have hhi_pt :
      ∑ n ∈ siftSet X z, f n ≤
      ∑ n ∈ Finset.Icc 2 X,
        f n * (evalRosserList (rosserList true D' ps_hi) n * indCoprimeList ps_lo n) := by
    rw [hsift_eq]
    apply Finset.sum_le_sum
    intro n _
    have hnn_lo : 0 ≤ indCoprimeList ps_lo n := by
      unfold indCoprimeList; split_ifs <;> norm_num
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (rosser_pointwise_bounds ps_hi hnd_hi hpr_hi D' n).2 hnn_lo) (hf_nn n)
  have hlo_err := (abs_le.mp (hmain_and_err false)).1
  have hhi_err := (abs_le.mp (hmain_and_err true)).2
  exact ⟨by linarith, by linarith⟩

end TwoStageRosserSieve

section AbelSummationIntegral

/-- Abel summation by parts for a telescoping difference `W n - W (n + 1)`. -/
lemma abel_sum_diff (W g : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (W n - W (n + 1)) * g n =
      W a * g a - W b * g b + ∑ n ∈ Finset.Ico a b, W (n + 1) * (g (n + 1) - g n) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ m ih =>
    by_cases ham : a ≤ m
    · have hIco : Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : m ∉ Finset.Ico a m := by simp only [Finset.mem_Ico]; omega
      rw [hIco, Finset.sum_insert hnot, Finset.sum_insert hnot, ih ham]
      ring
    · have ha : a = m + 1 := by omega
      subst ha; simp

/-- Smooth Abel summation upper bound: for a `C^1` non-decreasing nonnegative function `g`
on `[a, b]` (`y₀ <= a <= b`), bounds the prime sum weighted by `sieveProdBetween y₀ p`
by an elementary integral using the Mertens ratio constant `eps >= 1`. -/
theorem sum_prime_sieveProdBetween_le_integral
    {y₀ a b : ℕ} {eps : ℝ} (hy₀ : 5 ≤ y₀) (hya : y₀ ≤ a) (hab : a ≤ b)
    (heps : ∀ y z : ℕ, y₀ ≤ y → y ≤ z →
      sieveProd y / sieveProd z ≤ eps * (Real.log (z : ℝ) / Real.log (y : ℝ)))
    (g g' : ℝ → ℝ)
    (hg_nn : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), 0 ≤ g t)
    (hg_deriv : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt g (g' t) t)
    (hg'_nn : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), 0 ≤ g' t)
    (hg'_cont : ContinuousOn g' (Set.Icc (a : ℝ) (b : ℝ))) :
    ∑ p ∈ oddPrimesBetween a b,
        ((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₀ p * g (p : ℝ) ≤
      sieveProdBetween y₀ b *
        ((eps - 1) * g (b : ℝ) +
          eps * Real.log (b : ℝ) *
            ∫ t in (a : ℝ)..(b : ℝ), g t / (t * (Real.log t) ^ 2)) := by
  by_cases heq_ab : a = b
  · subst heq_ab
    rw [oddPrimesBetween_empty_of_le le_rfl, Finset.sum_empty, intervalIntegral.integral_same,
      mul_zero, add_zero]
    have h1 : 1 ≤ eps := by
      have hr := heps a a hya le_rfl
      have hlog_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
      rw [div_self (ne_of_gt (sieveProd_pos a)), div_self (ne_of_gt hlog_pos), mul_one] at hr
      exact hr
    have hgb : 0 ≤ g (a : ℝ) := hg_nn (a : ℝ) ⟨le_rfl, le_rfl⟩
    exact mul_nonneg (sieveProdBetween_pos y₀ a).le (mul_nonneg (by linarith) hgb)
  have hab_lt : a < b := by omega
  have ha_ge5 : 5 ≤ a := by omega
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hWb_pos : 0 < sieveProdBetween y₀ b := sieveProdBetween_pos y₀ b
  have heps_ge1 : 1 ≤ eps := by
    have hr := heps a a hya le_rfl
    rw [div_self (ne_of_gt (sieveProd_pos a)), div_self (ne_of_gt hloga_pos), mul_one] at hr
    exact hr
  -- Rewrite the prime sum as a sum over Finset.Ico a b of (W n - W (n+1)) * g n
  have hsum_eq :
      ∑ p ∈ oddPrimesBetween a b,
        ((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₀ p * g (p : ℝ) =
      ∑ n ∈ Finset.Ico a b,
        (sieveProdBetween y₀ n - sieveProdBetween y₀ (n + 1)) * g (n : ℝ) := by
    have hsub : oddPrimesBetween a b = (Finset.Ico a b).filter Nat.Prime := by
      ext p
      rw [mem_oddPrimesBetween, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨hap, hpb, hpr, _⟩; exact ⟨⟨hap, hpb⟩, hpr⟩
      · rintro ⟨⟨hap, hpb⟩, hpr⟩; exact ⟨hap, hpb, hpr, by omega⟩
    rw [hsub, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    have hn' := Finset.mem_Ico.mp hn
    rw [sieveProdBetween_succ (by omega : 3 ≤ y₀) (by omega : y₀ ≤ n)]
    by_cases hpr : Nat.Prime n
    · rw [if_pos hpr, if_pos hpr]
    · rw [if_neg hpr, if_neg hpr, zero_mul]
  rw [hsum_eq, abel_sum_diff (fun n => sieveProdBetween y₀ n) (fun n => g (n : ℝ)) a b hab]
  -- Bound W(y) <= eps * W(b) * (log b / log y) for a <= y <= b
  have hW_le : ∀ y : ℕ, a ≤ y → y ≤ b →
      sieveProdBetween y₀ y ≤
        sieveProdBetween y₀ b * (eps * (Real.log (b : ℝ) / Real.log (y : ℝ))) := by
    intro y hay hyb
    have hrat := heps y b (by omega) hyb
    rw [← sieveProdBetween_ratio (by omega : 3 ≤ y₀) (by omega : y₀ ≤ y) hyb] at hrat
    have h1 := (div_le_iff₀ hWb_pos).mp hrat
    linarith
  -- Step bound for each n in [a, b): W(n+1) * (g(n+1) - g(n))
  have hg_cont : ContinuousOn g (Set.Icc (a : ℝ) (b : ℝ)) :=
    fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
  have hstep_le : ∀ n ∈ Finset.Ico a b,
      sieveProdBetween y₀ (n + 1) * (g ((n + 1 : ℕ) : ℝ) - g (n : ℝ)) ≤
      sieveProdBetween y₀ b * (eps * Real.log (b : ℝ)) *
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), g' t / Real.log t := by
    intro n hn
    have hn' := Finset.mem_Ico.mp hn
    have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + 1)
    have huIcc_sub : Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Icc (a : ℝ) (b : ℝ) := by
      rw [Set.uIcc_of_le hn_le]
      intro t ht
      exact ⟨le_trans (by exact_mod_cast hn'.1) ht.1, le_trans ht.2 (by exact_mod_cast hn'.2)⟩
    have hdiff_eq : g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) =
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), g' t := by
      symm
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hg_deriv t (huIcc_sub ht))
        (hg'_cont.mono huIcc_sub).intervalIntegrable
    have hdiff_nn : 0 ≤ g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) := by
      rw [hdiff_eq]
      exact intervalIntegral.integral_nonneg hn_le (fun t ht => hg'_nn t (huIcc_sub (Set.Icc_subset_uIcc ht)))
    have hlogn1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
    have hint_le : (g ((n + 1 : ℕ) : ℝ) - g (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) ≤
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), g' t / Real.log t := by
      rw [hdiff_eq, div_eq_mul_inv, ← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_mono_on hn_le
      · exact ((hg'_cont.mono huIcc_sub).intervalIntegrable).mul_const _
      · apply ContinuousOn.intervalIntegrable
        apply ContinuousOn.div (hg'_cont.mono huIcc_sub)
        · exact Real.continuousOn_log.mono (fun t ht => by
            have hta : (a : ℝ) ≤ t := (huIcc_sub ht).1
            have : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
            exact ne_of_gt (lt_of_lt_of_le this hta))
        · intro t ht
          have hta : (a : ℝ) ≤ t := (huIcc_sub ht).1
          exact ne_of_gt (Real.log_pos (lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < a)) hta))
      · intro t ht
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (hg'_nn t (huIcc_sub (Set.Icc_subset_uIcc ht)))
        have ht_pos : 0 < t := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < n)) ht.1
        have hlogt_pos : 0 < Real.log t :=
          Real.log_pos (lt_of_lt_of_le (show (1 : ℝ) < (a : ℝ) by exact_mod_cast (by omega : 1 < a))
            (le_trans (show (a : ℝ) ≤ (n : ℝ) by exact_mod_cast hn'.1) ht.1))
        exact inv_anti₀ hlogt_pos (Real.log_le_log ht_pos ht.2)
    have hWn1 := hW_le (n + 1) (by omega) (by omega)
    calc sieveProdBetween y₀ (n + 1) * (g ((n + 1 : ℕ) : ℝ) - g (n : ℝ))
        ≤ sieveProdBetween y₀ b * (eps * (Real.log (b : ℝ) / Real.log ((n + 1 : ℕ) : ℝ))) *
            (g ((n + 1 : ℕ) : ℝ) - g (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hWn1 hdiff_nn
      _ = sieveProdBetween y₀ b * (eps * Real.log (b : ℝ)) *
            ((g ((n + 1 : ℕ) : ℝ) - g (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
      _ ≤ sieveProdBetween y₀ b * (eps * Real.log (b : ℝ)) *
            ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), g' t / Real.log t :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
  -- Sum the step integrals over Finset.Ico a b
  have hsum_int :
      ∑ n ∈ Finset.Ico a b, ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), g' t / Real.log t =
        ∫ t in (a : ℝ)..(b : ℝ), g' t / Real.log t := by
    have hcont_div : ContinuousOn (fun t => g' t / Real.log t) (Set.Icc (a : ℝ) (b : ℝ)) := by
      apply ContinuousOn.div hg'_cont
      · exact Real.continuousOn_log.mono (fun t ht => ne_of_gt (lt_of_lt_of_le
          (by exact_mod_cast (by omega : 0 < a)) ht.1))
      · intro t ht
        exact ne_of_gt (Real.log_pos (lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < a)) ht.1))
    -- Prove by induction on b >= a
    have htel : ∀ k : ℕ, a + k ≤ b →
        ∑ n ∈ Finset.Ico a (a + k), ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), g' t / Real.log t =
          ∫ t in (a : ℝ)..((a + k : ℕ) : ℝ), g' t / Real.log t := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ m ih =>
        intro hmk
        have hIco : Finset.Ico a (a + (m + 1)) = insert (a + m) (Finset.Ico a (a + m)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot : a + m ∉ Finset.Ico a (a + m) := by simp only [Finset.mem_Ico]; omega
        rw [hIco, Finset.sum_insert hnot, ih (by omega), add_comm]
        have h1 : IntervalIntegrable (fun t => g' t / Real.log t) MeasureTheory.volume
            (a : ℝ) ((a + m : ℕ) : ℝ) := by
          apply ContinuousOn.intervalIntegrable
          apply hcont_div.mono
          rw [Set.uIcc_of_le (by exact_mod_cast (by omega : a ≤ a + m))]
          intro t ht; exact ⟨ht.1, le_trans ht.2 (by exact_mod_cast (by omega : a + m ≤ b))⟩
        have h2 : IntervalIntegrable (fun t => g' t / Real.log t) MeasureTheory.volume
            ((a + m : ℕ) : ℝ) ((a + (m + 1) : ℕ) : ℝ) := by
          apply ContinuousOn.intervalIntegrable
          apply hcont_div.mono
          rw [Set.uIcc_of_le (by exact_mod_cast (by omega : a + m ≤ a + (m + 1)))]
          intro t ht
          exact ⟨le_trans (by exact_mod_cast (by omega : a ≤ a + m)) ht.1,
                 le_trans ht.2 (by exact_mod_cast hmk)⟩
        have hcast : ((a + m + 1 : ℕ) : ℝ) = ((a + (m + 1) : ℕ) : ℝ) := by push_cast; ring
        rw [hcast]
        exact intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hba : a + (b - a) = b := by omega
    have hres := htel (b - a) (by omega)
    rwa [hba] at hres
  -- Integration by parts: ∫ a..b, g'/log = g(b)/log b - g(a)/log a + ∫ a..b, g/(t (log t)^2)
  have hibp :
      ∫ t in (a : ℝ)..(b : ℝ), g' t / Real.log t =
        g (b : ℝ) / Real.log (b : ℝ) - g (a : ℝ) / Real.log (a : ℝ) +
          ∫ t in (a : ℝ)..(b : ℝ), g t / (t * (Real.log t) ^ 2) := by
    have hftc :
        ∫ t in (a : ℝ)..(b : ℝ), (g' t / Real.log t - g t / (t * (Real.log t) ^ 2)) =
          g (b : ℝ) / Real.log (b : ℝ) - g (a : ℝ) / Real.log (a : ℝ) := by
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => g t / Real.log t)
        (fun t ht => by
          rw [Set.uIcc_of_le (by exact_mod_cast hab : (a : ℝ) ≤ (b : ℝ))] at ht
          have ht_pos : 0 < t := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < a)) ht.1
          have hlogt_ne : Real.log t ≠ 0 :=
            ne_of_gt (Real.log_pos (lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < a)) ht.1))
          have hd := (hg_deriv t ht).div (Real.hasDerivAt_log (ne_of_gt ht_pos)) hlogt_ne
          convert hd using 1
          field_simp [hlogt_ne, ne_of_gt ht_pos])
        (by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le (by exact_mod_cast hab : (a : ℝ) ≤ (b : ℝ))]
          have hlog_ne : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), Real.log t ≠ 0 := fun t ht =>
            ne_of_gt (Real.log_pos (lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < a)) ht.1))
          have ht_ne : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), t ≠ 0 := fun t ht =>
            ne_of_gt (lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < a)) ht.1)
          have hlog_cont : ContinuousOn Real.log (Set.Icc (a : ℝ) (b : ℝ)) :=
            Real.continuousOn_log.mono (fun t ht => ht_ne t ht)
          apply ContinuousOn.sub
          · exact hg'_cont.div hlog_cont hlog_ne
          · exact hg_cont.div (continuousOn_id.mul (hlog_cont.pow 2))
              (fun t ht => mul_ne_zero (ht_ne t ht) (pow_ne_zero 2 (hlog_ne t ht))))
    have hcont1 : IntervalIntegrable (fun t => g' t / Real.log t) MeasureTheory.volume (a : ℝ) (b : ℝ) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by exact_mod_cast hab : (a : ℝ) ≤ (b : ℝ))]
      exact hg'_cont.div
        (Real.continuousOn_log.mono (fun t ht => ne_of_gt (lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < a)) ht.1)))
        (fun t ht => ne_of_gt (Real.log_pos (lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < a)) ht.1)))
    have hcont2 : IntervalIntegrable (fun t => g t / (t * (Real.log t) ^ 2)) MeasureTheory.volume (a : ℝ) (b : ℝ) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by exact_mod_cast hab : (a : ℝ) ≤ (b : ℝ))]
      have hlog_cont : ContinuousOn Real.log (Set.Icc (a : ℝ) (b : ℝ)) :=
        Real.continuousOn_log.mono (fun t ht => ne_of_gt (lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < a)) ht.1))
      exact hg_cont.div (continuousOn_id.mul (hlog_cont.pow 2))
        (fun t ht => mul_ne_zero (ne_of_gt (lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < a)) ht.1))
          (pow_ne_zero 2 (ne_of_gt (Real.log_pos (lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < a)) ht.1)))))
    rw [intervalIntegral.integral_sub hcont1 hcont2] at hftc
    linarith
  -- Assemble the final bound
  have hWa := hW_le a le_rfl hab
  have hga_nn : 0 ≤ g (a : ℝ) := hg_nn (a : ℝ) ⟨le_rfl, by exact_mod_cast hab⟩
  have hterm_a : sieveProdBetween y₀ a * g (a : ℝ) ≤
      sieveProdBetween y₀ b * (eps * (Real.log (b : ℝ) / Real.log (a : ℝ))) * g (a : ℝ) :=
    mul_le_mul_of_nonneg_right hWa hga_nn
  have hsum_le :
      ∑ n ∈ Finset.Ico a b, sieveProdBetween y₀ (n + 1) * (g ((n + 1 : ℕ) : ℝ) - g (n : ℝ)) ≤
        sieveProdBetween y₀ b * (eps * Real.log (b : ℝ)) *
          ∫ t in (a : ℝ)..(b : ℝ), g' t / Real.log t := by
    calc ∑ n ∈ Finset.Ico a b, sieveProdBetween y₀ (n + 1) * (g ((n + 1 : ℕ) : ℝ) - g (n : ℝ))
        ≤ ∑ n ∈ Finset.Ico a b,
            sieveProdBetween y₀ b * (eps * Real.log (b : ℝ)) *
              ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), g' t / Real.log t :=
          Finset.sum_le_sum hstep_le
      _ = sieveProdBetween y₀ b * (eps * Real.log (b : ℝ)) *
            ∑ n ∈ Finset.Ico a b, ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), g' t / Real.log t := by
          rw [← Finset.mul_sum]
      _ = sieveProdBetween y₀ b * (eps * Real.log (b : ℝ)) *
            ∫ t in (a : ℝ)..(b : ℝ), g' t / Real.log t := by rw [hsum_int]
  have halg :
      sieveProdBetween y₀ b * (eps * (Real.log (b : ℝ) / Real.log (a : ℝ))) * g (a : ℝ) -
        sieveProdBetween y₀ b * g (b : ℝ) +
        sieveProdBetween y₀ b * (eps * Real.log (b : ℝ)) *
          (g (b : ℝ) / Real.log (b : ℝ) - g (a : ℝ) / Real.log (a : ℝ) +
            ∫ t in (a : ℝ)..(b : ℝ), g t / (t * (Real.log t) ^ 2)) =
      sieveProdBetween y₀ b *
        ((eps - 1) * g (b : ℝ) +
          eps * Real.log (b : ℝ) *
            ∫ t in (a : ℝ)..(b : ℝ), g t / (t * (Real.log t) ^ 2)) := by
    have hlogb_ne : Real.log (b : ℝ) ≠ 0 := ne_of_gt hlogb_pos
    have hloga_ne : Real.log (a : ℝ) ≠ 0 := ne_of_gt hloga_pos
    field_simp [hlogb_ne, hloga_ne]
    ring
  rw [hibp] at hsum_le
  linarith

/-- Constant-weight telescoping bound on `oddPrimesBetween a b`:
`∑_{p ∈ [a, b)} (rho p / p) * sieveProdBetween y₀ p ≤ sieveProdBetween y₀ b * (eps * (log b / log a) - 1)`. -/
theorem sum_prime_sieveProdBetween_const_le
    {y₀ a b : ℕ} {eps : ℝ} (hy₀ : 5 ≤ y₀) (hya : y₀ ≤ a) (hab : a ≤ b)
    (heps : ∀ y z : ℕ, y₀ ≤ y → y ≤ z →
      sieveProd y / sieveProd z ≤ eps * (Real.log (z : ℝ) / Real.log (y : ℝ))) :
    ∑ p ∈ oddPrimesBetween a b,
        ((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₀ p ≤
      sieveProdBetween y₀ b * (eps * (Real.log (b : ℝ) / Real.log (a : ℝ)) - 1) := by
  have hsum_eq :
      ∑ p ∈ oddPrimesBetween a b, ((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₀ p =
      ∑ n ∈ Finset.Ico a b, (sieveProdBetween y₀ n - sieveProdBetween y₀ (n + 1)) := by
    have hsub : oddPrimesBetween a b = (Finset.Ico a b).filter Nat.Prime := by
      ext p
      rw [mem_oddPrimesBetween, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨hap, hpb, hpr, _⟩; exact ⟨⟨hap, hpb⟩, hpr⟩
      · rintro ⟨⟨hap, hpb⟩, hpr⟩; exact ⟨hap, hpb, hpr, by omega⟩
    rw [hsub, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    have hn' := Finset.mem_Ico.mp hn
    rw [sieveProdBetween_succ (by omega : 3 ≤ y₀) (by omega : y₀ ≤ n)]
  have htel :
      ∑ n ∈ Finset.Ico a b, (sieveProdBetween y₀ n - sieveProdBetween y₀ (n + 1)) =
      sieveProdBetween y₀ a - sieveProdBetween y₀ b := by
    have h := abel_sum_diff (fun n => sieveProdBetween y₀ n) (fun _ => 1) a b hab
    simp only [mul_one, sub_self, mul_zero, Finset.sum_const_zero, add_zero] at h
    exact h
  rw [hsum_eq, htel]
  have hWb_pos : 0 < sieveProdBetween y₀ b := sieveProdBetween_pos y₀ b
  have hrat := heps a b hya hab
  rw [← sieveProdBetween_ratio (by omega : 3 ≤ y₀) hya hab] at hrat
  have hWa := (div_le_iff₀ hWb_pos).mp hrat
  linarith

end AbelSummationIntegral

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
