import Mathlib
import Conjectures.Goldbach.KcOmegaMertensSums
import Conjectures.Goldbach.KcOmegaMertensSums.Helpers

/-!
# Nested Mertens Simplex Upper Bound

Establishes the nested Mertens upper bound for `KcOmegaNestedSieveSimplex`,
reusing the Mertens and elementary-symmetric-sum infrastructure from `KcOMS`.
-/

namespace KcOmegaNested
noncomputable section

open Finset
open scoped BigOperators Classical

def inGNested (K : ℕ) (W Wp : ℕ → Finset ℕ) (d : ℕ) : Prop :=
  Squarefree d ∧
  (∃ k ∈ Finset.Icc 7 K, (d.primeFactors.filter (fun p => p ∈ W k)).card ≥ k) ∧
  (∀ p ∈ d.primeFactors, ∀ p' ∈ d.primeFactors,
    p ∈ Wp K → p' ∈ Wp K → p < p' → 8 * Real.log (p : ℝ) ≤ Real.log (p' : ℝ))

def deltaLayer (ϑ : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 7 then ϑ 7 else ϑ k - ϑ (k - 1)

def betaNested (K r' : ℕ) (ϑ : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Fintype.piFinset (fun _ : Finset.Icc 7 K => Finset.range (r' + 1)),
    if (∑ i : Finset.Icc 7 K, n i ≤ r') ∧
       (∃ k : Finset.Icc 7 K, (k : ℕ) ≤ ∑ i : Finset.Icc 7 K, if (i : ℕ) ≤ (k : ℕ) then n i else 0)
    then (Nat.factorial r' : ℝ) /
           ((∏ i : Finset.Icc 7 K, (Nat.factorial (n i) : ℝ)) *
             (Nat.factorial (r' - ∑ i : Finset.Icc 7 K, n i) : ℝ)) *
         (∏ i : Finset.Icc 7 K, (deltaLayer ϑ (i : ℕ)) ^ (n i)) *
         (1 - ϑ K) ^ (r' - ∑ i : Finset.Icc 7 K, n i)
    else 0

/-! ### Part 1: Monotonicity and nonnegativity of `deltaLayer` and `betaNested` -/

private lemma theta_le_of_le {K : ℕ} {ϑ : ℕ → ℝ}
    (hmono : ∀ k ∈ Finset.Icc 7 (K - 1), ϑ k ≤ ϑ (k + 1))
    {a b : ℕ} (ha : 7 ≤ a) (hab : a ≤ b) (hbK : b ≤ K) :
    ϑ a ≤ ϑ b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m ham ih =>
    have hmK : m ≤ K - 1 := by omega
    have hstep : ϑ m ≤ ϑ (m + 1) := hmono m (Finset.mem_Icc.mpr ⟨le_trans ha ham, hmK⟩)
    exact le_trans (ih (by omega)) hstep

private lemma finset_subset_of_le {K : ℕ} {F : ℕ → Finset ℕ}
    (hmono : ∀ k ∈ Finset.Icc 7 (K - 1), F k ⊆ F (k + 1))
    {a b : ℕ} (ha : 7 ≤ a) (hab : a ≤ b) (hbK : b ≤ K) :
    F a ⊆ F b := by
  induction b, hab using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ m ham ih =>
    have hmK : m ≤ K - 1 := by omega
    have hstep : F m ⊆ F (m + 1) := hmono m (Finset.mem_Icc.mpr ⟨le_trans ha ham, hmK⟩)
    exact (ih (by omega)).trans hstep

private lemma deltaLayer_nonneg {K : ℕ} {ϑ : ℕ → ℝ}
    (h0 : ∀ k ∈ Finset.Icc 7 K, 0 ≤ ϑ k)
    (hmono : ∀ k ∈ Finset.Icc 7 (K - 1), ϑ k ≤ ϑ (k + 1))
    {k : ℕ} (hk : k ∈ Finset.Icc 7 K) :
    0 ≤ deltaLayer ϑ k := by
  obtain ⟨hk7, hkK⟩ := Finset.mem_Icc.mp hk
  unfold deltaLayer
  split_ifs with h7
  · exact h0 7 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  · have hstep := hmono (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hsub : k - 1 + 1 = k := by omega
    rw [hsub] at hstep
    linarith

private lemma deltaLayer_le_one {K : ℕ} {ϑ : ℕ → ℝ}
    (h0 : ∀ k ∈ Finset.Icc 7 K, 0 ≤ ϑ k)
    (hmono : ∀ k ∈ Finset.Icc 7 (K - 1), ϑ k ≤ ϑ (k + 1))
    (hKhalf : ϑ K ≤ 1 / 2)
    {k : ℕ} (hk : k ∈ Finset.Icc 7 K) :
    deltaLayer ϑ k ≤ 1 := by
  obtain ⟨hk7, hkK⟩ := Finset.mem_Icc.mp hk
  have hkK_le : ϑ k ≤ ϑ K := theta_le_of_le hmono hk7 hkK le_rfl
  unfold deltaLayer
  split_ifs with h7
  · subst h7; linarith
  · have hprev : 0 ≤ ϑ (k - 1) := h0 (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    linarith

theorem betaNested_nonneg {K r' : ℕ} {ϑ : ℕ → ℝ} (hK : 7 ≤ K)
    (h0 : ∀ k ∈ Finset.Icc 7 K, 0 ≤ ϑ k)
    (hmono : ∀ k ∈ Finset.Icc 7 (K - 1), ϑ k ≤ ϑ (k + 1))
    (hKhalf : ϑ K ≤ 1 / 2) :
    0 ≤ betaNested K r' ϑ := by
  have _ := hK
  unfold betaNested
  refine Finset.sum_nonneg fun n _ => ?_
  split_ifs
  · have h1 : 0 ≤ (Nat.factorial r' : ℝ) /
        ((∏ i : Finset.Icc 7 K, (Nat.factorial (n i) : ℝ)) *
          (Nat.factorial (r' - ∑ i : Finset.Icc 7 K, n i) : ℝ)) := by
      refine div_nonneg (Nat.cast_nonneg _) (mul_nonneg ?_ (Nat.cast_nonneg _))
      exact Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
    have h2 : 0 ≤ ∏ i : Finset.Icc 7 K, (deltaLayer ϑ (i : ℕ)) ^ (n i) :=
      Finset.prod_nonneg fun i _ => pow_nonneg (deltaLayer_nonneg h0 hmono i.2) _
    have h3 : 0 ≤ (1 - ϑ K) ^ (r' - ∑ i : Finset.Icc 7 K, n i) :=
      pow_nonneg (by linarith) _
    exact mul_nonneg (mul_nonneg h1 h2) h3
  · exact le_rfl

private lemma betaNested_zero (K : ℕ) (ϑ : ℕ → ℝ) :
    betaNested K 0 ϑ = 0 := by
  unfold betaNested
  refine Finset.sum_eq_zero fun n hn => ?_
  have hzero : ∀ i : Finset.Icc 7 K, n i = 0 := by
    intro i
    have hi := Fintype.mem_piFinset.mp hn i
    rw [Finset.mem_range] at hi
    omega
  have hno : ¬ (∃ k : Finset.Icc 7 K,
      (k : ℕ) ≤ ∑ i : Finset.Icc 7 K, if (i : ℕ) ≤ (k : ℕ) then n i else 0) := by
    rintro ⟨k, hk⟩
    have hsum0 : (∑ i : Finset.Icc 7 K, if (i : ℕ) ≤ (k : ℕ) then n i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hzero i]
      split_ifs <;> rfl
    have hk7 : 7 ≤ (k : ℕ) := (Finset.mem_Icc.mp k.2).1
    omega
  exact ite_eq_right (fun h => hno h.2)

/-! ### Part 2: Product approximation and disjoint-family combinatorics -/

private lemma abs_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b B : ι → ℝ) (hB : ∀ i ∈ s, |a i| ≤ B i ∧ |b i| ≤ B i) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤
      ∑ i ∈ s, |a i - b i| * ∏ j ∈ s.erase i, B j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s' hx ih =>
    have hB' : ∀ i ∈ s', |a i| ≤ B i ∧ |b i| ≤ B i := fun i hi =>
      hB i (Finset.mem_insert_of_mem hi)
    have hBx := hB x (Finset.mem_insert_self x s')
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx, Finset.erase_insert hx]
    have hident : a x * (∏ i ∈ s', a i) - b x * (∏ i ∈ s', b i) =
        (a x - b x) * (∏ i ∈ s', a i) + b x * ((∏ i ∈ s', a i) - (∏ i ∈ s', b i)) := by ring
    rw [hident]
    have htri := abs_add_le ((a x - b x) * (∏ i ∈ s', a i))
      (b x * ((∏ i ∈ s', a i) - (∏ i ∈ s', b i)))
    rw [abs_mul, abs_mul, Finset.abs_prod] at htri
    have hprod_a : ∏ i ∈ s', |a i| ≤ ∏ i ∈ s', B i :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi => (hB' i hi).1)
    have ht1 : |a x - b x| * (∏ i ∈ s', |a i|) ≤ |a x - b x| * ∏ i ∈ s', B i :=
      mul_le_mul_of_nonneg_left hprod_a (abs_nonneg _)
    have ht2 : |b x| * |∏ i ∈ s', a i - ∏ i ∈ s', b i| ≤
        B x * ∑ i ∈ s', |a i - b i| * ∏ j ∈ s'.erase i, B j :=
      mul_le_mul hBx.2 (ih hB') (abs_nonneg _) (le_trans (abs_nonneg _) hBx.2)
    have hsum_eq : B x * ∑ i ∈ s', |a i - b i| * ∏ j ∈ s'.erase i, B j =
        ∑ i ∈ s', |a i - b i| * ∏ j ∈ (insert x s').erase i, B j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hxi : x ≠ i := fun h => hx (h ▸ hi)
      have her : (insert x s').erase i = insert x (s'.erase i) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hji, rfl | hj⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hji, hj⟩
        · rintro (rfl | ⟨hji, hj⟩)
          · exact ⟨hxi, Or.inl rfl⟩
          · exact ⟨hji, Or.inr hj⟩
      have hxnot : x ∉ s'.erase i := fun h => hx (Finset.mem_erase.mp h).2
      rw [her, Finset.prod_insert hxnot]
      ring
    linarith

private lemma pi_biUnion_inter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Finset ℕ) (hdisj : Pairwise (fun u v => Disjoint (V u) (V v)))
    (m : ι → ℕ) {f : ι → Finset ℕ}
    (hf : f ∈ Fintype.piFinset (fun u : ι => (V u).powersetCard (m u))) (u : ι) :
    (Finset.univ.biUnion f) ∩ V u = f u := by
  ext p
  simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨v, hpv⟩, hpu⟩
    have hv_sub : f v ⊆ V v := (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hf v)).1
    have hvu : v = u := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) (hv_sub hpv) hpu
    exact hvu ▸ hpv
  · intro hpu
    have hu_sub : f u ⊆ V u := (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hf u)).1
    exact ⟨⟨u, hpu⟩, hu_sub hpu⟩

private lemma pi_biUnion_sum_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Finset ℕ) (hdisj : Pairwise (fun u v => Disjoint (V u) (V v)))
    (m : ι → ℕ) :
    let P := Fintype.piFinset (fun u : ι => (V u).powersetCard (m u))
    ∑ A ∈ P.image (fun f => Finset.univ.biUnion f), ∏ p ∈ A, (1 : ℝ) / (p : ℝ) =
      ∏ u : ι, KcOMS.elemSym (m u) (V u) := by
  intro P
  have hinj : Set.InjOn (fun f : ι → Finset ℕ => Finset.univ.biUnion f) (P : Set (ι → Finset ℕ)) := by
    intro f₁ hf₁ f₂ hf₂ heq
    funext u
    have h1 := pi_biUnion_inter V hdisj m (Finset.mem_coe.mp hf₁) u
    have h2 := pi_biUnion_inter V hdisj m (Finset.mem_coe.mp hf₂) u
    dsimp only at heq
    rw [← h1, ← h2, heq]
  rw [Finset.sum_image hinj]
  have hprod_eq : ∀ f ∈ P,
      (∏ p ∈ Finset.univ.biUnion f, (1 : ℝ) / (p : ℝ)) =
        ∏ u : ι, ∏ p ∈ f u, (1 : ℝ) / (p : ℝ) := by
    intro f hf
    refine Finset.prod_biUnion fun u _ v _ huv => ?_
    have hu : f u ⊆ V u := (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hf u)).1
    have hv : f v ⊆ V v := (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hf v)).1
    exact (hdisj huv).mono hu hv
  rw [Finset.sum_congr rfl hprod_eq]
  unfold KcOMS.elemSym
  exact (Finset.prod_univ_sum (t := fun u : ι => (V u).powersetCard (m u))
    (f := fun _ A => ∏ p ∈ A, (1 : ℝ) / (p : ℝ))).symm

private lemma prod_elemSym_approx {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r' : ℕ} {L2 E : ℝ} (hr'1 : 1 ≤ r') (hL2_1 : 1 ≤ L2) (hE0 : 0 ≤ E) (hEL2 : E ≤ L2)
    (V : ι → Finset ℕ) (α : ι → ℝ) (m : ι → ℕ)
    (hVpr : ∀ u : ι, ∀ p ∈ V u, Nat.Prime p)
    (hα0 : ∀ u : ι, 0 ≤ α u) (hα1 : ∀ u : ι, α u ≤ 1)
    (hm_sum : ∑ u : ι, m u = r')
    (hVsum : ∀ u : ι, |(∑ p ∈ V u, (1 : ℝ) / (p : ℝ)) - α u * L2| ≤ E) :
    |(∏ u : ι, KcOMS.elemSym (m u) (V u)) -
        ∏ u : ι, (α u * L2) ^ (m u) / ((m u).factorial : ℝ)| ≤
      (r' : ℝ) * (2 * L2) ^ (r' - 1) * (E + 2) := by
  have hL2_pos : 0 < L2 := by linarith
  have h2L2_ge1 : 1 ≤ 2 * L2 := by linarith
  let a : ι → ℝ := fun u => KcOMS.elemSym (m u) (V u)
  let b : ι → ℝ := fun u => (α u * L2) ^ (m u) / ((m u).factorial : ℝ)
  let B : ι → ℝ := fun u => (2 * L2) ^ (m u)
  have hB : ∀ u ∈ (Finset.univ : Finset ι), |a u| ≤ B u ∧ |b u| ≤ B u := by
    intro u _
    have hαL2 : α u * L2 ≤ L2 := by nlinarith [hα1 u]
    have hU : ∑ p ∈ V u, (1 : ℝ) / (p : ℝ) ≤ 2 * L2 := by
      linarith [(abs_le.mp (hVsum u)).2]
    constructor
    · rw [abs_of_nonneg (KcOMS.elemSym_nonneg _ _)]
      exact (KcOMS.elemSym_le_pow (m u) (V u)).trans
        ((div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos _)).trans
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hU _))
    · have hb_nn : 0 ≤ b u := by
        dsimp [b]
        exact div_nonneg (pow_nonneg (mul_nonneg (hα0 u) hL2_pos.le) _) (Nat.cast_nonneg _)
      rw [abs_of_nonneg hb_nn]
      exact (div_le_self (pow_nonneg (mul_nonneg (hα0 u) hL2_pos.le) _)
        (by exact_mod_cast Nat.factorial_pos _)).trans
        (pow_le_pow_left₀ (mul_nonneg (hα0 u) hL2_pos.le) (by linarith) _)
  refine (abs_prod_sub_prod_le Finset.univ a b B hB).trans ?_
  have hterm : ∀ u ∈ (Finset.univ : Finset ι),
      |a u - b u| * ∏ v ∈ (Finset.univ : Finset ι).erase u, B v ≤
        (m u : ℝ) * (2 * L2) ^ (r' - 1) * (E + 2) := by
    intro u _
    have hAM : α u * L2 + E ≤ 2 * L2 := by nlinarith [hα1 u]
    have hap := KcOMS.elemSym_approx_pow (m u) (V u) (hVpr u) (α u * L2) E (2 * L2)
      (mul_nonneg (hα0 u) hL2_pos.le) hE0 h2L2_ge1 (hVsum u) hAM
    by_cases hmu : m u = 0
    · rw [ite_eq_left hmu] at hap
      have h0 : |a u - b u| = 0 := le_antisymm hap (abs_nonneg _)
      rw [h0, zero_mul]
      positivity
    · rw [ite_eq_right hmu] at hap
      have hprod_B : ∏ v ∈ (Finset.univ : Finset ι).erase u, B v =
          (2 * L2) ^ (r' - m u) := by
        dsimp [B]
        rw [Finset.prod_pow_eq_pow_sum]
        congr 1
        have hsum_er := Finset.add_sum_erase Finset.univ m (Finset.mem_univ u)
        omega
      rw [hprod_B]
      have hmu_le : m u ≤ r' := by
        have hle := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
        omega
      have hexp : m u - 1 + (r' - m u) = r' - 1 := by omega
      have hmul := mul_le_mul_of_nonneg_right hap (pow_nonneg (by linarith : 0 ≤ 2 * L2) (r' - m u))
      calc |a u - b u| * (2 * L2) ^ (r' - m u)
          ≤ ((m u : ℝ) * (2 * L2) ^ (m u - 1) * (E + 2)) * (2 * L2) ^ (r' - m u) := hmul
        _ = (m u : ℝ) * ((2 * L2) ^ (m u - 1) * (2 * L2) ^ (r' - m u)) * (E + 2) := by ring
        _ = (m u : ℝ) * (2 * L2) ^ (r' - 1) * (E + 2) := by rw [← pow_add, hexp]
  calc ∑ u ∈ (Finset.univ : Finset ι),
        |a u - b u| * ∏ v ∈ (Finset.univ : Finset ι).erase u, B v
      ≤ ∑ u ∈ (Finset.univ : Finset ι), (m u : ℝ) * (2 * L2) ^ (r' - 1) * (E + 2) :=
        Finset.sum_le_sum hterm
    _ = (∑ u : ι, (m u : ℝ)) * (2 * L2) ^ (r' - 1) * (E + 2) := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = (r' : ℝ) * (2 * L2) ^ (r' - 1) * (E + 2) := by
        rw [← Nat.cast_sum, hm_sum]

/-! ### Part 3: Close-pair loss, layer decomposition, and good-set lower bound -/

private def spacedIn (WpK A : Finset ℕ) : Prop :=
  ∀ p ∈ A, ∀ p' ∈ A, p ∈ WpK → p' ∈ WpK → p < p' →
    8 * Real.log (p : ℝ) ≤ Real.log (p' : ℝ)

private lemma nested_close_pairs_le {r' : ℕ} {L2 : ℝ} {Pall WpK : Finset ℕ}
    (hr'1 : 1 ≤ r') (hL2_pos : 0 < L2)
    (hWp_sub : WpK ⊆ Pall)
    (hWp_ge100 : ∀ p ∈ WpK, Nat.Prime p ∧ 100 ≤ (p : ℝ))
    (hPall_sum : ∑ p ∈ Pall, (1 : ℝ) / (p : ℝ) ≤ 2 * L2)
    {Fall : Finset (Finset ℕ)} (hFall_sub : Fall ⊆ Pall.powersetCard r') :
    let Fgood := Fall.filter (spacedIn WpK)
    ∑ A ∈ Fall \ Fgood, ∏ p ∈ A, (1 : ℝ) / (p : ℝ) ≤
      1303 * ((r' + 1 : ℕ) : ℝ) * (2 * L2) ^ (r' - 1) := by
  intro Fgood
  let BadClose := Fall \ Fgood
  let Sout := Pall \ WpK
  have hdisj : Disjoint WpK Sout := Finset.disjoint_sdiff
  have hWp_sum_le : ∑ p ∈ WpK, (1 : ℝ) / (p : ℝ) ≤ 2 * L2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hWp_sub (fun _ _ _ => by positivity)).trans hPall_sum
  have hSout_sum_le : ∑ p ∈ Sout, (1 : ℝ) / (p : ℝ) ≤ 2 * L2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity)).trans
      hPall_sum
  have hbad_pair : ∀ A ∈ BadClose,
      A ∈ Pall.powersetCard r' ∧
      ∃ p ∈ A, ∃ p' ∈ A, p ∈ WpK ∧ p' ∈ WpK ∧ p < p' ∧
        Real.log (p' : ℝ) < 8 * Real.log (p : ℝ) := by
    intro A hA
    obtain ⟨hAFall, hnotG⟩ := Finset.mem_sdiff.mp hA
    refine ⟨hFall_sub hAFall, ?_⟩
    have hnot : ¬ spacedIn WpK A := by
      intro hgood
      exact hnotG (Finset.mem_filter.mpr ⟨hAFall, hgood⟩)
    unfold spacedIn at hnot
    push Not at hnot
    exact hnot
  have hfib := Finset.sum_fiberwise_of_maps_to (s := BadClose) (t := Finset.Icc 2 r')
    (g := fun A => (A.filter (fun p => p ∈ WpK)).card)
    (fun A hA => by
      obtain ⟨hAp, p, hpA, p', hp'A, hpW, hp'W, hlt, _⟩ := hbad_pair A hA
      have hpair : ({p, p'} : Finset ℕ) ⊆ A.filter (fun q => q ∈ WpK) := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hpA, hpW⟩
        · exact Finset.mem_filter.mpr ⟨hp'A, hp'W⟩
      have hc2 : 2 ≤ (A.filter (fun q => q ∈ WpK)).card := by
        have h := Finset.card_le_card hpair
        rw [Finset.card_pair (by omega : p ≠ p')] at h
        exact h
      have hcr : (A.filter (fun q => q ∈ WpK)).card ≤ r' :=
        (Finset.card_filter_le A _).trans_eq (Finset.mem_powersetCard.mp hAp).2
      exact Finset.mem_Icc.mpr ⟨hc2, hcr⟩)
    (fun A => ∏ p ∈ A, (1 : ℝ) / (p : ℝ))
  rw [← hfib]
  have hterm : ∀ m ∈ Finset.Icc 2 r',
      ∑ A ∈ BadClose.filter (fun A => (A.filter (fun p => p ∈ WpK)).card = m),
        ∏ p ∈ A, (1 : ℝ) / (p : ℝ) ≤ 1303 * (2 * L2) ^ (r' - 1) := by
    intro m hm
    obtain ⟨hm2, hmr'⟩ := Finset.mem_Icc.mp hm
    let B1 := (WpK.powersetCard m).filter (fun A1 : Finset ℕ =>
      ∃ p : ℕ, p ∈ A1 ∧ ∃ p' : ℕ, p' ∈ A1 ∧ p < p' ∧ Real.log (p' : ℝ) < 8 * Real.log (p : ℝ))
    have hsub_im : BadClose.filter (fun A => (A.filter (fun p => p ∈ WpK)).card = m) ⊆
        (B1 ×ˢ Sout.powersetCard (r' - m)).image (fun p => p.1 ∪ p.2) := by
      intro A hA
      obtain ⟨hBC, hcm⟩ := Finset.mem_filter.mp hA
      obtain ⟨hAp, p, hpA, p', hp'A, hpW, hp'W, hlt, hlog⟩ := hbad_pair A hBC
      obtain ⟨hAP, hAc⟩ := Finset.mem_powersetCard.mp hAp
      let A1 := A.filter (fun q => q ∈ WpK)
      let A2 := A.filter (fun q => q ∉ WpK)
      have hA12_u : A1 ∪ A2 = A := Finset.filter_union_filter_not_eq _ A
      have hA12_d : Disjoint A1 A2 := Finset.disjoint_filter_filter_not A A _
      have hc2 : A2.card = r' - m := by
        have h := Finset.card_union_of_disjoint hA12_d
        rw [hA12_u, hAc, hcm] at h
        omega
      have hA2S : A2 ⊆ Sout := fun q hq =>
        Finset.mem_sdiff.mpr ⟨hAP (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
      exact Finset.mem_image.mpr ⟨(A1, A2), Finset.mem_product.mpr ⟨
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun q hq => (Finset.mem_filter.mp hq).2, hcm⟩,
          p, Finset.mem_filter.mpr ⟨hpA, hpW⟩, p', Finset.mem_filter.mpr ⟨hp'A, hp'W⟩, hlt, hlog⟩,
        Finset.mem_powersetCard.mpr ⟨hA2S, hc2⟩⟩, hA12_u⟩
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun A : Finset ℕ => ∏ q ∈ A, (1 : ℝ) / (q : ℝ)) hsub_im
      (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)).trans
      (Finset.sum_image_le_of_nonneg (f := fun A : Finset ℕ => ∏ q ∈ A, (1 : ℝ) / (q : ℝ))
        (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity))
    have h2 : ∑ pr ∈ B1 ×ˢ Sout.powersetCard (r' - m), ∏ q ∈ pr.1 ∪ pr.2, (1 : ℝ) / (q : ℝ) =
        (∑ A1 ∈ B1, ∏ q ∈ A1, (1 : ℝ) / (q : ℝ)) * KcOMS.elemSym (r' - m) Sout := by
      unfold KcOMS.elemSym
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun pr hpr => ?_
      obtain ⟨h1', h2'⟩ := Finset.mem_product.mp hpr
      exact Finset.prod_union (hdisj.mono
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1').1).1
        (Finset.mem_powersetCard.mp h2').1)
    rw [h2] at h1
    have hB1_le : ∑ A1 ∈ B1, ∏ q ∈ A1, (1 : ℝ) / (q : ℝ) ≤ 1303 * (2 * L2) ^ (m - 1) :=
      (KcOMS.sum_close_pairs_W_le m WpK hWp_ge100 hm2).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hWp_sum_le _) (by norm_num))
    have hSout_le : KcOMS.elemSym (r' - m) Sout ≤ (2 * L2) ^ (r' - m) :=
      (KcOMS.elemSym_le_pow (r' - m) Sout).trans
        ((div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos _)).trans
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hSout_sum_le _))
    calc ∑ A ∈ BadClose.filter (fun A => (A.filter (fun p => p ∈ WpK)).card = m),
          ∏ p ∈ A, (1 : ℝ) / (p : ℝ)
        ≤ (1303 * (2 * L2) ^ (m - 1)) * (2 * L2) ^ (r' - m) :=
          h1.trans (mul_le_mul hB1_le hSout_le (KcOMS.elemSym_nonneg _ _) (by positivity))
      _ = 1303 * (2 * L2) ^ (r' - 1) := by
          rw [mul_assoc, ← pow_add, show m - 1 + (r' - m) = r' - 1 by omega]
  have hs := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  have hc : ((Finset.Icc 2 r').card : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) := by
    rw [Nat.card_Icc]
    exact_mod_cast (show r' + 1 - 2 ≤ r' + 1 by omega)
  have hmul := mul_le_mul_of_nonneg_right hc (show 0 ≤ 1303 * (2 * L2) ^ (r' - 1) by positivity)
  linarith

private lemma nested_scale_y_bounds {r r' : ℕ} {C0 x : ℝ}
    (hC0 : 1 ≤ C0) (hx : KcOMS.X0Const r (1 / 10) C0 ≤ x)
    (hr'1 : 1 ≤ r') (hr'r : r' ≤ r) :
    let y : ℝ := x ^ (1 / (2 * (r' : ℝ)))
    100 ≤ y ∧ y ≤ x ∧ Real.exp ((Real.log x) ^ (1 / 2 : ℝ)) ≤ y ∧
      |Real.log (Real.log y) - Real.log (Real.log x)| ≤ Real.log ((r + 2 : ℕ) : ℝ) + 2 := by
  intro y
  obtain ⟨hxpos, _, hx_1000, _, hL_ge, _, hL_pos, _, _, _, _, _, _, _, _, _, _⟩ :=
    KcOMS.scale_facts (r := r) (σ0 := 1 / 10) (C0 := C0) (by norm_num) (by norm_num) hC0 hx
  have hr'_pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast hr'1
  have hr'le_r2 : (r' : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show r' ≤ r + 2 by omega)
  have hy_ge100 : 100 ≤ y := by
    have hL_big : 1000 * ((r + 2 : ℕ) : ℝ) / (1 / 10 : ℝ) ≤ Real.log x :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
    have h1 : 100 ≤ Real.log x * (1 / (2 * (r' : ℝ))) := by
      rw [mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (r' : ℝ))]
      nlinarith
    have h2 : (100 : ℝ) ≤ Real.exp 100 := by linarith [KcOMS.exp100_ge_1000]
    have h3 : Real.exp (Real.log x * (1 / (2 * (r' : ℝ)))) = y := by
      dsimp [y]; rw [Real.rpow_def_of_pos hxpos]
    exact h2.trans ((Real.exp_le_exp.mpr h1).trans_eq h3)
  have hy_le_x : y ≤ x := by
    have hexp : 1 / (2 * (r' : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ (r' : ℝ) by exact_mod_cast hr'1]
    have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x) hexp
    rwa [Real.rpow_one] at h1
  have hexp_le_y : Real.exp ((Real.log x) ^ (1 / 2 : ℝ)) ≤ y := by
    have hL_pow4 : (1000 * ((r + 2 : ℕ) : ℝ)) ^ (4 : ℕ) ≤ Real.log x :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge
    have hsq : (2 * (r' : ℝ)) ^ 2 ≤ Real.log x := by
      have hpos : (1 : ℝ) ≤ 1000 * ((r + 2 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r + 2 by omega)
        linarith
      have h2 : (2 * (r' : ℝ)) ^ 2 ≤ (1000 * ((r + 2 : ℕ) : ℝ)) ^ 2 := by nlinarith
      have h4 : (1000 * ((r + 2 : ℕ) : ℝ)) ^ 2 ≤ (1000 * ((r + 2 : ℕ) : ℝ)) ^ (4 : ℕ) :=
        pow_le_pow_right₀ hpos (by norm_num)
      exact (h2.trans h4).trans hL_pow4
    have hrt : 2 * (r' : ℝ) ≤ (Real.log x) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) hL_pos.le]
      exact hsq
    have hmul : (Real.log x) ^ (1 / 2 : ℝ) ≤ Real.log x * (1 / (2 * (r' : ℝ))) := by
      rw [mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (r' : ℝ))]
      have hLsq : (Real.log x) ^ (1 / 2 : ℝ) * (Real.log x) ^ (1 / 2 : ℝ) = Real.log x := by
        rw [← Real.rpow_add hL_pos]; norm_num
      nlinarith [Real.rpow_nonneg hL_pos.le (1 / 2 : ℝ)]
    have hy_eq : Real.exp (Real.log x * (1 / (2 * (r' : ℝ)))) = y := by
      dsimp [y]; rw [Real.rpow_def_of_pos hxpos]
    exact (Real.exp_le_exp.mpr hmul).trans_eq hy_eq
  have hloglogy : |Real.log (Real.log y) - Real.log (Real.log x)| ≤ Real.log ((r + 2 : ℕ) : ℝ) + 2 := by
    have hly : Real.log y = Real.log x / (2 * (r' : ℝ)) := by
      dsimp [y]; rw [Real.log_rpow hxpos]; ring
    have hll : Real.log (Real.log y) = Real.log (Real.log x) - Real.log (2 * (r' : ℝ)) := by
      rw [hly, Real.log_div hL_pos.ne' (by positivity)]
    rw [hll, sub_sub_cancel_left, abs_neg,
      abs_of_nonneg (Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (r' : ℝ) by exact_mod_cast hr'1]))]
    rw [Real.log_mul (by norm_num) hr'_pos.ne']
    have hlog2 : Real.log 2 ≤ 2 := by linarith [Real.log_two_lt_d9]
    have hlogr : Real.log (r' : ℝ) ≤ Real.log ((r + 2 : ℕ) : ℝ) :=
      Real.log_le_log hr'_pos hr'le_r2
    linarith
  exact ⟨hy_ge100, hy_le_x, hexp_le_y, hloglogy⟩

private lemma nested_layers_facts {r K r' : ℕ} {C0 x : ℝ} {b : ℤ}
    {W Wp : ℕ → Finset ℕ} {ϑ : ℕ → ℝ}
    (hK : 7 ≤ K) (hC0 : 1 ≤ C0)
    (hx : KcOMS.X0Const r (1 / 10) C0 ≤ x)
    (hb0 : b ≠ 0) (hbx : (Int.natAbs b : ℝ) ≤ x)
    (hr'1 : 1 ≤ r') (hr'r : r' ≤ r)
    (hWWp : ∀ k ∈ Finset.Icc 7 K, W k ⊆ Wp k)
    (hWmono : ∀ k ∈ Finset.Icc 7 (K - 1), W k ⊆ W (k + 1))
    (hWp_prop : ∀ k ∈ Finset.Icc 7 K, ∀ p ∈ Wp k,
      Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b) ∧
      (Real.log x) ^ 3 < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp ((Real.log x) ^ (1 / 2 : ℝ)))
    (hWsum : ∀ k ∈ Finset.Icc 7 K,
      |∑ p ∈ W k, 1 / (p : ℝ) - ϑ k * Real.log (Real.log x)| ≤
        C0 * Real.log (Real.log (Real.log x)))
    (hWpDiff : ∀ k ∈ Finset.Icc 7 K,
      (∑ p ∈ (Wp k).filter (fun p => p ∉ W k), 1 / (p : ℝ)) ≤
        C0 * Real.log (Real.log (Real.log x))) :
    let y : ℝ := x ^ (1 / (2 * (r' : ℝ)))
    let Pall : Finset ℕ := (Finset.Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b))
    let V : Option (Finset.Icc 7 K) → Finset ℕ := fun u =>
      match u with
      | none => Pall.filter (fun p => p ≤ Nat.floor y) \ Wp K
      | some i => if (i : ℕ) = 7 then W 7 else W (i : ℕ) \ W ((i : ℕ) - 1)
    let α : Option (Finset.Icc 7 K) → ℝ := fun u =>
      match u with
      | none => 1 - ϑ K
      | some i => deltaLayer ϑ (i : ℕ)
    Wp K ⊆ Pall ∧
    (∀ u : Option (Finset.Icc 7 K), V u ⊆ Pall) ∧
    Pairwise (fun u v : Option (Finset.Icc 7 K) => Disjoint (V u) (V v)) ∧
    (∀ u : Option (Finset.Icc 7 K),
      |(∑ p ∈ V u, (1 : ℝ) / (p : ℝ)) - α u * Real.log (Real.log x)| ≤
        KcOMS.AcConst r C0 * Real.log (Real.log (Real.log x))) := by
  intro y Pall V α
  obtain ⟨_, hx_e100, _, _, _, _, _, _, _, _, _, hlogL2_10, hlogL2_pos, _, _, _, _⟩ :=
    KcOMS.scale_facts (r := r) (σ0 := 1 / 10) (C0 := C0) (by norm_num) (by norm_num) hC0 hx
  obtain ⟨hy_ge100, hy_le_x, hexp_le_y, hloglogy⟩ := nested_scale_y_bounds hC0 hx hr'1 hr'r
  have hWpK_sub_Py : Wp K ⊆ Pall.filter (fun p => p ≤ Nat.floor y) := by
    intro p hp
    obtain ⟨hpr, hodd, hndvd, _, hle⟩ := hWp_prop K (Finset.mem_Icc.mpr ⟨hK, le_rfl⟩) p hp
    have hpy : p ≤ Nat.floor y := Nat.le_floor (hle.trans hexp_le_y)
    have hpN : p ≤ Nat.floor x := hpy.trans (Nat.floor_mono hy_le_x)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hpN⟩, hpr, hodd, hndvd⟩, hpy⟩
  have hWpK_sub_Pall : Wp K ⊆ Pall := hWpK_sub_Py.trans (Finset.filter_subset _ _)
  have hVlayer_sub_W : ∀ i : Finset.Icc 7 K, V (some i) ⊆ W (i : ℕ) := by
    intro i; dsimp [V]; split_ifs with h7
    · rw [h7]
    · exact Finset.sdiff_subset
  have hVlayer_sub_WpK : ∀ i : Finset.Icc 7 K, V (some i) ⊆ Wp K := fun i =>
    (hVlayer_sub_W i).trans
      ((finset_subset_of_le hWmono (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 le_rfl).trans
        (hWWp K (Finset.mem_Icc.mpr ⟨hK, le_rfl⟩)))
  have hV_sub_Pall : ∀ u : Option (Finset.Icc 7 K), V u ⊆ Pall := by
    intro u; cases u with
    | none => exact Finset.sdiff_subset.trans (Finset.filter_subset _ _)
    | some i => exact (hVlayer_sub_WpK i).trans hWpK_sub_Pall
  have hV_disj : Pairwise (fun u v : Option (Finset.Icc 7 K) => Disjoint (V u) (V v)) := by
    intro u v huv
    cases u with
    | none =>
      cases v with
      | none => exact (huv rfl).elim
      | some j => exact (Finset.disjoint_sdiff.symm).mono_right (hVlayer_sub_WpK j)
    | some i =>
      cases v with
      | none => exact Finset.disjoint_sdiff.mono_left (hVlayer_sub_WpK i)
      | some j =>
        have hij : (i : ℕ) ≠ (j : ℕ) := fun h => huv (congrArg some (Subtype.ext h))
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hj7 : (j : ℕ) ≠ 7 := by have := (Finset.mem_Icc.mp i.2).1; omega
          have hi_sub : V (some i) ⊆ W ((j : ℕ) - 1) :=
            (hVlayer_sub_W i).trans
              (finset_subset_of_le hWmono (Finset.mem_Icc.mp i.2).1 (by omega)
                (by have := (Finset.mem_Icc.mp j.2).2; omega))
          have hj_eq : V (some j) = W (j : ℕ) \ W ((j : ℕ) - 1) := by
            dsimp [V]; exact ite_eq_right hj7
          rw [hj_eq]; exact Finset.disjoint_sdiff.mono_left hi_sub
        · have hi7 : (i : ℕ) ≠ 7 := by have := (Finset.mem_Icc.mp j.2).1; omega
          have hj_sub : V (some j) ⊆ W ((i : ℕ) - 1) :=
            (hVlayer_sub_W j).trans
              (finset_subset_of_le hWmono (Finset.mem_Icc.mp j.2).1 (by omega)
                (by have := (Finset.mem_Icc.mp i.2).2; omega))
          have hi_eq : V (some i) = W (i : ℕ) \ W ((i : ℕ) - 1) := by
            dsimp [V]; exact ite_eq_right hi7
          rw [hi_eq]; exact (Finset.disjoint_sdiff.symm).mono_right hj_sub
  have hVsum : ∀ u : Option (Finset.Icc 7 K),
      |(∑ p ∈ V u, (1 : ℝ) / (p : ℝ)) - α u * Real.log (Real.log x)| ≤
        KcOMS.AcConst r C0 * Real.log (Real.log (Real.log x)) := by
    intro u
    have hC0_le : 2 * C0 * Real.log (Real.log (Real.log x)) ≤
        KcOMS.AcConst r C0 * Real.log (Real.log (Real.log x)) := by
      have : 0 ≤ Real.log ((r + 2 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ r + 2 by omega))
      refine mul_le_mul_of_nonneg_right ?_ hlogL2_pos.le
      unfold KcOMS.AcConst; linarith
    cases u with
    | none =>
      dsimp [V, α]
      have hPy_sum := KcOMS.helper_Pall_Py_sum hb0 hx_e100 hbx y hy_ge100 hy_le_x
      have hsd : ∑ p ∈ Pall.filter (fun p => p ≤ Nat.floor y) \ Wp K, (1 : ℝ) / (p : ℝ) =
          (∑ p ∈ Pall.filter (fun p => p ≤ Nat.floor y), (1 : ℝ) / (p : ℝ)) -
          (∑ p ∈ Wp K, (1 : ℝ) / (p : ℝ)) := by
        have h := Finset.sum_sdiff hWpK_sub_Py (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
        linarith
      have hWp_split : ∑ p ∈ Wp K, (1 : ℝ) / (p : ℝ) =
          (∑ p ∈ W K, (1 : ℝ) / (p : ℝ)) +
          (∑ p ∈ (Wp K).filter (fun p => p ∉ W K), (1 : ℝ) / (p : ℝ)) := by
        have h1 := Finset.sum_sdiff (hWWp K (Finset.mem_Icc.mpr ⟨hK, le_rfl⟩))
          (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
        have hfeq : Wp K \ W K = (Wp K).filter (fun p => p ∉ W K) := by
          ext p; simp only [Finset.mem_sdiff, Finset.mem_filter]
        rw [hfeq] at h1; linarith
      have hWK := hWsum K (Finset.mem_Icc.mpr ⟨hK, le_rfl⟩)
      have hWpD := hWpDiff K (Finset.mem_Icc.mpr ⟨hK, le_rfl⟩)
      have hWpD_nn : 0 ≤ ∑ p ∈ (Wp K).filter (fun p => p ∉ W K), (1 : ℝ) / (p : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hAc := KcOMS.helper_AcConst_sum_le (r := r) hC0 hlogL2_10
      rw [hsd, hWp_split, abs_le]
      rw [abs_le] at hPy_sum hloglogy hWK
      constructor <;> linarith
    | some i =>
      dsimp [V, α, deltaLayer]
      split_ifs with h7
      · have hW7 := hWsum 7 (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩)
        have hC0L_nn : 0 ≤ C0 * Real.log (Real.log (Real.log x)) := by positivity
        linarith
      · have hi1 : (i : ℕ) - 1 ∈ Finset.Icc 7 K := by
          have := Finset.mem_Icc.mp i.2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hsub : W ((i : ℕ) - 1) ⊆ W (i : ℕ) :=
          finset_subset_of_le hWmono (Finset.mem_Icc.mp hi1).1 (by omega) (Finset.mem_Icc.mp i.2).2
        have hsd : ∑ p ∈ W (i : ℕ) \ W ((i : ℕ) - 1), (1 : ℝ) / (p : ℝ) =
            (∑ p ∈ W (i : ℕ), (1 : ℝ) / (p : ℝ)) -
            (∑ p ∈ W ((i : ℕ) - 1), (1 : ℝ) / (p : ℝ)) := by
          have h := Finset.sum_sdiff hsub (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
          linarith
        have hi_sum := hWsum (i : ℕ) i.2
        have hp_sum := hWsum ((i : ℕ) - 1) hi1
        rw [hsd, abs_le]
        rw [abs_le] at hi_sum hp_sum
        constructor <;> linarith
  exact ⟨hWpK_sub_Pall, hV_sub_Pall, hV_disj, hVsum⟩

private lemma nested_beta_sum_approx {r K r' : ℕ} {C0 L2 : ℝ}
    {ϑ : ℕ → ℝ} {V : Option (Finset.Icc 7 K) → Finset ℕ}
    (hK : 7 ≤ K) (hC0 : 1 ≤ C0) (hr'1 : 1 ≤ r') (hr'r : r' ≤ r)
    (hL2_100 : 100 ≤ L2) (hlogL2_10 : 10 ≤ Real.log L2)
    (hAc_log : KcOMS.AcConst r C0 * Real.log L2 ≤ L2)
    (hϑ0 : ∀ k ∈ Finset.Icc 7 K, 0 ≤ ϑ k)
    (hϑmono : ∀ k ∈ Finset.Icc 7 (K - 1), ϑ k ≤ ϑ (k + 1))
    (hϑK : ϑ K ≤ 1 / 2)
    (hVpr : ∀ u : Option (Finset.Icc 7 K), ∀ p ∈ V u, Nat.Prime p)
    (hVsum : ∀ u : Option (Finset.Icc 7 K),
      |(∑ p ∈ V u, (1 : ℝ) / (p : ℝ)) -
        (match u with | none => 1 - ϑ K | some i => deltaLayer ϑ (i : ℕ)) * L2| ≤
        KcOMS.AcConst r C0 * Real.log L2) :
    let Valid : Finset (Finset.Icc 7 K → ℕ) :=
      (Fintype.piFinset (fun _ : Finset.Icc 7 K => Finset.range (r' + 1))).filter
        (fun n => (∑ i : Finset.Icc 7 K, n i ≤ r') ∧
          (∃ k : Finset.Icc 7 K,
            (k : ℕ) ≤ ∑ i : Finset.Icc 7 K, if (i : ℕ) ≤ (k : ℕ) then n i else 0))
    let mOf : (Finset.Icc 7 K → ℕ) → Option (Finset.Icc 7 K) → ℕ := fun n u =>
      match u with | none => r' - ∑ i : Finset.Icc 7 K, n i | some i => n i
    |(∑ n ∈ Valid, ∏ u : Option (Finset.Icc 7 K), KcOMS.elemSym (mOf n u) (V u)) -
        betaNested K r' ϑ * (L2 ^ r' / (Nat.factorial r' : ℝ))| ≤
      ((r + 1 : ℕ) : ℝ) ^ (K + 1) * (r : ℝ) * (2 : ℝ) ^ r *
        (KcOMS.AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2 := by
  intro Valid mOf
  let α : Option (Finset.Icc 7 K) → ℝ := fun u =>
    match u with | none => 1 - ϑ K | some i => deltaLayer ϑ (i : ℕ)
  have hL2_pos : 0 < L2 := by linarith
  have hlogL2_pos : 0 < Real.log L2 := by linarith
  have hα0 : ∀ u, 0 ≤ α u := by
    intro u; cases u with
    | none => dsimp [α]; linarith
    | some i => exact deltaLayer_nonneg hϑ0 hϑmono i.2
  have hα1 : ∀ u, α u ≤ 1 := by
    intro u; cases u with
    | none =>
      dsimp [α]; have := hϑ0 K (Finset.mem_Icc.mpr ⟨hK, le_rfl⟩); linarith
    | some i => exact deltaLayer_le_one hϑ0 hϑmono hϑK i.2
  have hbeta_eq : betaNested K r' ϑ * (L2 ^ r' / (Nat.factorial r' : ℝ)) =
      ∑ n ∈ Valid, ∏ u : Option (Finset.Icc 7 K),
        (α u * L2) ^ (mOf n u) / ((mOf n u).factorial : ℝ) := by
    unfold betaNested
    rw [← Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hsum_le : ∑ i : Finset.Icc 7 K, n i ≤ r' := (Finset.mem_filter.mp hn).2.1
    rw [Fintype.prod_option]
    dsimp only [α, mOf]
    rw [Finset.prod_div_distrib]
    have hprod_mul : ∏ i : Finset.Icc 7 K, (deltaLayer ϑ (i : ℕ) * L2) ^ (n i) =
        (∏ i : Finset.Icc 7 K, (deltaLayer ϑ (i : ℕ)) ^ (n i)) *
          L2 ^ (∑ i : Finset.Icc 7 K, n i) := by
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hprod_mul, mul_pow]
    have hL2_pow : L2 ^ (r' - ∑ i : Finset.Icc 7 K, n i) * L2 ^ (∑ i : Finset.Icc 7 K, n i) =
        L2 ^ r' := by rw [← pow_add, Nat.sub_add_cancel hsum_le]
    have hfac_r' : (Nat.factorial r' : ℝ) ≠ 0 := by positivity
    have hfac_p : (∏ i : Finset.Icc 7 K, (Nat.factorial (n i) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => by positivity
    have hfac_m : (Nat.factorial (r' - ∑ i : Finset.Icc 7 K, n i) : ℝ) ≠ 0 := by positivity
    field_simp [hfac_r', hfac_p, hfac_m]
    rw [← hL2_pow]
    ring
  have hValid_card : (Valid.card : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ (K + 1) := by
    have h1 : Valid.card ≤ (Fintype.piFinset (fun _ : Finset.Icc 7 K => Finset.range (r' + 1))).card :=
      Finset.card_filter_le _ _
    have h2 : (Fintype.piFinset (fun _ : Finset.Icc 7 K => Finset.range (r' + 1))).card =
        (r' + 1) ^ Fintype.card (Finset.Icc 7 K) := by
      rw [Fintype.card_piFinset]; simp [Finset.prod_const]
    have h3 : Fintype.card (Finset.Icc 7 K) ≤ K + 1 := by
      rw [Fintype.card_coe, Nat.card_Icc]; omega
    have h4 : (r' + 1) ^ Fintype.card (Finset.Icc 7 K) ≤ (r + 1) ^ (K + 1) :=
      (Nat.pow_le_pow_left (by omega : r' + 1 ≤ r + 1) _).trans
        (Nat.pow_le_pow_right (by omega : 1 ≤ r + 1) h3)
    exact_mod_cast (h1.trans (h2 ▸ h4))
  rw [hbeta_eq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ n ∈ Valid,
      |(∏ u : Option (Finset.Icc 7 K), KcOMS.elemSym (mOf n u) (V u)) -
        ∏ u : Option (Finset.Icc 7 K), (α u * L2) ^ (mOf n u) / ((mOf n u).factorial : ℝ)| ≤
        (r : ℝ) * (2 : ℝ) ^ r * (KcOMS.AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2 := by
    intro n hn
    have hsum_le : ∑ i : Finset.Icc 7 K, n i ≤ r' := (Finset.mem_filter.mp hn).2.1
    have hm_sum : ∑ u : Option (Finset.Icc 7 K), mOf n u = r' := by
      rw [Fintype.sum_option]
      have hs : ∑ i : Finset.Icc 7 K, mOf n (some i) = ∑ i : Finset.Icc 7 K, n i := rfl
      rw [hs]; exact Nat.sub_add_cancel hsum_le
    have hpr := prod_elemSym_approx hr'1 (by linarith)
      (mul_nonneg (KcOMS.AcConst_pos r hC0).le hlogL2_pos.le) hAc_log
      V α (mOf n) hVpr hα0 hα1 hm_sum hVsum
    refine hpr.trans ?_
    rw [mul_pow]
    have h1 : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr'r
    have h2 : (2 : ℝ) ^ (r' - 1) ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : KcOMS.AcConst r C0 * Real.log L2 + 2 ≤ (KcOMS.AcConst r C0 + 1) * Real.log L2 := by
      linarith
    have h12 : (r' : ℝ) * (2 : ℝ) ^ (r' - 1) ≤ (r : ℝ) * (2 : ℝ) ^ r :=
      mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg r)
    have hL2_nn : 0 ≤ L2 ^ (r' - 1) := pow_nonneg hL2_pos.le _
    have hleft : (r' : ℝ) * ((2 : ℝ) ^ (r' - 1) * L2 ^ (r' - 1)) ≤
        (r : ℝ) * (2 : ℝ) ^ r * L2 ^ (r' - 1) := by
      have := mul_le_mul_of_nonneg_right h12 hL2_nn
      linarith
    have hprod1 := mul_le_mul hleft h3
      (add_nonneg (mul_nonneg (KcOMS.AcConst_pos r hC0).le hlogL2_pos.le) (by norm_num))
      (by positivity)
    linarith
  have hs := Finset.sum_le_sum hpt
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  have hAc_nn : 0 ≤ KcOMS.AcConst r C0 + 1 := by linarith [KcOMS.AcConst_pos r hC0]
  have hnn : 0 ≤ (r : ℝ) * (2 : ℝ) ^ r * (KcOMS.AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2 :=
    by positivity
  have hmul := mul_le_mul_of_nonneg_right hValid_card hnn
  linarith

private lemma nested_good_prop {r K : ℕ} {x : ℝ} {b : ℤ}
    {W Wp : ℕ → Finset ℕ}
    (hK : 7 ≤ K) (hx_1000 : 1000 ≤ x)
    (hr'1 : 1 ≤ r - KcOMS.varpiDef b)
    (hWWp : ∀ k ∈ Finset.Icc 7 K, W k ⊆ Wp k)
    (hWmono : ∀ k ∈ Finset.Icc 7 (K - 1), W k ⊆ W (k + 1))
    (hWp_prop : ∀ k ∈ Finset.Icc 7 K, ∀ p ∈ Wp k,
      Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b) ∧
      (Real.log x) ^ 3 < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp ((Real.log x) ^ (1 / 2 : ℝ)))
    (hy_ge100 : 100 ≤ x ^ (1 / (2 * ((r - KcOMS.varpiDef b : ℕ) : ℝ))))
    (hexp_le_y : Real.exp ((Real.log x) ^ (1 / 2 : ℝ)) ≤ x ^ (1 / (2 * ((r - KcOMS.varpiDef b : ℕ) : ℝ))))
    (hV_disj : Pairwise (fun u v : Option (Finset.Icc 7 K) =>
      Disjoint
        (match u with
          | none => ((Finset.Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b))).filter
              (fun p => p ≤ Nat.floor (x ^ (1 / (2 * ((r - KcOMS.varpiDef b : ℕ) : ℝ))))) \ Wp K
          | some i => if (i : ℕ) = 7 then W 7 else W (i : ℕ) \ W ((i : ℕ) - 1))
        (match v with
          | none => ((Finset.Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b))).filter
              (fun p => p ≤ Nat.floor (x ^ (1 / (2 * ((r - KcOMS.varpiDef b : ℕ) : ℝ))))) \ Wp K
          | some i => if (i : ℕ) = 7 then W 7 else W (i : ℕ) \ W ((i : ℕ) - 1))))
    (hV_sub_Pall : ∀ u : Option (Finset.Icc 7 K),
      (match u with
        | none => ((Finset.Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b))).filter
            (fun p => p ≤ Nat.floor (x ^ (1 / (2 * ((r - KcOMS.varpiDef b : ℕ) : ℝ))))) \ Wp K
        | some i => if (i : ℕ) = 7 then W 7 else W (i : ℕ) \ W ((i : ℕ) - 1)) ⊆
        (Finset.Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b))) :
    let varpi : ℕ := KcOMS.varpiDef b
    let r' : ℕ := r - varpi
    let y : ℝ := x ^ (1 / (2 * (r' : ℝ)))
    let Pall : Finset ℕ := (Finset.Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b))
    let V : Option (Finset.Icc 7 K) → Finset ℕ := fun u =>
      match u with
      | none => Pall.filter (fun p => p ≤ Nat.floor y) \ Wp K
      | some i => if (i : ℕ) = 7 then W 7 else W (i : ℕ) \ W ((i : ℕ) - 1)
    let Valid : Finset (Finset.Icc 7 K → ℕ) :=
      (Fintype.piFinset (fun _ : Finset.Icc 7 K => Finset.range (r' + 1))).filter
        (fun n => (∑ i : Finset.Icc 7 K, n i ≤ r') ∧
          (∃ k : Finset.Icc 7 K,
            (k : ℕ) ≤ ∑ i : Finset.Icc 7 K, if (i : ℕ) ≤ (k : ℕ) then n i else 0))
    let mOf : (Finset.Icc 7 K → ℕ) → Option (Finset.Icc 7 K) → ℕ := fun n u =>
      match u with | none => r' - ∑ i : Finset.Icc 7 K, n i | some i => n i
    let Fam : (Finset.Icc 7 K → ℕ) → Finset (Finset ℕ) := fun n =>
      (Fintype.piFinset (fun u : Option (Finset.Icc 7 K) => (V u).powersetCard (mOf n u))).image
        (fun f => Finset.univ.biUnion f)
    let Fall : Finset (Finset ℕ) := Valid.biUnion Fam
    Fall ⊆ Pall.powersetCard r' ∧
    (∀ A ∈ Fall.filter (spacedIn (Wp K)),
      2 ^ varpi * (∏ p ∈ A, p) ≤ Nat.floor x ∧ inGNested K W Wp (2 ^ varpi * (∏ p ∈ A, p))) := by
  intro varpi r' y Pall V Valid mOf Fam Fall
  have hxpos : 0 < x := by linarith
  have hr'_pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast hr'1
  have hPall_pr : ∀ p ∈ Pall, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hPall_odd : ∀ p ∈ Pall, Odd p := fun p hp => (Finset.mem_filter.mp hp).2.2.1
  have hVlayer_sub_W : ∀ i : Finset.Icc 7 K, V (some i) ⊆ W (i : ℕ) := by
    intro i; dsimp [V]; split_ifs with h7
    · rw [h7]
    · exact Finset.sdiff_subset
  have hVlayer_sub_WpK : ∀ i : Finset.Icc 7 K, V (some i) ⊆ Wp K := fun i =>
    (hVlayer_sub_W i).trans
      ((finset_subset_of_le hWmono (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 le_rfl).trans
        (hWWp K (Finset.mem_Icc.mpr ⟨hK, le_rfl⟩)))
  have hFam_sub : ∀ n ∈ Valid, Fam n ⊆ Pall.powersetCard r' := by
    intro n hn A hA
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hA
    have hsum_le : ∑ i : Finset.Icc 7 K, n i ≤ r' := (Finset.mem_filter.mp hn).2.1
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨u, _, hpu⟩ := Finset.mem_biUnion.mp hp
      exact hV_sub_Pall u ((Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hf u)).1 hpu)
    · rw [Finset.card_biUnion (fun u _ v _ huv => (hV_disj huv).mono
        (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hf u)).1
        (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hf v)).1)]
      have hcards : ∑ u : Option (Finset.Icc 7 K), (f u).card =
          ∑ u : Option (Finset.Icc 7 K), mOf n u :=
        Finset.sum_congr rfl fun u _ =>
          (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hf u)).2
      rw [hcards, Fintype.sum_option]
      have hs : ∑ i : Finset.Icc 7 K, mOf n (some i) = ∑ i : Finset.Icc 7 K, n i := rfl
      rw [hs]; exact Nat.sub_add_cancel hsum_le
  have hFall_sub : Fall ⊆ Pall.powersetCard r' := by
    intro A hA
    obtain ⟨n, hn, hAF⟩ := Finset.mem_biUnion.mp hA
    exact hFam_sub n hn hAF
  refine ⟨hFall_sub, ?_⟩
  intro A hA
  obtain ⟨hAFall, hspace⟩ := Finset.mem_filter.mp hA
  obtain ⟨n, hn, hAFam⟩ := Finset.mem_biUnion.mp hAFall
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hAFam
  obtain ⟨hAP, hAc⟩ := Finset.mem_powersetCard.mp (hFam_sub n hn hAFam)
  have hApr : ∀ p ∈ Finset.univ.biUnion f, Nat.Prime p := fun p hp => hPall_pr p (hAP hp)
  have hAodd : ∀ p ∈ Finset.univ.biUnion f, Odd p := fun p hp => hPall_odd p (hAP hp)
  obtain ⟨hd'_pos, hsq', hpf', _, _⟩ := KcOMS.prod_primes_facts hApr
  have hle_y : ∀ p ∈ Finset.univ.biUnion f, (p : ℝ) ≤ y := by
    intro p hp
    obtain ⟨u, _, hpu⟩ := Finset.mem_biUnion.mp hp
    have hpV : p ∈ V u := (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hf u)).1 hpu
    cases u with
    | none =>
      have hfl := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hpV).1).2
      exact (Nat.cast_le.mpr hfl).trans (Nat.floor_le (by linarith))
    | some i =>
      have hpWp : p ∈ Wp K := hVlayer_sub_WpK i hpV
      exact (hWp_prop K (Finset.mem_Icc.mpr ⟨hK, le_rfl⟩) p hpWp).2.2.2.2.trans hexp_le_y
  have hprod_le : ((∏ p ∈ Finset.univ.biUnion f, p : ℕ) : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
    rw [Nat.cast_prod]
    calc ∏ p ∈ Finset.univ.biUnion f, (p : ℝ)
        ≤ ∏ _p ∈ Finset.univ.biUnion f, y :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) hle_y
      _ = y ^ r' := by rw [Finset.prod_const, hAc]
      _ = x ^ (1 / 2 : ℝ) := by
          dsimp [y]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
          congr 1
          field_simp [hr'_pos.ne']
  have h2v_le : ((2 ^ varpi : ℕ) : ℝ) ≤ 2 := by
    dsimp [varpi, KcOMS.varpiDef]; split_ifs <;> norm_num
  have hleN : 2 ^ varpi * (∏ p ∈ Finset.univ.biUnion f, p) ≤ Nat.floor x := by
    refine Nat.le_floor ?_
    rw [Nat.cast_mul]
    have h2le : (2 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hxpos.le]
      linarith
    have hxsq : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
      rw [← Real.rpow_add hxpos]; norm_num
    have hrt_nn : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hxpos.le (1 / 2 : ℝ)
    have hstep1 : ((2 ^ varpi : ℕ) : ℝ) * ((∏ p ∈ Finset.univ.biUnion f, p : ℕ) : ℝ) ≤
        2 * x ^ (1 / 2 : ℝ) := mul_le_mul h2v_le hprod_le (Nat.cast_nonneg _) (by norm_num)
    have hstep2 : 2 * x ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right h2le hrt_nn
    linarith only [hstep1, hstep2, hxsq]
  refine ⟨hleN, ?_, ?_, ?_⟩
  · by_cases hbe : Even b
    · have hv0 : varpi = 0 := by dsimp [varpi, KcOMS.varpiDef]; exact ite_eq_left hbe
      rw [hv0, pow_zero, one_mul]; exact hsq'
    · have hv1 : varpi = 1 := by dsimp [varpi, KcOMS.varpiDef]; exact ite_eq_right hbe
      rw [hv1, pow_one]
      have hcop2 : Nat.Coprime 2 (∏ p ∈ Finset.univ.biUnion f, p) :=
        Nat.Coprime.prod_right fun p hp =>
          Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
            Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2) (hAodd p hp)
      exact (Nat.squarefree_mul hcop2).mpr ⟨Nat.prime_two.squarefree, hsq'⟩
  · obtain ⟨k, hk_ge⟩ := (Finset.mem_filter.mp hn).2.2
    refine ⟨(k : ℕ), k.2, ?_⟩
    let S_k := (Finset.univ.filter (fun i : Finset.Icc 7 K => (i : ℕ) ≤ (k : ℕ))).biUnion
      (fun i => f (some i))
    have hSk_sub : S_k ⊆
        (2 ^ varpi * ∏ p ∈ Finset.univ.biUnion f, p).primeFactors.filter
          (fun p => p ∈ W (k : ℕ)) := by
      intro p hp
      obtain ⟨i, hi_f, hpi⟩ := Finset.mem_biUnion.mp hp
      have hik : (i : ℕ) ≤ (k : ℕ) := (Finset.mem_filter.mp hi_f).2
      have hpA : p ∈ Finset.univ.biUnion f :=
        Finset.mem_biUnion.mpr ⟨some i, Finset.mem_univ _, hpi⟩
      have hpWk : p ∈ W (k : ℕ) := by
        have hpVi : p ∈ V (some i) :=
          (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hf (some i))).1 hpi
        exact finset_subset_of_le hWmono (Finset.mem_Icc.mp i.2).1 hik
          (Finset.mem_Icc.mp k.2).2 (hVlayer_sub_W i hpVi)
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hApr p hpA,
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hpA) _,
        mul_ne_zero (pow_ne_zero _ (by norm_num)) hd'_pos.ne'⟩, hpWk⟩
    have hSk_card : S_k.card =
        ∑ i : Finset.Icc 7 K, if (i : ℕ) ≤ (k : ℕ) then n i else 0 := by
      dsimp [S_k]
      rw [Finset.card_biUnion (fun i _ j _ hij =>
        (hV_disj (fun h => hij (Option.some.inj h))).mono
          (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hf (some i))).1
          (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hf (some j))).1)]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ =>
        (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hf (some i))).2
    exact le_trans hk_ge (hSk_card ▸ Finset.card_le_card hSk_sub)
  · intro p hp p' hp' hpWp hp'Wp hlt
    have mem_A : ∀ q, q ∈ (2 ^ varpi * ∏ u ∈ Finset.univ.biUnion f, u).primeFactors →
        q ∈ Wp K → q ∈ Finset.univ.biUnion f := by
      intro q hq hqWp
      obtain ⟨hpr, hqd, _⟩ := Nat.mem_primeFactors.mp hq
      have hodd_q := (hWp_prop K (Finset.mem_Icc.mpr ⟨hK, le_rfl⟩) q hqWp).2.1
      have hcop2 : Nat.Coprime q (2 ^ varpi) := Nat.Coprime.pow_right _
        ((Nat.coprime_primes hpr Nat.prime_two).mpr
          (fun h => Nat.not_odd_iff_even.mpr even_two (h ▸ hodd_q)))
      rw [← hpf']
      exact Nat.mem_primeFactors.mpr ⟨hpr, hcop2.dvd_of_dvd_mul_left hqd, hd'_pos.ne'⟩
    exact hspace p (mem_A p hp hpWp) p' (mem_A p' hp' hp'Wp) hpWp hp'Wp hlt

private lemma nested_inG_lower {r K : ℕ} {C0 x : ℝ} {b : ℤ}
    {W Wp : ℕ → Finset ℕ} {ϑ : ℕ → ℝ}
    (hK : 7 ≤ K) (hC0 : 1 ≤ C0)
    (hx : KcOMS.X0Const r (1 / 10) C0 ≤ x)
    (hb0 : b ≠ 0) (hbx : (Int.natAbs b : ℝ) ≤ x)
    (hWWp : ∀ k ∈ Finset.Icc 7 K, W k ⊆ Wp k)
    (hWmono : ∀ k ∈ Finset.Icc 7 (K - 1), W k ⊆ W (k + 1))
    (hWp_prop : ∀ k ∈ Finset.Icc 7 K, ∀ p ∈ Wp k,
      Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b) ∧
      (Real.log x) ^ 3 < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp ((Real.log x) ^ (1 / 2 : ℝ)))
    (hWsum : ∀ k ∈ Finset.Icc 7 K,
      |∑ p ∈ W k, 1 / (p : ℝ) - ϑ k * Real.log (Real.log x)| ≤
        C0 * Real.log (Real.log (Real.log x)))
    (hWpDiff : ∀ k ∈ Finset.Icc 7 K,
      (∑ p ∈ (Wp k).filter (fun p => p ∉ W k), 1 / (p : ℝ)) ≤
        C0 * Real.log (Real.log (Real.log x)))
    (hϑ0 : ∀ k ∈ Finset.Icc 7 K, 0 ≤ ϑ k)
    (hϑmono : ∀ k ∈ Finset.Icc 7 (K - 1), ϑ k ≤ ϑ (k + 1))
    (hϑK : ϑ K ≤ 1 / 2)
    (hvr : KcOMS.varpiDef b ≤ r) (hr'1 : 1 ≤ r - KcOMS.varpiDef b) :
    let L2 : ℝ := Real.log (Real.log x)
    let varpi : ℕ := KcOMS.varpiDef b
    let r' : ℕ := r - varpi
    let main : ℝ := (1 / (2 : ℝ) ^ varpi) * L2 ^ r' / (Nat.factorial r' : ℝ)
    betaNested K r' ϑ * main -
      (((r + 1 : ℕ) : ℝ) ^ (K + 1) * (r : ℝ) * (2 : ℝ) ^ r * (KcOMS.AcConst r C0 + 1) +
        1303 * ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r) * L2 ^ (r' - 1) * Real.log L2 ≤
      KcOMS.MrDef r b ((Finset.range (Nat.floor x + 1)).filter (fun d => inGNested K W Wp d)) := by
  intro L2 varpi r' main
  let L : ℝ := Real.log x
  let N : ℕ := Nat.floor x
  let Pall : Finset ℕ := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b))
  obtain ⟨_, hx_e100, hx_1000, _, _, hL_1000, _, _, _, hL2_100, hL2_pos, hlogL2_10, _, _, hAc_log, _, _⟩ :=
    KcOMS.scale_facts (r := r) (σ0 := 1 / 10) (C0 := C0) (by norm_num) (by norm_num) hC0 hx
  have hr'r : r' ≤ r := by omega
  obtain ⟨hy_ge100, _, hexp_le_y, _⟩ := nested_scale_y_bounds hC0 hx hr'1 hr'r
  obtain ⟨hWpK_sub_Pall, hV_sub_Pall, hV_disj, hVsum⟩ :=
    nested_layers_facts hK hC0 hx hb0 hbx hr'1 hr'r hWWp hWmono hWp_prop hWsum hWpDiff
  let y : ℝ := x ^ (1 / (2 * (r' : ℝ)))
  let V : Option (Finset.Icc 7 K) → Finset ℕ := fun u =>
    match u with
    | none => Pall.filter (fun p => p ≤ Nat.floor y) \ Wp K
    | some i => if (i : ℕ) = 7 then W 7 else W (i : ℕ) \ W ((i : ℕ) - 1)
  let Valid : Finset (Finset.Icc 7 K → ℕ) :=
    (Fintype.piFinset (fun _ : Finset.Icc 7 K => Finset.range (r' + 1))).filter
      (fun n => (∑ i : Finset.Icc 7 K, n i ≤ r') ∧
        (∃ k : Finset.Icc 7 K,
          (k : ℕ) ≤ ∑ i : Finset.Icc 7 K, if (i : ℕ) ≤ (k : ℕ) then n i else 0))
  let mOf : (Finset.Icc 7 K → ℕ) → Option (Finset.Icc 7 K) → ℕ := fun n u =>
    match u with | none => r' - ∑ i : Finset.Icc 7 K, n i | some i => n i
  let Fam : (Finset.Icc 7 K → ℕ) → Finset (Finset ℕ) := fun n =>
    (Fintype.piFinset (fun u : Option (Finset.Icc 7 K) => (V u).powersetCard (mOf n u))).image
      (fun f => Finset.univ.biUnion f)
  let Fall : Finset (Finset ℕ) := Valid.biUnion Fam
  let Fgood : Finset (Finset ℕ) := Fall.filter (spacedIn (Wp K))
  obtain ⟨hFall_sub, hGood_prop⟩ :=
    nested_good_prop hK hx_1000 hr'1 hWWp hWmono hWp_prop hy_ge100 hexp_le_y hV_disj hV_sub_Pall
  have hlow := KcOMS.helper_Mr_lower_from_sets (r := r) (N := N) (M := N) hvr
    (fun d => inGNested K W Wp d) Fgood ((Finset.filter_subset _ _).trans hFall_sub) hGood_prop
  have hGood_diff : ∑ A ∈ Fgood, ∏ p ∈ A, (1 : ℝ) / (p : ℝ) =
      (∑ A ∈ Fall, ∏ p ∈ A, (1 : ℝ) / (p : ℝ)) -
      (∑ A ∈ Fall \ Fgood, ∏ p ∈ A, (1 : ℝ) / (p : ℝ)) := by
    have h := Finset.sum_sdiff (Finset.filter_subset (spacedIn (Wp K)) Fall)
      (f := fun A : Finset ℕ => ∏ p ∈ A, (1 : ℝ) / (p : ℝ))
    linarith
  have hPall_sum_le : ∑ p ∈ Pall, (1 : ℝ) / (p : ℝ) ≤ 2 * L2 := by
    have h1 := KcOMS.helper_Pall_Py_sum hb0 hx_e100 hbx x (by linarith) le_rfl
    have hPall_eq : Pall.filter (fun p => p ≤ Nat.floor x) = Pall := by
      ext p; simp only [Finset.mem_filter, Pall, Finset.mem_Icc, N]; tauto
    rw [hPall_eq] at h1
    have h2 := (abs_le.mp h1).2
    have hAc1 : (1610 : ℝ) ≤ KcOMS.AcConst r C0 := by
      have : 0 ≤ Real.log ((r + 2 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ r + 2 by omega))
      unfold KcOMS.AcConst; linarith
    have h3 : Real.log L2 + 1610 ≤ L2 := by nlinarith only [hAc1, hAc_log, hlogL2_10]
    linarith
  have hWpK_ge100 : ∀ p ∈ Wp K, Nat.Prime p ∧ 100 ≤ (p : ℝ) := by
    intro p hp
    obtain ⟨hpr, _, _, hgt, _⟩ := hWp_prop K (Finset.mem_Icc.mpr ⟨hK, le_rfl⟩) p hp
    have hL3 : (100 : ℝ) ≤ L ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) hL_1000 3
      norm_num at h
      linarith
    exact ⟨hpr, by linarith⟩
  have hClose_le : ∑ A ∈ Fall \ Fgood, ∏ p ∈ A, (1 : ℝ) / (p : ℝ) ≤
      1303 * ((r' + 1 : ℕ) : ℝ) * (2 * L2) ^ (r' - 1) :=
    nested_close_pairs_le hr'1 hL2_pos hWpK_sub_Pall hWpK_ge100 hPall_sum_le hFall_sub
  have hFam_disj : (Valid : Set (Finset.Icc 7 K → ℕ)).PairwiseDisjoint Fam := by
    intro n₁ _ n₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro A hA₁ hA₂
    obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hA₁
    obtain ⟨f₂, hf₂, heq⟩ := Finset.mem_image.mp hA₂
    apply hne
    funext i
    have h1 := pi_biUnion_inter V hV_disj (mOf n₁) hf₁ (some i)
    have h2 := pi_biUnion_inter V hV_disj (mOf n₂) hf₂ (some i)
    have hfeq : f₁ (some i) = f₂ (some i) := by rw [← h1, ← h2, heq]
    have hc1 : (f₁ (some i)).card = n₁ i :=
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hf₁ (some i))).2
    have hc2 : (f₂ (some i)).card = n₂ i :=
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hf₂ (some i))).2
    rw [← hc1, ← hc2, hfeq]
  have hFall_eq : ∑ A ∈ Fall, ∏ p ∈ A, (1 : ℝ) / (p : ℝ) =
      ∑ n ∈ Valid, ∏ u : Option (Finset.Icc 7 K), KcOMS.elemSym (mOf n u) (V u) := by
    rw [Finset.sum_biUnion hFam_disj]
    exact Finset.sum_congr rfl fun n _ => pi_biUnion_sum_prod V hV_disj (mOf n)
  have hApprox : |(∑ A ∈ Fall, ∏ p ∈ A, (1 : ℝ) / (p : ℝ)) -
      betaNested K r' ϑ * (L2 ^ r' / (Nat.factorial r' : ℝ))| ≤
      ((r + 1 : ℕ) : ℝ) ^ (K + 1) * (r : ℝ) * (2 : ℝ) ^ r *
        (KcOMS.AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2 := by
    rw [hFall_eq]
    exact nested_beta_sum_approx (V := V) hK hC0 hr'1 hr'r hL2_100 hlogL2_10 hAc_log
      hϑ0 hϑmono hϑK (fun u p hp => (Finset.mem_filter.mp (hV_sub_Pall u hp)).2.1) hVsum
  have hClose_le' : ∑ A ∈ Fall \ Fgood, ∏ p ∈ A, (1 : ℝ) / (p : ℝ) ≤
      1303 * ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * L2 ^ (r' - 1) * Real.log L2 := by
    refine hClose_le.trans ?_
    rw [mul_pow]
    have h1 : ((r' + 1 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show r' + 1 ≤ r + 1 by omega)
    have h2 : (2 : ℝ) ^ (r' - 1) ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
    have h12 : 1303 * ((r' + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (r' - 1) ≤
        1303 * ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r := by
      have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith only [hm]
    have hm2 := mul_le_mul_of_nonneg_right h12 (pow_nonneg hL2_pos.le (r' - 1))
    have hlog1 : (1 : ℝ) ≤ Real.log L2 := by linarith
    have hm3 := le_mul_of_one_le_right
      (show 0 ≤ 1303 * ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * L2 ^ (r' - 1) by positivity) hlog1
    linarith only [hm2, hm3]
  let E_tot : ℝ := (((r + 1 : ℕ) : ℝ) ^ (K + 1) * (r : ℝ) * (2 : ℝ) ^ r * (KcOMS.AcConst r C0 + 1) +
      1303 * ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r) * L2 ^ (r' - 1) * Real.log L2
  have hE_nn : 0 ≤ E_tot := by
    dsimp [E_tot]; have := KcOMS.AcConst_pos r hC0; positivity
  have hGood_lo : betaNested K r' ϑ * (L2 ^ r' / (Nat.factorial r' : ℝ)) - E_tot ≤
      ∑ A ∈ Fgood, ∏ p ∈ A, (1 : ℝ) / (p : ℝ) := by
    have h1 := (abs_le.mp hApprox).1
    have hsplitE : (((r + 1 : ℕ) : ℝ) ^ (K + 1) * (r : ℝ) * (2 : ℝ) ^ r *
          (KcOMS.AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2) +
        (1303 * ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * L2 ^ (r' - 1) * Real.log L2) = E_tot := by
      dsimp [E_tot]; ring
    linarith only [h1, hGood_diff, hClose_le', hsplitE]
  have h1v : (1 / (2 : ℝ) ^ varpi) ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hGood_lo (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ varpi)
  have he1 : (1 / (2 : ℝ) ^ varpi) * E_tot ≤ E_tot := mul_le_of_le_one_left hE_nn h1v
  dsimp [main]
  have hrew : (1 / (2 : ℝ) ^ varpi) *
      (betaNested K r' ϑ * (L2 ^ r' / (Nat.factorial r' : ℝ)) - E_tot) =
      betaNested K r' ϑ * ((1 / (2 : ℝ) ^ varpi) * L2 ^ r' / (Nat.factorial r' : ℝ)) -
      (1 / (2 : ℝ) ^ varpi) * E_tot := by ring
  dsimp [E_tot] at hmul he1 hrew
  linarith only [hlow, hmul, he1, hrew]

/-! ### Part 4: Main Theorem -/

theorem nested_Mr_not_inG_upper (r K : ℕ) (C0 ε1 : ℝ) (hK : 7 ≤ K) (hC0 : 1 ≤ C0) (hε1 : 0 < ε1) :
    ∃ x0 : ℝ, 100 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      let L : ℝ := Real.log x
      let L2 : ℝ := Real.log L
      ∀ b : ℤ, b ≠ 0 → (Int.natAbs b : ℝ) ≤ x →
      ∀ (W Wp : ℕ → Finset ℕ) (ϑ : ℕ → ℝ),
        (∀ k ∈ Finset.Icc 7 K, W k ⊆ Wp k) →
        (∀ k ∈ Finset.Icc 7 (K - 1), W k ⊆ W (k + 1)) →
        (∀ k ∈ Finset.Icc 7 (K - 1), Wp k ⊆ Wp (k + 1)) →
        (∀ k ∈ Finset.Icc 7 K, ∀ p ∈ Wp k,
          Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b) ∧ L ^ 3 < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (L ^ (1 / 2 : ℝ))) →
        (∀ k ∈ Finset.Icc 7 K, |∑ p ∈ W k, 1 / (p : ℝ) - ϑ k * L2| ≤ C0 * Real.log L2) →
        (∀ k ∈ Finset.Icc 7 K, (∑ p ∈ (Wp k).filter (fun p => p ∉ W k), 1 / (p : ℝ)) ≤ C0 * Real.log L2) →
        (∀ k ∈ Finset.Icc 7 K, 0 ≤ ϑ k) →
        (∀ k ∈ Finset.Icc 7 (K - 1), ϑ k ≤ ϑ (k + 1)) →
        ϑ K ≤ 1 / 2 →
        let varpi : ℕ := KcOMS.varpiDef b
        let r' : ℕ := r - varpi
        varpi ≤ r →
        let main : ℝ := (1 / (2 : ℝ) ^ varpi) * L2 ^ r' / (Nat.factorial r' : ℝ)
        KcOMS.MrDef r b ((Finset.range (Nat.floor x + 1)).filter (fun d => ¬ inGNested K W Wp d)) ≤
          (1 - betaNested K r' ϑ + ε1) * main := by
  let Km : ℝ := KcOMS.KConst r (1 / 10) C0
  let C_tot : ℝ := Km / 4 +
    ((r + 1 : ℕ) : ℝ) ^ (K + 1) * (r : ℝ) * (2 : ℝ) ^ r * (KcOMS.AcConst r C0 + 1) +
    1303 * ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r
  have hKm_pos : 0 < Km := KcOMS.KConst_pos r (by norm_num) (by norm_num) hC0
  have hAc_pos : 0 < KcOMS.AcConst r C0 := KcOMS.AcConst_pos r hC0
  have hCtot_pos : 0 < C_tot := by dsimp [C_tot]; positivity
  let M_L2 : ℝ := (4 * (Nat.factorial r : ℝ) * C_tot / ε1) ^ 2
  let x0 : ℝ := max 100 (max (KcOMS.X0Const r (1 / 10) C0) (Real.exp (Real.exp M_L2)))
  refine ⟨x0, le_max_left _ _, ?_⟩
  intro x hx L L2 b hb0 hbx W Wp ϑ hWWp hWmono _hWpmono hWp_prop hWsum hWpDiff hϑ0 hϑmono hϑK
    varpi r' hvr main
  have hx_m : KcOMS.X0Const r (1 / 10) C0 ≤ x :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx_exp : Real.exp (Real.exp M_L2) ≤ x :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  obtain ⟨_, _, hx_1000, hx_sig, _, _, _, _, _, _, hL2_pos, _, hlogL2_pos, _, _, _, _⟩ :=
    KcOMS.scale_facts (r := r) (σ0 := 1 / 10) (C0 := C0) (by norm_num) (by norm_num) hC0 hx_m
  by_cases hr'0 : r' = 0
  · have h0 := KcOMS.case_r'_zero (r := r) (k := 1) (δ0 := 1 / 8) (σ0 := 1 / 10) (x := x)
      (γ := 0) (b := b) (W := ∅) (Wp := ∅)
      le_rfl (by norm_num) hx_1000 hx_sig (by simp) (Finset.Subset.rfl) hvr hr'0
    dsimp only at h0
    have hMr_le : KcOMS.MrDef r b (Finset.range (Nat.floor x + 1)) ≤ main := by
      have h1 := (abs_le.mp h0.1).2
      dsimp [main, L2, L, r', varpi]
      linarith
    have hfilt_le : KcOMS.MrDef r b
        ((Finset.range (Nat.floor x + 1)).filter (fun d => ¬ inGNested K W Wp d)) ≤
        KcOMS.MrDef r b (Finset.range (Nat.floor x + 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d _ _ => by
        split_ifs
        · exact div_nonneg (KcOMS.rfunDef_nonneg b d) (Nat.cast_nonneg d)
        · exact le_rfl
    have hbeta0 : betaNested K r' ϑ = 0 := by rw [hr'0]; exact betaNested_zero K ϑ
    have hmain_nn : 0 ≤ main := by dsimp [main]; positivity
    rw [hbeta0]
    nlinarith only [hfilt_le, hMr_le, hmain_nn, hε1]
  · have hr'1 : 1 ≤ r' := by omega
    have hUp := KcOMS.helper_ineq1_upper (r := r) (σ0 := 1 / 10) (C0 := C0) (x := x) (b := b)
      (by norm_num) (by norm_num) hC0 hx_m hb0 hbx hvr hr'1
    have hLo := nested_inG_lower hK hC0 hx_m hb0 hbx hWWp hWmono hWp_prop hWsum hWpDiff
      hϑ0 hϑmono hϑK hvr hr'1
    dsimp only at hUp hLo
    have hpart : KcOMS.MrDef r b (Finset.range (Nat.floor x + 1)) =
        KcOMS.MrDef r b ((Finset.range (Nat.floor x + 1)).filter (fun d => inGNested K W Wp d)) +
        KcOMS.MrDef r b ((Finset.range (Nat.floor x + 1)).filter (fun d => ¬ inGNested K W Wp d)) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range (Nat.floor x + 1))
        (fun d => inGNested K W Wp d) _).symm
    have hL2_ge_M : M_L2 ≤ L2 := by
      have hL_ge_exp : Real.exp M_L2 ≤ L := by
        simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_exp
      simpa [L2, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hL_ge_exp
    have hrt : 4 * (Nat.factorial r : ℝ) * C_tot / ε1 ≤ Real.sqrt L2 := by
      rw [Real.le_sqrt (by positivity) hL2_pos.le]
      exact hL2_ge_M
    have hlog_sq : Real.log L2 ≤ 2 * Real.sqrt L2 := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL2_pos)
      rw [Real.sqrt_eq_rpow, Real.log_rpow hL2_pos] at h1
      rw [Real.sqrt_eq_rpow]; linarith
    have hsqL2 : Real.sqrt L2 * Real.sqrt L2 = L2 := Real.mul_self_sqrt hL2_pos.le
    have hCtot_log : C_tot * Real.log L2 ≤ ε1 / (2 * (Nat.factorial r : ℝ)) * L2 := by
      have hfac_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := by positivity
      have h1 : (4 * (Nat.factorial r : ℝ) * C_tot / ε1) * Real.sqrt L2 ≤ L2 := by
        have hm := mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg L2)
        linarith only [hm, hsqL2]
      have h2 : (2 * (Nat.factorial r : ℝ) * C_tot / ε1) * Real.log L2 ≤ L2 := by
        have hm := mul_le_mul_of_nonneg_left hlog_sq
          (by positivity : 0 ≤ 2 * (Nat.factorial r : ℝ) * C_tot / ε1)
        have hrew2 : 2 * (Nat.factorial r : ℝ) * C_tot / ε1 * (2 * Real.sqrt L2) =
            4 * (Nat.factorial r : ℝ) * C_tot / ε1 * Real.sqrt L2 := by ring
        linarith only [h1, hm, hrew2]
      have hcoef_pos : 0 < ε1 / (2 * (Nat.factorial r : ℝ)) := by positivity
      have h3 := mul_le_mul_of_nonneg_left h2 hcoef_pos.le
      have hsimp : ε1 / (2 * (Nat.factorial r : ℝ)) *
          (2 * (Nat.factorial r : ℝ) * C_tot / ε1 * Real.log L2) = C_tot * Real.log L2 := by
        field_simp [hε1.ne', hfac_pos.ne']
      linarith only [h3, hsimp]
    have hmain_ge : (1 / (2 * (Nat.factorial r : ℝ))) * L2 ^ r' ≤ main := by
      dsimp [main]
      have h2v : (1 / 2 : ℝ) ≤ 1 / (2 : ℝ) ^ varpi := by
        dsimp [varpi, KcOMS.varpiDef]; split_ifs <;> norm_num
      have hfac : (Nat.factorial r' : ℝ) ≤ (Nat.factorial r : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega : r' ≤ r)
      have hinv : 1 / (Nat.factorial r : ℝ) ≤ 1 / (Nat.factorial r' : ℝ) :=
        one_div_le_one_div_of_le (by positivity) hfac
      have h1 : (1 / 2 : ℝ) * (1 / (Nat.factorial r : ℝ)) ≤
          (1 / (2 : ℝ) ^ varpi) * (1 / (Nat.factorial r' : ℝ)) :=
        mul_le_mul h2v hinv (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hL2_pos.le r')
      have hlhs : (1 / 2 : ℝ) * (1 / (Nat.factorial r : ℝ)) * L2 ^ r' =
          (1 / (2 * (Nat.factorial r : ℝ))) * L2 ^ r' := by ring
      have hrhs : (1 / (2 : ℝ) ^ varpi) * (1 / (Nat.factorial r' : ℝ)) * L2 ^ r' =
          (1 / (2 : ℝ) ^ varpi) * L2 ^ r' / (Nat.factorial r' : ℝ) := by ring
      linarith only [h2, hlhs, hrhs]
    have hErr_le : C_tot * L2 ^ (r' - 1) * Real.log L2 ≤ ε1 * main := by
      have hL2_pow : L2 * L2 ^ (r' - 1) = L2 ^ r' := by
        rw [← pow_succ', show r' - 1 + 1 = r' by omega]
      have h1 := mul_le_mul_of_nonneg_right hCtot_log (pow_nonneg hL2_pos.le (r' - 1))
      have h2 := mul_le_mul_of_nonneg_left hmain_ge hε1.le
      have h3 : ε1 / (2 * (Nat.factorial r : ℝ)) * L2 * L2 ^ (r' - 1) =
          ε1 * ((1 / (2 * (Nat.factorial r : ℝ))) * L2 ^ r') := by
        rw [← hL2_pow]; ring
      linarith only [h1, h2, h3]
    have hcomb : Km * L2 ^ (r' - 1) * Real.log L2 / 4 +
        (((r + 1 : ℕ) : ℝ) ^ (K + 1) * (r : ℝ) * (2 : ℝ) ^ r * (KcOMS.AcConst r C0 + 1) +
          1303 * ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r) * L2 ^ (r' - 1) * Real.log L2 =
        C_tot * L2 ^ (r' - 1) * Real.log L2 := by
      dsimp [C_tot]; ring
    dsimp [Km] at hcomb
    have hmain_rew : (1 - betaNested K r' ϑ + ε1) * main =
        main - betaNested K r' ϑ * main + ε1 * main := by ring
    linarith only [hUp, hLo, hpart, hErr_le, hcomb, hmain_rew]

end
end KcOmegaNested
