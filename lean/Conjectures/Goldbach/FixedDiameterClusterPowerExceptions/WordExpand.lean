import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.WordPairs
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.AtomSet

/-!
For each pair of words, separate the local product at a prime into its
constant coefficient and a linear combination of at most two single
letters. Distributing the product indexes the result by the set of
primes where the nonconstant term was chosen.
-/

noncomputable section
namespace FixedCluster.Square
open Finset

variable {R K p : ℕ} {s d : Finset ℕ} {A : Finset ℤ} {h : Fin K → ℤ} {F : SlotWord K → ℝ}

def remainder (p : ℕ) (h : Fin K → ℤ) (a b : Option (Fin K)) (t : ℤ) : ℝ :=
  a.elim 1 (fun i => rp p (t-h i)) * b.elim 1 (fun i => rp p (t-h i)) - pair p a b

def expand (s d : Finset ℕ) (h : Fin K → ℤ) (F : SlotWord K → ℝ) (t : ℤ) : ℝ :=
  ∑ u ∈ words K s, ∑ v ∈ words K s,
    (F u * F v * core s d u v) * ∏ p ∈ d, remainder p h (u p) (v p) t

private theorem pair_sum (s : Finset ℕ) (h : Fin K → ℤ) (u v : SlotWord K) (t : ℤ) :
    wordMon s h u t * wordMon s h v t =
      ∑ d ∈ s.powerset, (∏ p ∈ d, remainder p h (u p) (v p) t) * core s d u v := by
  unfold core wordMon
  rw [← prod_add (fun p => remainder p h (u p) (v p) t)
    (fun p => pair p (u p) (v p)), ← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  exact (sub_add_cancel _ _).symm

theorem expand_sum (s : Finset ℕ) (h : Fin K → ℤ) (F : SlotWord K → ℝ) (t : ℤ) :
    (∑ u ∈ words K s, F u * wordMon s h u t)^2 = ∑ d ∈ s.powerset, expand s d h F t := by
  rw [sq, sum_mul_sum]
  unfold expand
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro u _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [mul_mul_mul_comm, pair_sum, mul_sum]
  apply sum_congr rfl
  intro d _
  ring

theorem expand_empty (s : Finset ℕ) (h : Fin K → ℤ) (F : SlotWord K → ℝ) (t : ℤ) :
    expand s ∅ h F t = ∑ u ∈ words K s, ∑ v ∈ words K s, F u * F v * core s ∅ u v := by
  simp [expand]

private theorem one_letter {x : ℤ} {c : ℝ} (hx : x ∈ A) (hc : |c| ≤ 1) :
    AtomSet {p} A 1 (fun t => c * rp p (t-x)) := by
  simpa using AtomSet.single (s := {p}) (A := A) (h := fun _ => x) (fun _ _ => hx) hc

private theorem remainder_atom (hp : p.Prime)
    (hsep : ∀ i j : Fin K, i ≠ j → ¬ (p : ℤ) ∣ h i - h j)
    {a b : Option (Fin K)}
    (ha : ∀ i, a = some i → h i ∈ A) (hb : ∀ i, b = some i → h i ∈ A) :
    AtomSet {p} A 2 (remainder p h a b) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : (0 : ℝ) < p - 1 := by linarith
  cases a with
  | none =>
    cases b with
    | none =>
      apply (AtomSet.zero {p} A (by norm_num : (0:ℝ) ≤ 2)).congr
      intro t
      simp [remainder, pair, diag]
    | some j =>
      have hA := one_letter (p := p) (hb j rfl) (by norm_num : |(1:ℝ)| ≤ 1)
      apply (hA.mono (by norm_num : (1:ℝ) ≤ 2)).congr
      intro t
      simp [remainder, pair]
  | some i =>
    cases b with
    | none =>
      have hA := one_letter (p := p) (ha i rfl) (by norm_num : |(1:ℝ)| ≤ 1)
      apply (hA.mono (by norm_num : (1:ℝ) ≤ 2)).congr
      intro t
      simp [remainder, pair]
    | some j =>
      by_cases hij : i = j
      · subst j
        have hc : |(-(((p:ℝ)-2) / (p-1)))| ≤ 1 := by
          rw [abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr h2) h1.le), div_le_one h1]
          linarith
        apply ((one_letter (p := p) (ha i rfl) hc).mono (by norm_num : (1:ℝ) ≤ 2)).congr
        intro t
        simp only [remainder, Option.elim_some, pair, ite_true, diag, Option.some_ne_none,
          ite_false, ← sq, rp_sq hp]
        ring
      · have hc : |1 / ((p:ℝ)-1)| ≤ 1 := by
          rw [abs_of_nonneg (div_nonneg zero_le_one h1.le), div_le_one h1]
          linarith
        have hA := (one_letter (p := p) (ha i rfl) hc).add (one_letter (hb j rfl) hc)
        apply (hA.mono (by norm_num : (1:ℝ) + 1 ≤ 2)).congr
        intro t
        have hn : ¬ (p : ℤ) ∣ (t-h i) - (t-h j) := by
          rw [show (t-h i) - (t-h j) = h j - h i by ring]
          exact hsep j i (Ne.symm hij)
        simp [remainder, pair, hij, rp_mul hp hn]
        ring

private theorem atom_prod {g : ℕ → ℤ → ℝ}
    (hg : ∀ p ∈ d, AtomSet {p} A 2 (g p)) :
    AtomSet d A (2^d.card) (fun t => ∏ p ∈ d, g p t) := by
  induction d using Finset.induction_on with
  | empty =>
    exact AtomSet.empty_iff.mpr ⟨1, by simp, by simp⟩
  | @insert p d hp ih =>
    have h1 := hg p (mem_insert_self _ _)
    have h2 := ih fun q hq => hg q (mem_insert_of_mem hq)
    have h3 := h1.mul_of_disjoint h2 (disjoint_singleton_left.mpr hp)
    simpa [hp, pow_succ'] using h3

theorem expand_atom (hd : d ⊆ s) (hs : ∀ p ∈ s, Nat.Prime p)
    (hsep : ∀ p ∈ s, ∀ i j : Fin K, i ≠ j → ¬ (p : ℤ) ∣ h i - h j)
    (hA : ∀ u ∈ words K s, F u ≠ 0 → ∀ p ∈ s, ∀ i, u p = some i → h i ∈ A) :
    AtomSet d A (total s d F * 2^d.card) (expand s d h F) := by
  unfold expand total
  simp only [sum_mul]
  apply AtomSet.sum
  intro u hu
  apply AtomSet.sum
  intro v hv
  by_cases hfu : F u = 0
  · simpa [hfu] using AtomSet.zero d A (le_refl 0)
  by_cases hfv : F v = 0
  · simpa [hfv] using AtomSet.zero d A (le_refl 0)
  apply AtomSet.scale
  apply atom_prod
  intro p hp
  have hps := hd hp
  exact remainder_atom (hs p hps) (hsep p hps)
    (hA u hu hfu p hps) (hA v hv hfv p hps)

private theorem empty_at_prime (hd : d ⊆ s) (hs : ∀ p ∈ s, Nat.Prime p)
    {u v : SlotWord K} (hu : wordProd s u ≤ R) (hv : wordProd s v ≤ R)
    (hbig : R^2 < ∏ p ∈ d, p) : ∃ p ∈ d, u p = none ∧ v p = none := by
  by_contra! hn
  have hdiv : (∏ p ∈ d, p) ∣ wordProd s u * wordProd s v := by
    unfold wordProd
    rw [← prod_mul_distrib]
    refine dvd_trans ?_ (prod_dvd_prod_of_subset d s _ hd)
    apply prod_dvd_prod_of_dvd
    intro p hp
    by_cases hu' : u p = none
    · simp [hu', hn p hp hu']
    · rw [ite_eq_right hu']
      exact dvd_mul_right _ _
  have hpos := Nat.mul_pos (wordProd_pos hs u) (wordProd_pos hs v)
  exact (not_le_of_gt hbig) ((Nat.le_of_dvd hpos hdiv).trans (by rw [sq]; exact Nat.mul_le_mul hu hv))

theorem expand_zero (h : Fin K → ℤ) (hd : d ⊆ s) (hs : ∀ p ∈ s, Nat.Prime p)
    (hF : ∀ u ∈ words K s, F u ≠ 0 → wordProd s u ≤ R)
    (hbig : R^2 < ∏ p ∈ d, p) (t : ℤ) : expand s d h F t = 0 := by
  unfold expand
  apply sum_eq_zero
  intro u hu
  apply sum_eq_zero
  intro v hv
  by_cases hfu : F u = 0
  · simp [hfu]
  by_cases hfv : F v = 0
  · simp [hfv]
  obtain ⟨p,hp,hpu,hpv⟩ := empty_at_prime hd hs (hF u hu hfu) (hF v hv hfv) hbig
  refine mul_eq_zero_of_right _ (prod_eq_zero hp ?_)
  simp [hpu, hpv, remainder, pair, diag]

end FixedCluster.Square
