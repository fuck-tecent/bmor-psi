import Mathlib

namespace ShSSokB

open Finset

def Z {m : ℕ} (adj : Fin m → Fin m → Bool) (p : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  Finset.sum (S.powerset.filter (fun T => ∀ u ∈ T, ∀ v ∈ T, adj u v = false))
    (fun T => (-1 : ℝ) ^ T.card * Finset.prod T (fun v => p v))

def av {m N : ℕ} (A : Fin m → Finset (Fin N)) (S : Finset (Fin m)) : Finset (Fin N) :=
  Finset.univ.filter (fun ω => ∀ u ∈ S, ω ∉ A u)

def mu {m N : ℕ} (μ : Fin N → ℝ) (A : Fin m → Finset (Fin N)) (S : Finset (Fin m)) : ℝ :=
  ∑ ω ∈ av A S, μ ω

lemma Z_ite {m : ℕ} (adj : Fin m → Fin m → Bool) (p : Fin m → ℝ) (S : Finset (Fin m)) :
    Z adj p S = ∑ T ∈ S.powerset, if (∀ u ∈ T, ∀ v ∈ T, adj u v = false) then
      (-1 : ℝ) ^ T.card * Finset.prod T (fun v => p v) else 0 := by
  unfold Z
  rw [Finset.sum_filter]

lemma Z_empty {m : ℕ} (adj : Fin m → Fin m → Bool) (p : Fin m → ℝ) :
    Z adj p ∅ = 1 := by
  rw [Z_ite]
  simp

lemma indep_insert {m : ℕ} (adj : Fin m → Fin m → Bool) (hsym : ∀ u v, adj u v = adj v u)
    (hself : ∀ v, adj v v = false) (v : Fin m) (t : Finset (Fin m)) :
    (∀ u ∈ insert v t, ∀ w ∈ insert v t, adj u w = false) ↔
      ((∀ u ∈ t, ∀ w ∈ t, adj u w = false) ∧ ∀ u ∈ t, adj v u = false) := by
  constructor
  · intro h
    refine ⟨fun u hu w hw => h u (mem_insert_of_mem hu) w (mem_insert_of_mem hw), ?_⟩
    intro u hu
    exact h v (mem_insert_self v t) u (mem_insert_of_mem hu)
  · rintro ⟨h1, h2⟩ u hu w hw
    rcases mem_insert.mp hu with hu' | hu'
    · rcases mem_insert.mp hw with hw' | hw'
      · rw [hu', hw']; exact hself v
      · rw [hu']; exact h2 w hw'
    · rcases mem_insert.mp hw with hw' | hw'
      · rw [hw', hsym]; exact h2 u hu'
      · exact h1 u hu' w hw'

lemma Z_insert {m : ℕ} (adj : Fin m → Fin m → Bool) (hsym : ∀ u v, adj u v = adj v u)
    (hself : ∀ v, adj v v = false) (p : Fin m → ℝ) (v : Fin m) (S : Finset (Fin m))
    (hv : v ∉ S) :
    Z adj p (insert v S) = Z adj p S - p v * Z adj p (S.filter (fun u => adj v u = false)) := by
  rw [Z_ite, Z_ite, Z_ite, Finset.sum_powerset_insert hv]
  rw [sub_eq_add_neg]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  have hsub : (S.filter (fun u => adj v u = false)).powerset ⊆ S.powerset := by
    intro t ht
    rw [mem_powerset] at ht ⊢
    exact ht.trans (filter_subset _ _)
  refine (Finset.sum_subset (M := ℝ) hsub ?_).symm.trans ?_
  · intro t ht hnt
    rw [mem_powerset] at ht hnt
    rw [if_neg]
    rw [indep_insert adj hsym hself]
    rintro ⟨_, h2⟩
    apply hnt
    intro u hu
    rw [mem_filter]
    exact ⟨ht hu, h2 u hu⟩
  · apply Finset.sum_congr rfl
    intro t ht
    rw [mem_powerset] at ht
    have hvt : v ∉ t := fun h => hv (ht h |> fun h' => (mem_filter.mp h').1)
    have h2 : ∀ u ∈ t, adj v u = false := fun u hu => (mem_filter.mp (ht hu)).2
    have hiff := indep_insert adj hsym hself v t
    by_cases h1 : (∀ u ∈ t, ∀ w ∈ t, adj u w = false)
    · rw [if_pos (hiff.mpr ⟨h1, h2⟩), if_pos h1, card_insert_of_notMem hvt,
        prod_insert hvt, pow_succ]
      ring
    · rw [if_neg (fun h => h1 (hiff.mp h).1), if_neg h1]
      ring

lemma mu_insert {m N : ℕ} (μ : Fin N → ℝ) (A : Fin m → Finset (Fin N)) (v : Fin m)
    (S : Finset (Fin m)) :
    mu μ A S = mu μ A (insert v S) + ∑ ω ∈ A v ∩ av A S, μ ω := by
  unfold mu
  rw [← Finset.sum_sdiff (inter_subset_right : A v ∩ av A S ⊆ av A S)]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext ω
  simp only [av, mem_sdiff, mem_filter, mem_univ, true_and, mem_inter, forall_mem_insert]
  tauto

lemma av_anti {m N : ℕ} (A : Fin m → Finset (Fin N)) {R S : Finset (Fin m)} (h : R ⊆ S) :
    av A S ⊆ av A R := by
  intro ω hω
  simp only [av, mem_filter, mem_univ, true_and] at hω ⊢
  exact fun u hu => hω u (h hu)

lemma mu_nonneg {m N : ℕ} (μ : Fin N → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (A : Fin m → Finset (Fin N))
    (S : Finset (Fin m)) : 0 ≤ mu μ A S :=
  Finset.sum_nonneg (fun ω _ => hμ ω)

theorem claim {m N : ℕ} (adj : Fin m → Fin m → Bool) (hsym : ∀ u v, adj u v = adj v u)
    (hself : ∀ v, adj v v = false) (p : Fin m → ℝ) (hp : ∀ v, 0 ≤ p v)
    (hZ : ∀ S, 0 < Z adj p S) (μ : Fin N → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (A : Fin m → Finset (Fin N))
    (hA : ∀ (v : Fin m) (S : Finset (Fin m)), (∀ u ∈ S, u ≠ v ∧ adj v u = false) →
      ∑ ω ∈ A v ∩ av A S, μ ω ≤ p v * ∑ ω ∈ av A S, μ ω) :
    ∀ k, ∀ S : Finset (Fin m), S.card = k → ∀ R ⊆ S,
      Z adj p S * mu μ A R ≤ Z adj p R * mu μ A S := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S hk R hRS
  by_cases hRe : R = S
  · subst hRe; exact le_refl _
  have hss : R ⊂ S := lt_of_le_of_ne hRS hRe
  obtain ⟨v, hvS, hvR⟩ := exists_of_ssubset hss
  set S' := S.erase v with hS'
  have hvS' : v ∉ S' := notMem_erase v S
  have hSeq : S = insert v S' := (insert_erase hvS).symm
  have hcard : S'.card < k := by
    rw [hS', card_erase_of_mem hvS, ← hk]
    exact Nat.sub_lt (card_pos.mpr ⟨v, hvS⟩) Nat.one_pos
  have hRS' : R ⊆ S' := by
    intro u hu
    rw [hS', mem_erase]
    exact ⟨fun h => hvR (h ▸ hu), hRS hu⟩
  set R₀ := S'.filter (fun u => adj v u = false) with hR₀
  have hR₀S' : R₀ ⊆ S' := filter_subset _ _
  -- IH instances
  have ih1 := ih S'.card hcard S' rfl R₀ hR₀S'
  have ih2 := ih S'.card hcard S' rfl R hRS'
  -- Z recursion and mu split
  have hZS : Z adj p S = Z adj p S' - p v * Z adj p R₀ := by
    rw [hSeq]; exact Z_insert adj hsym hself p v S' hvS'
  have hmuS : mu μ A S' = mu μ A S + ∑ ω ∈ A v ∩ av A S', μ ω := by
    rw [hSeq]; exact mu_insert μ A v S'
  have hX1 : ∑ ω ∈ A v ∩ av A S', μ ω ≤ ∑ ω ∈ A v ∩ av A R₀, μ ω := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact inter_subset_inter_left (av_anti A hR₀S')
    · intro ω _ _; exact hμ ω
  have hX2 : ∑ ω ∈ A v ∩ av A R₀, μ ω ≤ p v * mu μ A R₀ := by
    apply hA v R₀
    intro u hu
    rw [hR₀, mem_filter] at hu
    exact ⟨fun h => hvS' (h ▸ hu.1), hu.2⟩
  have hZS'pos := hZ S'
  have hZRnn := (hZ R).le
  have hZSnn := (hZ S).le
  have hpv := hp v
  have hmuS'nn := mu_nonneg μ hμ A S'
  -- step inequality
  have step : Z adj p S * mu μ A S' ≤ Z adj p S' * mu μ A S := by
    have e1 := mul_le_mul_of_nonneg_left (hX1.trans hX2) hZS'pos.le
    have e2 := mul_le_mul_of_nonneg_left ih1 hpv
    rw [hZS]
    nlinarith
  have c1 := mul_le_mul_of_nonneg_left step hZRnn
  have c2 := mul_le_mul_of_nonneg_left ih2 hZSnn
  have key : Z adj p S' * (Z adj p S * mu μ A R) ≤ Z adj p S' * (Z adj p R * mu μ A S) := by
    nlinarith
  exact le_of_mul_le_mul_left key hZS'pos

end ShSSokB

theorem Conjectures.Goldbach.ShearerScottSokalIndependentSet : (∀ (m N : ℕ) (adj : Fin m → Fin m → Bool), (∀ u v : Fin m, adj u v = adj v u) → (∀ v : Fin m, adj v v = false) → ∀ (p : Fin m → ℝ), (∀ v : Fin m, 0 ≤ p v) → let indepPoly : Finset (Fin m) → ℝ := fun S => Finset.sum (S.powerset.filter (fun T => ∀ u ∈ T, ∀ v ∈ T, adj u v = false)) (fun T => (-1 : ℝ) ^ T.card * Finset.prod T (fun v => p v)); (∀ S : Finset (Fin m), 0 < indepPoly S) → ∀ (μ : Fin N → ℝ), (∀ ω : Fin N, 0 ≤ μ ω) → (Finset.sum Finset.univ μ = 1) → ∀ (A : Fin m → Finset (Fin N)), let avoid : Finset (Fin m) → Finset (Fin N) := fun S => Finset.univ.filter (fun ω => ∀ u ∈ S, ω ∉ A u); (∀ (v : Fin m) (S : Finset (Fin m)), (∀ u ∈ S, u ≠ v ∧ adj v u = false) → Finset.sum (A v ∩ avoid S) μ ≤ p v * Finset.sum (avoid S) μ) → indepPoly Finset.univ ≤ Finset.sum (avoid Finset.univ) μ) := by
  intro m N adj hsym hself p hp indepPoly hZ μ hμ hsum A avoid hA
  have hZ' : ∀ S, 0 < ShSSokB.Z adj p S := fun S => hZ S
  have hA' : ∀ (v : Fin m) (S : Finset (Fin m)), (∀ u ∈ S, u ≠ v ∧ adj v u = false) →
      ∑ ω ∈ A v ∩ ShSSokB.av A S, μ ω ≤ p v * ∑ ω ∈ ShSSokB.av A S, μ ω := fun v S h => hA v S h
  have hc := ShSSokB.claim adj hsym hself p hp hZ' μ hμ A hA' _ Finset.univ rfl ∅
    (Finset.empty_subset _)
  have hmu0 : ShSSokB.mu μ A ∅ = 1 := by
    unfold ShSSokB.mu ShSSokB.av
    simpa using hsum
  rw [ShSSokB.Z_empty, hmu0, mul_one, one_mul] at hc
  exact hc
