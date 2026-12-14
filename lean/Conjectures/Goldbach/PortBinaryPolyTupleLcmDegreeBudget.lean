import Mathlib

/- Port of `L-goldbach-port-binary-poly-tuple-lcm-degree-budget`. -/

namespace PortDB

open Polynomial UniqueFactorizationMonoid

variable {K : Type*} [Field K] [DecidableEq K]

/-- Degree of a product of powers of monic polynomials. -/
private lemma natDegree_prod_pow (U : Finset K[X]) (m : K[X] → ℕ) (hm : ∀ P ∈ U, P.Monic) :
    (∏ P ∈ U, P ^ m P).natDegree = ∑ P ∈ U, m P * P.natDegree := by
  rw [natDegree_prod_of_monic _ _ (fun P hP => (hm P hP).pow _)]
  exact Finset.sum_congr rfl (fun P _ => natDegree_pow _ _)

/-- A monic polynomial is the product of its normalized prime factors. -/
private lemma eq_prod_normalizedFactors {f : K[X]} (hf : f.Monic) :
    f = ∏ P ∈ (normalizedFactors f).toFinset, P ^ (normalizedFactors f).count P := by
  have hprod : (normalizedFactors f).prod = f := by
    have h := leadingCoeff_mul_prod_normalizedFactors f
    rw [hf.leadingCoeff, map_one, one_mul] at h
    exact h
  calc f = (normalizedFactors f).prod := hprod.symm
    _ = ∏ P ∈ (normalizedFactors f).toFinset, P ^ (normalizedFactors f).count P := by
          rw [Finset.prod_multiset_count_of_subset _ _ (Finset.Subset.refl _)]

/-- Degree of a monic polynomial as a sum over its normalized prime factors. -/
private lemma natDegree_eq_sum_count {f : K[X]} (hf : f.Monic) :
    f.natDegree = ∑ P ∈ (normalizedFactors f).toFinset,
      (normalizedFactors f).count P * P.natDegree := by
  rw [congrArg Polynomial.natDegree (eq_prod_normalizedFactors hf),
    natDegree_prod_pow _ _ (fun P hP =>
      ((Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp (Multiset.mem_toFinset.mp hP)).2.1)]

/-- Extend the product formula to a finset containing the support. -/
private lemma eq_prod_of_subset {f : K[X]} (hf : f.Monic) {U : Finset K[X]}
    (hsub : (normalizedFactors f).toFinset ⊆ U) :
    f = ∏ P ∈ U, P ^ (normalizedFactors f).count P := by
  calc f = ∏ P ∈ (normalizedFactors f).toFinset, P ^ (normalizedFactors f).count P :=
        eq_prod_normalizedFactors hf
    _ = ∏ P ∈ U, P ^ (normalizedFactors f).count P :=
        Finset.prod_subset hsub (fun P _ hP => by
          rw [Multiset.count_eq_zero.mpr (fun hmem => hP (Multiset.mem_toFinset.mpr hmem)),
            pow_zero])

/-- Extend the degree formula to a finset containing the support. -/
private lemma natDegree_eq_sum_of_subset {f : K[X]} (hf : f.Monic) {U : Finset K[X]}
    (hsub : (normalizedFactors f).toFinset ⊆ U) :
    f.natDegree = ∑ P ∈ U, (normalizedFactors f).count P * P.natDegree := by
  calc f.natDegree = ∑ P ∈ (normalizedFactors f).toFinset,
        (normalizedFactors f).count P * P.natDegree := natDegree_eq_sum_count hf
    _ = ∑ P ∈ U, (normalizedFactors f).count P * P.natDegree :=
        Finset.sum_subset hsub (fun P _ hP => by
          rw [Multiset.count_eq_zero.mpr (fun hmem => hP (Multiset.mem_toFinset.mpr hmem)),
            zero_mul])

/-- Pointwise combinatorial bound: the sum of the coordinates is at most the maximum
plus the sum over unordered pairs of the pairwise minima. -/
private lemma sum_le_sup_add_pairs {n : ℕ} (e : Fin n → ℕ) :
    (∑ i, e i) ≤ Finset.univ.sup e +
      ∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin n))).filter
          (fun p : Fin n × Fin n => p.1 < p.2), min (e p.1) (e p.2) := by
  classical
  by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin n))) hne e
    have h1 : (∑ i, e i) = e i₀ + ∑ i ∈ Finset.univ.erase i₀, e i := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
      ring
    have h2 : (∑ i ∈ Finset.univ.erase i₀, e i) =
        ∑ i ∈ Finset.univ.erase i₀, min (e i) (e i₀) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hle : e i ≤ e i₀ := by
        rw [← hi₀]
        exact Finset.le_sup (s := (Finset.univ : Finset (Fin n))) (f := e) (Finset.mem_univ i)
      exact (min_eq_left hle).symm
    have h3 : (∑ i ∈ Finset.univ.erase i₀, min (e i) (e i₀)) ≤
        ∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin n))).filter (fun p : Fin n × Fin n => p.1 < p.2),
          min (e p.1) (e p.2) := by
      set S : Finset (Fin n) := Finset.univ.erase i₀ with hS
      set φ : Fin n → Fin n × Fin n := fun a => if a < i₀ then (a, i₀) else (i₀, a) with hφ
      have hφinj : ∀ a ∈ S, ∀ b ∈ S, φ a = φ b → a = b := by
        intro a ha b hb hab
        have hai : a ≠ i₀ := Finset.ne_of_mem_erase ha
        have hbi : b ≠ i₀ := Finset.ne_of_mem_erase hb
        simp only [hφ] at hab
        by_cases ha' : a < i₀ <;> by_cases hb' : b < i₀
        · rw [if_pos ha', if_pos hb'] at hab
          injection hab with h _
        · rw [if_pos ha', if_neg hb'] at hab
          injection hab with h _
          exact absurd h hai
        · rw [if_neg ha', if_pos hb'] at hab
          injection hab with h _
          exact absurd h.symm hbi
        · rw [if_neg ha', if_neg hb'] at hab
          injection hab with _ h
      have hsub : S.image φ ⊆
          (Finset.univ ×ˢ (Finset.univ : Finset (Fin n))).filter (fun p : Fin n × Fin n => p.1 < p.2) := by
        intro p hp
        obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hp
        have hai : a ≠ i₀ := Finset.ne_of_mem_erase haS
        simp only [hφ, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        split
        · assumption
        · next h => exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hai)
      have hval : ∀ a ∈ S, min (e (φ a).1) (e (φ a).2) = min (e a) (e i₀) := by
        intro a ha
        simp only [hφ]
        split
        · rfl
        · exact min_comm _ _
      calc (∑ i ∈ S, min (e i) (e i₀))
          = ∑ a ∈ S, min (e (φ a).1) (e (φ a).2) := by
            exact Finset.sum_congr rfl (fun a ha => (hval a ha).symm)
        _ = ∑ p ∈ S.image φ, min (e p.1) (e p.2) := by
            rw [Finset.sum_image hφinj]
        _ ≤ ∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin n))).filter (fun p : Fin n × Fin n => p.1 < p.2),
              min (e p.1) (e p.2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    calc (∑ i, e i) = e i₀ + ∑ i ∈ Finset.univ.erase i₀, e i := h1
      _ = Finset.univ.sup e + ∑ i ∈ Finset.univ.erase i₀, min (e i) (e i₀) := by
          rw [hi₀, h2]
      _ ≤ Finset.univ.sup e +
            ∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin n))).filter (fun p : Fin n × Fin n => p.1 < p.2),
              min (e p.1) (e p.2) :=
          Nat.add_le_add_left h3 _
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

end PortDB

namespace PortDB

open Polynomial UniqueFactorizationMonoid

/-- The lcm-type product of a tuple of monic polynomials has degree at most the sum of
their degrees, and the deficit is bounded by the pairwise gcd degrees. -/
private lemma tuple_lcm_degree_budget (L : ℕ) (h d : Fin L → (ZMod 2)[X])
    (hinj : Function.Injective h)
    (hpack : (∀ i, (d i).Monic) ∧ ∃ r : (ZMod 2)[X], ∀ i, (d i) ^ 2 ∣ r + h i) :
    let indices : Finset (Fin L) := Finset.univ
    let support := fun f : (ZMod 2)[X] => (normalizedFactors f).toFinset
    let mult := fun f P : (ZMod 2)[X] => (normalizedFactors f).count P
    let D := ∏ P ∈ indices.biUnion (fun i => support (d i)),
      P ^ (indices.sup (fun i => mult (d i) P))
    let B := ∑ p ∈ (indices ×ˢ indices).filter (fun p : Fin L × Fin L => p.1 < p.2),
      (h p.1 + h p.2).natDegree / 2
    (∑ i : Fin L, (d i).natDegree) ≤ D.natDegree + B := by
  classical
  obtain ⟨hdmonic, r, hrdvd⟩ := hpack
  dsimp only
  set U : Finset (ZMod 2)[X] := Finset.univ.biUnion (fun i => (normalizedFactors (d i)).toFinset)
    with hU
  set e : Fin L → (ZMod 2)[X] → ℕ := fun i P => (normalizedFactors (d i)).count P with he
  set D : (ZMod 2)[X] := ∏ P ∈ U, P ^ (Finset.univ.sup (fun i => e i P)) with hDdef
  set B : ℕ := ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
    (fun p : Fin L × Fin L => p.1 < p.2), (h p.1 + h p.2).natDegree / 2 with hBdef
  have hsub : ∀ i, (normalizedFactors (d i)).toFinset ⊆ U := by
    intro i
    exact Finset.subset_biUnion_of_mem (fun i => (normalizedFactors (d i)).toFinset)
      (Finset.mem_univ i)
  have hmono : ∀ P ∈ U, P.Monic := by
    intro P hP
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hP
    exact ((Polynomial.mem_normalizedFactors_iff (hdmonic i).ne_zero).mp
      (Multiset.mem_toFinset.mp hi)).2.1
  -- degree of each d i as a sum over U
  have hdeg : ∀ i, (d i).natDegree = ∑ P ∈ U, e i P * P.natDegree := by
    intro i
    exact natDegree_eq_sum_of_subset (hdmonic i) (hsub i)
  -- total degree as a sum over U
  have hsum : (∑ i, (d i).natDegree) = ∑ P ∈ U, (∑ i, e i P) * P.natDegree := by
    calc (∑ i, (d i).natDegree) = ∑ i, ∑ P ∈ U, e i P * P.natDegree := by
          exact Finset.sum_congr rfl (fun i _ => hdeg i)
      _ = ∑ P ∈ U, ∑ i, e i P * P.natDegree := Finset.sum_comm
      _ = ∑ P ∈ U, (∑ i, e i P) * P.natDegree := by
          exact Finset.sum_congr rfl (fun P _ => (Finset.sum_mul _ _ _).symm)
  -- degree of D
  have hDdeg : D.natDegree = ∑ P ∈ U, (Finset.univ.sup (fun i => e i P)) * P.natDegree := by
    rw [hDdef]
    exact natDegree_prod_pow U _ hmono
  -- pointwise comparison
  have hPle : ∀ P ∈ U, (∑ i, e i P) ≤ (Finset.univ.sup (fun i => e i P)) +
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin L × Fin L => p.1 < p.2),
        min (e p.1 P) (e p.2 P) := by
    intro P _
    exact sum_le_sup_add_pairs (fun i => e i P)
  -- pair bound
  have hpair : ∀ p ∈ (Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin L × Fin L => p.1 < p.2),
      (∑ P ∈ U, min (e p.1 P) (e p.2 P) * P.natDegree) ≤
        (h p.1 + h p.2).natDegree / 2 := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨-, hlt⟩ := hp
    set G : (ZMod 2)[X] := ∏ P ∈ U, P ^ min (e p.1 P) (e p.2 P) with hGdef
    have hGdeg : G.natDegree = ∑ P ∈ U, min (e p.1 P) (e p.2 P) * P.natDegree := by
      rw [hGdef]
      exact natDegree_prod_pow U _ hmono
    have hdvd1 : G ∣ d p.1 := by
      rw [eq_prod_of_subset (hdmonic p.1) (hsub p.1)]
      change (∏ P ∈ U, P ^ min (e p.1 P) (e p.2 P)) ∣ ∏ P ∈ U, P ^ e p.1 P
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun P _ => pow_dvd_pow P (min_le_left _ _))
    have hdvd2 : G ∣ d p.2 := by
      rw [eq_prod_of_subset (hdmonic p.2) (hsub p.2)]
      change (∏ P ∈ U, P ^ min (e p.1 P) (e p.2 P)) ∣ ∏ P ∈ U, P ^ e p.2 P
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun P _ => pow_dvd_pow P (min_le_right _ _))
    have hchar : h p.1 - h p.2 = h p.1 + h p.2 := by
      rw [CharTwo.sub_eq_add]
    have hne : h p.1 + h p.2 ≠ 0 := by
      intro hz
      have hz' : h p.1 - h p.2 = 0 := by rw [hchar]; exact hz
      have hEq : h p.1 = h p.2 := sub_eq_zero.mp hz'
      exact absurd (hinj hEq) (ne_of_lt hlt)
    have hsq' : G ^ 2 ∣ h p.1 + h p.2 := by
      rw [← hchar]
      have h1 : G ^ 2 ∣ (d p.1) ^ 2 := pow_dvd_pow_of_dvd hdvd1 2
      have h2 : G ^ 2 ∣ (d p.2) ^ 2 := pow_dvd_pow_of_dvd hdvd2 2
      have h3 : G ^ 2 ∣ (r + h p.1) - (r + h p.2) :=
        dvd_sub (dvd_trans h1 (hrdvd p.1)) (dvd_trans h2 (hrdvd p.2))
      rwa [add_sub_add_left_eq_sub] at h3
    have hle := natDegree_le_of_dvd hsq' hne
    rw [natDegree_pow] at hle
    rw [← hGdeg]
    omega
  -- assemble
  have hstep : (∑ i, (d i).natDegree) ≤
      ∑ P ∈ U, ((Finset.univ.sup (fun i => e i P)) +
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin L × Fin L => p.1 < p.2),
          min (e p.1 P) (e p.2 P)) * P.natDegree := by
    rw [hsum]
    exact Finset.sum_le_sum (fun P hP => Nat.mul_le_mul_right _ (hPle P hP))
  have hexp : (∑ P ∈ U, ((Finset.univ.sup (fun i => e i P)) +
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin L × Fin L => p.1 < p.2),
          min (e p.1 P) (e p.2 P)) * P.natDegree)
      = (∑ P ∈ U, (Finset.univ.sup (fun i => e i P)) * P.natDegree) +
        ∑ P ∈ U, (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin L × Fin L => p.1 < p.2), min (e p.1 P) (e p.2 P)) * P.natDegree := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun P _ => add_mul _ _ _)
  have hswap : (∑ P ∈ U, (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin L × Fin L => p.1 < p.2), min (e p.1 P) (e p.2 P)) * P.natDegree)
      = ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin L × Fin L => p.1 < p.2),
          ∑ P ∈ U, min (e p.1 P) (e p.2 P) * P.natDegree := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  have hBbound : (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin L × Fin L => p.1 < p.2),
        ∑ P ∈ U, min (e p.1 P) (e p.2 P) * P.natDegree) ≤ B := by
    rw [hBdef]
    exact Finset.sum_le_sum hpair
  calc (∑ i, (d i).natDegree)
      ≤ ∑ P ∈ U, ((Finset.univ.sup (fun i => e i P)) +
          ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin L × Fin L => p.1 < p.2),
            min (e p.1 P) (e p.2 P)) * P.natDegree := hstep
    _ = (∑ P ∈ U, (Finset.univ.sup (fun i => e i P)) * P.natDegree) +
          ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin L × Fin L => p.1 < p.2),
            ∑ P ∈ U, min (e p.1 P) (e p.2 P) * P.natDegree := by rw [hexp, hswap]
    _ ≤ D.natDegree + B := by
          rw [← hDdeg]
          exact Nat.add_le_add_left hBbound _

end PortDB

theorem Conjectures.Goldbach.PortBinaryPolyTupleLcmDegreeBudget : (by
  classical
  exact
    ∀ (L : ℕ) (h d : Fin L → Polynomial (ZMod 2)),
      Function.Injective h →
      ((∀ i, (d i).Monic) ∧ ∃ r : Polynomial (ZMod 2), ∀ i, (d i) ^ 2 ∣ r + h i) →
      let indices : Finset (Fin L) := Finset.univ
      let support := fun f : Polynomial (ZMod 2) => (UniqueFactorizationMonoid.normalizedFactors f).toFinset
      let mult := fun f P : Polynomial (ZMod 2) => (UniqueFactorizationMonoid.normalizedFactors f).count P
      let D := ∏ P ∈ indices.biUnion (fun i => support (d i)), P ^ (indices.sup (fun i => mult (d i) P))
      let B := ∑ p ∈ (indices ×ˢ indices).filter (fun p => p.1 < p.2),
        (h p.1 + h p.2).natDegree / 2
      (∑ i : Fin L, (d i).natDegree) ≤ D.natDegree + B) := by
  classical
  exact PortDB.tuple_lcm_degree_budget
