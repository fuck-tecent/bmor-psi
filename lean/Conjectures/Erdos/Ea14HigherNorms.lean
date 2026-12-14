import Mathlib

namespace HigherNorms

noncomputable def cost (X : ℝ) (m : ℕ) : ℝ := by
  classical
  exact (∑ j ∈ Finset.Icc 1 ⌊X⌋₊,
      if m ^ j ≤ ⌊X⌋₊ then Real.log (m : ℝ) else 0) -
      if m.Prime then Real.log (m : ℝ) else 0

lemma estimate {X : ℝ} (hX : 3 ≤ X) {p f : ℕ} (hp : p.Prime) (hf : 0 < f)
    (hm : p^f ≤ ⌊X⌋₊) :
    0 ≤ cost X (p^f) ∧ cost X (p^f) ≤ Real.log (2*X) ∧
      (cost X (p^f) ≠ 0 → p ≤ ⌊Real.sqrt X⌋₊) := by
  classical
  let m := p^f
  have ht : 1 < m := one_lt_pow₀ hp.one_lt hf.ne'
  have hx : 0 ≤ X := by linarith
  have hlog : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast ht.le)
  let s := (Finset.Icc 1 ⌊X⌋₊).filter (fun j => m^j ≤ ⌊X⌋₊)
  have hs : 1 ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_Icc, pow_one]
    exact ⟨⟨le_rfl,ht.le.trans hm⟩,hm⟩
  have hc : cost X m = (s.card : ℝ)*Real.log m - if m.Prime then Real.log m else 0 := by
    unfold cost
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hn := Finset.card_pos.mpr (show s.Nonempty from ⟨1,hs⟩)
  have he : 1 ≤ (s.card : ℝ) := by exact_mod_cast hn
  let j := s.max' ⟨1,hs⟩
  have hj : j ∈ s := Finset.max'_mem _ _
  have hj' := (Finset.mem_filter.mp hj).2
  have hk : s.card ≤ j := by
    have hsub : s ⊆ Finset.Icc 1 j := fun i hi => Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1, Finset.le_max' s i hi⟩
    simpa using Finset.card_le_card hsub
  change 0 ≤ cost X m ∧ cost X m ≤ _ ∧ (cost X m ≠ 0 → _)
  rw [hc]
  refine ⟨?_,?_,?_⟩
  · split
    · exact sub_nonneg.mpr (le_mul_of_one_le_left hlog he)
    · rw [sub_zero];exact mul_nonneg (by positivity) hlog
  · calc
      _ ≤ (s.card : ℝ)*Real.log m := sub_le_self _ (by split <;> simp [hlog])
      _ ≤ (j:ℝ)*Real.log m := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hlog
      _ = Real.log ((m:ℝ)^j) := (Real.log_pow _ _).symm
      _ ≤ Real.log (2*X) := by
        have hm' : 0 < m := by omega
        apply Real.log_le_log (by positivity)
        have hle : (m:ℝ)^j ≤ X := (show (m:ℝ)^j ≤ (⌊X⌋₊:ℝ) by exact_mod_cast hj').trans (Nat.floor_le hx)
        linarith
  · intro hne
    have hj1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
    have hfj : 2 ≤ f*j := by
      by_contra! e
      have hf1 : f = 1 := by nlinarith
      have hj2 : j = 1 := by nlinarith
      have hm' : m = p := by simp [m,hf1]
      have hs' : s.card = 1 := by omega
      exact hne (by rw [hs',hm',ite_eq_left hp];simp)
    have hle : p^2 ≤ ⌊X⌋₊ := (Nat.pow_le_pow_right hp.pos hfj).trans (by rw [pow_mul];exact hj')
    exact Nat.le_floor ((Real.le_sqrt (by positivity) hx).mpr
      ((show (p:ℝ)^2 ≤ (⌊X⌋₊:ℝ) by exact_mod_cast hle).trans (Nat.floor_le hx)))


open NumberField IsDedekindDomain

lemma count (K : Type) [Field K] [NumberField K] (Y : ℕ)
    (Q : Finset (Ideal (RingOfIntegers K)))
    (hq : ∀ I ∈ Q, I.IsPrime ∧ ∃ p : ℕ, p.Prime ∧ p ≤ Y ∧ (p : RingOfIntegers K) ∈ I) :
    Q.card ≤ Module.finrank ℚ K * Y := by
  classical
  let s := (Finset.Icc 1 Y).filter Nat.Prime
  let t := fun p : ℕ => Ideal.span ({(p : ℤ)} : Set ℤ)
  let F := fun p => primesOverFinset (t p) (RingOfIntegers K)
  have aux (p : ℕ) (hp : p.Prime) : t p ≠ ⊥ ∧ (t p).IsMaximal := by
    have h := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
    have hn : t p ≠ ⊥ := by simp [t,hp.ne_zero]
    exact ⟨hn,h.isMaximal hn⟩
  have hsub : Q ⊆ s.biUnion F := by
    intro I hi
    obtain ⟨hI,p,hp,hy,hpi⟩ := hq I hi
    obtain ⟨hn,hm⟩ := aux p hp
    refine Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,hy⟩,hp⟩,?_⟩
    refine (mem_primesOverFinset_iff hn _).mpr ⟨hI,⟨hm.eq_of_le ?_ ?_⟩⟩
    · exact (Ideal.comap_isPrime (algebraMap ℤ (RingOfIntegers K)) I).ne_top
    · unfold t; rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_under]
      simpa using hpi
  have hcard (p) (hp : p ∈ s) : (F p).card ≤ Module.finrank ℚ K := by
    obtain ⟨hn,hm⟩ := aux p (Finset.mem_filter.mp hp).2
    exact Ideal.card_primesOverFinset_le_finrank (RingOfIntegers K) ℚ K hn
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum hcard).trans ?_))
  have hs : s.card ≤ Y := by simpa using (Finset.card_filter_le (Finset.Icc 1 Y) Nat.Prime)
  rw [Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ hs

end HigherNorms

open HigherNorms

theorem Conjectures.Erdos.Ea14HigherNorms : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [Field K] [NumberField K] (X : ℝ), 3 ≤ X →
    let d := (Module.finrank ℚ K : ℝ)
    let S : Finset (Ideal (NumberField.RingOfIntegers K)) :=
      (Ring.HasFiniteQuotients.finite_absNorm_le ⌊X⌋₊).toFinset
    let P := S.filter (fun I => I ≠ ⊥ ∧ I.IsPrime)
    let ψ := ∑ I ∈ P, ∑ j ∈ Finset.Icc 1 ⌊X⌋₊,
      if I.absNorm ^ j ≤ ⌊X⌋₊ then Real.log (I.absNorm : ℝ) else 0
    let θ := ∑ I ∈ P, if I.absNorm.Prime then Real.log (I.absNorm : ℝ) else 0
    0 ≤ ψ - θ ∧ ψ - θ ≤ C * d * Real.sqrt X * Real.log (2*X)) := by
  classical
  refine ⟨1,zero_lt_one,?_⟩
  intro K _ _ X hX d S P ψ θ
  let w := fun I : Ideal (NumberField.RingOfIntegers K) => cost X I.absNorm
  have hw (I) (hi : I ∈ P) : 0 ≤ w I ∧ w I ≤ Real.log (2*X) ∧
      (w I ≠ 0 → I.IsPrime ∧ ∃ p : ℕ, p.Prime ∧ p ≤ ⌊Real.sqrt X⌋₊ ∧
        (p : NumberField.RingOfIntegers K) ∈ I) := by
    obtain ⟨hs,hn,hp⟩ := Finset.mem_filter.mp hi
    have hm : I.absNorm ≤ ⌊X⌋₊ := (Set.Finite.mem_toFinset _).mp hs
    haveI : I.IsMaximal := hp.isMaximal hn
    obtain ⟨p,f,hf,hpi,hpr,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow I
    unfold w
    rw [he] at hm ⊢
    obtain ⟨hu,hv,hl⟩ := estimate hX hpr hf hm
    exact ⟨hu,hv,fun h => ⟨hp,p,hpr,hl h,hpi⟩⟩
  have heq : ψ - θ = ∑ I ∈ P, w I := by
    unfold w cost
    rw [Finset.sum_sub_distrib]
  rw [heq]
  refine ⟨Finset.sum_nonneg (fun I hi => (hw I hi).1),?_⟩
  let Q := P.filter fun I => w I ≠ 0
  have hs : Q ⊆ P := Finset.filter_subset _ _
  have hQ := HigherNorms.count K ⌊Real.sqrt X⌋₊ Q (fun I hi =>
    (hw I (hs hi)).2.2 (Finset.mem_filter.mp hi).2)
  have hlog : 0 ≤ Real.log (2*X) := Real.log_nonneg (by linarith)
  calc
    _ = ∑ I ∈ Q, w I := (Finset.sum_subset hs (by
      intro I hi hn
      exact Classical.byContradiction fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩))).symm
    _ ≤ ∑ _I ∈ Q, Real.log (2*X) := Finset.sum_le_sum fun I hi => (hw I (hs hi)).2.1
    _ = (Q.card : ℝ) * Real.log (2*X) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      rw [one_mul]
      apply mul_le_mul_of_nonneg_right _ hlog
      exact (show (Q.card : ℝ) ≤ d * (⌊Real.sqrt X⌋₊ : ℝ) by unfold d; exact_mod_cast hQ).trans
        (mul_le_mul_of_nonneg_left (Nat.floor_le (Real.sqrt_nonneg X)) (by unfold d; positivity))
