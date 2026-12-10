import Mathlib
open Finset
theorem Conjectures.Goldbach.AlpogeWangPrimeBoxSymmetricFactorialRealization : (by
  classical
  exact
    ∀ (k n : ℕ) (p₀ : Fin k → ℕ) (a : (Fin k → ℕ) → ℝ),
      0 < n → Squarefree n →
      (∀ i, (p₀ i).Prime) → (∏ i, p₀ i) = n →
      (∀ (σ : Equiv.Perm (Fin k)) (p : Fin k → ℕ), a (p ∘ σ) = a p) →
      let P := (Fintype.piFinset
        (fun _ : Fin k => (Finset.Icc 1 n).filter Nat.Prime)).filter (fun p => (∏ i, p i) = n)
      (∑ p ∈ P, a p) = (k.factorial : ℝ)*a p₀) := by
  classical
  intro k n p₀ a hn hsf hprime hprod hsym P
  have sortP (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hm : ∏ i, p i = n) :
      (List.ofFn p).Perm n.primeFactorsList :=
    Nat.primeFactorsList_unique (by simpa only [List.prod_ofFn] using hm)
      (List.forall_mem_ofFn_iff.mpr hp)
  have pm := sortP p₀ hprime hprod
  have inj0 : Function.Injective p₀ := List.nodup_ofFn.mp (pm.nodup_iff.mpr hsf.nodup_primeFactorsList)
  let f := fun σ : Equiv.Perm (Fin k) => p₀ ∘ σ
  have inj : Function.Injective f := by
    intro σ τ h
    apply Equiv.ext
    intro i
    exact inj0 (congrFun h i)
  have he : P = Finset.univ.image f := by
    ext p
    constructor
    · intro hp
      obtain ⟨hbox,hm⟩ := Finset.mem_filter.mp hp
      have hpp := fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hbox i)).2
      have pp := sortP p hpp hm
      have hip : Function.Injective p := List.nodup_ofFn.mp (pp.nodup_iff.mpr hsf.nodup_primeFactorsList)
      have hcho (i : Fin k) : ∃ j, p₀ j = p i := by
        have hmem : p i ∈ List.ofFn p₀ := (pp.trans pm.symm).mem_iff.mp (List.mem_ofFn.mpr ⟨i,rfl⟩)
        simpa using hmem
      choose g hg using hcho
      have hgi : Function.Injective g := by
        intro i j e
        exact hip (by rw [←hg i,e,hg j])
      let σ := Equiv.ofBijective g ⟨hgi,Finite.surjective_of_injective hgi⟩
      exact Finset.mem_image.mpr ⟨σ,mem_univ _,funext hg⟩
    · intro hp
      obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hp
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_),?_⟩
      · have hp := hprime (σ i)
        have hd : p₀ (σ i) ∣ n := hprod ▸ Finset.dvd_prod_of_mem p₀ (mem_univ (σ i))
        exact Finset.mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le,Nat.le_of_dvd hn hd⟩,hp⟩
      · exact (Equiv.prod_comp σ p₀).trans hprod
  rw [he,Finset.sum_image (fun _ _ _ _ h => inj h)]
  simp [f,hsym,Fintype.card_perm]

