import Mathlib


theorem Conjectures.CaccettaHaggkvist.NonnegativeTwoSidedInverse : (
by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Strict : Rel → Vec → Prop := fun A z => (∀ i, 0 < z i) ∧ ∀ i, 0 < Act A z i
    let Atomic : Rel → Prop := fun A => ∀ z : Vec, (∀ i, 0 ≤ z i) → 0 < Tot z → (∀ i, 0 < z i → 0 < Act A z i) → ∀ i, 0 < z i
    let Table : Type := V → V → ℚ
    let Right : Rel → Table → Prop := fun A C => ∀ i j, Act A (fun t => C t j) i = if i = j then 1 else 0
    let Left : Rel → Table → Prop := fun A C => ∀ i j, Act (Rev A) (C i) j = if i = j then 1 else 0
    let Inverse : Rel → Table → Prop := fun A C => Right A C ∧ Left A C ∧ ∀ i j, 0 ≤ C i j
    (∀ A, Atomic A → (∃ x, Strict A x) → ∃ C, Inverse A C)
  ) := by
  classical
  intro k V _ _ Rel Out Rev Vec Mass Tot Hit Act Strict Atomic Table Right Left Inverse A ha hx
  obtain ⟨x, hxpos, hxact⟩ := hx
  let M : Matrix V V ℚ := Matrix.of fun i j => (if A i j then (k : ℚ) else 0) - 1
  have hM : ∀ z : Vec, ∀ i, M.mulVecLin z i = Act A z i := by
    intro z i
    simp [M, Matrix.mulVec, dotProduct, Act, Hit, Out, Mass, Tot, Finset.sum_filter,
      Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, ite_mul, mul_ite]
  have hpos : ∀ z : Vec, (∀ i, 0 ≤ M.mulVecLin z i) → ∀ i, 0 ≤ z i := by
    intro z hz i
    by_contra! hi
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (fun u => z u / x u)
      Finset.univ_nonempty
    let t := z j / x j
    have ht : t < 0 := lt_of_le_of_lt (hj i (Finset.mem_univ i)) (div_neg_of_neg_of_pos hi (hxpos i))
    let y : Vec := z - t • x
    have hy : ∀ u, 0 ≤ y u := by
      intro u
      change 0 ≤ z u - t * x u
      exact sub_nonneg.mpr ((le_div_iff₀ (hxpos u)).mp (hj u (Finset.mem_univ u)))
    have hyj : y j = 0 := by
      change z j - (z j / x j) * x j = 0
      rw [div_mul_cancel₀ _ (hxpos j).ne', sub_self]
    have hact : ∀ u, 0 < M.mulVecLin y u := by
      intro u
      dsimp only [y]
      rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hM x]
      exact sub_pos.mpr (lt_of_lt_of_le (mul_neg_of_neg_of_pos ht (hxact u)) (hz u))
    have hex : ∃ u, 0 < y u := by
      by_contra! h
      have heq : y = 0 := funext fun u => le_antisymm (h u) (hy u)
      have hc := hact j
      rw [heq, map_zero, Pi.zero_apply] at hc
      exact lt_irrefl _ hc
    have htot : 0 < Tot y := by
      obtain ⟨u, hu⟩ := hex
      exact Finset.sum_pos' (fun v _ => hy v) ⟨u, Finset.mem_univ u, hu⟩
    have hj' := ha y hy htot (fun u _ => hM y u ▸ hact u) j
    exact hj'.ne hyj.symm
  have hinj : Function.Injective M.mulVecLin := by
    intro y z he
    have h₁ := hpos (y - z) (fun u => by rw [map_sub, he, sub_self]; exact le_rfl)
    have h₂ := hpos (z - y) (fun u => by rw [map_sub, he, sub_self]; exact le_rfl)
    exact funext fun u => le_antisymm (sub_nonneg.mp (h₂ u)) (sub_nonneg.mp (h₁ u))
  have hs := LinearMap.surjective_of_injective hinj
  choose g hg using (fun j : V => hs (fun i => if i = j then 1 else 0))
  let C : Matrix V V ℚ := Matrix.of fun i j => g j i
  have hright : M * C = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact congrFun (hg j) i
  have hleft : C * M = 1 := mul_eq_one_comm.mp hright
  refine ⟨fun i j => C i j, ?_, ?_, ?_⟩
  · intro i j
    rw [← hM]
    exact congrFun (hg j) i
  · intro i j
    have h := congrArg (fun D : Matrix V V ℚ => D i j) hleft
    change (C*M) i j = (1 : Matrix V V ℚ) i j at h
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simp only [Act, Hit, Mass, Tot, Out, Rev, Finset.sum_filter, Finset.mul_sum]
    simpa [M, sub_mul, Finset.sum_sub_distrib, ite_mul, mul_comm] using h
  · intro i j
    exact hpos (g j) (fun u => by by_cases hu : u = j <;> simp [hg, hu]) i
