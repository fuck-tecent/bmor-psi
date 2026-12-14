import Mathlib

namespace SupportAux11
open Submodule

theorem greedy {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (cost : E → ℕ) (k : ℕ) (hk : k ≤ Module.finrank ℝ E) :
    ∃ f : Fin k → E, LinearIndependent ℝ f ∧
      (∀ i, (cost (f i) : ℝ) = sInf {t : ℝ | i.val <
        Module.finrank ℝ (span ℝ {x : E | (cost x : ℝ) ≤ t})}) ∧
      ∀ v, v ∉ span ℝ (Set.range f) → ∀ i, cost (f i) ≤ cost v := by
  classical
  induction k with
  | zero =>
    exact ⟨Fin.elim0, linearIndependent_empty_type, fun i => i.elim0, fun _ _ i => i.elim0⟩
  | succ k ih =>
    obtain ⟨f,hf,he,hmin⟩ := ih (by omega)
    let W := span ℝ (Set.range f)
    have hd : Module.finrank ℝ W = k := by simpa using finrank_span_eq_card hf
    have hex : ∃ c : ℕ, ∃ x : E, x ∉ W ∧ cost x = c := by
      by_contra! hn
      have ht : W = ⊤ := eq_top_iff.mpr (fun x _ => by
        by_contra h
        exact hn (cost x) x h rfl)
      rw [ht, finrank_top] at hd
      omega
    obtain ⟨x,hx,hc⟩ := Nat.find_spec hex
    have hleast (v : E) (hv : v ∉ W) : cost x ≤ cost v := by
      rw [hc]
      exact Nat.find_min' hex ⟨v,hv,rfl⟩
    let g : Fin (k+1) → E := Fin.snoc f x
    have hg : LinearIndependent ℝ g := hf.finSnoc hx
    have hl (i : Fin (k+1)) : cost (g i) ≤ cost x := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [g]
      · simpa [g] using hmin x hx j
    have hu : IsLeast {t : ℝ | k < Module.finrank ℝ
        (span ℝ {z : E | (cost z : ℝ) ≤ t})} (cost x : ℝ) := by
      constructor
      · have hsub : span ℝ (Set.range g) ≤ span ℝ {z : E | (cost z : ℝ) ≤ (cost x : ℝ)} := by
          apply span_mono
          rintro _ ⟨i,rfl⟩
          change (cost (g i) : ℝ) ≤ cost x
          exact_mod_cast hl i
        have hz := Submodule.finrank_mono hsub
        rw [finrank_span_eq_card hg, Fintype.card_fin] at hz
        exact hz
      · intro t ht
        by_contra! h
        have hsub : span ℝ {z : E | (cost z : ℝ) ≤ t} ≤ W := by
          apply span_le.mpr
          intro v hv
          by_contra hne
          have htv : (cost x : ℝ) ≤ cost v := Nat.cast_le.mpr (hleast v hne)
          exact h.not_ge (htv.trans hv)
        exact (not_le_of_gt ht) ((Submodule.finrank_mono hsub).trans hd.le)
    refine ⟨g,hg,?_,?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [g] using hu.csInf_eq.symm
      · simpa [g] using he j
    · intro v hv i
      refine (hl i).trans (hleast v (fun h => hv (span_mono ?_ h)))
      rintro _ ⟨j,rfl⟩
      exact ⟨j.castSucc, by simp [g]⟩

end SupportAux11

theorem SupportAux11.pivots : (by
  classical
  exact
    ∀ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)) (B : Finset (Fin n)),
    let h := fun v : V => ((B.filter (fun j => v.val j ≠ 0)).card : ℝ)
    let R := fun t : ℝ => Module.finrank ℝ (Submodule.span ℝ {v : V | h v ≤ t})
    let μ := fun i : ℕ => sInf {t : ℝ | i < R t}
    let D := Module.finrank ℝ V
    ∀ k : ℕ, k ≤ D → ∃ f : Fin k → V, LinearIndependent ℝ f ∧ ∀ i, h (f i) = μ i.val) := by
  classical
  intro n V B
  dsimp only
  intro k hk
  obtain ⟨f,hf,he,-⟩ := SupportAux11.greedy
    (fun v : V => (B.filter (fun j => v.val j ≠ 0)).card) k hk
  exact ⟨f,hf,he⟩

theorem SupportAux11.erase : (by
  classical
  exact
    ∀ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)) (B : Finset (Fin n)),
    ∀ (k : ℕ) (f : Fin k → V), LinearIndependent ℝ f →
    ∃ T : Finset (Fin n), T ⊆ B ∧
    B.card ≤ T.card + ∑ i, (B.filter (fun j => (f i).val j ≠ 0)).card ∧
    Module.finrank ℝ (Submodule.span ℝ (Set.range (fun v : V => fun j : ↥T => v.val j.val))) + k ≤ Module.finrank ℝ V) := by
  classical
  intro n V B k f hf
  let S := fun i : Fin k => B.filter (fun j => (f i).val j ≠ 0)
  let U := Finset.univ.biUnion S
  let T := B \ U
  refine ⟨T, Finset.sdiff_subset, Finset.card_le_card_sdiff_add_card.trans
    (Nat.add_le_add_left (Finset.card_biUnion_le (s := Finset.univ) (t := S)) _), ?_⟩
  let L : V →ₗ[ℝ] (↥T → ℝ) :=
    { toFun := fun v j => v.val j.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hker (i : Fin k) : f i ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker]
    ext j
    change (f i).val j.val = 0
    by_contra h
    have hj := Finset.mem_sdiff.mp j.property
    exact hj.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hj.1, h⟩⟩)
  let g : Fin k → LinearMap.ker L := fun i => ⟨f i, hker i⟩
  have hg : LinearIndependent ℝ g := LinearIndependent.of_comp (LinearMap.ker L).subtype hf
  have hd : k ≤ Module.finrank ℝ (LinearMap.ker L) := by
    simpa only [Fintype.card_fin] using hg.fintype_card_le_finrank
  change Module.finrank ℝ (Submodule.span ℝ (↑(LinearMap.range L) : Set (↥T → ℝ))) + k ≤ _
  rw [Submodule.span_eq, ← L.finrank_range_add_finrank_ker]
  exact Nat.add_le_add_left hd _

theorem SupportAux11.compress : (by
  classical
  exact
    ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), ∀ (A : Finset (Fin m)) (B : Finset (Fin n)),
    let V := Submodule.span ℝ ((fun i : Fin m => fun j : Fin n => M i j) '' (A : Set (Fin m)))
    let h := fun v : V => ((B.filter (fun j => v.val j ≠ 0)).card : ℝ)
    let R := fun t : ℝ => Module.finrank ℝ (Submodule.span ℝ {v : V | h v ≤ t})
    let μ := fun i : ℕ => sInf {t : ℝ | i < R t}
    let D := Module.finrank ℝ V
    (∃ k : ℕ, k ≤ D ∧ D ≤ k + M.rank / 2 ∧ 2 * (∑ i ∈ Finset.range k, μ i) ≤ (B.card : ℝ)) → ∃ T : Finset (Fin n), T ⊆ B ∧ B.card ≤ 2*T.card ∧ (M.submatrix (fun i : ↥A => i.val) (fun j : ↥T => j.val)).rank ≤ M.rank / 2) := by
  classical
  intro m n M A B V h R μ D hh
  obtain ⟨k,hk,hd,hs⟩ := hh
  obtain ⟨f,hf,he⟩ := SupportAux11.pivots n V B k hk
  obtain ⟨T,hT,hc,hr⟩ := SupportAux11.erase n V B k f hf
  refine ⟨T,hT,?_,?_⟩
  · have heq : (∑ i ∈ Finset.range k, μ i) =
        ((∑ i, (B.filter (fun j => (f i).val j ≠ 0)).card : ℕ) : ℝ) := by
      rw [Finset.sum_range, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => (he i).symm
    rw [heq] at hs
    have hl : 2 * ∑ i, (B.filter (fun j => (f i).val j ≠ 0)).card ≤ B.card := by
      exact_mod_cast hs
    omega
  · rw [Matrix.rank_eq_finrank_span_row]
    have hl : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun v : V =>
        fun j : ↥T => v.val j.val))) ≤ M.rank/2 := by
      change _ + k ≤ D at hr
      omega
    refine le_trans (Submodule.finrank_mono (Submodule.span_mono ?_)) hl
    rintro _ ⟨i,rfl⟩
    have hi : (fun j => M i.val j) ∈ V :=
      Submodule.subset_span ⟨i.val,i.property,rfl⟩
    exact ⟨⟨_,hi⟩,rfl⟩

theorem Conjectures.LogRank.MuTransfer : (by
  classical
  exact
    (∃ C d : ℕ, 0 < C ∧ 0 < d ∧
    ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
    2 ≤ M.rank → ∃ (A : Finset (Fin m)) (B : Finset (Fin n)), m*n ≤ A.card*B.card*2^(C*(1+Nat.log 2 M.rank)^d) ∧
    let V := Submodule.span ℝ ((fun i : Fin m => fun j : Fin n => M i j) '' (A : Set (Fin m)))
    let h := fun v : V => ((B.filter (fun j => v.val j ≠ 0)).card : ℝ)
    let R := fun t : ℝ => Module.finrank ℝ (Submodule.span ℝ {v : V | h v ≤ t})
    let μ := fun i : ℕ => sInf {t : ℝ | i < R t}
    let D := Module.finrank ℝ V
    ∃ k : ℕ, k ≤ D ∧ D ≤ k + M.rank / 2 ∧ 2 * (∑ i ∈ Finset.range k, μ i) ≤ (B.card : ℝ))
    → (∃ C d : ℕ, 0 < C ∧ 0 < d ∧
    ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
    2 ≤ M.rank → ∃ (A : Finset (Fin m)) (B : Finset (Fin n)), m*n ≤ A.card*B.card*2^(C*(1+Nat.log 2 M.rank)^d) ∧
    (M.submatrix (fun i : ↥A => i.val) (fun j : ↥B => j.val)).rank ≤ M.rank / 2)) := by
  classical
  rintro ⟨C,d,hC,hd,h⟩
  refine ⟨C+1,d,by omega,hd,?_⟩
  intro m n M hm hn hM hr
  obtain ⟨A,B,hsize,hbudget⟩ := h m n M hm hn hM hr
  obtain ⟨T,_,hT,hsub⟩ := SupportAux11.compress m n M A B hbudget
  refine ⟨A,T,hsize.trans ?_,hsub⟩
  let q := (1 + Nat.log 2 M.rank)^d
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (by unfold q; positivity)
  calc
    _ ≤ A.card * (2*T.card) * 2^(C*q) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hT)
    _ = A.card * T.card * 2^(C*q+1) := by rw [pow_succ]; ring
    _ ≤ A.card * T.card * 2^((C+1)*q) := by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left hq _
