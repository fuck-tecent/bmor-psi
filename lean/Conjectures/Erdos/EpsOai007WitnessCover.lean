import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Erdos.EpsOai007WitnessCover : (letI := Classical.propDecidable;
∀ (S₁ m smax : ℕ), 1 ≤ S₁ → 1 ≤ smax →
  ∀ (supp : Fin m → Finset (Fin S₁)) (I : Fin m → (Fin S₁ → Bool) → ℤ),
    (∀ w : Fin m, (supp w).card ≤ smax) →
    (∀ w : Fin m, ∀ x : Fin S₁ → Bool, I w x = 0 ∨ I w x = 1) →
    (∀ w : Fin m, ∀ x y : Fin S₁ → Bool,
      (∀ u ∈ supp w, x u = y u) → I w x = I w y) →
    let G : (Fin S₁ → Bool) → ℤ := fun x =>
      Finset.prod Finset.univ (fun w : Fin m => 1 - I w x)
    Finset.sum (Finset.univ : Finset (Fin S₁ → Bool)) (fun x =>
      ((-1 : ℤ) ^ (Finset.univ.filter (fun u : Fin S₁ => x u = false)).card) * G x) ≠ 0 →
    ∃ (x₀ : Fin S₁ → Bool) (T : Finset (Fin m)),
      S₁ ≤ T.card * smax ∧
      (∀ w ∈ T, I w x₀ = 1) ∧
      (∀ w ∈ T, ∃ u ∈ supp w, ∀ w' ∈ T, w' ≠ w → u ∉ supp w')) := by
  intro S₁ m smax _ _ supp I hsupp hval hloc G hne
  let sgn : (Fin S₁ → Bool) → ℤ := fun x =>
    (-1 : ℤ) ^ (Finset.univ.filter (fun u : Fin S₁ => x u = false)).card
  have hG : ∀ x : Fin S₁ → Bool,
      G x = ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
        (-1 : ℤ) ^ A.card * ∏ w ∈ A, I w x := by
    intro x
    have h1 : G x = ∏ w ∈ (Finset.univ : Finset (Fin m)), (-(I w x) + 1) := by
      show (∏ w ∈ (Finset.univ : Finset (Fin m)), (1 - I w x)) = _
      refine Finset.prod_congr rfl fun w _ => ?_
      ring
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_neg]
  have hswap :
      (∑ x : Fin S₁ → Bool, sgn x * G x) =
        ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
          (-1 : ℤ) ^ A.card * ∑ x : Fin S₁ → Bool, sgn x * ∏ w ∈ A, I w x := by
    calc (∑ x : Fin S₁ → Bool, sgn x * G x)
        = ∑ x : Fin S₁ → Bool,
            ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
              sgn x * ((-1 : ℤ) ^ A.card * ∏ w ∈ A, I w x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hG x, Finset.mul_sum]
      _ = ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
            ∑ x : Fin S₁ → Bool, sgn x * ((-1 : ℤ) ^ A.card * ∏ w ∈ A, I w x) :=
          Finset.sum_comm
      _ = ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
            (-1 : ℤ) ^ A.card * ∑ x : Fin S₁ → Bool, sgn x * ∏ w ∈ A, I w x := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
  have hne0 : (∑ x : Fin S₁ → Bool, sgn x * G x) ≠ 0 := by
    intro hzero
    apply hne
    refine Eq.trans ?_ hzero
    apply Finset.sum_congr
    · ext x
      simp
    · intro x _
      dsimp only [sgn]
      congr 3
      ext u
      simp
  have hne' : (∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
      (-1 : ℤ) ^ A.card * ∑ x : Fin S₁ → Bool, sgn x * ∏ w ∈ A, I w x) ≠ 0 := by
    rw [← hswap]
    exact hne0
  obtain ⟨A, _, hA_term⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
  have hA_ne : (∑ x : Fin S₁ → Bool, sgn x * ∏ w ∈ A, I w x) ≠ 0 :=
    right_ne_zero_of_mul hA_term
  have hcover : A.biUnion supp = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro u₀
    by_contra hu₀
    have hnotmem : ∀ w ∈ A, u₀ ∉ supp w := fun w hw hu =>
      hu₀ (Finset.mem_biUnion.mpr ⟨w, hw, hu⟩)
    let flip : (Fin S₁ → Bool) → (Fin S₁ → Bool) := fun x => Function.update x u₀ (!x u₀)
    have hflip_inv : Function.Involutive flip := by
      intro x
      funext u
      by_cases hu : u = u₀
      · subst hu
        simp [flip]
      · simp [flip, hu]
    have hflip_prod : ∀ x : Fin S₁ → Bool,
        (∏ w ∈ A, I w (flip x)) = ∏ w ∈ A, I w x := by
      intro x
      refine Finset.prod_congr rfl fun w hw => ?_
      apply hloc w (flip x) x
      intro u hu
      have hne_u : u ≠ u₀ := fun heq => hnotmem w hw (heq ▸ hu)
      simp [flip, hne_u]
    have hflip_sgn : ∀ x : Fin S₁ → Bool, sgn (flip x) = -sgn x := by
      intro x
      let F := fun y : Fin S₁ → Bool => Finset.univ.filter (fun u : Fin S₁ => y u = false)
      change (-1 : ℤ) ^ (F (flip x)).card = -((-1 : ℤ) ^ (F x).card)
      cases hx : x u₀
      · have hnot : u₀ ∉ F (flip x) := by
          simp [F, flip, hx]
        have hins : F x = insert u₀ (F (flip x)) := by
          ext u
          by_cases hu : u = u₀
          · subst hu
            simp [F, flip, hx]
          · simp [F, flip, hu]
        rw [hins, Finset.card_insert_of_notMem hnot, pow_succ]
        ring
      · have hnot : u₀ ∉ F x := by
          simp [F, hx]
        have hins : F (flip x) = insert u₀ (F x) := by
          ext u
          by_cases hu : u = u₀
          · subst hu
            simp [F, flip, hx]
          · simp [F, flip, hu]
        rw [hins, Finset.card_insert_of_notMem hnot, pow_succ]
        ring
    let e : (Fin S₁ → Bool) ≃ (Fin S₁ → Bool) := Function.Involutive.toPerm flip hflip_inv
    have hsum_eq :
        (∑ x : Fin S₁ → Bool, sgn (flip x) * ∏ w ∈ A, I w (flip x)) =
          ∑ x : Fin S₁ → Bool, sgn x * ∏ w ∈ A, I w x :=
      Equiv.sum_comp e (fun x => sgn x * ∏ w ∈ A, I w x)
    have hsum_neg :
        (∑ x : Fin S₁ → Bool, sgn (flip x) * ∏ w ∈ A, I w (flip x)) =
          -(∑ x : Fin S₁ → Bool, sgn x * ∏ w ∈ A, I w x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hflip_sgn x, hflip_prod x, neg_mul]
    exact hA_ne (by linarith)
  obtain ⟨x₀, _, hx₀_term⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA_ne
  have hprod_ne : (∏ w ∈ A, I w x₀) ≠ 0 := right_ne_zero_of_mul hx₀_term
  have hx₀ : ∀ w ∈ A, I w x₀ = 1 := by
    intro w hw
    rcases hval w x₀ with h0 | h1
    · exact absurd (Finset.prod_eq_zero hw h0) hprod_ne
    · exact h1
  let covers : Finset (Finset (Fin m)) :=
    A.powerset.filter (fun T => T.biUnion supp = Finset.univ)
  have hA_cov : A ∈ covers :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl A), hcover⟩
  obtain ⟨T, hT_cov, hT_min⟩ := Finset.exists_min_image covers Finset.card ⟨A, hA_cov⟩
  have hTA : T ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hT_cov).1
  have hT_eq : T.biUnion supp = Finset.univ := (Finset.mem_filter.mp hT_cov).2
  refine ⟨x₀, T, ?_, fun w hw => hx₀ w (hTA hw), ?_⟩
  · calc S₁ = (Finset.univ : Finset (Fin S₁)).card := by simp
      _ = (T.biUnion supp).card := by rw [hT_eq]
      _ ≤ ∑ w ∈ T, (supp w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ T, smax := Finset.sum_le_sum fun w _ => hsupp w
      _ = T.card * smax := by simp
  · intro w hw
    have hnot_cov : (T.erase w).biUnion supp ≠ Finset.univ := by
      intro heq
      have herase_mem : T.erase w ∈ covers :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr ((Finset.erase_subset w T).trans hTA), heq⟩
      have hle : T.card ≤ (T.erase w).card := hT_min (T.erase w) herase_mem
      have hlt : (T.erase w).card < T.card := Finset.card_erase_lt_of_mem hw
      omega
    have hex : ∃ u : Fin S₁, u ∉ (T.erase w).biUnion supp := by
      by_contra hall
      apply hnot_cov
      rw [Finset.eq_univ_iff_forall]
      intro u
      by_contra hu
      exact hall ⟨u, hu⟩
    obtain ⟨u, hu_not⟩ := hex
    have hu_in : u ∈ T.biUnion supp := by
      rw [hT_eq]
      exact Finset.mem_univ u
    obtain ⟨w₁, hw₁T, hu_w₁⟩ := Finset.mem_biUnion.mp hu_in
    have hw₁_eq : w₁ = w := by
      by_contra hne_w
      exact hu_not (Finset.mem_biUnion.mpr ⟨w₁, Finset.mem_erase.mpr ⟨hne_w, hw₁T⟩, hu_w₁⟩)
    subst hw₁_eq
    refine ⟨u, hu_w₁, fun w' hw'T hne_w' hu_w' => ?_⟩
    exact hu_not (Finset.mem_biUnion.mpr ⟨w', Finset.mem_erase.mpr ⟨hne_w', hw'T⟩, hu_w'⟩)
