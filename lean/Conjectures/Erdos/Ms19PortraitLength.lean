import Mathlib
import Conjectures.Erdos.Ms19PreperiodicLang

theorem Conjectures.Erdos.Ms19PortraitLength : (
by
  classical
  exact
    ∃ B : ℕ → ℕ, Computable B ∧ ∀ D : ℕ, 1 ≤ D →
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
    ∀ c z : K, ∀ m n : ℕ, 1 ≤ n →
    let a := fun i : ℕ => (fun w : K => w^2+c)^[i] z
    a (m+n) = a m → Set.InjOn a (Set.Iio (m+n)) → m+n ≤ B D
) := by
  classical
  obtain ⟨_, B, _, hB, hLang⟩ := Conjectures.Erdos.Ms19PreperiodicLang
  refine ⟨fun D => B (2, D), hB.comp (Computable.pair (Computable.const 2) Computable.id), ?_⟩
  intro D hD K _ _ hKD c z m n hn a hret hinj
  obtain ⟨_, _, hK⟩ := hLang 2 D (by decide) hD
  let C := Fin 2 × Fin 3 → K
  let lift : Option K → Fin 2 → K := fun x => Option.elim x ![1, 0] (fun z => ![z, 1])
  let proj : (Fin 2 → K) → Option K := fun v => if v 1 = 0 then (none : Option K) else some (v 0 / v 1)
  let eval : C → (Fin 2 → K) → Fin 2 → K := fun A v i =>
    ∑ j : Fin 3, A (i, j) * v 0 ^ j.val * v 1 ^ (2 - j.val)
  let act : C → Option K → Option K := fun A x => proj (eval A (lift x))
  let F : C := fun p =>
    if p.1 = 0 then (if p.2 = 0 then c else if p.2 = 2 then 1 else 0)
    else (if p.2 = 0 then 1 else 0)
  have hFgood : ∀ x y : AlgebraicClosure K, x ≠ 0 ∨ y ≠ 0 →
      ∃ i : Fin 2, (∑ j : Fin 3, algebraMap K (AlgebraicClosure K) (F (i, j)) *
        x ^ j.val * y ^ (2 - j.val)) ≠ 0 := by
    intro x y hxy
    by_cases hy : y = 0
    · have hx : x ≠ 0 := hxy.resolve_right (not_not.mpr hy)
      refine ⟨0, ?_⟩
      simp [F, Fin.sum_univ_three, hy, hx]
    · refine ⟨1, ?_⟩
      simp [F, hy]
  obtain ⟨_, _, hcard, _⟩ := hK K hKD F hFgood
  let g : K → K := fun w => w ^ 2 + c
  have hact_some : ∀ w : K, act F (some w) = some (g w) := by
    intro w
    simp only [act, proj, eval, lift, Option.elim_some, Fin.sum_univ_three, F, g]
    simp [add_comm]
  have hact_iter : ∀ (k : ℕ) (w : K), (act F)^[k] (some w) = some (g^[k] w) := by
    intro k
    induction k with
    | zero => intro w; rfl
    | succ k ih =>
      intro w
      rw [Function.iterate_succ_apply, hact_some, ih, Function.iterate_succ_apply]
  have ha_mem : ∀ i : ℕ, a i ∈ a '' Set.Iio (m + n) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hlt : i < m + n
      · exact ⟨i, hlt, rfl⟩
      · have hle : m + n ≤ i := Nat.le_of_not_lt hlt
        have hstep : a i = a (i - n) := by
          have hi1 : i = (i - (m + n)) + (m + n) := by omega
          have hi2 : i - n = (i - (m + n)) + m := by omega
          calc
            a i = a ((i - (m + n)) + (m + n)) := congrArg a hi1
            _ = g^[i - (m + n)] (a (m + n)) := Function.iterate_add_apply g _ _ z
            _ = g^[i - (m + n)] (a m) := congrArg (g^[i - (m + n)]) hret
            _ = a ((i - (m + n)) + m) := (Function.iterate_add_apply g _ _ z).symm
            _ = a (i - n) := congrArg a hi2.symm
        rw [hstep]
        exact ih (i - n) (by omega)
  have hsub : (fun i : ℕ => some (a i)) '' Set.Iio (m + n) ⊆
      {x : Option K | (Set.range (fun k : ℕ => (act F)^[k] x)).Finite} := by
    rintro x ⟨i, _, rfl⟩
    show (Set.range (fun k : ℕ => (act F)^[k] (some (a i)))).Finite
    have hr : Set.range (fun k : ℕ => (act F)^[k] (some (a i))) ⊆
        Option.some '' (a '' Set.Iio (m + n)) := by
      rintro y ⟨k, rfl⟩
      dsimp only
      rw [hact_iter k (a i)]
      refine ⟨a (k + i), ha_mem (k + i), ?_⟩
      dsimp only [a]
      rw [Function.iterate_add_apply]
    exact (((Set.finite_Iio (m + n)).image a).image Option.some).subset hr
  have hinj_some : Set.InjOn (fun i : ℕ => some (a i)) (Set.Iio (m + n)) := by
    intro i hi j hj heq
    exact hinj hi hj (Option.some.inj heq)
  have henc_eq : ((fun i : ℕ => some (a i)) '' Set.Iio (m + n)).encard = ((m + n : ℕ) : ENat) := by
    rw [hinj_some.encard_image]
    have hcoe : Set.Iio (m + n) = (Finset.range (m + n) : Set ℕ) := by
      ext k
      simp
    rw [hcoe, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  have hle_enc : ((m + n : ℕ) : ENat) ≤ (B (2, D) : ENat) := by
    rw [← henc_eq]
    exact (Set.encard_le_encard hsub).trans hcard
  exact_mod_cast hle_enc
