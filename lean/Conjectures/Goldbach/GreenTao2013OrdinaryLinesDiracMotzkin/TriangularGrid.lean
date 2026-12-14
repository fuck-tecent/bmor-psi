import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Chasles

namespace Conjectures.Goldbach.GreenTao2013

lemma chasles_theorem_any (L M : Fin 3 → RP2)
    (hLM : ∀ i j : Fin 3, L i ≠ M j)
    (hdist : Function.Injective (fun ij : Fin 3 × Fin 3 => meet (L ij.1) (M ij.2)))
    (F : CubicForm) (i0 j0 : Fin 3)
    (hvan : ∀ i j : Fin 3, (i, j) ≠ (i0, j0) → vanishesCubic F (meet (L i) (M j))) :
    vanishesCubic F (meet (L i0) (M j0)) := by
  let sL : Equiv.Perm (Fin 3) := Equiv.swap i0 2
  let sM : Equiv.Perm (Fin 3) := Equiv.swap j0 2
  have h1 := chasles_theorem (L ∘ sL) (M ∘ sM)
    (fun i j => hLM (sL i) (sM j))
    (fun a b hab => by
      have := @hdist (sL a.1, sM a.2) (sL b.1, sM b.2) hab
      exact Prod.ext (sL.injective (congrArg Prod.fst this)) (sM.injective (congrArg Prod.snd this)))
    F
    (fun i j hij => by
      apply hvan (sL i) (sM j)
      intro heq
      apply hij
      have h1 : sL i = sL 2 := by rw [(Prod.mk.inj heq).1]; simp [sL]
      have h2 : sM j = sM 2 := by rw [(Prod.mk.inj heq).2]; simp [sM]
      exact Prod.ext (sL.injective h1) (sM.injective h2))
  simpa [sL, sM] using h1

structure TriangularGrid (iMin iMax jMin jMax kMin kMax : ℤ) where
  p : ℤ → RP2
  q : ℤ → RP2
  r : ℤ → RP2
  collinear : ∀ i j k : ℤ,
    iMin ≤ i → i ≤ iMax → jMin ≤ j → j ≤ jMax → kMin ≤ k → k ≤ kMax →
    i + j + k = 0 →
    p i ≠ q j ∧ p i ≠ r k ∧ q j ≠ r k ∧
    incident (r k) (join (p i) (q j))
  exclusive_p : ∀ i i' j k : ℤ,
    iMin ≤ i → i ≤ iMax → iMin ≤ i' → i' ≤ iMax →
    jMin ≤ j → j ≤ jMax → kMin ≤ k → k ≤ kMax →
    i + j + k = 0 → incident (p i') (join (p i) (q j)) →
    p i' = p i ∨ p i' = q j ∨ p i' = r k
  exclusive_q : ∀ i j j' k : ℤ,
    iMin ≤ i → i ≤ iMax → jMin ≤ j → j ≤ jMax → jMin ≤ j' → j' ≤ jMax →
    kMin ≤ k → k ≤ kMax →
    i + j + k = 0 → incident (q j') (join (p i) (q j)) →
    q j' = p i ∨ q j' = q j ∨ q j' = r k
  exclusive_r : ∀ i j k k' : ℤ,
    iMin ≤ i → i ≤ iMax → jMin ≤ j → j ≤ jMax →
    kMin ≤ k → k ≤ kMax → kMin ≤ k' → k' ≤ kMax →
    i + j + k = 0 → incident (r k') (join (p i) (q j)) →
    r k' = p i ∨ r k' = q j ∨ r k' = r k
  dist_i : ∀ i j j' k k' : ℤ,
    iMin ≤ i → i ≤ iMax → jMin ≤ j → j ≤ jMax → jMin ≤ j' → j' ≤ jMax →
    kMin ≤ k → k ≤ kMax → kMin ≤ k' → k' ≤ kMax →
    i + j + k = 0 → i + j' + k' = 0 → j ≠ j' → |j - j'| ≤ 2 →
    join (p i) (q j) ≠ join (p i) (q j')
  dist_j : ∀ i i' j k k' : ℤ,
    iMin ≤ i → i ≤ iMax → iMin ≤ i' → i' ≤ iMax →
    jMin ≤ j → j ≤ jMax → kMin ≤ k → k ≤ kMax → kMin ≤ k' → k' ≤ kMax →
    i + j + k = 0 → i' + j + k' = 0 → i ≠ i' → |i - i'| ≤ 2 →
    join (p i) (q j) ≠ join (p i') (q j)
  dist_k : ∀ i i' j j' k : ℤ,
    iMin ≤ i → i ≤ iMax → iMin ≤ i' → i' ≤ iMax →
    jMin ≤ j → j ≤ jMax → jMin ≤ j' → j' ≤ jMax →
    kMin ≤ k → k ≤ kMax →
    i + j + k = 0 → i' + j' + k = 0 → i ≠ i' → |i - i'| ≤ 2 →
    join (p i) (q j) ≠ join (p i') (q j')

lemma TriangularGrid.line_eq_join_pr {iMin iMax jMin jMax kMin kMax : ℤ}
    (G : TriangularGrid iMin iMax jMin jMax kMin kMax)
    {i j k : ℤ} (hi1 : iMin ≤ i) (hi2 : i ≤ iMax)
    (hj1 : jMin ≤ j) (hj2 : j ≤ jMax) (hk1 : kMin ≤ k) (hk2 : k ≤ kMax)
    (hsum : i + j + k = 0) :
    join (p G i) (r G k) = join (p G i) (q G j) := by
  have hc := G.collinear i j k hi1 hi2 hj1 hj2 hk1 hk2 hsum
  exact (join_unique hc.2.1 (incident_join_left hc.1) hc.2.2.2).symm

lemma TriangularGrid.line_eq_join_qr {iMin iMax jMin jMax kMin kMax : ℤ}
    (G : TriangularGrid iMin iMax jMin jMax kMin kMax)
    {i j k : ℤ} (hi1 : iMin ≤ i) (hi2 : i ≤ iMax)
    (hj1 : jMin ≤ j) (hj2 : j ≤ jMax) (hk1 : kMin ≤ k) (hk2 : k ≤ kMax)
    (hsum : i + j + k = 0) :
    join (q G j) (r G k) = join (p G i) (q G j) := by
  have hc := G.collinear i j k hi1 hi2 hj1 hj2 hk1 hk2 hsum
  exact (join_unique hc.2.2.1 (incident_join_right hc.1) hc.2.2.2).symm

lemma complete_hexagon {iMin iMax jMin jMax kMin kMax : ℤ}
    (G : TriangularGrid iMin iMax jMin jMax kMin kMax)
    (i0 j0 k0 : ℤ) (hsum0 : i0 + j0 + k0 = 0)
    (hi1 : iMin ≤ i0 - 1) (hi2 : i0 + 1 ≤ iMax)
    (hj1 : jMin ≤ j0 - 1) (hj2 : j0 + 1 ≤ jMax)
    (hk1 : kMin ≤ k0 - 1) (hk2 : k0 + 1 ≤ kMax)
    (F : CubicForm) :
    let pts : Fin 3 × Fin 3 → RP2 := fun ab =>
      match ab with
      | (0, 0) => G.p i0
      | (0, 1) => G.q (j0 - 1)
      | (0, 2) => G.r (k0 + 1)
      | (1, 0) => G.r (k0 - 1)
      | (1, 1) => G.p (i0 + 1)
      | (1, 2) => G.q j0
      | (2, 0) => G.q (j0 + 1)
      | (2, 1) => G.r k0
      | (2, 2) => G.p (i0 - 1)
    Function.Injective pts ∧
    ∀ a0 b0 : Fin 3,
      (∀ a b : Fin 3, (a, b) ≠ (a0, b0) → vanishesCubic F (pts (a, b))) →
      vanishesCubic F (pts (a0, b0)) := by
  intro pts
  let L : Fin 3 → RP2 := ![
    join (G.p i0) (G.q (j0 - 1)),
    join (G.p (i0 + 1)) (G.q j0),
    join (G.p (i0 - 1)) (G.q (j0 + 1))
  ]
  let M : Fin 3 → RP2 := ![
    join (G.p i0) (G.q (j0 + 1)),
    join (G.p (i0 + 1)) (G.q (j0 - 1)),
    join (G.p (i0 - 1)) (G.q j0)
  ]
  have hLM : ∀ a b : Fin 3, L a ≠ M b := by
    intro a b
    fin_cases a <;> fin_cases b <;> dsimp [L, M]
    · exact G.dist_i i0 (j0 - 1) (j0 + 1) (k0 + 1) (k0 - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [show (j0 - 1) - (j0 + 1) = -2 by ring]; norm_num)
    · exact G.dist_j i0 (i0 + 1) (j0 - 1) (k0 + 1) k0
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [show i0 - (i0 + 1) = -1 by ring]; norm_num)
    · exact G.dist_k i0 (i0 - 1) (j0 - 1) j0 (k0 + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [show i0 - (i0 - 1) = 1 by ring]; norm_num)
    · exact G.dist_k (i0 + 1) i0 j0 (j0 + 1) (k0 - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [show (i0 + 1) - i0 = 1 by ring]; norm_num)
    · exact G.dist_i (i0 + 1) j0 (j0 - 1) (k0 - 1) k0
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [show j0 - (j0 - 1) = 1 by ring]; norm_num)
    · exact G.dist_j (i0 + 1) (i0 - 1) j0 (k0 - 1) (k0 + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [show (i0 + 1) - (i0 - 1) = 2 by ring]; norm_num)
    · exact G.dist_j (i0 - 1) i0 (j0 + 1) k0 (k0 - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [show (i0 - 1) - i0 = -1 by ring]; norm_num)
    · exact G.dist_k (i0 - 1) (i0 + 1) (j0 + 1) (j0 - 1) k0
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [show (i0 - 1) - (i0 + 1) = -2 by ring]; norm_num)
    · exact G.dist_i (i0 - 1) (j0 + 1) j0 k0 (k0 + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [show (j0 + 1) - j0 = 1 by ring]; norm_num)
  have hmeet : ∀ a b : Fin 3, meet (L a) (M b) = pts (a, b) := by
    intro a b
    have c0 := G.collinear i0 (j0 - 1) (k0 + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have c1 := G.collinear (i0 + 1) j0 (k0 - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have c2 := G.collinear (i0 - 1) (j0 + 1) k0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d0 := G.collinear i0 (j0 + 1) (k0 - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d1 := G.collinear (i0 + 1) (j0 - 1) k0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d2 := G.collinear (i0 - 1) j0 (k0 + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    fin_cases a <;> fin_cases b <;> dsimp [pts]
    · exact (meet_unique (hLM 0 0) (incident_join_left c0.1) (incident_join_left d0.1)).symm
    · exact (meet_unique (hLM 0 1) (incident_join_right c0.1) (incident_join_right d1.1)).symm
    · exact (meet_unique (hLM 0 2) c0.2.2.2 d2.2.2.2).symm
    · exact (meet_unique (hLM 1 0) c1.2.2.2 d0.2.2.2).symm
    · exact (meet_unique (hLM 1 1) (incident_join_left c1.1) (incident_join_left d1.1)).symm
    · exact (meet_unique (hLM 1 2) (incident_join_right c1.1) (incident_join_right d2.1)).symm
    · exact (meet_unique (hLM 2 0) (incident_join_right c2.1) (incident_join_right d0.1)).symm
    · exact (meet_unique (hLM 2 1) c2.2.2.2 d1.2.2.2).symm
    · exact (meet_unique (hLM 2 2) (incident_join_left c2.1) (incident_join_left d2.1)).symm
  have hp_ne : ∀ i1 i2 : ℤ, i0 - 1 ≤ i1 → i1 ≤ i0 + 1 → i0 - 1 ≤ i2 → i2 ≤ i0 + 1 → i1 ≠ i2 →
      G.p i1 ≠ G.p i2 := by
    intro i1 i2 h1 h2 h3 h4 hne heq
    have hd := G.dist_j i1 i2 j0 (-i1 - j0) (-i2 - j0)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hne
      (by rw [abs_le]; omega)
    rw [heq] at hd; exact hd rfl
  have hq_ne : ∀ j1 j2 : ℤ, j0 - 1 ≤ j1 → j1 ≤ j0 + 1 → j0 - 1 ≤ j2 → j2 ≤ j0 + 1 → j1 ≠ j2 →
      G.q j1 ≠ G.q j2 := by
    intro j1 j2 h1 h2 h3 h4 hne heq
    have hd := G.dist_i i0 j1 j2 (-i0 - j1) (-i0 - j2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hne
      (by rw [abs_le]; omega)
    rw [heq] at hd; exact hd rfl
  have hr_ne : ∀ k1 k2 : ℤ, k0 - 1 ≤ k1 → k1 ≤ k0 + 1 → k0 - 1 ≤ k2 → k2 ≤ k0 + 1 → k1 ≠ k2 →
      G.r k1 ≠ G.r k2 := by
    intro k1 k2 h1 h2 h3 h4 hne heq
    have hd := G.dist_i i0 (-i0 - k1) (-i0 - k2) k1 k2
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [abs_le]; omega)
    have hL1 := G.line_eq_join_pr (by omega : iMin ≤ i0) (by omega)
      (by omega : jMin ≤ -i0 - k1) (by omega) (by omega : kMin ≤ k1) (by omega) (by omega)
    have hL2 := G.line_eq_join_pr (by omega : iMin ≤ i0) (by omega)
      (by omega : jMin ≤ -i0 - k2) (by omega) (by omega : kMin ≤ k2) (by omega) (by omega)
    rw [← hL1, ← hL2, heq] at hd; exact hd rfl
  have hpq_ne : ∀ i j : ℤ, i0 - 1 ≤ i → i ≤ i0 + 1 → j0 - 1 ≤ j → j ≤ j0 + 1 →
      G.p i ≠ G.q j := by
    intro i j h1 h2 h3 h4
    by_cases hs : k0 - 1 ≤ -(i + j) ∧ -(i + j) ≤ k0 + 1
    · exact (G.collinear i j (-(i + j)) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)).1
    · intro heq
      have hcases : (i = i0 + 1 ∧ j = j0 + 1) ∨ (i = i0 - 1 ∧ j = j0 - 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hd := hLM 2 1
        have hL2 := G.line_eq_join_qr (by omega : iMin ≤ i0 - 1) (by omega)
          (by omega : jMin ≤ j0 + 1) (by omega) (by omega : kMin ≤ k0) (by omega) (by omega)
        have hM1 := G.line_eq_join_pr (by omega : iMin ≤ i0 + 1) (by omega)
          (by omega : jMin ≤ j0 - 1) (by omega) (by omega : kMin ≤ k0) (by omega) (by omega)
        dsimp [L, M] at hd
        rw [← hL2, ← hM1, heq] at hd; exact hd rfl
      · have hd := hLM 2 1
        have hL2 := G.line_eq_join_pr (by omega : iMin ≤ i0 - 1) (by omega)
          (by omega : jMin ≤ j0 + 1) (by omega) (by omega : kMin ≤ k0) (by omega) (by omega)
        have hM1 := G.line_eq_join_qr (by omega : iMin ≤ i0 + 1) (by omega)
          (by omega : jMin ≤ j0 - 1) (by omega) (by omega : kMin ≤ k0) (by omega) (by omega)
        dsimp [L, M] at hd
        rw [← hL2, ← hM1, heq] at hd; exact hd rfl
  have hpr_ne : ∀ i k : ℤ, i0 - 1 ≤ i → i ≤ i0 + 1 → k0 - 1 ≤ k → k ≤ k0 + 1 →
      G.p i ≠ G.r k := by
    intro i k h1 h2 h3 h4
    by_cases hs : j0 - 1 ≤ -(i + k) ∧ -(i + k) ≤ j0 + 1
    · exact (G.collinear i (-(i + k)) k (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)).2.1
    · intro heq
      have hcases : (i = i0 + 1 ∧ k = k0 + 1) ∨ (i = i0 - 1 ∧ k = k0 - 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hd := hLM 1 2
        have hM2 := G.line_eq_join_qr (by omega : iMin ≤ i0 - 1) (by omega)
          (by omega : jMin ≤ j0) (by omega) (by omega : kMin ≤ k0 + 1) (by omega) (by omega)
        dsimp [L, M] at hd
        rw [← hM2, join_comm (G.q j0) (G.r (k0 + 1)), ← heq] at hd; exact hd rfl
      · have hd := hLM 1 2
        have hL1 := G.line_eq_join_qr (by omega : iMin ≤ i0 + 1) (by omega)
          (by omega : jMin ≤ j0) (by omega) (by omega : kMin ≤ k0 - 1) (by omega) (by omega)
        dsimp [L, M] at hd
        rw [← hL1, join_comm (G.q j0) (G.r (k0 - 1)), ← heq] at hd; exact hd rfl
  have hqr_ne : ∀ j k : ℤ, j0 - 1 ≤ j → j ≤ j0 + 1 → k0 - 1 ≤ k → k ≤ k0 + 1 →
      G.q j ≠ G.r k := by
    intro j k h1 h2 h3 h4
    by_cases hs : i0 - 1 ≤ -(j + k) ∧ -(j + k) ≤ i0 + 1
    · exact (G.collinear (-(j + k)) j k (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)).2.2.1
    · intro heq
      have hcases : (j = j0 + 1 ∧ k = k0 + 1) ∨ (j = j0 - 1 ∧ k = k0 - 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hd := hLM 0 0
        have hL0 := G.line_eq_join_pr (by omega : iMin ≤ i0) (by omega)
          (by omega : jMin ≤ j0 - 1) (by omega) (by omega : kMin ≤ k0 + 1) (by omega) (by omega)
        dsimp [L, M] at hd
        rw [← hL0, ← heq] at hd; exact hd rfl
      · have hd := hLM 0 0
        have hM0 := G.line_eq_join_pr (by omega : iMin ≤ i0) (by omega)
          (by omega : jMin ≤ j0 + 1) (by omega) (by omega : kMin ≤ k0 - 1) (by omega) (by omega)
        dsimp [L, M] at hd
        rw [← hM0, ← heq] at hd; exact hd rfl
  have hpts_inj : Function.Injective pts := by
    intro a b hab
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> dsimp [pts] at hab ⊢
    all_goals first
      | exact absurd hab (hp_ne _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
      | exact absurd hab (hq_ne _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
      | exact absurd hab (hr_ne _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
      | exact absurd hab (hpq_ne _ _ (by omega) (by omega) (by omega) (by omega))
      | exact absurd hab.symm (hpq_ne _ _ (by omega) (by omega) (by omega) (by omega))
      | exact absurd hab (hpr_ne _ _ (by omega) (by omega) (by omega) (by omega))
      | exact absurd hab.symm (hpr_ne _ _ (by omega) (by omega) (by omega) (by omega))
      | exact absurd hab (hqr_ne _ _ (by omega) (by omega) (by omega) (by omega))
      | exact absurd hab.symm (hqr_ne _ _ (by omega) (by omega) (by omega) (by omega))
  refine ⟨hpts_inj, fun a0 b0 hvan => ?_⟩
  rw [← hmeet a0 b0]
  refine chasles_theorem_any L M hLM ?_ F a0 b0 ?_
  · intro x y hxy
    apply hpts_inj
    rw [← hmeet x.1 x.2, ← hmeet y.1 y.2]
    exact hxy
  · intro a b hab
    rw [hmeet a b]
    exact hvan a b hab

theorem triangularGrid_on_cubic {m : ℤ} {iMin iMax : ℤ}
    (hm : 4 ≤ m) (hiMax1 : 2 ≤ iMax) (hiMax2 : iMax ≤ m - 2)
    (hiMin1 : 2 - m ≤ iMin) (hiMin2 : iMin ≤ -1)
    (G : TriangularGrid iMin iMax (-m) (-1) 1 m) :
    ∃ F : CubicForm, F ≠ 0 ∧
      (∀ i : ℤ, iMin ≤ i → i ≤ iMax → vanishesCubic F (G.p i)) ∧
      (∀ j : ℤ, -m ≤ j → j ≤ -1 → vanishesCubic F (G.q j)) ∧
      (∀ k : ℤ, 1 ≤ k → k ≤ m → vanishesCubic F (G.r k)) := by
  classical
  let nine : Fin 9 → RP2 := ![
    G.p (-1), G.p 0, G.p 1, G.p 2,
    G.q (-3), G.q (-2), G.q (-1),
    G.r 1, G.r 2
  ]
  let S9 : Finset RP2 := Finset.univ.image nine
  have hS9_card : S9.card ≤ 9 := by
    calc S9.card ≤ (Finset.univ : Finset (Fin 9)).card := Finset.card_image_le
      _ = 9 := by simp
  obtain ⟨F, hFne, hF9⟩ := exists_cubic_through_nine S9 hS9_card
  have hmem9 : ∀ idx : Fin 9, vanishesCubic F (nine idx) :=
    fun idx => hF9 (nine idx) (Finset.mem_image_of_mem _ (Finset.mem_univ idx))
  have hp_m1 : vanishesCubic F (G.p (-1)) := hmem9 0
  have hp_0 : vanishesCubic F (G.p 0) := hmem9 1
  have hp_1 : vanishesCubic F (G.p 1) := hmem9 2
  have hp_2 : vanishesCubic F (G.p 2) := hmem9 3
  have hq_m3 : vanishesCubic F (G.q (-3)) := hmem9 4
  have hq_m2 : vanishesCubic F (G.q (-2)) := hmem9 5
  have hq_m1 : vanishesCubic F (G.q (-1)) := hmem9 6
  have hr_1 : vanishesCubic F (G.r 1) := hmem9 7
  have hr_2 : vanishesCubic F (G.r 2) := hmem9 8
  -- Step 1: r 3 lies on F via hexagon (0, -2, 2)
  have hr_3 : vanishesCubic F (G.r 3) := by
    apply (complete_hexagon G 0 (-2) 2 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) F).2 0 2
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp
    all_goals first
      | exact (hab rfl).elim | exact hp_0 | exact hq_m3 | exact hr_1
      | exact hp_1 | exact hq_m2 | exact hq_m1 | exact hr_2 | exact hp_m1
  -- Step 2: Strong induction on k : ℕ for 1 ≤ k ≤ m: q (-k) and r k lie on F
  have hqr_all : ∀ k : ℕ, 1 ≤ k → (k : ℤ) ≤ m →
      vanishesCubic F (G.q (-(k : ℤ))) ∧ vanishesCubic F (G.r (k : ℤ)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk1 hkm
      match k with
      | 0 => omega
      | 1 => exact ⟨hq_m1, hr_1⟩
      | 2 => exact ⟨hq_m2, hr_2⟩
      | 3 => exact ⟨hq_m3, hr_3⟩
      | n + 4 =>
        have h1 := ih (n + 1) (by omega) (by omega) (by omega)
        have h2 := ih (n + 2) (by omega) (by omega) (by omega)
        have h3 := ih (n + 3) (by omega) (by omega) (by omega)
        have hq_new : vanishesCubic F (G.q (-((n + 4 : ℕ) : ℤ))) := by
          have := (complete_hexagon G 1 (-((n + 3 : ℕ) : ℤ)) ((n + 2 : ℕ) : ℤ)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) F).2 0 1
          have heq : -((n + 3 : ℕ) : ℤ) - 1 = -((n + 4 : ℕ) : ℤ) := by omega
          rw [← heq]
          apply this; intro a b hab
          fin_cases a <;> fin_cases b <;> dsimp
          all_goals first
            | exact (hab rfl).elim
            | exact hp_1 | exact hp_2 | exact hp_0
            | (convert h3.2 using 2; omega)
            | (convert h1.2 using 2; omega)
            | (convert h2.2 using 2; omega)
            | (convert h3.1 using 2; omega)
            | (convert h2.1 using 2; omega)
        have hr_new : vanishesCubic F (G.r ((n + 4 : ℕ) : ℤ)) := by
          have := (complete_hexagon G 0 (-((n + 3 : ℕ) : ℤ)) ((n + 3 : ℕ) : ℤ)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) F).2 0 2
          have heq : ((n + 3 : ℕ) : ℤ) + 1 = ((n + 4 : ℕ) : ℤ) := by omega
          rw [← heq]
          apply this; intro a b hab
          fin_cases a <;> fin_cases b <;> dsimp
          all_goals first
            | exact (hab rfl).elim
            | exact hp_0 | exact hp_1 | exact hp_m1
            | (convert hq_new using 2; omega)
            | (convert h2.2 using 2; omega)
            | (convert h3.1 using 2; omega)
            | (convert h2.1 using 2; omega)
            | (convert h3.2 using 2; omega)
        exact ⟨hq_new, hr_new⟩
  have hq_all : ∀ j : ℤ, -m ≤ j → j ≤ -1 → vanishesCubic F (G.q j) := by
    intro j hj1 hj2
    have := (hqr_all (-j).toNat (by omega) (by omega)).1
    convert this using 2; omega
  have hr_all : ∀ k : ℤ, 1 ≤ k → k ≤ m → vanishesCubic F (G.r k) := by
    intro k hk1 hk2
    have := (hqr_all k.toNat (by omega) (by omega)).2
    convert this using 2; omega
  -- Step 3: Upward induction for p i, 0 ≤ i ≤ iMax
  have hp_pos : ∀ t : ℕ, (t : ℤ) ≤ iMax → vanishesCubic F (G.p (t : ℤ)) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      match t with
      | 0 => exact hp_0
      | 1 => exact hp_1
      | 2 => exact hp_2
      | n + 3 =>
        have hp_n1 := ih (n + 1) (by omega) (by omega)
        have hp_n2 := ih (n + 2) (by omega) (by omega)
        have := (complete_hexagon G ((n + 2 : ℕ) : ℤ) (-((n + 4 : ℕ) : ℤ)) 2
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) F).2 1 1
        have heq : ((n + 2 : ℕ) : ℤ) + 1 = ((n + 3 : ℕ) : ℤ) := by omega
        rw [← heq]
        apply this; intro a b hab
        fin_cases a <;> fin_cases b <;> dsimp
        all_goals first
          | exact (hab rfl).elim
          | exact hp_n2
          | (convert hp_n1 using 2; omega)
          | exact hq_all _ (by omega) (by omega)
          | exact hr_all _ (by omega) (by omega)
  -- Step 4: Downward induction for p (-t), 1 ≤ t ≤ -iMin
  have hp_neg : ∀ t : ℕ, 1 ≤ t → iMin ≤ -(t : ℤ) → vanishesCubic F (G.p (-(t : ℤ))) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht1 ht2
      match t with
      | 0 => omega
      | 1 => exact hp_m1
      | n + 2 =>
        have hp_prev1 : vanishesCubic F (G.p (-((n + 1 : ℕ) : ℤ))) := ih (n + 1) (by omega) (by omega) (by omega)
        have hp_prev0 : vanishesCubic F (G.p (-(n : ℤ))) := by
          cases n with
          | zero => exact hp_0
          | succ n' => exact ih (n' + 1) (by omega) (by omega) (by omega)
        have := (complete_hexagon G (-((n + 1 : ℕ) : ℤ)) (-2) ((n + 3 : ℕ) : ℤ)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) F).2 2 2
        have heq : -((n + 1 : ℕ) : ℤ) - 1 = -((n + 2 : ℕ) : ℤ) := by omega
        rw [← heq]
        apply this; intro a b hab
        fin_cases a <;> fin_cases b <;> dsimp
        all_goals first
          | exact (hab rfl).elim
          | exact hp_prev1
          | (convert hp_prev0 using 2; omega)
          | exact hq_all _ (by omega) (by omega)
          | exact hr_all _ (by omega) (by omega)
  refine ⟨F, hFne, fun i hi1 hi2 => ?_, hq_all, hr_all⟩
  by_cases hi0 : 0 ≤ i
  · have := hp_pos i.toNat (by omega); convert this using 2; omega
  · have := hp_neg (-i).toNat (by omega) (by omega); convert this using 2; omega

end Conjectures.Goldbach.GreenTao2013
