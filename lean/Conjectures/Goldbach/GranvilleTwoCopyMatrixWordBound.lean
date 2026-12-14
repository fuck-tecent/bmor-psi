import Mathlib

namespace GranvilleMatrixWord

def liftedM {m r T : ℕ} (source : Fin r → Bool)
    (A : Fin T → Fin r → Matrix (Fin m) (Fin m) ℂ) (t : Fin T) (a : Fin r) :
    Matrix (Bool × Fin m) (Bool × Fin m) ℂ :=
  fun x y => if x.1 = source a ∧ y.1 = !(source a) then A t a x.2 y.2 else 0

lemma list_prod_spec {m r T : ℕ} (source : Fin r → Bool)
    (A : Fin T → Fin r → Matrix (Fin m) (Fin m) ℂ) :
    ∀ (L : List (Fin r)), L ≠ [] →
      ∃ (ok c0 d0 : Bool),
        ∀ (t : Fin T) (c d : Bool) (i j : Fin m),
          ((L.map (liftedM source A t)).prod) (c, i) (d, j) =
            if ok = true ∧ c = c0 ∧ d = d0 then ((L.map (A t)).prod) i j else 0 := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons a tl ih =>
    intro _
    cases tl with
    | nil =>
      refine ⟨true, source a, !(source a), ?_⟩
      intro t c d i j
      simp [liftedM]
    | cons b tl' =>
      obtain ⟨ok', c0', d0', htl⟩ := ih (List.cons_ne_nil b tl')
      refine ⟨((!source a) == c0') && ok', source a, d0', ?_⟩
      intro t c d i j
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ (b1 : Bool) (k : Fin m),
          liftedM source A t a (c, i) (b1, k) *
            ((List.map (liftedM source A t) (b :: tl')).prod (b1, k) (d, j)) =
          if b1 = !(source a) ∧ c = source a ∧ (!source a) = c0' ∧ ok' = true ∧ d = d0' then
            A t a i k * ((List.map (A t) (b :: tl')).prod k j)
          else 0 := by
        intro b1 k
        rw [htl t b1 d k j]
        change (if c = source a ∧ b1 = !(source a) then A t a i k else 0) * _ = _
        generalize source a = sa
        cases sa <;> cases b1 <;> cases c <;> cases c0' <;> cases d <;> cases d0' <;> cases ok' <;> simp
      refine (Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun k _ => hterm b1 k).trans ?_
      by_cases hcond : ((!source a) = c0' ∧ ok' = true) ∧ c = source a ∧ d = d0'
      · rcases hcond with ⟨⟨hmid, hok⟩, hc, hd⟩
        have hok_lhs : (((!source a) == c0') && ok') = true := by simp [hmid, hok]
        rw [if_pos ⟨hok_lhs, hc, hd⟩]
        rw [Finset.sum_eq_single (!(source a))]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [if_pos ⟨rfl, hc, hmid, hok, hd⟩]
          simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
        · intro b1 _ hb1
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [if_neg (fun h => hb1 h.1)]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · have hnot : ¬ ((((!source a) == c0') && ok') = true ∧ c = source a ∧ d = d0') := by
          intro h
          apply hcond
          rcases h with ⟨h1, h2, h3⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at h1
          exact ⟨h1, h2, h3⟩
        rw [if_neg hnot]
        refine Finset.sum_eq_zero fun b1 _ => Finset.sum_eq_zero fun k _ => ?_
        rw [if_neg]
        intro h1
        rcases h1 with ⟨_, hc, hmid, hok, hd⟩
        exact hcond ⟨⟨hmid, hok⟩, hc, hd⟩

end GranvilleMatrixWord

theorem Conjectures.Goldbach.GranvilleTwoCopyMatrixWordBound : (by
  classical
  exact ∀ (m r T k : ℕ), 0 < k →
    ∀ (source : Fin r → Bool) (A : Fin T → Fin r → Matrix (Fin m) (Fin m) ℂ)
      (weight : Fin T → ℂ) (w v : Fin k → Fin r) (i j : Fin m),
      let lifted : Fin T → Fin r → Matrix (Bool × Fin m) (Bool × Fin m) ℂ :=
        fun t a x y =>
          if x.1 = source a ∧ y.1 = !(source a) then A t a x.2 y.2 else 0
      let product := fun (t : Fin T) (u : Fin k → Fin r) =>
        (List.ofFn (fun a => A t (u a))).prod
      let liftedProduct := fun (t : Fin T) (u : Fin k → Fin r) =>
        (List.ofFn (α := Matrix (Bool × Fin m) (Bool × Fin m) ℂ) (fun a => lifted t (u a))).prod
      Finset.sum Finset.univ (fun c : Bool => Finset.sum Finset.univ (fun d : Bool =>
        ‖Finset.sum Finset.univ (fun t : Fin T =>
          weight t * (liftedProduct t w) (c, i) (d, j) *
            star ((liftedProduct t v) (c, i) (d, j)))‖)) ≤
        ‖Finset.sum Finset.univ (fun t : Fin T =>
          weight t * (product t w) i j * star ((product t v) i j))‖) := by
  classical
  intro m r T k hk source A weight w v i j lifted product liftedProduct
  have hne_w : List.ofFn w ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp at hlen
    omega
  have hne_v : List.ofFn v ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp at hlen
    omega
  obtain ⟨okW, cW, dW, hW⟩ := GranvilleMatrixWord.list_prod_spec source A (List.ofFn w) hne_w
  obtain ⟨okV, cV, dV, hV⟩ := GranvilleMatrixWord.list_prod_spec source A (List.ofFn v) hne_v
  have hW' : ∀ t c d, liftedProduct t w (c, i) (d, j) =
      if okW = true ∧ c = cW ∧ d = dW then product t w i j else 0 := by
    intro t c d
    have h1 : liftedProduct t w = ((List.ofFn w).map (GranvilleMatrixWord.liftedM source A t)).prod := by
      dsimp only [liftedProduct]
      rw [List.map_ofFn]
      rfl
    have h2 : product t w = ((List.ofFn w).map (A t)).prod := by
      dsimp only [product]
      rw [List.map_ofFn]
      rfl
    rw [h1, h2]
    exact hW t c d i j
  have hV' : ∀ t c d, liftedProduct t v (c, i) (d, j) =
      if okV = true ∧ c = cV ∧ d = dV then product t v i j else 0 := by
    intro t c d
    have h1 : liftedProduct t v = ((List.ofFn v).map (GranvilleMatrixWord.liftedM source A t)).prod := by
      dsimp only [liftedProduct]
      rw [List.map_ofFn]
      rfl
    have h2 : product t v = ((List.ofFn v).map (A t)).prod := by
      dsimp only [product]
      rw [List.map_ofFn]
      rfl
    rw [h1, h2]
    exact hV t c d i j
  by_cases hboth : okW = true ∧ okV = true ∧ cW = cV ∧ dW = dV
  · rcases hboth with ⟨h1, h2, h3, h4⟩
    subst h3; subst h4
    rw [Finset.sum_eq_single cW]
    · rw [Finset.sum_eq_single dW]
      · refine le_of_eq (congrArg norm (Finset.sum_congr rfl fun t _ => ?_))
        rw [hW' t cW dW, hV' t cW dW, if_pos ⟨h1, rfl, rfl⟩, if_pos ⟨h2, rfl, rfl⟩]
      · intro d _ hd
        have hz : ∀ t : Fin T,
            weight t * liftedProduct t w (cW, i) (d, j) * star (liftedProduct t v (cW, i) (d, j)) = 0 := by
          intro t
          rw [hW' t cW d, if_neg (fun h => hd h.2.2)]
          ring
        simp_rw [hz, Finset.sum_const_zero, norm_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro c _ hc
      refine Finset.sum_eq_zero fun d _ => ?_
      have hz : ∀ t : Fin T,
          weight t * liftedProduct t w (c, i) (d, j) * star (liftedProduct t v (c, i) (d, j)) = 0 := by
        intro t
        rw [hW' t c d, if_neg (fun h => hc h.2.1)]
        ring
      simp_rw [hz, Finset.sum_const_zero, norm_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · have hzero : ∀ c d : Bool,
        ‖∑ t : Fin T, weight t * liftedProduct t w (c, i) (d, j) * star (liftedProduct t v (c, i) (d, j))‖ = 0 := by
      intro c d
      have hinner : ∀ t : Fin T,
          weight t * liftedProduct t w (c, i) (d, j) * star (liftedProduct t v (c, i) (d, j)) = 0 := by
        intro t
        rw [hW' t c d, hV' t c d]
        split_ifs with hw hv
        · exfalso
          exact hboth ⟨hw.1, hv.1, hw.2.1.symm.trans hv.2.1, hw.2.2.symm.trans hv.2.2⟩
        · simp
        · simp
        · simp
      simp_rw [hinner, Finset.sum_const_zero, norm_zero]
    simp_rw [hzero, Finset.sum_const_zero]
    exact norm_nonneg _
