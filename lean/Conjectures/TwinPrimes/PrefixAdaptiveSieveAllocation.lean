import Mathlib

namespace AdaptiveSlots

private def Fits (D u x y z : ℝ) : Prop :=
  ∃ X Y Z : ℝ, x ≤ X ∧ y ≤ Y ∧ z ≤ Z ∧ X+Y+Z = D ∧
    X ≤ u ∧ 2*u+Y+2*Z ≤ 1 ∧ 2*u+5*Y+2*Z ≤ 2 ∧ (X=x ∨ Y=y ∨ Z=z)

private lemma finish {D u x y z : ℝ} (h : Fits D u x y z) :
    x ≤ u ∧ 2*u+y+2*z ≤ 1 ∧ 2*u+5*y+2*z ≤ 2 := by
  obtain ⟨X,Y,Z,hx,hy,hz,_,hu,h1,h2,_⟩ := h
  exact ⟨hx.trans hu, by linarith, by linarith⟩

private lemma extend {D u x y z v : ℝ}
    (h : Fits D u x y z) (hv : 0 < v) (hsum : x+y+z+2*v ≤ D) :
    Fits D u (x+v) y z ∨ Fits D u x (y+v) z ∨ Fits D u x y (z+v) := by
  obtain ⟨X,Y,Z,hx,hy,hz,hD,hu,h1,h2,he⟩ := h
  by_cases ha : x+v ≤ X
  · left
    refine ⟨X,Y,Z,ha,hy,hz,hD,hu,h1,h2,?_⟩
    rcases he with he|he|he
    · linarith
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr he)
  right
  by_cases hb : y+v ≤ Y
  · left
    refine ⟨X,Y,Z,hx,hb,hz,hD,hu,h1,h2,?_⟩
    rcases he with he|he|he
    · exact Or.inl he
    · linarith
    · exact Or.inr (Or.inr he)
  right
  have hc : z+v ≤ Z := by rcases he with he|he|he <;> linarith
  refine ⟨X,Y,Z,hx,hy,hc,hD,hu,h1,h2,?_⟩
  rcases he with he|he|he
  · exact Or.inl he
  · exact Or.inr (Or.inl he)
  · linarith

private lemma start {D u L M R d : ℝ} (hd : 0 ≤ d) (hsum : L+M+R+d = D) :
    let a := 2*D-1
    let b := (2-2*D)/3
    let t := u-L
    ((0 ≤ t ∧ t ≤ (M+d-a)/2 ∧ t ≤ 3*(b-M)/2 ∧ t ≤ 3*(b-a)/8) ∨
     (a ≤ M ∧ M ≤ b ∧ 0 ≤ t ∧ t ≤ d+min ((M-a)/2) (3*(b-M)/2)) ∨
     (max 0 (M+d-b) ≤ t ∧ t ≤ min d (M+d-a))) → Fits D u L M R := by
  dsimp only
  rintro (⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ | ⟨h0,h1⟩)
  · by_cases h : M ≤ 2*D-1+2*(u-L)
    · refine ⟨L, 2*D-1+2*(u-L), D-L-(2*D-1+2*(u-L)),
        le_rfl, h, ?_, ?_, ?_, ?_, ?_, Or.inl rfl⟩ <;> linarith
    · refine ⟨L, M, R+d, le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_, Or.inl rfl⟩ <;> linarith
  · rw [← min_add_add_left, le_min_iff] at h3
    by_cases h : u-L ≤ d
    · refine ⟨u, M, D-u-M, ?_, le_rfl, ?_, ?_, le_rfl, ?_, ?_, Or.inr (Or.inl rfl)⟩ <;> linarith
    · refine ⟨L+d, M, R, ?_, le_rfl, le_rfl, ?_, ?_, ?_, ?_, Or.inr (Or.inl rfl)⟩ <;>
        linarith [h3.1, h3.2]
  · rw [max_le_iff] at h0
    rw [le_min_iff] at h1
    refine ⟨u, D-u-R, R, ?_, ?_, le_rfl, ?_, le_rfl, ?_, ?_, Or.inr (Or.inr rfl)⟩ <;>
      linarith [h0.1, h0.2, h1.1, h1.2]

variable {n : ℕ}

private noncomputable def loadAt (v : Fin n → ℝ) (T : Finset (Fin n))
    (f : Fin n → Fin 3) (k : Fin 3) : ℝ :=
  ∑ i ∈ T, if f i = k then v i else 0

private def Good (v : Fin n → ℝ) (D u L M R : ℝ) (T : Finset (Fin n)) : Prop :=
  ∃ f : Fin n → Fin 3, Fits D u (L+loadAt v T f 0) (M+loadAt v T f 1) (R+loadAt v T f 2)

private lemma update_load (v : Fin n → ℝ) {T : Finset (Fin n)} {i : Fin n} (hi : i ∉ T)
    (f : Fin n → Fin 3) (c k : Fin 3) :
    loadAt v (insert i T) (Function.update f i c) k =
      loadAt v T f k + if c = k then v i else 0 := by
  unfold loadAt
  rw [Finset.sum_insert hi, Function.update_self, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]

private lemma add_one {v : Fin n → ℝ} {D u L M R : ℝ} {T : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ T) (hv : 0 < v i)
    (h : L+M+R+(∑ j ∈ T, v j)+2*v i ≤ D)
    (hg : Good v D u L M R T) : Good v D u L M R (insert i T) := by
  obtain ⟨f,hf⟩ := hg
  have total : loadAt v T f 0 + loadAt v T f 1 + loadAt v T f 2 = ∑ j ∈ T, v j := by
    unfold loadAt
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    generalize f j = k
    fin_cases k <;> norm_num
  rcases extend hf hv (by linarith) with h0 | h1 | h2
  · refine ⟨Function.update f i 0, ?_⟩
    simpa [update_load v hi, ← add_assoc] using h0
  · refine ⟨Function.update f i 1, ?_⟩
    simpa [update_load v hi, ← add_assoc] using h1
  · refine ⟨Function.update f i 2, ?_⟩
    simpa [update_load v hi, ← add_assoc] using h2

end AdaptiveSlots

open AdaptiveSlots

set_option maxHeartbeats 900000 in
theorem Conjectures.TwinPrimes.PrefixAdaptiveSieveAllocation : (by
  classical
  exact
    ∀ D u L M R d : ℝ, 3/5 < D → D < 5/8 → 0 ≤ u → u ≤ 1/3 →
    0 ≤ L → 0 ≤ M → 0 ≤ R → 0 ≤ d → L+M+R+d = D →
    let a := 2*D-1
    let b := (2-2*D)/3
    let t := u-L
    ∀ (n : ℕ) (v : Fin n → ℝ) (r : ℝ), Antitone v → (∀ i, 0 < v i ∧ v i ≤ r) →
    (∀ i, (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), v j)+2*v i ≤ d) →
    (((0 ≤ t ∧ t ≤ (M+d-a)/2 ∧ t ≤ 3*(b-M)/2 ∧ t ≤ 3*(b-a)/8) ∨
     (a ≤ M ∧ M ≤ b ∧ 0 ≤ t ∧ t ≤ d+min ((M-a)/2) (3*(b-M)/2)) ∨
     (max 0 (M+d-b) ≤ t ∧ t ≤ min d (M+d-a))) ∨
     (L ≤ u ∧ ∃ A B : ℝ, 0 ≤ A ∧ A ≤ B ∧ r ≤ B ∧ 2*A ≤ B ∧
       ∀ s ∈ Set.Icc A B, s ≤ D-u-M-R ∧
        ((a ≤ M+s ∧ M+s ≤ b) ∨ (a ≤ D-u-R-s ∧ D-u-R-s ≤ b)))) →
    ∃ f : Fin n → Fin 3,
     let w := fun k => ∑ i, if f i = k then v i else 0
     let x := L+w 0
     let y := M+w 1
     let z := R+w 2
     x ≤ u ∧ 2*u+y+2*z ≤ 1 ∧ 2*u+5*y+2*z ≤ 2) := by
  classical
  intro D u L M R d _ _ _ _ _ _ _ hd hsum a b t n v r hmono hv hcap cases
  have grow (i : Fin n) (T : Finset (Fin n)) (hlt : ∀ j ∈ T, j < i)
      (hg : Good v D u L M R T) : Good v D u L M R (insert i T) := by
    have sub : T ⊆ Finset.univ.filter (fun j : Fin n => j < i) :=
      fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt j hj⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => (hv j).1.le)
    exact add_one (fun hi => (lt_irrefl i) (hlt i hi)) (hv i).1
      (by linarith only [hsum, le, hcap i]) hg
  suffices Good v D u L M R Finset.univ ∨
      (∃ s : ℝ, (∑ j, v j) ≤ s ∧
        (Fits D u L (M+s) R ∨ Fits D u L M (R+s))) by
    rcases this with ⟨f,hf⟩ | ⟨s, hs, hf | hf⟩
    · exact ⟨f, finish hf⟩
    · refine ⟨fun _ => 1, ?_⟩
      obtain ⟨h0,h1,h2⟩ := finish hf
      simp only [show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        if_false, if_true, Finset.sum_const_zero, add_zero]
      exact ⟨h0, by linarith only [h1, hs], by linarith only [h2, hs]⟩
    · refine ⟨fun _ => 2, ?_⟩
      obtain ⟨h0,h1,h2⟩ := finish hf
      simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
        if_false, if_true, Finset.sum_const_zero, add_zero]
      exact ⟨h0, by linarith only [h1, hs], by linarith only [h2, hs]⟩
  rcases cases with fixed | ⟨hL,A,B,hA,hAB,hr,hB,window⟩
  · left
    have all (T : Finset (Fin n)) : Good v D u L M R T := by
      induction T using Finset.induction_on_max with
      | empty =>
        refine ⟨fun _ => 0, ?_⟩
        simpa [loadAt] using (start (u := u) hd hsum fixed)
      | insert i T hlt ih => exact grow i T hlt ih
    exact all _
  have place (s : ℝ) (hs : s ∈ Set.Icc A B) :
      Fits D u L (M+s) R ∨ Fits D u L M (R+s) := by
    obtain ⟨hlim, mid | last⟩ := window s hs
    · left
      unfold a b at mid
      refine ⟨u,M+s,D-u-(M+s),hL,le_rfl,?_,?_,le_rfl,?_,?_,Or.inr (Or.inl rfl)⟩ <;>
        linarith only [mid.1, mid.2, hlim]
    · right
      unfold a b at last
      refine ⟨u,D-u-R-s,R+s,hL,?_,le_rfl,?_,le_rfl,?_,?_,Or.inr (Or.inr rfl)⟩ <;>
        linarith only [last.1, last.2, hlim]
  have initial (T : Finset (Fin n)) (ht : (∑ j ∈ T, v j) ∈ Set.Icc A B) :
      Good v D u L M R T := by
    rcases place _ ht with h | h
    · refine ⟨fun _ => 1, ?_⟩
      simpa [loadAt] using h
    · refine ⟨fun _ => 2, ?_⟩
      simpa [loadAt] using h
  -- At the first crossing of A all terms so far go in a single slot.
  have step (T : Finset (Fin n)) : (∑ j ∈ T, v j) < A ∨ Good v D u L M R T := by
    induction T using Finset.induction_on_max with
    | empty =>
      by_cases h : 0 < A
      · left; simpa using h
      right
      apply initial
      rw [Finset.sum_empty]
      exact ⟨le_of_not_gt h, hA.trans hAB⟩
    | insert i T hlt ih =>
      rcases ih with small | hg
      · by_cases h : (∑ j ∈ insert i T, v j) < A
        · exact Or.inl h
        right
        apply initial
        refine ⟨le_of_not_gt h, ?_⟩
        rw [Finset.sum_insert (show i ∉ T from fun e => (lt_irrefl i) (hlt i e))]
        rcases T.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
        · simpa using (hv i).2.trans hr
        have hi : v i ≤ ∑ k ∈ T, v k :=
          (hmono (hlt j hj).le).trans (Finset.single_le_sum (f := v) (fun k _ => (hv k).1.le) hj)
        linarith only [hi, small, hB]
      · exact Or.inr (grow i T hlt hg)
  rcases step Finset.univ with less | done
  · exact Or.inr ⟨A,less.le,place A ⟨le_rfl,hAB⟩⟩
  · exact Or.inl done
