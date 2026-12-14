import Mathlib

private lemma cover_pair (t k : ℕ) :
    0 ≤ ((t:ℝ)-k)*((t:ℝ)-k-1) := by
  rcases le_or_gt t k with h | h
  · have hx : (t:ℝ) ≤ k := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have hx : (k:ℝ)+1 ≤ t := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)

private lemma cover_cubic (t k : ℕ) (ht : 1 ≤ t) :
    6 * (t.choose 3 : ℝ) + (2-4*(k:ℝ)) * (t.choose 2 : ℝ) +
      (k:ℝ)*(k+1) * (t.choose 1 : ℝ) - (k:ℝ)*(k+1) * (t.choose 0 : ℝ) =
      ((t:ℝ)-1)*(((t:ℝ)-k)*((t:ℝ)-k-1)) := by
  by_cases h : 2 ≤ t
  · have he : (t.choose 3 : ℝ) * 3 = (t.choose 2 : ℝ) * ((t:ℝ)-2) := by
      rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_sub h]
      exact_mod_cast Nat.choose_succ_right_eq t 2
    rw [Nat.cast_choose_two] at he
    rw [Nat.cast_choose_two, Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one]
    linear_combination 2*he
  · have ht' : t = 1 := by omega
    subst t
    norm_num [Nat.choose]

private lemma cover_data {p m : ℕ} (s : Fin p → ℕ) (hs : ∀ j, 1 ≤ s j)
    (hb : ∀ j, s j ≤ m) :
    let U := fun a : ℕ => ∑ j : Fin p, ((s j).choose a : ℝ)
    let A := U 1 - p
    let D := 2 * U 2
    (p:ℝ) - U 1 + U 2 ≤ U 3 ∧ 0 ≤ A ∧ 2*A ≤ D ∧ D ≤ m*A ∧
      ∀ k : ℕ, 0 ≤ D - 2*(k:ℝ)*A + (k:ℝ)*(k-1)*p := by
  intro U A D
  have ha : A = ∑ j, ((s j : ℝ) - 1) := by
    simp [A, U, Finset.sum_sub_distrib]
  have hd : D = ∑ j, (s j : ℝ)*((s j:ℝ)-1) := by
    simp only [D, U, Finset.mul_sum, Nat.cast_choose_two]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hc (j : Fin p) : 0 ≤ (s j:ℝ) - 1 := by
    have : (1:ℝ) ≤ s j := by exact_mod_cast hs j
    linarith
  have hp : (p:ℝ) = ∑ _j : Fin p, (1:ℝ) := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold U
    rw [hp, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have h := cover_cubic (s j) 2 (hs j)
    norm_num only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_ofNat] at h
    have h' := mul_nonneg (hc j) (cover_pair (s j) 2)
    norm_num only [Nat.cast_ofNat] at h'
    linarith
  · rw [ha]
    exact Finset.sum_nonneg fun _ _ => hc _
  · rw [ha, hd, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have h := cover_pair (s j) 1
    rw [Nat.cast_one] at h
    nlinarith
  · rw [ha, hd, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast hb j) (hc j)
  · intro k
    rw [ha, hd, hp, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro j _
    nlinarith [cover_pair (s j) k]

private lemma cover_nodes {m : ℕ} (hm : 2 ≤ m) (A D P : ℝ) (ha : 0 ≤ A)
    (h₁ : 2*A ≤ D) (h₂ : D ≤ m*A)
    (he : ∀ k : ℕ, 0 ≤ D - 2*(k:ℝ)*A + (k:ℝ)*(k-1)*P) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ m ∧ ∃ b c : ℝ, 0 ≤ b ∧ 0 ≤ c ∧ b+c ≤ P ∧
      (k = m → c = 0) ∧ ((k:ℝ)-1)*b + k*c = A ∧
      (k:ℝ)*((k:ℝ)-1)*b + ((k:ℝ)+1)*k*c = D := by
  classical
  let f : ℕ → Prop := fun i => i*A ≤ D
  let k := Nat.findGreatest f m
  have h2 : f 2 := by simpa [f] using h₁
  have hk : 2 ≤ k := Nat.le_findGreatest hm h2
  have hkm : k ≤ m := Nat.findGreatest_le m
  have hlo : k*A ≤ D := Nat.findGreatest_spec hm h2
  have hhi : D ≤ ((k:ℝ)+1)*A := by
    rcases hkm.eq_or_lt with e | l
    · rw [e]
      linarith
    · have hh : ¬f (k+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self k) l
      simp only [f, Nat.cast_add, Nat.cast_one, not_le] at hh
      exact hh.le
  have hkp : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have hm1 : (0:ℝ) < k-1 := by linarith
  let b := (((k:ℝ)+1)*A-D) / (k-1)
  let c := (D-k*A) / k
  have hb : ((k:ℝ)-1)*b = ((k:ℝ)+1)*A-D := mul_div_cancel₀ _ hm1.ne'
  have hc : (k:ℝ)*c = D-k*A := mul_div_cancel₀ _ hp.ne'
  refine ⟨k, hk, hkm, b, c, div_nonneg (by linarith) hm1.le,
    div_nonneg (by linarith) hp.le, ?_, ?_, by linarith, ?_⟩
  · apply le_of_mul_le_mul_left _ (mul_pos hp hm1)
    have hb' := congrArg (fun r : ℝ => (k:ℝ)*r) hb
    have hc' := congrArg (fun r : ℝ => ((k:ℝ)-1)*r) hc
    linarith [he k]
  · intro h
    have hd : D = k*A := le_antisymm (by rw [h]; exact h₂) hlo
    simp [c, hd]
  · linear_combination (k:ℝ)*hb + ((k:ℝ)+1)*hc

private lemma cover_cost (I : Finset ℕ) (hi : ∀ t ∈ I, 1 ≤ t) (k : ℕ) (w : ℕ → ℝ) :
    let F := fun a : ℕ => ∑ t ∈ I, w t * (t.choose a : ℝ)
    6 * F 3 + (2 - 4*(k:ℝ)) * F 2 + (k:ℝ)*(k+1)*F 1 - (k:ℝ)*(k+1)*F 0 =
      ∑ t ∈ I, w t * (((t:ℝ)-1)*(((t:ℝ)-k)*((t:ℝ)-k-1))) := by
  intro F
  simp only [F, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← cover_cubic t k (hi t ht)]
  ring

private lemma cover_cost_min (I : Finset ℕ) (hi : ∀ t ∈ I, 1 ≤ t) (k : ℕ) (w v : ℕ → ℝ)
    (hw : ∀ t ∈ I, w t ≠ 0 → t = 1 ∨ t = k ∨ t = k+1)
    (hv : ∀ t ∈ I, 0 ≤ v t) :
    let F := fun (a : ℕ → ℝ) (d : ℕ) => ∑ t ∈ I, a t * (t.choose d : ℝ)
    F w 0 = F v 0 → F w 1 = F v 1 → F w 2 = F v 2 → F w 3 ≤ F v 3 := by
  intro F e0 e1 e2
  let G := fun a : ℕ → ℝ => 6 * F a 3 + (2-4*(k:ℝ))*F a 2 +
    (k:ℝ)*(k+1)*F a 1 - (k:ℝ)*(k+1)*F a 0
  have h0 : G w = 0 := by
    unfold G F
    rw [cover_cost I hi k w]
    apply Finset.sum_eq_zero
    intro t ht
    by_cases h : w t = 0
    · rw [h, zero_mul]
    rcases hw t ht h with rfl | rfl | rfl <;> push_cast <;> ring
  have h1 : 0 ≤ G v := by
    unfold G F
    rw [cover_cost I hi k v]
    apply Finset.sum_nonneg
    intro t ht
    have hx : (1:ℝ) ≤ t := by exact_mod_cast hi t ht
    exact mul_nonneg (hv t ht) (mul_nonneg (sub_nonneg.mpr hx) (cover_pair t k))
  unfold G at h0 h1
  rw [e0,e1,e2] at h0
  linarith

private lemma cover_atoms (I : Finset ℕ) (k : ℕ) (a b c P : ℝ) (hP : 0 < P)
    (h1 : 1 ∈ I) (hk : k ∈ I) (hc : k+1 ∉ I → c = 0) :
    let w := fun t : ℕ => ((if t=1 then a else 0) + (if t=k then b else 0) +
      (if t=k+1 then c else 0)) / P
    ∀ f : ℕ → ℝ, P * (∑ t ∈ I, w t * f t) = a*f 1 + b*f k + c*f (k+1) := by
  intro w f
  rw [Finset.mul_sum]
  have H (t : ℕ) : P * (w t * f t) =
      (if t=1 then a * f t else 0) + (if t=k then b * f t else 0) +
      (if t=k+1 then c * f t else 0) := by
    unfold w
    rw [← mul_assoc, mul_div_cancel₀ _ hP.ne', add_mul, add_mul]
    simp only [ite_mul, zero_mul]
  simp only [H, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left h1, ite_eq_left hk]
  by_cases h : k+1 ∈ I
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, hc h, zero_mul]

set_option maxHeartbeats 900000 in
theorem Conjectures.LonelyRunner.RedCoverOptimalThirdFactorialMoment : (by
  classical
  exact
    ∀ m p : ℕ, 2 ≤ m → 0 < p → ∀ B : Fin m → Finset (Fin p),
      let s := fun j : Fin p => (Finset.univ.filter fun i => j ∈ B i).card
      (∀ j, 1 ≤ s j) →
      let U := fun a : ℕ => ∑ j : Fin p, ((s j).choose a : ℝ)
      let I := Finset.Icc 1 m
      let F := fun (w : ℕ → ℝ) (a : ℕ) => ∑ t ∈ I, w t * (t.choose a : ℝ)
      let ok := fun w : ℕ → ℝ => (∀ t ∈ I, 0 ≤ w t) ∧
        F w 0 = 1 ∧ (p:ℝ)*F w 1 = U 1 ∧ (p:ℝ)*F w 2 = U 2
      (p:ℝ) - U 1 + U 2 ≤ U 3 ∧
      ∃ k ∈ Finset.Ico 1 m, ∃ w : ℕ → ℝ, ok w ∧
        (∀ t ∈ I, w t ≠ 0 → t=1 ∨ t=k ∨ t=k+1) ∧
        ∀ v : ℕ → ℝ, ok v → F w 3 ≤ F v 3) := by
  classical
  intro m p hm hp B s hs U I F ok
  have hsm (j : Fin p) : s j ≤ m := by
    unfold s
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hdata : (p:ℝ) - U 1 + U 2 ≤ U 3 ∧ 0 ≤ U 1 - p ∧
      2*(U 1 - p) ≤ 2 * U 2 ∧ 2 * U 2 ≤ m*(U 1 - p) ∧
      ∀ k : ℕ, 0 ≤ 2 * U 2 - 2*(k:ℝ)*(U 1 - p) + (k:ℝ)*(k-1)*p :=
    cover_data s hs hsm
  obtain ⟨hmain, ha, h₁, h₂, he⟩ := hdata
  refine ⟨hmain, ?_⟩
  obtain ⟨k,hk,hkm,b,c,hb,hc,hbc,hend,hA,hD⟩ :=
    cover_nodes hm (U 1 - p) (2 * U 2) p ha h₁ h₂ he
  let a := (p:ℝ)-b-c
  have ha0 : 0 ≤ a := by unfold a; linarith
  have hP : 0 < (p:ℝ) := by exact_mod_cast hp
  let w := fun t : ℕ => ((if t=1 then a else 0) + (if t=k then b else 0) +
      (if t=k+1 then c else 0)) / (p:ℝ)
  have hw (d : ℕ) : p * F w d = a*((1:ℕ).choose d : ℝ) +
      b*(k.choose d : ℝ) + c*((k+1).choose d : ℝ) := by
    apply cover_atoms I k a b c p hP _ _ _ (fun t => (t.choose d : ℝ))
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, hkm⟩
    · intro h
      apply hend
      by_contra hne
      exact h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hw0 : F w 0 = 1 := by
    apply mul_left_cancel₀ hP.ne'
    rw [hw]
    simp [a]
    ring
  have hw1 : p * F w 1 = U 1 := by
    rw [hw]
    simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, a]
    linarith
  have hw2 : p * F w 2 = U 2 := by
    rw [hw]
    simp only [Nat.cast_choose_two, Nat.cast_add, Nat.cast_one]
    linarith
  have hsup (t : ℕ) (_ : t ∈ I) (ht : w t ≠ 0) : t=1 ∨ t=k ∨ t=k+1 := by
    by_contra! h
    exact ht (by simp [w, h.1, h.2.1, h.2.2])
  refine ⟨min k (m-1), Finset.mem_Ico.mpr ⟨by omega,by omega⟩, w,
    ⟨?_, hw0, hw1, hw2⟩, ?_, ?_⟩
  · intro t _
    unfold w
    exact div_nonneg (add_nonneg (add_nonneg (by split <;> positivity)
      (by split <;> positivity)) (by split <;> positivity)) hP.le
  · intro t ht hn
    have h := hsup t ht hn
    have htm := (Finset.mem_Icc.mp ht).2
    omega
  · rintro v ⟨hv,hv0,hv1,hv2⟩
    exact cover_cost_min I (fun _ h => (Finset.mem_Icc.mp h).1) k w v hsup hv
      (hw0.trans hv0.symm) (mul_left_cancel₀ hP.ne' (hw1.trans hv1.symm))
      (mul_left_cancel₀ hP.ne' (hw2.trans hv2.symm))
