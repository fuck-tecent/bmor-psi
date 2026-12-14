import Mathlib

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

noncomputable section
namespace D23

private def localUpper (p : ℕ) : ℝ :=
  if p = 5 then 97 / 96 else 1 + (2 * (p : ℝ) - 1) / ((p : ℝ) - 1)^3

private lemma localUpper_ge {p : ℕ} (hp : 3 ≤ p) : 1 ≤ localUpper p := by
  have h : 3 ≤ (p : ℝ) := by exact_mod_cast hp
  unfold localUpper
  split
  · norm_num
  exact le_add_of_nonneg_right (div_nonneg (by linarith) (pow_nonneg (by linarith) _))

private def tailUpper (x : ℝ) : ℝ := (4*x-7)/(4*x-11)

private lemma localUpper_step {p : ℕ} (hp : 11 ≤ p) :
    localUpper p * tailUpper ((p : ℝ) + 2) ≤ tailUpper p := by
  have h : 11 ≤ (p : ℝ) := by exact_mod_cast hp
  have h1 : (0:ℝ) < (p : ℝ) - 1 := by linarith
  have h2 : (0:ℝ) < 4 * (p : ℝ) - 11 := by linarith
  have h3 : (0:ℝ) < 4 * ((p : ℝ) + 2) - 11 := by linarith
  rw [localUpper, ite_eq_right (by omega : p ≠ 5)]
  unfold tailUpper
  rw [le_div_iff₀ h2]
  field_simp
  linarith only [h]

private lemma tail_bound (s : Finset ℕ) (q : ℕ) (hq : 11 ≤ q)
    (hs : ∀ p ∈ s, p.Prime ∧ q ≤ p) : ∏ p ∈ s, localUpper p ≤ tailUpper q := by
  induction s using Finset.induction_on_min generalizing q with
  | empty =>
    have h : 11 ≤ (q : ℝ) := by exact_mod_cast hq
    rw [Finset.prod_empty, tailUpper, le_div_iff₀ (by linarith)]
    linarith
  | insert p s hmin ih =>
    have hp := hs p (Finset.mem_insert_self _ _)
    have hlarge : 11 ≤ p := hq.trans hp.2
    have hp' : 11 ≤ (p : ℝ) := by exact_mod_cast hlarge
    have hq' : 11 ≤ (q : ℝ) := by exact_mod_cast hq
    have hqp : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
    have hstep : ∀ r ∈ s, r.Prime ∧ p + 2 ≤ r := by
      intro r hr
      have hrp := (hs r (Finset.mem_insert_of_mem hr)).1
      have hpr := hmin r hr
      obtain ⟨j, hj⟩ := hp.1.odd_of_ne_two (by omega)
      obtain ⟨k, hk⟩ := hrp.odd_of_ne_two (by omega)
      exact ⟨hrp, by omega⟩
    have htail := ih (p + 2) (by omega) hstep
    push_cast at htail
    rw [Finset.prod_insert (fun h => (lt_irrefl p) (hmin p h))]
    refine (mul_le_mul_of_nonneg_left htail (zero_le_one.trans (localUpper_ge (by omega)))).trans
      ((localUpper_step hlarge).trans ?_)
    unfold tailUpper
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

lemma primeProd {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 3 ≤ p) :
    (∏ p ∈ s, if p = 5 then (97:ℝ)/96 else 1+(2*(p:ℝ)-1)/((p:ℝ)-1)^3) ≤ 99/50 := by
  let t := s.filter (fun p => 11 ≤ p)
  have ht : ∀ p ∈ t, p.Prime ∧ 11 ≤ p := by
    intro p hp
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hp
    exact ⟨(hs p h).1,h'⟩
  have hsub : s ⊆ insert 3 (insert 5 (insert 7 t)) := by
    intro p hp
    obtain ⟨h,h3⟩ := hs p hp
    by_cases h11 : 11 ≤ p
    · simp [t,hp,h11]
    simp only [Finset.mem_insert]
    interval_cases p <;> norm_num <;> norm_num at h
  have hge : ∀ p ∈ insert 3 (insert 5 (insert 7 t)), p ∉ s → 1 ≤ localUpper p := by
    intro p hp _
    simp only [Finset.mem_insert, t, Finset.mem_filter] at hp
    apply localUpper_ge
    omega
  change ∏ p ∈ s, localUpper p ≤ 99/50
  refine (Finset.prod_le_prod_of_subset_of_one_le₀ hsub
    (fun p h => zero_le_one.trans (localUpper_ge (hs p h).2)) hge).trans ?_
  rw [Finset.prod_insert (by simp [t]), Finset.prod_insert (by simp [t]),
    Finset.prod_insert (by simp [t])]
  have h := tail_bound t 11 (by decide) ht
  norm_num [tailUpper] at h
  norm_num [show localUpper 3 = 13/8 by norm_num [localUpper],
    show localUpper 5 = 97/96 by norm_num [localUpper],
    show localUpper 7 = 229/216 by norm_num [localUpper]]
  linarith

end D23
end
