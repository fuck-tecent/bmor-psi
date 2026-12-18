import Mathlib

namespace FareyPoisson
open Polynomial Finset
variable {F : Type} [Field F] {d : ℕ}
noncomputable def box (v : Fin d → F) : F[X] :=
  ∑ i, C (v i) * X ^ (i : ℕ)

lemma box_low (v : Fin d → F) (i : Fin d) : (box v).coeff i.val = v i := by
  simp [box, Fin.val_inj]

lemma box_deg (v : Fin d → F) : (box v).degree < ↑d := by
  rw [degree_lt_iff_coeff_zero]
  intro n hn
  simp only [box, finsetSum_coeff, coeff_C_mul_X_pow]
  exact sum_eq_zero fun i _ => ite_eq_right (ne_of_gt (i.isLt.trans_le hn))

lemma box_rep {p : F[X]} (hp : p.degree < ↑d) :
    ∃ v : Fin d → F, box v = p := by
  refine ⟨fun i => p.coeff i.val, ?_⟩
  ext n
  by_cases hn : n < d
  · exact box_low _ ⟨n,hn⟩
  · rw [(degree_lt_iff_coeff_zero _ _).mp (box_deg _) n (by omega),
      (degree_lt_iff_coeff_zero _ _).mp hp n (by omega)]

lemma box_add (v w : Fin d → F) : box (v+w) = box v + box w := by
  simp [box, add_mul, Finset.sum_add_distrib]

variable {h : F[X]} {ψ : AddChar F ℂ}

noncomputable def phase (ψ : AddChar F ℂ) (h a : F[X]) : ℂ :=
  ψ ((a %ₘ h).coeff (h.natDegree - 1))

lemma witness (hh : h.Monic) (hψ : ψ ≠ 1) (a : F[X]) (ha : ¬ h ∣ a) :
    ∃ w : Fin h.natDegree → F, phase ψ h (a * box w) ≠ 1 := by
  obtain ⟨t,ht⟩ : ∃ t, ψ t ≠ 1 := by
    by_contra! ht
    apply hψ
    ext t
    exact ht t
  let r := a %ₘ h
  have nr : r ≠ 0 := mt (modByMonic_eq_zero_iff_dvd hh).mp ha
  have lt : r.natDegree < h.natDegree := natDegree_lt_natDegree nr (degree_modByMonic_lt a hh)
  let n := h.natDegree - 1 - r.natDegree
  let c := t / r.leadingCoeff
  have hn : r.natDegree + n = h.natDegree - 1 := by unfold n; omega
  have hdeg : (C c * X ^ n).natDegree ≤ n :=
    natDegree_mul_le.trans (by simp)
  obtain ⟨w,hw⟩ := box_rep (d := h.natDegree) (p := C c * X ^ n)
    (degree_le_natDegree.trans_lt (by exact_mod_cast (show (C c * X ^ n).natDegree < h.natDegree by omega)))
  refine ⟨w, ?_⟩
  have he : (a * box w) %ₘ h = (r * box w) %ₘ h := by
    symm
    apply modByMonic_eq_of_dvd_sub hh
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (dvd_modByMonic_sub a h) _
  have hd : (r * box w).degree < h.degree := by
    rw [degree_eq_natDegree hh.ne_zero, hw]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast
      (show (r * (C c * X ^ n)).natDegree < h.natDegree from natDegree_mul_le.trans_lt (by omega)))
  unfold phase
  rw [he, (modByMonic_eq_self_iff hh).mpr hd, hw, mul_left_comm, coeff_C_mul,
    ← hn, coeff_mul_X_pow, coeff_natDegree, div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr nr)]
  exact ht

variable [Fintype F]

lemma orthog (hh : h.Monic) (hψ : ψ ≠ 1) (a b : F[X]) (ha : ¬ h ∣ a) :
    ∑ w : Fin h.natDegree → F, phase ψ h (a * box w + b) = 0 := by
  obtain ⟨z,hz⟩ := witness hh hψ a ha
  let f (w : Fin h.natDegree → F) := phase ψ h (a * box w + b)
  have hf (w) : f (w+z) = f w * phase ψ h (a * box z) := by
    unfold f phase
    rw [box_add, mul_add, add_right_comm, add_modByMonic, coeff_add, AddChar.map_add_eq_mul]
  have hs : (∑ w, f w) * phase ψ h (a * box z) = (∑ w, f w) := by
    rw [Finset.sum_mul]
    simp_rw [← hf]
    exact Equiv.sum_comp (Equiv.addRight z) f
  exact (mul_eq_zero.mp (show (∑ w, f w) * (phase ψ h (a * box z) - 1) = 0 by
    rw [mul_sub, mul_one, hs, sub_self])).resolve_right (sub_ne_zero.mpr hz)

lemma eval_sum (hh : h.Monic) (hψ : ψ ≠ 1) (u ui j k : F[X]) (hu : h ∣ u * ui - 1) :
    (∑ v : Fin h.natDegree → F, ∑ w : Fin h.natDegree → F,
      phase ψ h (u * box v * box w + j * box v + k * box w)) =
    ((Fintype.card F ^ h.natDegree : ℕ) : ℂ) * phase ψ h (-(j*k*ui)) := by
  let p := -(k*ui)
  obtain ⟨v,hv⟩ := box_rep ((degree_modByMonic_lt p hh).trans_le degree_le_natDegree)
  have h1 : h ∣ box v - p := by rw [hv]; exact dvd_modByMonic_sub _ _
  have h2 : h ∣ u * box v + k := by
    convert dvd_sub (dvd_mul_of_dvd_right h1 u) (dvd_mul_of_dvd_right hu k) using 1
    unfold p
    ring
  rw [Finset.sum_eq_single v]
  · have he (w : Fin h.natDegree → F) :
        phase ψ h (u * box v * box w + j * box v + k * box w) = phase ψ h (-(j*k*ui)) := by
      unfold phase
      rw [modByMonic_eq_of_dvd_sub (p₂ := -(j*k*ui)) hh (by
        convert dvd_add (dvd_mul_of_dvd_left h2 (box w)) (dvd_mul_of_dvd_right h1 j) using 1
        unfold p
        ring)]
    simp [he]
  · intro x _ hx
    have hn : ¬ h ∣ u * box x + k := by
      intro hdiv
      have h3 : h ∣ box x - p := by
        convert dvd_sub (dvd_mul_of_dvd_left hdiv ui) (dvd_mul_of_dvd_right hu (box x)) using 1
        unfold p
        ring
      have h4 : (box x).degree < h.degree := by
        rw [degree_eq_natDegree hh.ne_zero]
        exact box_deg _
      have he := modByMonic_eq_of_dvd_sub hh h3
      rw [(modByMonic_eq_self_iff hh).mpr h4, ← hv] at he
      apply hx
      funext i
      rw [← box_low x i, he, box_low]
    convert orthog hh hψ (u * box x + k) (j * box x) hn using 1
    apply Finset.sum_congr rfl
    intro w _
    congr 1
    ring
  · simp

end FareyPoisson
theorem part3 : (letI := Classical.propDecidable;
∀ (F : Type) [Field F] [Fintype F],
  let q : ℕ := Fintype.card F
  let ofVec : ∀ d : ℕ, (Fin d → F) → Polynomial F := fun d c =>
    (Finset.univ : Finset (Fin d)).sum (fun i => Polynomial.C (c i) * Polynomial.X ^ (i : ℕ))
  let laurentPrefix : ∀ N : ℕ, Polynomial F → Polynomial F → (Fin N → F) := fun _ a Q i =>
    (Polynomial.X * ((Polynomial.X ^ (i : ℕ) * a).modByMonic Q)).coeff Q.natDegree
  (∀ (ψ : AddChar F ℂ), ψ ≠ 1 →
    ∀ (h u u_inv j1 j2 : Polynomial F),
      h.Monic → 1 ≤ h.natDegree → h ∣ (u * u_inv - 1) →
      let d : ℕ := h.natDegree
      let eh : Polynomial F → ℂ := fun f => ψ ((f.modByMonic h).coeff (d - 1))
      (Finset.univ : Finset (Fin d → F)).sum (fun v =>
        (Finset.univ : Finset (Fin d → F)).sum (fun w =>
          eh (u * ofVec d v * ofVec d w + j1 * ofVec d v + j2 * ofVec d w))) =
        ((q ^ d : ℕ) : ℂ) * eh (-(j1 * j2 * u_inv)))) := by
  intro F inst ft q ofVec laurentPrefix ψ hψ h u ui j k hh _ hu
  convert FareyPoisson.eval_sum hh hψ u ui j k hu using 1
  all_goals simp only [FareyPoisson.phase, FareyPoisson.box, ofVec, q] <;> congr!
