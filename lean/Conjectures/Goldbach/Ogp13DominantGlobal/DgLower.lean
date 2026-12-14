import Conjectures.Goldbach.Anon13Eventual.ApDefs
import Conjectures.Goldbach.Anon13Positive.Power

namespace DG

-- Generalization of Anon13Zeros.majorize to a variable finite range.
theorem maxMap {X : Type} [Primcodable X] {f : X × ℕ → ℕ} {k : X → ℕ}
    (hf : Computable f) (hk : Computable k) :
    ∃ B : X → ℕ, Computable B ∧ ∀ x j, j < k x → f (x,j) ≤ B x := by
  let B := fun x : X => ∑ j ∈ Finset.range (k x), f (x,j)
  refine ⟨B, ?_, ?_⟩
  · have step : Computable₂ (fun x : X => fun s : ℕ × ℕ => s.2 + f (x,s.1)) :=
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hf.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))).to₂
    refine (Computable.nat_rec hk (.const 0) step).of_eq ?_
    intro x
    have recsum (t : ℕ) : Nat.rec (motive := fun _ => ℕ) 0
        (fun idx acc => acc + f (x,idx)) t = ∑ j ∈ Finset.range t, f (x,j) := by
      induction t with
      | zero => simp
      | succ t ih => rw [Finset.sum_range_succ, ← ih]
    exact recsum (k x)
  · intro x j hj
    exact Finset.single_le_sum (f := fun i => f (x,i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hj)

theorem lower (h : APos.PowerEstimate) :
    ∃ B : ℕ × ℕ → ℕ, Computable B ∧
    ∀ K D m : ℕ, 0 < m → m ≤ K → 4 ≤ D →
    ∀ (a w : Fin m → ℂ), AP.Sep w → (∀ i, ‖w i‖ = 1) →
    (∀ i, 1 ≤ (D : ℝ) * ‖a i‖) →
    (∃ (F : Type) (_f : Field F) (_nf : NumberField F) (σ : F →ₐ[ℚ] ℂ) (A W : Fin m → F),
      Module.finrank ℚ F ≤ D ∧ Real.log |(NumberField.discr F : ℝ)| ≤ (D : ℝ) ∧
      ∀ i, σ (A i) = a i ∧ σ (W i) = w i ∧
        Height.logHeight₁ (A i) ≤ (D : ℝ) ∧ Height.logHeight₁ (W i) ≤ (D : ℝ)) →
    ∀ n > B (K,D), 1/(D : ℝ) * Real.exp (-(n : ℝ)/D) ≤ ‖AP.powerSum a w n‖ := by
  obtain ⟨bound,hb,hpower⟩ := h
  obtain ⟨B,hB,hcap⟩ := maxMap
    (f := fun x : (ℕ × ℕ) × ℕ => bound (x.2,x.1.2)) (k := fun x => x.1 + 1)
    (hb.comp (Computable.snd.pair (Computable.snd.comp Computable.fst)))
    (Primrec.succ.to_comp.comp Computable.fst)
  refine ⟨B,hB,?_⟩
  rintro K D m hm hmK hD a w hw hnorm ha ⟨F,f,nf,σ,A,W,hdeg,hdisc,hmap⟩ n hn
  have hA (i) : σ (A i) = a i := (hmap i).1
  have hW (i) : σ (W i) = w i := (hmap i).2.1
  have hbnd (i) : A i ≠ 0 ∧ W i ≠ 0 ∧
      Height.logHeight₁ (A i) ≤ (D : ℝ) ∧ Height.logHeight₁ (W i) ≤ (D : ℝ) := by
    refine ⟨?_,fun e => hw.1 i (by rw [← hW, e, map_zero]),(hmap i).2.2⟩
    intro e
    have h1 := ha i
    rw [← hA, e, map_zero, norm_zero, mul_zero] at h1
    exact (not_le.mpr zero_lt_one) h1
  have hsep (i j) (hij : i ≠ j) (q : ℕ) (hq : 1 ≤ q) : W i ^ q ≠ W j ^ q := by
    intro e
    apply hw.2 i j hij q hq
    rw [← hW, ← hW, ← map_pow, ← map_pow, e]
  have hbn : bound (m,D) < n :=
    (hcap (K,D) m (Nat.lt_succ_of_le hmK)).trans_lt hn
  have hlo := hpower m D hm (by omega) F σ hdeg hdisc A W hbnd hsep n hbn
  simp only [hA,hW,norm_mul,norm_pow,hnorm,one_pow,mul_one] at hlo
  apply le_trans _ hlo.le
  exact mul_le_mul_of_nonneg_right
    ((div_le_iff₀' (by exact_mod_cast (show 0 < D by omega) : (0 : ℝ) < D)).mpr (ha _))
    (Real.exp_pos _).le

end DG
