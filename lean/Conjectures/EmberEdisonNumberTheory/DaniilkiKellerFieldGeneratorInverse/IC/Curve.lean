import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Basic
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.IC.Poly
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.IC.Valued
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/IC/Curve.lean
-/

open Polynomial

namespace RationalFibre.IC

variable {k : Type*} [Field k]

 
noncomputable def ray : Poly2 k →+* (Poly2 k)[X] :=
  MvPolynomial.eval₂Hom ((C : Poly2 k →+* (Poly2 k)[X]).comp MvPolynomial.C)
    (fun i => C (MvPolynomial.X i) * (1 + X))

lemma ray_eval_zero (P : Poly2 k) : (ray P).eval 0 = P := by
  have : (evalRingHom (0 : Poly2 k)).comp ray = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [ray]
    · intro i; simp [ray]
  exact congrArg (fun φ : Poly2 k →+* Poly2 k => φ P) this

lemma ray_eval_neg_one (P : Poly2 k) :
    (ray P).eval (-1) = MvPolynomial.C (MvPolynomial.constantCoeff P) := by
  have : (evalRingHom (-1 : Poly2 k)).comp ray =
      (MvPolynomial.C : k →+* Poly2 k).comp MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [ray]
    · intro i; simp [ray]
  exact congrArg (fun φ : Poly2 k →+* Poly2 k => φ P) this

variable {Ω : Type*} [Field Ω]

 
lemma ray_map_eval (ι : Poly2 k →+* Ω) (w : Ω) (P : Poly2 k) :
    ((ray P).map ι).eval w =
      MvPolynomial.eval₂Hom (ι.comp MvPolynomial.C) (fun i => ι (MvPolynomial.X i) * (1 + w)) P := by
  have : (evalRingHom w).comp ((mapRingHom ι).comp ray) =
      MvPolynomial.eval₂Hom (ι.comp MvPolynomial.C) (fun i => ι (MvPolynomial.X i) * (1 + w)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [ray]
    · intro i; simp [ray]
  exact congrArg (fun φ : Poly2 k →+* Ω => φ P) this

 
lemma exists_ray_coeff_ne_zero {P : Poly2 k} (hP : ∀ c, P ≠ MvPolynomial.C c) :
    ∃ n, 1 ≤ n ∧ (ray P).coeff n ≠ 0 := by
  by_contra h
  push Not at h
  have hC : ray P = C ((ray P).coeff 0) := by
    refine Polynomial.ext fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [coeff_C, ite_eq_right (Nat.pos_iff_ne_zero.mp hn)]; exact h n hn
  have h1 := ray_eval_neg_one P
  rw [hC, eval_C, coeff_zero_eq_eval_zero, ray_eval_zero] at h1
  exact hP _ h1

 
noncomputable def kToV (ι : Poly2 k →+* Ω) (𝒱 : ValuationSubring Ω)
    (hk : ∀ c : k, ι (MvPolynomial.C c) ∈ 𝒱) : k →+* 𝒱 :=
  (ι.comp MvPolynomial.C).codRestrict 𝒱 hk

@[simp] lemma kToV_coe (ι : Poly2 k →+* Ω) (𝒱 : ValuationSubring Ω)
    (hk : ∀ c : k, ι (MvPolynomial.C c) ∈ 𝒱) (c : k) :
    ((kToV ι 𝒱 hk c : 𝒱) : Ω) = ι (MvPolynomial.C c) := rfl

 
lemma exists_lift (𝒱 : ValuationSubring Ω) (p : Ω[X]) (hp : ∀ n, p.coeff n ∈ 𝒱) :
    ∃ q : 𝒱[X], q.map (algebraMap 𝒱 Ω) = p := by
  have : p ∈ Polynomial.lifts (algebraMap 𝒱 Ω) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨p.coeff n, hp n⟩, rfl⟩
  obtain ⟨q, hq⟩ := this
  exact ⟨q, by simpa using hq⟩

 
theorem lemmaJ [IsAlgClosed Ω] [Infinite k] (ι : Poly2 k →+* Ω) (hι : Function.Injective ι)
    (𝒱 : ValuationSubring Ω) (hk : ∀ c : k, ι (MvPolynomial.C c) ∈ 𝒱)
    {F G : Poly2 k} (hF𝒱 : ι F ∈ 𝒱) (hG𝒱 : ι G ∈ 𝒱) (hFc : ∀ c, F ≠ MvPolynomial.C c)
    (i : Fin 2) (hx : ι (MvPolynomial.X i) ∉ 𝒱)
    (A : (k[X][X])[X]) (hAdeg : 1 ≤ A.natDegree)
    (hA : (A.map (bev MvPolynomial.C F G)).eval (MvPolynomial.X i) = 0) :
    ∃ l₁ l₂ : (IsLocalRing.ResidueField 𝒱)[X], (0 < l₁.natDegree ∨ 0 < l₂.natDegree) ∧
      l₁.eval 0 = IsLocalRing.residue 𝒱 ⟨ι F, hF𝒱⟩ ∧
      l₂.eval 0 = IsLocalRing.residue 𝒱 ⟨ι G, hG𝒱⟩ ∧
      bev ((C : _ →+* (IsLocalRing.ResidueField 𝒱)[X]).comp
        ((IsLocalRing.residue 𝒱).comp (kToV ι 𝒱 hk))) l₁ l₂ A.leadingCoeff = 0 := by
  classical
  set v := 𝒱.valuation
  set res := IsLocalRing.residue 𝒱
  set ρ := kToV ι 𝒱 hk
  let P : Fin 2 → Poly2 k := ![F, G]
  have hP𝒱 : ∀ j, ι (P j) ∈ 𝒱 := by intro j; fin_cases j <;> simpa [P]
  let c : Fin 2 → ℕ → Ω := fun j n => ι ((ray (P j)).coeff n)
  set N := max (ray F).natDegree (ray G).natDegree
  have hcN : ∀ j n, c j n ≠ 0 → n ≤ N := by
    intro j n hn
    have h1 : (ray (P j)).coeff n ≠ 0 := fun h => hn (by simp [c, h])
    have h2 := le_natDegree_of_ne_zero h1
    fin_cases j
    · exact le_trans h2 (le_max_left _ _)
    · exact le_trans h2 (le_max_right _ _)
  let s : Finset (Fin 2 × ℕ) :=
    (Finset.univ ×ˢ Finset.Icc 1 N).filter (fun p => c p.1 p.2 ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨n, hn1, hn⟩ := exists_ray_coeff_ne_zero hFc
    have hcn : c 0 n ≠ 0 := by
      simp only [c, P, Matrix.cons_val_zero]
      exact fun h => hn (hι (by rw [h, map_zero]))
    exact ⟨(0, n), by simp [s, hcn, hn1, hcN 0 n hcn]⟩
  obtain ⟨lam, hlam1, ⟨j₀, n₀⟩, hj₀s, hlam2⟩ := exists_scaling 𝒱 s hs (fun p => p.2)
    (fun p hp => by simp only [s, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp; omega)
    (fun p => c p.1 p.2) (fun p hp => by simp only [s, Finset.mem_filter] at hp; exact hp.2)
  
  let Φ : Fin 2 → Ω[X] := fun j => ((ray (P j)).map ι).comp (C lam * X)
  have hΦcoeff : ∀ j n, (Φ j).coeff n = c j n * lam ^ n := by
    intro j n; simp [Φ, c, comp_C_mul_X_coeff]
  have hΦ𝒱 : ∀ j n, (Φ j).coeff n ∈ 𝒱 := by
    intro j n
    rw [hΦcoeff]
    by_cases h0 : c j n = 0
    · rw [h0, zero_mul]; exact 𝒱.zero_mem
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [pow_zero, mul_one, c]
      rw [coeff_zero_eq_eval_zero, ray_eval_zero]; exact hP𝒱 j
    · apply (𝒱.valuation_le_one_iff _).1
      exact hlam1 (j, n) (by simp [s, h0, Nat.one_le_iff_ne_zero.mpr hn.ne', hcN j n h0])
  choose Ψ hΨ using fun j => exists_lift 𝒱 (Φ j) (hΦ𝒱 j)
  let l : Fin 2 → (IsLocalRing.ResidueField 𝒱)[X] := fun j => (Ψ j).map res
  have hΨcoeff : ∀ j n, ((Ψ j).coeff n : Ω) = (Φ j).coeff n := by
    intro j n; rw [← hΨ j, coeff_map]; rfl
  have hl_eval : ∀ j (a : 𝒱), (l j).eval (res a) = res ((Ψ j).eval a) := by
    intro j a; simp only [l, eval_map, eval₂_at_apply]
  have hΨ_eval : ∀ j (a : 𝒱), (((Ψ j).eval a : 𝒱) : Ω) = (Φ j).eval (a : Ω) := by
    intro j a
    rw [← hΨ j, eval_map]
    exact (eval₂_at_apply (p := Ψ j) (algebraMap 𝒱 Ω) a).symm
  have hΦ0 : ∀ j, (Φ j).eval 0 = ι (P j) := by
    intro j
    rw [← coeff_zero_eq_eval_zero, hΦcoeff, pow_zero, mul_one]
    simp only [c]
    rw [coeff_zero_eq_eval_zero, ray_eval_zero]
  have hbase : ∀ j, (l j).eval 0 = res ⟨ι (P j), hP𝒱 j⟩ := by
    intro j
    have h1 := hl_eval j 0
    rw [map_zero] at h1
    rw [h1]
    have h2 : (Ψ j).eval 0 = ⟨ι (P j), hP𝒱 j⟩ := by
      apply Subtype.ext
      rw [hΨ_eval]
      exact hΦ0 j
    rw [h2]
  refine ⟨l 0, l 1, ?_, ?_, ?_, ?_⟩
  · 
    have hj₀ : n₀ ≠ 0 := by
      simp only [s, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hj₀s; omega
    have hunit : IsUnit ((Ψ j₀).coeff n₀) := by
      rw [ValuationSubring.valuation_eq_one_iff]
      change v (((Ψ j₀).coeff n₀ : 𝒱) : Ω) = 1
      rw [hΨcoeff, hΦcoeff]; exact hlam2
    have hne : (l j₀).coeff n₀ ≠ 0 := by
      simp only [l, coeff_map]; exact (hunit.map res).ne_zero
    have hpos : 0 < (l j₀).natDegree :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero hj₀) (le_natDegree_of_ne_zero hne)
    fin_cases j₀
    · exact Or.inl hpos
    · exact Or.inr hpos
  · exact hbase 0
  · exact hbase 1
  · 
    set Q := bev ((C : _ →+* (IsLocalRing.ResidueField 𝒱)[X]).comp (res.comp ρ)) (l 0) (l 1)
      A.leadingCoeff
    
    let bad : Set k := {s₀ | v (1 + lam * ι (MvPolynomial.C s₀)) < 1}
    have hbad : bad.Subsingleton := by
      intro s₀ h₀ s₁ h₁
      by_contra hne
      have hd : ι (MvPolynomial.C s₀) - ι (MvPolynomial.C s₁) = ι (MvPolynomial.C (s₀ - s₁)) := by
        simp [map_sub]
      have hsub0 : s₀ - s₁ ≠ 0 := sub_ne_zero.mpr hne
      have hv1 : v (ι (MvPolynomial.C (s₀ - s₁))) = 1 := by
        apply valuation_eq_one_of_mem_of_inv_mem
        · intro h0; apply hsub0; apply MvPolynomial.C_injective (Fin 2) k; apply hι; simpa using h0
        · exact hk _
        · have hinv : (ι (MvPolynomial.C (s₀ - s₁)))⁻¹ = ι (MvPolynomial.C (s₀ - s₁)⁻¹) := by
            symm
            apply eq_inv_of_mul_eq_one_left
            rw [← map_mul, ← map_mul, inv_mul_cancel₀ hsub0, map_one, map_one]
          rw [hinv]; exact hk _
      exact not_two_bad 𝒱 lam _ _ ((𝒱.valuation_le_one_iff _).2 (hk s₀)) (hd ▸ hv1) h₀ h₁
    
    have hroot : ∀ s₀ : k, s₀ ∉ bad → Q.IsRoot (res (ρ s₀)) := by
      intro s₀ hgood
      set σ : 𝒱 := ρ s₀
      set w : Ω := lam * ι (MvPolynomial.C s₀)
      set E := MvPolynomial.eval₂Hom (ι.comp MvPolynomial.C)
        (fun i => ι (MvPolynomial.X i) * (1 + w))
      have hEP : ∀ j, E (P j) = (((Ψ j).eval σ : 𝒱) : Ω) := by
        intro j
        rw [hΨ_eval]
        simp only [Φ, eval_comp, eval_mul, eval_C, eval_X, kToV_coe, σ, ρ]
        exact (ray_map_eval ι w (P j)).symm
      
      have hEC : E.comp MvPolynomial.C = ι.comp MvPolynomial.C := by
        ext r; simp [E]
      set a₀ := A.leadingCoeff
      set y : 𝒱 := bev ρ ((Ψ 0).eval σ) ((Ψ 1).eval σ) a₀
      have hcoef : ∀ b : k[X][X], E (bev MvPolynomial.C F G b) =
          ((bev ρ ((Ψ 0).eval σ) ((Ψ 1).eval σ) b : 𝒱) : Ω) := by
        intro b
        rw [bev_map, hEC]
        have h2 := bev_map ρ (algebraMap 𝒱 Ω) ((Ψ 0).eval σ) ((Ψ 1).eval σ) b
        change _ = algebraMap 𝒱 Ω _
        rw [h2]
        have hF' := hEP 0; have hG' := hEP 1
        simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hF' hG'
        rw [hF', hG']
        rfl
      set p : Ω[X] := A.map ((E.comp (bev MvPolynomial.C F G)))
      have hpeval : p.eval (E (MvPolynomial.X i)) = 0 := by
        have := congrArg E hA
        rw [map_zero, ← eval₂_at_apply, eval₂_map] at this
        rw [eval_map]; exact this
      have hpc : ∀ n, v (p.coeff n) ≤ 1 := by
        intro n
        rw [coeff_map, RingHom.comp_apply, hcoef, 𝒱.valuation_le_one_iff]
        exact SetLike.coe_mem _
      have hz : 1 < v (E (MvPolynomial.X i)) := by
        have hEX : E (MvPolynomial.X i) = ι (MvPolynomial.X i) * (1 + w) := by simp [E]
        rw [hEX, map_mul]
        have hx1 : 1 < v (ι (MvPolynomial.X i)) := by
          rw [← not_le, 𝒱.valuation_le_one_iff]; exact hx
        have hw1 : 1 ≤ v (1 + w) := not_lt.mp hgood
        calc (1 : _) < v (ι (MvPolynomial.X i)) := hx1
          _ = v (ι (MvPolynomial.X i)) * 1 := (mul_one _).symm
          _ ≤ v (ι (MvPolynomial.X i)) * v (1 + w) := by gcongr
      have hlt := coeff_lt_one_of_root 𝒱 hAdeg (natDegree_map_le) hpc hz hpeval
      rw [coeff_map, RingHom.comp_apply, hcoef] at hlt
      have hy : res y = 0 := by
        rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
        exact hlt
      have hQ : Q.eval (res σ) = res y := by
        have h1 := bev_map ((C : _ →+* (IsLocalRing.ResidueField 𝒱)[X]).comp (res.comp ρ))
          (evalRingHom (res σ)) (l 0) (l 1) a₀
        have h2 := bev_map ρ res ((Ψ 0).eval σ) ((Ψ 1).eval σ) a₀
        have hc : (evalRingHom (res σ)).comp
            ((C : _ →+* (IsLocalRing.ResidueField 𝒱)[X]).comp (res.comp ρ)) = res.comp ρ := by
          ext r; simp
        rw [hc, coe_evalRingHom, hl_eval, hl_eval] at h1
        exact h1.trans h2.symm
      rw [IsRoot, hQ, hy]
    have hinf : Set.Infinite {x | Q.IsRoot x} := by
      have hgood : Set.Infinite badᶜ := (hbad.finite).infinite_compl
      refine Set.Infinite.mono ?_ (hgood.image ((res.comp ρ).injective.injOn))
      rintro _ ⟨s₀, hs₀, rfl⟩
      exact hroot s₀ hs₀
    exact eq_zero_of_infinite_isRoot Q hinf

end RationalFibre.IC
