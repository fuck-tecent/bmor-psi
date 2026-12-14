import Mathlib
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Jets
import Conjectures.Goldbach.PolynomialTripleCollisions

-- StableDense
section
/-! Equations with controlled linear coefficients from an almost isometric logarithmic basis. -/
noncomputable section
namespace EightStableRing
namespace Poly

open BLRowDeriv OAI.NumberTheory.Transcendence.Fields MvPolynomial
variable {σ J H : Type} [Field H] [CharZero H] [Algebra ℚ H]

theorem select_partial (P : MvPolynomial σ ℚ)
    (h : P ≠ C (constantCoeff P)) :
    ∃ i : σ, pderiv i P ≠ 0 := by
  classical
  by_contra! hh
  apply h
  apply MvPolynomial.ext
  intro e
  by_cases e0 : e = 0
  · subst e
    rw [coeff_C,ite_eq_left rfl,constantCoeff_eq]
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr e0
  have he : Finsupp.single i 1 ≤ e :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  have eq := coeff_pderiv (i := i) P (e - Finsupp.single i 1)
  rw [tsub_add_cancel_of_le he, hh, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at eq
  rw [coeff_C,ite_eq_right (Ne.symm e0)]
  exact (mul_eq_zero.mp eq.symm).resolve_right (by positivity)

theorem pderiv_lt (P : MvPolynomial σ ℚ) (i : σ) (h : pderiv i P ≠ 0) :
    (pderiv i P).totalDegree < P.totalDegree := by
  have hs : ∀ e ∈ (pderiv i P).support, Finsupp.degree e + 1 ≤ P.totalDegree := by
    intro e he
    have h0 := mem_support_iff.mp he
    rw [coeff_pderiv] at h0
    have h1 := left_ne_zero_of_mul h0
    have h2 : Finsupp.degree (e + Finsupp.single i 1) ≤ P.totalDegree :=
      le_totalDegree (mem_support_iff.mpr h1)
    rwa [map_add, Finsupp.degree_single] at h2
  have hle : (pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
    apply Finset.sup_le
    intro e he
    exact Nat.le_sub_one_of_lt (hs e he)
  obtain ⟨e,he⟩ := (MvPolynomial.support_nonempty.mpr h)
  have := hs e he
  omega

variable {b : J → H}

def coords (b : J → H) (f : H) : Option J → H := fun i => i.elim f b

theorem partial_formula (hb : IsTranscendenceBasis ℚ b) (f : H) (j : J)
    (P : MvPolynomial (Option J) ℚ) :
    partialD hb j (aeval (coords b f) P) =
      aeval (coords b f) (pderiv none P) * partialD hb j f +
      aeval (coords b f) (pderiv (some j) P) := by
  classical
  induction P using induction_on with
  | C r => simp only [aeval_C, Derivation.map_algebraMap,pderiv_C,map_zero,zero_mul,add_zero]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p i hp =>
    cases i with
    | none =>
      simp only [map_mul,Derivation.leibniz,aeval_X,pderiv_X_self,
        pderiv_X_of_ne (show none ≠ some j by simp),map_one,map_zero,map_add,smul_eq_mul,hp]
      simp only [coords, Option.elim_none]
      ring
    | some k =>
      by_cases e : j = k
      · subst k
        simp only [map_mul,Derivation.leibniz,aeval_X,pderiv_X_self,
          pderiv_X_of_ne (show some j ≠ none by simp),map_one,map_zero,map_add,smul_eq_mul,hp]
        simp only [coords, Option.elim_some,partial_apply,ite_true]
        ring
      · simp only [map_mul,Derivation.leibniz,aeval_X,
          pderiv_X_of_ne (show some k ≠ none by simp),
          pderiv_X_of_ne (show some k ≠ some j by simp [Ne.symm e]),map_zero,map_add,smul_eq_mul,hp]
        simp only [coords, Option.elim_some,partial_apply,ite_eq_right e]
        ring

theorem relation (hb : IsTranscendenceBasis ℚ b) (f : H) :
    ∃ P : MvPolynomial (Option J) ℚ, aeval (coords b f) P = 0 ∧
      aeval (coords b f) (pderiv none P) ≠ 0 := by
  classical
  let y := coords b f
  have hn : ¬ AlgebraicIndependent ℚ y := by
    intro hi
    obtain ⟨E,hE⟩ := exists_derivation hi (fun i => i.elim (1 : H) (fun _ => 0))
    have h0 : E = 0 := deriv_ext hb (fun j => hE (some j))
    have hh := hE none
    rw [h0] at hh
    exact zero_ne_one hh
  rw [algebraicIndependent_iff] at hn
  push Not at hn
  obtain ⟨p,hp,hp0⟩ := hn
  let S := {P : MvPolynomial (Option J) ℚ | aeval y P = 0 ∧ P ≠ 0}
  obtain ⟨P,⟨hP,h0⟩,hmin⟩ := (measure (fun Q : MvPolynomial (Option J) ℚ => Q.totalDegree)).wf.has_min
    S ⟨p,hp,hp0⟩
  refine ⟨P,hP,?_⟩
  intro hd
  obtain ⟨i,hi⟩ := select_partial P (by
    intro e
    rw [e,aeval_C] at hP
    exact h0 (e.trans (by rw [(map_eq_zero (algebraMap ℚ H)).mp hP, map_zero])))
  apply hmin _ _ (pderiv_lt P i hi)
  refine ⟨?_,hi⟩
  cases i with
  | none => exact hd
  | some j =>
    have h := partial_formula hb f j P
    change aeval (coords b f) P = 0 at hP
    rw [hP,map_zero,hd,zero_mul,zero_add] at h
    exact h.symm

variable {v : AbsoluteValue H ℝ} {c c₀ : ℝ} {a : H}

theorem prepared_relation (hb : IsTranscendenceBasis ℚ b)
    (he : ∀ j x, v (b j * partialD hb j x) ≤ c₀ * v x)
    (hc₀ : 0 ≤ c₀) (ha₀ : a ≠ 0) (hsep : v a * c * c₀ ≤ 1)
    (f y : H) (hy : y ≠ 0) (hf : v f ≤ c * v y) :
    ∃ P : MvPolynomial (Option J) ℚ, ∃ B : H, B ≠ 0 ∧
      eval₂Hom (algebraMap ℚ H) (coords b f) P = 0 ∧
      y / a * eval₂Hom (algebraMap ℚ H) (coords b f) (pderiv none P) = B ∧
      ∀ i, v (B⁻¹ * (coords b (y / a) i *
        eval₂Hom (algebraMap ℚ H) (coords b f) (pderiv i P))) ≤ 1 := by
  obtain ⟨P,hp,hl⟩ := relation hb f
  let p₀ := aeval (coords b f) (pderiv none P)
  let B := y / a * p₀
  have hb₀ : B ≠ 0 := mul_ne_zero (div_ne_zero hy ha₀) hl
  refine ⟨P,B,hb₀,hp,rfl,fun i => ?_⟩
  change v (B⁻¹ * (coords b (y/a) i * aeval (coords b f) (pderiv i P))) ≤ 1
  cases i with
  | none =>
    change v (B⁻¹ * B) ≤ 1
    rw [inv_mul_cancel₀ hb₀,map_one]
  | some j =>
    have heq := partial_formula hb f j P
    rw [hp,map_zero,eq_comm,add_eq_zero_iff_neg_eq] at heq
    have ht : B⁻¹ * (b j * aeval (coords b f) (pderiv (some j) P)) =
        -(a * (b j * partialD hb j f) / y) := by
      rw [← heq]
      change (y/a*p₀)⁻¹ * (b j * -(p₀ * _)) = _
      have hx : p₀ ≠ 0 := hl
      field_simp
    change v (B⁻¹ * (b j * _)) ≤ 1
    rw [ht,v.map_neg,map_div₀,map_mul,div_le_one (v.pos hy)]
    calc
      _ ≤ v a * (c₀ * (c * v y)) := mul_le_mul_of_nonneg_left
        ((he j f).trans (mul_le_mul_of_nonneg_left hf hc₀)) (v.nonneg _)
      _ = (v a * c * c₀) * v y := by ring
      _ ≤ v y := mul_le_of_le_one_left (v.nonneg _) hsep

end Poly
end EightStableRing
end
noncomputable section
namespace EightStableRing

variable {H I L J : Type} [Field H] [CharZero H] [Algebra ℚ H] [Fintype I]
    {v : AbsoluteValue H ℝ}

def Controls (v : AbsoluteValue H ℝ) (P : Subring H → Prop) :=
  ∃ T : Set H, T.Finite ∧ (∀ x ∈ T, v x ≤ 1) ∧ ∀ A : Subring H, T ⊆ A → P A

namespace Controls

variable {P Q : Subring H → Prop}

omit [CharZero H] [Algebra ℚ H] in
theorem imp (h : Controls v P) (e : ∀ A, P A → Q A) : Controls v Q := by
  obtain ⟨T,hT,ht,hp⟩ := h
  exact ⟨T,hT,ht,fun A hA => e A (hp A hA)⟩

omit [CharZero H] [Algebra ℚ H] in
theorem and (h : Controls v P) (g : Controls v Q) : Controls v (fun A => P A ∧ Q A) := by
  obtain ⟨T,hT,ht,hp⟩ := h
  obtain ⟨S,hS,hs,hq⟩ := g
  exact ⟨T ∪ S,hT.union hS,fun x hx => hx.elim (ht x) (hs x),
    fun A hA => ⟨hp A (Set.subset_union_left.trans hA),hq A (Set.subset_union_right.trans hA)⟩⟩

omit [CharZero H] [Algebra ℚ H] in
theorem all {L : Type} [Finite L] {P : L → Subring H → Prop} (h : ∀ i, Controls v (P i)) :
    Controls v (fun A => ∀ i, P i A) := by
  unfold Controls at h
  choose T hT ht hp using h
  refine ⟨⋃ i, T i,Set.finite_iUnion hT,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact ht i x hi
  · exact fun A hA i => hp i A ((Set.subset_iUnion T i).trans hA)

omit [CharZero H] [Algebra ℚ H] in
theorem finite (hv : IsNonarchimedean v) {x : Jet I H}
    (hx : x ∈ Jet.finite) (hi : x ∈ Jet.overRing (Jet.unitBall v hv)) :
    Controls v (fun A => x ∈ Jet.overRing A) :=
  ⟨Set.range x.atWord,Jet.finite_values hx,
    fun _ ⟨w,hw⟩ => hw ▸ hi w,fun _ hA w => hA ⟨w,rfl⟩⟩

omit [CharZero H] [Algebra ℚ H] in
theorem element {x : H} (hx : v x ≤ 1) : Controls v (fun A => x ∈ A) :=
  ⟨{x},Set.finite_singleton x,by simpa,fun _ hA => hA (Set.mem_singleton _)⟩

omit [CharZero H] in
theorem ring (hv : IsNonarchimedean v)
    (hQ : ∀ q : ℚ, q ≠ 0 → v (algebraMap ℚ H q) = 1)
    (h : Controls v P) :
    ∃ A : Subalgebra ℤ H, A.FG ∧ (∀ x ∈ A, v x ≤ 1) ∧ P A.toSubring := by
  obtain ⟨T,hT,ht,hp⟩ := h
  exact ⟨Algebra.adjoin ℤ T, Subalgebra.fg_def.mpr ⟨T,hT,rfl⟩,
    adjoin_bound hv hQ ht, hp _ (Algebra.subset_adjoin (R := ℤ) (s := T))⟩

end Controls

def Determines (A : Subring H) (U : J → Jet I H) (V : Jet I H) : Prop :=
  ∀ w : List I, (∀ j, U j ∈ Jet.through A w.length) →
    (∀ r : List I, r.length < w.length → V.atWord r ∈ A) → V.atWord w ∈ A

omit [CharZero H] [Algebra ℚ H] [Fintype I] in
theorem solve_jets (A : Subring H) (U : L → Jet I H) (V : I × L → Jet I H)
    (j : J → L) (hu : ∀ l, (U l).atWord [] = 0)
    (hd : ∀ z, Determines A (U ∘ j) (V z))
    (hs : ∀ z : I × L, Jet.shift z.1 (U z.2) - V z ∈ Jet.overRing A) :
    ∀ l, U l ∈ Jet.overRing A := by
  have h : ∀ n : ℕ, (∀ l, U l ∈ Jet.through A n) ∧
      ∀ z, V z ∈ Jet.through A n := by
    intro n
    induction n with
    | zero =>
      have h0 : ∀ l, U l ∈ Jet.through A 0 := by
        intro l r hr
        rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hr),hu]
        exact A.zero_mem
      refine ⟨h0,?_⟩
      intro z w hw
      rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)]
      exact hd z [] (fun i => h0 (j i)) (fun r h => by simp at h)
    | succ n ih =>
      have hn : ∀ l, U l ∈ Jet.through A (n+1) := by
        intro l r hr
        cases r with
        | nil => rw [hu]; exact A.zero_mem
        | cons i r =>
          have hc := A.add_mem (hs (i,l) r) (ih.2 (i,l) r (Nat.le_of_succ_le_succ hr))
          rw [Jet.at_sub,sub_add_cancel] at hc
          exact hc
      refine ⟨hn,?_⟩
      intro z w hw
      exact hd z w (fun i r hr => hn (j i) r (hr.trans hw))
        (fun r hr => ih.2 z r (by omega))
  exact fun l w => (h w.length).1 l w le_rfl

namespace Jet

omit [CharZero H] [Algebra ℚ H] [Fintype I] in
theorem finite_shift (i : I) {x : Jet I H} (hx : x ∈ finite) : shift i x ∈ finite := by
  obtain ⟨n,h⟩ := hx
  exact ⟨n,fun r hr => h (i::r) (by simp only [List.length_cons]; omega)⟩

omit [CharZero H] in
theorem compare_shift
    (hv : IsNonarchimedean v)
    (D : I → Derivation ℚ H H) (i : I) {a d y t : H} (ha : a ≠ 0) (hd : d ≠ 0) (ht : t ≠ 0)
    {T U T' V : Jet I H} (he : Jet.J D a y = T + C (d * t) * U)
    (he' : Jet.J D a (D i y) = T' + C (d * (t/a)) * V)
    (hf : T ∈ finite) (hf' : T' ∈ finite)
    (hu : U ∈ overRing (unitBall v hv)) (hv' : V ∈ overRing (unitBall v hv)) :
    Controls v (fun A => shift i U - V ∈ overRing A) := by
  have h1 := congrArg (shift i) he
  have hs : shift i (C (d*t)) = 0 := rfl
  rw [J_shift,he',shift_add,shift_mul,hs,zero_mul,zero_add,mul_add,←mul_assoc,
    ←map_mul,show a*(d*(t/a)) = d*t by field_simp] at h1
  have hr : C (d * t) * (shift i U - V) = C a * T' - shift i T := by
    rw [mul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (C a * T')]; exact
      (show _ from by rw [add_comm, ← h1, add_comm]))
  apply Controls.finite hv
  · have h2 : C (d * t)⁻¹ * (C (d * t) * (shift i U - V)) = shift i U - V := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (mul_ne_zero hd ht), map_one, one_mul]
    rw [← h2, hr]
    exact finite.mul_mem (C_finite _) (finite.sub_mem
      (finite.mul_mem (C_finite _) hf') (finite_shift _ hf))
  · exact (overRing _).sub_mem (fun w => hu (i::w)) hv'

omit [CharZero H] in
theorem unsplit
    (hv : IsNonarchimedean v) (D : I → Derivation ℚ H H) {a d y t : H}
    {c : ℝ} (hc : 0 ≤ c) (hD : ∀ i x, v (D i x) ≤ c * v x)
    (ha : v a * c < 1)
    (hd : v d ≤ 1) (ht : t ≠ 0) (hy : v y ≤ v t)
    {T U : Jet I H} (he : Jet.J D a y = T + C (d*t) * U)
    (hf : T ∈ finite) (hu : U ∈ overRing (unitBall v hv)) :
    Controls v (fun A => U ∈ overRing A → C t⁻¹ * Jet.J D a y ∈ overRing A) := by
  have hh : C t⁻¹ * Jet.J D a y = C t⁻¹ * T + C d * U := by
    rw [he,mul_add,← mul_assoc (C t⁻¹), ← map_mul,
      mul_left_comm t⁻¹, inv_mul_cancel₀ ht,mul_one]
  have hi : C t⁻¹ * T ∈ overRing (unitBall v hv) := by
    rw [show C t⁻¹ * T = C t⁻¹ * Jet.J D a y - C d * U from eq_sub_of_add_eq hh.symm]
    apply (overRing _).sub_mem
    · intro w
      change v ((C t⁻¹ * Jet.J D a y).atWord w) ≤ 1
      rw [C_mul_at,map_mul,map_inv₀,inv_mul_le_iff₀ (v.pos ht),mul_one]
      exact (jet_bound D a hc hD y w).trans
        ((mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀
          (mul_nonneg (v.nonneg _) hc) ha.le)).trans hy)
    · apply (overRing _).mul_mem _ hu
      intro w
      cases w with
      | nil => exact hd
      | cons i w => exact (unitBall v hv).zero_mem
  apply ((Controls.finite hv (finite.mul_mem (C_finite _) hf) hi).and (Controls.element hd)).imp
  intro A h hU
  rw [hh]
  apply (overRing _).add_mem h.1
  apply (overRing _).mul_mem _ hU
  intro w
  cases w with
  | nil => exact h.2
  | cons i w => exact A.zero_mem

end Jet
open Filter BLRowDeriv

theorem eventually_controls
    (hv : IsNonarchimedean v)
    {D : I → Derivation ℚ H H} {a : H} {c c₀ : ℝ} (hc : 1 ≤ c)
    (hD : ∀ i x, v (D i x) ≤ c * v x) (ha₀ : a ≠ 0) (ha : v a * c < 1)
    (hc₀ : 0 ≤ c₀) (hsep : v a * c * c₀ ≤ 1)
    {b : J → H} (hb : IsTranscendenceBasis ℚ b)
    (he : ∀ j x, v (b j * partialD hb j x) ≤ c₀ * v x)
    (f y : H) (hy : y ≠ 0) (hf : v f ≤ c * v y) :
    ∀ᶠ n : ℕ in atTop,
      ∀ T U : Option J → Jet I H,
      (∀ k, Jet.J D a (Poly.coords b f k) =
        T k + Jet.C (a^n * Poly.coords b (y/a) k) * U k) →
      (∀ k, T k ∈ Jet.finite) →
      (∀ k, U k ∈ Jet.overRing (Jet.unitBall v hv)) →
      (∀ k, (U k).atWord [] = 0) →
      Controls v (fun A => Determines A (U ∘ some) (U none)) := by
  obtain ⟨P,B,hB,hp,hl,hi⟩ := Poly.prepared_relation hb he hc₀ ha₀ hsep f y hy hf
  have haa := (le_mul_of_one_le_right (v.nonneg _) hc).trans_lt ha
  filter_upwards [Poly.box_integral hv _ _ _ P ha₀ haa hp hi] with n hn
  intro T U hTU hT hU hUz
  have hne : ∀ k, a^n * Poly.coords b (y/a) k ≠ 0 := by
    intro k
    apply mul_ne_zero (pow_ne_zero _ ha₀)
    cases k with
    | none => exact div_ne_zero hy ha₀
    | some j => exact (hb.1.transcendental j).ne_zero
  have hl' : (a^n * (y/a)) * MvPolynomial.eval₂Hom (algebraMap ℚ H) (Poly.coords b f)
      (MvPolynomial.pderiv none P) = a^n * B := by rw [mul_assoc,hl]
  obtain ⟨Q,hfQ,hiQ,hroot,hlin⟩ := Poly.lifted_equation hv (zero_le_one.trans hc) hD ha
    _ _ hne T U hTU hT hU hUz none _ P (mul_ne_zero (pow_ne_zero _ ha₀) hB) hp hl' hn
  obtain ⟨Z,hZ,hz,hA⟩ := Poly.finite_coeff hv hfQ hiQ
  refine ⟨Z,hZ,hz,?_⟩
  intro A h w hs hh
  apply Poly.simple_root A none w U hUz hh _ Q (hA A h) hroot hlin
  intro k hk
  cases k with
  | none => exact False.elim (hk rfl)
  | some j => exact hs j

theorem normalized (hv : IsNonarchimedean v)
    (hQ : ∀ q : ℚ, q ≠ 0 → v (algebraMap ℚ H q) = 1)
    (D : I → Derivation ℚ H H) {a : H} {c c₀ : ℝ}
    (hc : 1 ≤ c) (hc₀ : 0 ≤ c₀)
    (hD : ∀ i x, v (D i x) ≤ c * v x) (ha₀ : a ≠ 0) (ha : v a * c < 1)
    (hsep : v a * c * c₀ ≤ 1)
    {b : J → H} (hb : IsTranscendenceBasis ℚ b)
    (he : ∀ j x, v (b j * partialD hb j x) ≤ c₀ * v x)
    [Fintype J] (S : Finset H) (g : H → H)
    (hg : ∀ x ∈ S, g x ≠ 0) (hS : ∀ x ∈ S, v x ≤ v (g x)) :
    ∃ A : Subalgebra ℤ H, A.FG ∧ (∀ x ∈ A, v x ≤ 1) ∧
      a ∈ A ∧ ∀ x ∈ S, Jet.C (g x)⁻¹ * Jet.J D a x ∈ Jet.overRing A.toSubring := by
  classical
  let L := J ⊕ ↥S
  let X : L → H := Sum.elim b Subtype.val
  let N : L → H := Sum.elim b (fun x => g x.val)
  have hN : ∀ l, N l ≠ 0 := by
    intro l
    cases l with
    | inl j => exact (hb.1.transcendental j).ne_zero
    | inr x => exact hg x x.property
  have hX : ∀ l, v (X l) ≤ v (N l) := by
    intro l
    cases l with
    | inl j => exact le_rfl
    | inr x => exact hS _ x.property
  let f : I × L → H := fun z => D z.1 (X z.2)
  let : Fintype L := inferInstanceAs (Fintype (J ⊕ ↥S))
  have h0 := zero_le_one.trans hc
  have hf : ∀ z, v (f z) ≤ c * v (N z.2) :=
    fun z => (hD _ _).trans (mul_le_mul_of_nonneg_left (hX _) h0)
  have hsolve := (eventually_all.mpr fun z : I × L =>
    eventually_controls hv hc hD ha₀ ha hc₀ hsep hb he (f z) (N z.2) (hN _) (hf z))
  obtain ⟨n,hn⟩ := hsolve.exists
  have hpow : a^n ≠ 0 := pow_ne_zero _ ha₀
  have hnle : v (a^n) ≤ 1 := by
    rw [map_pow]
    exact pow_le_one₀ (v.nonneg _) ((le_mul_of_one_le_right (v.nonneg _) hc).trans ha.le)
  choose T U hT hU hu hTU using fun l : L =>
    Jet.split_jet hv h0 hD ha (X l) (a^n * N l) (mul_ne_zero hpow (hN l))
  choose T' V hT' hV hν hTV using fun z : I × L =>
    Jet.split_jet hv h0 hD ha (f z) (a^n * (N z.2 / a))
      (mul_ne_zero hpow (div_ne_zero (hN _) ha₀))
  let κ : J → L := Sum.inl
  have hcV : Controls v (fun A => ∀ z, Determines A (U ∘ κ) (V z)) := by
    apply Controls.all
    intro z
    let X1 := Poly.coords (T ∘ κ) (T' z)
    let X2 := Poly.coords (U ∘ κ) (V z)
    have h := hn z X1 X2
      (fun k => by cases k with
                   | none => exact hTV z
                   | some j => exact hTU (κ j))
      (fun k => by cases k with
                   | none => exact hT' z
                   | some j => exact hT (κ j))
      (fun k => by cases k with
                   | none => exact hV z
                   | some j => exact hU (κ j))
      (fun k => by cases k with
                   | none => exact hν z
                   | some j => exact hu (κ j))
    exact h
  have hcS : Controls v (fun A => ∀ z : I × L,
      Jet.shift z.1 (U z.2) - V z ∈ Jet.overRing A) :=
    Controls.all fun z => Jet.compare_shift hv D z.1 ha₀ hpow (hN z.2)
      (hTU z.2) (hTV z) (hT z.2) (hT' z) (hU z.2) (hV z)
  have hcU : Controls v (fun A => ∀ l, U l ∈ Jet.overRing A) :=
    (hcV.and hcS).imp fun A h => solve_jets A U V κ hu h.1 h.2
  have hcX : Controls v (fun A => ∀ x : ↥S, U (Sum.inr x) ∈ Jet.overRing A →
      Jet.C (g x.val)⁻¹ * Jet.J D a x.val ∈ Jet.overRing A) := by
    apply Controls.all
    intro x
    exact Jet.unsplit hv D h0 hD ha hnle (hg x x.property) (hS x x.property)
      (hTU (Sum.inr x)) (hT _) (hU _)
  have hLa := (le_mul_of_one_le_right (v.nonneg _) hc).trans ha.le
  obtain ⟨A,hA,hA',ha',h1,h2⟩ :=
    ((Controls.element hLa).and (hcU.and hcX)).ring hv hQ
  exact ⟨A,hA,hA',ha',fun x hx => h2 ⟨x,hx⟩ (h1 _)⟩

theorem dense (hv : IsNonarchimedean v)
    (hQ : ∀ q : ℚ, q ≠ 0 → v (algebraMap ℚ H q) = 1)
    (D : I → Derivation ℚ H H) {a : H} {c c₀ : ℝ}
    (hc : 1 ≤ c) (hc₀ : 0 ≤ c₀)
    (hD : ∀ i x, v (D i x) ≤ c * v x) (ha₀ : a ≠ 0) (ha : v a * c < 1)
    (hsep : v a * c * c₀ ≤ 1)
    {b : J → H} (hb : IsTranscendenceBasis ℚ b)
    (he : ∀ j x, v (b j * partialD hb j x) ≤ c₀ * v x)
    [Fintype J] (S : Finset H) (hS : ∀ x ∈ S, v x ≤ 1) :
    ∃ A : Subalgebra ℤ H, A.FG ∧ (∀ x ∈ A, v x ≤ 1) ∧
      ∀ w : List I, ∀ x ∈ S, a^w.length * w.foldl (fun y i => D i y) x ∈ A := by
  obtain ⟨A,hA,hA',_,h⟩ := normalized hv hQ D hc hc₀ hD ha₀ ha hsep hb he S
    (fun _ => 1) (fun _ _ => one_ne_zero) (by simpa using hS)
  refine ⟨A,hA,hA',fun w x hx => ?_⟩
  have he' := h x hx
  rw [inv_one,map_one,one_mul] at he'
  exact he' w

end EightStableRing
end

end

-- StableDiscrete
section
/-!
A discrete absolute value and a bounded derivation. A maximal derivative at an integral
element forces the latter to remain transcendental after reduction provided the derivation
kills a nonzero nonunit. The argument uses a minimal polynomial relation before reduction.
-/

noncomputable section
namespace EightStableRing

open Polynomial
open scoped IntermediateField

variable {H K : Type} [Field H] [CharZero H] [Field K] [CharZero K] [Algebra K H]
variable {v : AbsoluteValue H ℝ}

omit [CharZero H] [CharZero K] in
theorem maximal_derivative
    (gap : ∃ τ : ℝ, 0 < τ ∧ ∀ x, Real.log (v x) ≤ 0 ∨ τ ≤ Real.log (v x))
    (D : Derivation K H H) (hD : ∃ u, D u ≠ 0)
    (hb : ∃ C, ∀ x, v x ≤ 1 → v (D x) ≤ C) :
    ∃ y, v y ≤ 1 ∧ D y ≠ 0 ∧ ∀ x, v x ≤ 1 → v (D x) ≤ v (D y) := by
  obtain ⟨u,hu⟩ := hD
  have ini : ∃ x, v x ≤ 1 ∧ D x ≠ 0 := by
    by_cases h : v u ≤ 1
    · exact ⟨u,h,hu⟩
    have un : u ≠ 0 := by intro e; simp [e] at hu
    refine ⟨u⁻¹, ?_, ?_⟩
    · rw [map_inv₀, inv_le_one₀ (v.pos un)]
      exact (not_le.mp h).le
    · rw [Derivation.leibniz_inv, smul_eq_mul]
      exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero un))) hu
  obtain ⟨u,hu,hd⟩ := ini
  obtain ⟨τ,ht,hg⟩ := gap
  obtain ⟨C,hC⟩ := hb
  by_contra! h
  have iter : ∀ n : ℕ, ∃ x, v x ≤ 1 ∧ D x ≠ 0 ∧
      Real.exp τ ^ n * v (D u) ≤ v (D x) := by
    intro n
    induction n with
    | zero => exact ⟨u,hu,hd, by simp⟩
    | succ n ih =>
      obtain ⟨x,hx,h0,hx'⟩ := ih
      obtain ⟨y,hy,hy'⟩ := h x hx h0
      have hpos := v.pos h0
      have h1 : 1 < v (D y / D x) := by
        rw [map_div₀]
        exact (one_lt_div hpos).mpr hy'
      have h2 := (hg (D y / D x)).resolve_left (not_le.mpr (Real.log_pos h1))
      rw [← Real.exp_le_exp, Real.exp_log (zero_lt_one.trans h1), map_div₀,
        le_div_iff₀ hpos] at h2
      refine ⟨y,hy, fun e => ?_,?_⟩
      · rw [e,map_zero] at hy'
        exact hpos.not_ge hy'.le
      · rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left hx' (Real.exp_pos τ).le).trans h2
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C / v (D u)) (Real.one_lt_exp_iff.mpr ht)
  obtain ⟨x,hx,_,he⟩ := iter n
  exact ((div_lt_iff₀ (v.pos hd)).mp hn).not_ge (he.trans (hC x hx))

omit [CharZero H] in
theorem maximal_small
    (hk : ∀ a : K, a ≠ 0 → v (algebraMap K H a) = 1)
    (D : Derivation K H H) {s y : H} (hs : 0 < v s) (h1 : v s < 1)
    (hds : D s = 0) (hd : D y ≠ 0) (hm : ∀ x, v x ≤ 1 → v (D x) ≤ v (D y))
    {z : H} (hz : v z < 1) : v (D z) < v (D y) := by
  classical
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hs hz
  have ex : ∃ n : ℕ, v z ^ n ≤ v s := ⟨n,hn.le⟩
  let N := Nat.find ex
  have hN : v z ^ N ≤ v s := Nat.find_spec ex
  have hn0 : N ≠ 0 := by
    intro e
    rw [e,pow_zero] at hN
    exact h1.not_ge hN
  have hNm : v s < v z ^ (N-1) :=
    not_le.mp (Nat.find_min ex (show N-1 < N by omega))
  have hNv : v (N : H) = 1 := by
    simpa only [map_natCast (algebraMap K H)] using
      hk (N : K) (by exact_mod_cast hn0)
  have hm' := hm (z^N / s) (by rw [map_div₀, map_pow]; exact (div_le_one hs).mpr hN)
  rw [Derivation.leibniz_div_const _ _ _ hds, Derivation.leibniz_pow, nsmul_eq_mul,
    smul_eq_mul, smul_eq_mul, map_mul, map_inv₀, map_mul, hNv, one_mul, map_mul,
    map_pow, ← mul_assoc] at hm'
  have hw : 1 < (v s)⁻¹ * v z ^ (N - 1) := (one_lt_inv_mul₀ hs).mpr hNm
  by_contra! he
  exact (lt_mul_of_one_lt_left (v.pos hd) hw).not_ge
    ((mul_le_mul_of_nonneg_left he (zero_lt_one.trans hw).le).trans hm')

omit [CharZero H] in
theorem maximal_residue
    (hv : IsNonarchimedean v)
    (hk : ∀ a : K, a ≠ 0 → v (algebraMap K H a) = 1)
    (D : Derivation K H H) {s y : H} (hs : 0 < v s) (h1 : v s < 1)
    (hds : D s = 0) (hy : v y ≤ 1) (hd : D y ≠ 0)
    (hm : ∀ x, v x ≤ 1 → v (D x) ≤ v (D y)) :
    ∀ P : K[X], P ≠ 0 → v (aeval y P) = 1 := by
  have aux : ∀ P : K[X], v (aeval y P) ≤ 1 := by
    intro P
    induction P using Polynomial.induction_on with
    | C a =>
      rw [aeval_C]
      by_cases e : a = 0
      · simp [e]
      exact (hk a e).le
    | add f g hf hg =>
      rw [map_add]
      exact (hv _ _).trans (max_le hf hg)
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X, map_mul]
      exact (mul_le_of_le_one_left (v.nonneg _) h).trans hy
  intro P
  induction P using (measure (natDegree (R := K))).wf.induction with
  | h P ih =>
    intro hp
    by_cases e : P.natDegree = 0
    · have h0 := eq_C_of_natDegree_eq_zero e
      rw [h0] at hp ⊢
      rw [aeval_C]
      exact hk _ (by intro hh; simp [hh] at hp)
    apply le_antisymm (aux P)
    by_contra! h
    have ha := maximal_small hk D hs h1 hds hd hm h
    have h' := ih (derivative P) (natDegree_derivative_lt e) (derivative_ne_zero.mpr e)
    rw [D.map_aeval, smul_eq_mul, map_mul, h', one_mul] at ha
    exact ha.false

omit [CharZero H] [CharZero K] in
theorem adjoin_trivial {y : H} (hy : ∀ P : K[X], P ≠ 0 → v (aeval y P) = 1)
    {x : H} (hx : x ∈ K⟮y⟯) (h0 : x ≠ 0) : v x = 1 := by
  obtain ⟨p,q,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K x).mp hx
  have hp : p ≠ 0 := by intro he; simp [he] at h0
  have hq : q ≠ 0 := by intro he; simp [he] at h0
  rw [map_div₀, hy p hp, hy q hq, div_one]

end EightStableRing
end

/-! Reduction to an algebraic function field over a trivially valued field. -/

noncomputable section
namespace EightStableRing
open OAI.NumberTheory.Transcendence.Fields
open BLRowDeriv
open scoped IntermediateField

variable {H J : Type} [Field H] [CharZero H] [Algebra ℚ H] [Fintype J]
variable {v : AbsoluteValue H ℝ} {b : J → H}

theorem finite_derivations (hb : IsTranscendenceBasis ℚ b) :
    FiniteDimensional H (Derivation ℚ H H) := by
  let f : Derivation ℚ H H →ₗ[H] (J → H) :=
    { toFun := fun D j => D (b j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective f (fun _ _ h => deriv_ext hb (congrFun h))

theorem all_bounded (hb : IsTranscendenceBasis ℚ b)
    (hd : ∀ i y, v y ≤ 1 → v (partialD hb i y) ≤ 1)
    (D : Derivation ℚ H H) : ∃ C, ∀ x, v x ≤ 1 → v (D x) ≤ C := by
  classical
  have h : D = ∑ i : J, D (b i) • partialD hb i := by
    apply deriv_ext hb
    intro j
    simp [partial_apply, smul_eq_mul]
  refine ⟨∑ i : J, v (D (b i)), fun x hx => ?_⟩
  conv_lhs => rw [h]
  rw [sum_apply]
  refine (v.sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [smul_apply, smul_eq_mul, map_mul]
  exact mul_le_of_le_one_right (v.nonneg _) (hd i x hx)

def killing (K : IntermediateField ℚ H) : Submodule H (Derivation ℚ H H) := {
  carrier := { D | ∀ x ∈ K, D x = 0 }, add_mem' := by
    intro D E hD hE x hx
    rw [add_apply, hD x hx, hE x hx, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro c D hD x hx
    rw [smul_apply, hD x hx, smul_zero] }

theorem minimal_field
    (hQ : ∀ q : ℚ, q ≠ 0 → v (algebraMap ℚ H q) = 1)
    (hb : IsTranscendenceBasis ℚ b) :
    ∃ K : IntermediateField ℚ H, K.FG ∧ (∀ x ∈ K, x ≠ 0 → v x = 1) ∧
      ∀ L : IntermediateField ℚ H, L.FG → (∀ x ∈ L, x ≠ 0 → v x = 1) →
        ¬ (killing L < killing K) := by
  let := finite_derivations hb
  let S : Set (Submodule H (Derivation ℚ H H)) :=
    { M | ∃ K : IntermediateField ℚ H, K.FG ∧ (∀ x ∈ K, x ≠ 0 → v x = 1) ∧ killing K = M }
  have hS : S.Nonempty := by
    refine ⟨killing ⊥, ⊥, ⟨∅,by simp⟩,?_,rfl⟩
    intro x hx hn
    obtain ⟨q,rfl⟩ := IntermediateField.mem_bot.mp hx
    exact hQ q (by intro e; simp [e] at hn)
  obtain ⟨M,⟨K,hK,htr,rfl⟩,hmin⟩ :=
    (inferInstance : IsArtinian H (Derivation ℚ H H)).has_min S hS
  exact ⟨K,hK,htr,fun L hL ht => hmin _ ⟨L,hL,ht,rfl⟩⟩

omit [CharZero H] in
theorem simple_fg (K : IntermediateField ℚ H) (hK : K.FG) (y : H) :
    (K⟮y⟯.restrictScalars ℚ).FG := by
  classical
  obtain ⟨U,rfl⟩ := hK
  refine ⟨U ∪ {y}, ?_⟩
  rw [Finset.coe_union, Finset.coe_singleton]
  exact (IntermediateField.adjoin_adjoin_left ℚ (U : Set H) ({y} : Set H)).symm

theorem function_field_base
    (hv : IsNonarchimedean v) (hQ : ∀ q : ℚ, q ≠ 0 → v (algebraMap ℚ H q) = 1)
    (gap : ∃ τ : ℝ, 0 < τ ∧ ∀ x, Real.log (v x) ≤ 0 ∨ τ ≤ Real.log (v x))
    (hb : IsTranscendenceBasis ℚ b)
    (hd : ∀ i y, v y ≤ 1 → v (partialD hb i y) ≤ 1)
    {s : H} (hs : 0 < v s) (h1 : v s < 1) :
    ∃ K : IntermediateField ℚ H, K.FG ∧ (∀ x ∈ K, x ≠ 0 → v x = 1) ∧
      Transcendental K s ∧ Algebra.IsAlgebraic K⟮s⟯ H := by
  obtain ⟨K,hK,ht,hmin⟩ := minimal_field hQ hb
  have hk : ∀ a : K, a ≠ 0 → v (algebraMap K H a) = 1 := by
    exact fun a ha => ht a a.property ((map_ne_zero (algebraMap K H)).mpr ha)
  have htr : Transcendental K s := by
    intro ha
    have sn : s ≠ 0 := by intro e; simp [e] at hs
    exact h1.ne (BLConst.const_one hv hk ha sn)
  refine ⟨K,hK,ht,htr,⟨fun x => ?_⟩⟩
  by_contra hnx
  have hi : AlgebraicIndependent K⟮s⟯ (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hnx
  obtain ⟨E,hE⟩ := exists_derivation hi (fun _ : Unit => (1:H))
  let D := E.restrictScalars K
  have hds : D s = 0 := E.map_algebraMap (⟨s,IntermediateField.mem_adjoin_simple_self K s⟩ : K⟮s⟯)
  have he : D x ≠ 0 := by
    change E x ≠ 0
    exact (hE ()).trans_ne one_ne_zero
  obtain ⟨y,hy,dy,hm⟩ := maximal_derivative gap D ⟨x,he⟩
    (all_bounded hb hd (D.restrictScalars ℚ))
  have hy' := maximal_residue hv hk D hs h1 hds hy dy hm
  let L := K⟮y⟯.restrictScalars ℚ
  have hL : ∀ x ∈ L, x ≠ 0 → v x = 1 := fun _ hx => adjoin_trivial hy' hx
  apply hmin L (simple_fg K hK y) hL
  refine ⟨?_, ?_⟩
  · intro d hd x hx
    exact hd x (K⟮y⟯.algebraMap_mem (⟨x,hx⟩ : K))
  · intro hle
    have hdk : D.restrictScalars ℚ ∈ killing K :=
      fun x hx => D.map_algebraMap (⟨x,hx⟩ : K)
    exact dy (hle hdk y (IntermediateField.mem_adjoin_simple_self K y))

end EightStableRing
end

/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Sources: lean/OAI/NumberTheory/Vojta/Unbounded/Four/FunctionField/AffineChart.lean
and lean/OAI/NumberTheory/Vojta/Unbounded/Four/FunctionField/PrimeIdeals.lean.
Adaptation via BLFour.  The constant field is no longer required to be algebraically
closed.  We return a finite chart and explicit denominators of valuation units.
-/

noncomputable section
namespace EightStableRing
open Polynomial IsDedekindDomain
open scoped IntermediateField

variable {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] [Algebra K F]
variable {x : F}

omit [CharZero K] [CharZero F] in
private theorem int_transfer {S : Subalgebra K F} (hx : x ∈ S) {y}
    (hy : (aeval (R := K) x).toRingHom.IsIntegralElem y) :
    IsIntegral S y := by
  let f := (aeval (R := K) x).codRestrict S fun _ =>
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)) (aeval_mem_adjoin_singleton K x)
  exact RingHom.IsIntegralElem.of_comp (f := f.toRingHom) hy

omit [CharZero K] [CharZero F] in
private theorem rat_alg (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ F]
    [Algebra K[X] F]
    (h : ∀ p : K[X], algebraMap K[X] F p = aeval x p) :
    ∃ _ : Algebra (RatFunc K) F,
      IsScalarTower K[X] (RatFunc K) F ∧ FunctionField K F := by
  let e := RatFunc.algEquivOfTranscendental x hx
  let f := K⟮x⟯.val.comp e.toAlgHom
  let := f.toRingHom.toAlgebra
  have hfin : FunctionField K F := RingHom.Finite.comp
    (RingHom.finite_algebraMap.mpr (inferInstance : FiniteDimensional K⟮x⟯ F))
    (RingHom.Finite.of_surjective e.toAlgHom.toRingHom e.surjective)
  refine ⟨_, .of_algebraMap_eq ?_, hfin⟩
  intro p
  rw [h]
  change _ = K⟮x⟯.val (e (algebraMap _ _ p))
  unfold e
  rw [RatFunc.algEquivOfTranscendental_algebraMap, ← aeval_algHom_apply]
  rfl

omit [CharZero F] in
theorem finite_chart (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ F]
    (V : ValuationSubring F) (hk : ∀ a : K, algebraMap K F a ∈ V) (hV : x ∈ V) :
    ∃ A : Subalgebra K F, IsDedekindDomain A ∧ IsFractionRing A F ∧
      Algebra.FiniteType K A ∧ ¬ IsField A ∧ A.toSubring ≤ V.toSubring := by
  let := (aeval (R := K) x).toRingHom.toAlgebra
  have : IsScalarTower K K[X] F :=
    .of_algebraMap_eq fun _ => ((aeval x).commutes _).symm
  obtain ⟨_, tw, hfin⟩ := rat_alg hx (fun _ => rfl)
  let B := FunctionField.ringOfIntegers K F
  let A := B.restrictScalars K
  let alg := (inferInstance : Algebra K[X] B)
  let : Algebra K[X] A := alg
  have hb : Module.Finite K[X] B := IsIntegralClosure.finite K[X] (RatFunc K) F B
  have ht : Algebra.FiniteType K B := .trans (S := K[X]) inferInstance inferInstance
  refine ⟨A, (inferInstance : IsDedekindDomain B), (inferInstance : IsFractionRing B F),
    ht, FunctionField.ringOfIntegers.not_isField K F, ?_⟩
  let S : Subalgebra K F := { V.toSubring with algebraMap_mem' := hk }
  intro y hy
  have hy' : IsIntegral V y := int_transfer (S := S) hV hy
  obtain ⟨z,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy'
  exact z.property

omit [CharZero K] [CharZero F] in
theorem chart_denominator {A : Subalgebra K F}
    [IsDedekindDomain A] [IsFractionRing A F]
    (nf : ¬ IsField A) (V : ValuationSubring F) (hne : V ≠ ⊤)
    (h : A.toSubring ≤ V.toSubring) :
    ∀ x ∈ V, ∃ d ∈ A, ∃ e ∈ V, d * e = 1 ∧ d * x ∈ A := by
  let i : A →+* V := Subring.inclusion h
  let p := (IsLocalRing.maximalIdeal V).comap i
  obtain ⟨q, hq, hle⟩ := p.exists_le_maximal (Ideal.IsPrime.ne_top inferInstance)
  let n : HeightOneSpectrum A :=
    ⟨q, hq.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hq nf⟩
  have hu : ∀ d : q.primeCompl, IsUnit (i d.val) := by
    intro d
    by_contra hu
    exact d.property (hle (show d.val ∈ p from hu))
  have he : n.valuationSubringAtPrime F = V := by
    refine ValuationSubring.eq_of_le_of_ne_top _ ?_ hne
    rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    intro x hx
    obtain ⟨z, d, hd⟩ := n.exists_primeCompl_mul_eq_of_integer x hx
    have h1 : V.valuation (algebraMap A F d.val) = 1 := (V.valuation_eq_one_iff _).mp (hu d)
    rw [← V.valuation_le_one_iff, ← mul_one (V.valuation x), ← h1, ← map_mul, hd, h1]
    exact (V.valuation_le_one_iff _).mpr (h z.property)
  rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at he
  intro x hx
  rw [← he] at hx
  obtain ⟨z, d, hd⟩ := n.exists_primeCompl_mul_eq_of_integer x hx
  obtain ⟨e,hu'⟩ := (hu d).exists_right_inv
  refine ⟨↑d.val,d.val.property,e,e.property,?_,?_⟩
  · exact congrArg (fun t : V => t.val) hu'
  · rw [mul_comm]
    change x * (algebraMap A F d.val) ∈ A
    rw [hd]
    exact z.property

end EightStableRing
end

/-!
The discrete case of the stable subring lemma. The basis of integral derivations need
not contain any of the derivations to be stabilized. No commutation hypothesis is used.
-/

noncomputable section
namespace EightStableRing

open OAI.NumberTheory.Transcendence
open scoped IntermediateField
variable {I H J : Type} [Field H] [CharZero H] [Algebra ℚ H]
  [Fintype I] [Fintype J] [Algebra.EssFiniteType ℚ H]
  {v : AbsoluteValue H ℝ}

omit [CharZero H] in
theorem chart_over_int
    (hv : IsNonarchimedean v) (hQ : ∀ q : ℚ, q ≠ 0 → v (algebraMap ℚ H q) = 1)
    {s : H} (hs : 0 < v s) (h1 : v s < 1)
    (K : IntermediateField ℚ H) (hK : K.FG) (ht : ∀ x ∈ K, x ≠ 0 → v x = 1)
    (htr : Transcendental K s) [Algebra.IsAlgebraic K⟮s⟯ H] :
    ∃ U : Finset H, (∀ x ∈ U, v x ≤ 1) ∧
      ∀ x, v x ≤ 1 → Clears v (Algebra.adjoin ℤ (U : Set H)) x := by
  classical
  let := Algebra.EssFiniteType.of_comp ℚ K H
  let := Algebra.EssFiniteType.of_comp K K⟮s⟯ H
  let : FiniteDimensional K⟮s⟯ H := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let V := (Gauss.toValuation v hv).valuationSubring
  have hV : ∀ x, x ∈ V ↔ v x ≤ 1 := fun _ => Iff.rfl
  have hvK : ∀ x ∈ K, v x ≤ 1 := by
    intro x hx
    by_cases h : x = 0
    · simp [h]
    exact (ht x hx h).le
  have hk : ∀ x : K, algebraMap K H x ∈ V := fun x => hvK x x.property
  have hne : V ≠ ⊤ := by
    intro e
    have hinv := (hV s⁻¹).mp (by rw [e]; trivial)
    rw [map_inv₀, inv_le_one₀ hs] at hinv
    exact h1.not_ge hinv
  obtain ⟨A,hA,hF,hg,nf,hAV⟩ := finite_chart htr V hk h1.le
  obtain ⟨T,hT⟩ := A.fg_iff_finiteType.mpr hg
  obtain ⟨U,hU⟩ := hK
  let R := Algebra.adjoin ℤ ((U ∪ T : Finset H) : Set H)
  have huK : ∀ x ∈ U, x ∈ K := fun x hx => hU ▸ IntermediateField.subset_adjoin ℚ _ hx
  have htA : ∀ x ∈ T, x ∈ A := fun x hx => hT ▸ Algebra.subset_adjoin hx
  have huR : (U : Set H) ⊆ R :=
    fun _ hx => Algebra.subset_adjoin (Finset.mem_union_left _ hx)
  have htR : (T : Set H) ⊆ R :=
    fun _ hx => Algebra.subset_adjoin (Finset.mem_union_right _ hx)
  have hKR : ∀ a : K, Clears v R (algebraMap K H a) := by
    intro a
    apply Clears.field hQ huR
    · rwa [hU]
    · rw [hU]; exact a.property
  have hAR : ∀ x ∈ A, Clears v R x :=
    fun _ hx => Clears.algebra hKR htR (by rwa [hT])
  refine ⟨U ∪ T, ?_,?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hvK _ (huK _ h)
    · exact hAV (htA x h)
  · intro x hx
    obtain ⟨d,hd,e,he,hde,hdx⟩ := chart_denominator nf V hne hAV x hx
    have h1d : v d = 1 := by
      refine le_antisymm (hAV hd) ?_
      calc
        1 = v (d * e) := by rw [hde, map_one]
        _ = v d * v e := map_mul _ _ _
        _ ≤ v d := mul_le_of_le_one_right (v.nonneg _) ((hV _).mp he)
    have h0 : d ≠ 0 := by intro e; simp [e] at h1d
    simpa only [inv_mul_cancel_left₀ h0] using
      ((hAR _ hd).inv h1d).mul (hAR _ hdx)

theorem discrete (hv : IsNonarchimedean v)
    (hQ : ∀ q : ℚ, q ≠ 0 → v (algebraMap ℚ H q) = 1)
    (hn : ∃ s, 0 < v s ∧ v s < 1)
    (gap : ∃ τ : ℝ, 0 < τ ∧ ∀ x, Real.log (v x) ≤ 0 ∨ τ ≤ Real.log (v x))
    {b : J → H} (hb : IsTranscendenceBasis ℚ b)
    (hd : ∀ i y, v y ≤ 1 → v (BLRowDeriv.partialD hb i y) ≤ 1)
    (D : I → Derivation ℚ H H) (hD : ∀ i x, v x ≤ 1 → v (D i x) ≤ 1)
    (S : Finset H) (hS : ∀ x ∈ S, v x ≤ 1) :
    ∃ B : Subalgebra ℤ H, B.FG ∧ (∀ x ∈ B, v x ≤ 1) ∧
      (∀ x ∈ S, x ∈ B) ∧ ∀ i x, x ∈ B → D i x ∈ B := by
  obtain ⟨s,hs,h1⟩ := hn
  obtain ⟨K,hK,ht,htr,ha⟩ := function_field_base hv hQ gap hb hd hs h1
  obtain ⟨U,hU,hC⟩ := chart_over_int hv hQ hs h1 K hK ht htr
  exact stable_of_chart hv hQ hU hC D hD S hS

end EightStableRing
end

end
