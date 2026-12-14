import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
import Conjectures.Goldbach.BealAbcEffective.Part0

-- Adapted for version 4.36 from OpenAI/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Apache License 2.0. Modules combined and local abbreviations expanded.

-- OAI.NumberTheory.ABC.Effective.Line.DerivativeBound
section


section

namespace OAI.NumberTheory.ABC.Effective.Line

open ABC.Witt OAI.RingTheory MvPolynomial

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def DerivativeBound (σ : Type) (s T p : ℕ) [NeZero s] : Prop :=
  ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
      {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
      (t : Γ), 0 < t →
    ∀ v : LogValuation (WP σ s K) Γ,
      (∀ {g : MvPolynomial σ K}, g ≠ 0 → v (rename (fun i => (i, 0)) g) = 0) →
      (∀ i, v (X i) ≤ ↑(p ^ i.2.val • t)) →
    ∀ f, f ≠ 0 → Deg (wt p) (T * (p : ℝ) ^ (s - 1)) f →
      ∃ m, Finsupp.weight (wt p) m ≤ (p : ℝ) ^ (s - 1) ∧
        0 ≤ v (invDeriv p m f) + ↑(p ^ (s - 1) • t)

end OAI.NumberTheory.ABC.Effective.Line
end
end

-- OAI.RingTheory.LogValuation.Gauss
section


section

namespace OAI.RingTheory.LogValuation

noncomputable section

variable {A B k M Γ Δ : Type*}
  [CommRing A] [CommRing B] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]
  (v : LogValuation A Γ) {b : WithBot Γ}

section Monoid

open AddMonoidAlgebra

variable [AddCommMonoid M] (w : M →+ Γ)

namespace MonoidGauss

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def weightedSup (p : AddMonoidAlgebra A M) : WithBot Γ :=
  p.coeff.support.sup fun i => v (p.coeff i) + ↑(w i)

variable {p : AddMonoidAlgebra A M}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem term_le (p : AddMonoidAlgebra A M) (i : M) :
    v (p.coeff i) + ↑(w i) ≤ weightedSup v w p := by
  by_cases h : i ∈ p.coeff.support
  · exact Finset.le_sup (f := fun i => v (p.coeff i) + ↑(w i)) h
  · simp [Finsupp.notMem_support_iff.mp h]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem exists_term_eq_weightedSup (hp : p ≠ 0) :
    ∃ i ∈ p.coeff.support, v (p.coeff i) + ↑(w i) = weightedSup v w p := by
  have hn := Finsupp.support_nonempty_iff.mpr (coeff_eq_zero.not.mpr hp)
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup _ hn (fun i => v (p.coeff i) + ↑(w i))
  exact ⟨i, hi, h.symm⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem le_of_terms (h : ∀ i, v (p.coeff i) + ↑(w i) ≤ b) :
    weightedSup v w p ≤ b :=
  Finset.sup_le fun i _ => h i

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem weightedSup_single (i : M) (x : A) :
    weightedSup v w (single i x) = v x + ↑(w i) := by
  classical
  apply le_antisymm
  · refine le_of_terms _ _ fun j => ?_
    rw [coeff_single, Finsupp.single_apply]
    split
    · subst j; exact le_rfl
    · simp
  · simpa using term_le v w (single i x) i

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem weightedSup_zero : weightedSup v w 0 = ⊥ := by
  simp [weightedSup]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem map_sum_shift_le {ι : Type*} {f : ι → A} {s : Finset ι} {g : WithBot Γ}
    (h : ∀ i ∈ s, v (f i) + g ≤ b) : v (∑ i ∈ s, f i) + g ≤ b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine (add_le_add_left (v.map_add _ _) _).trans ?_
    rw [← max_add_add_right]
    exact max_le (h _ (Finset.mem_insert_self ..))
      (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem mul_term (p q : AddMonoidAlgebra A M) {i j t : M} (h : i + j = t) :
    v (p.coeff i * q.coeff j) + ↑(w t) =
      (v (p.coeff i) + ↑(w i)) + (v (q.coeff j) + ↑(w j)) := by
  rw [← h, v.map_mul, map_add, WithBot.coe_add, add_add_add_comm]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem weightedSup_mul [UniqueSums M] (p q : AddMonoidAlgebra A M) :
    weightedSup v w (p * q) = weightedSup v w p + weightedSup v w q := by
  classical
  apply le_antisymm
  · refine le_of_terms _ _ fun t => ?_
    rw [coeff_mul]
    unfold Finsupp.sum
    refine map_sum_shift_le v fun i _ => map_sum_shift_le v fun j _ => ?_
    dsimp only
    split
    · next h =>
        rw [mul_term v w p q h]
        exact add_le_add (term_le ..) (term_le ..)
    · simp
  by_cases hb : weightedSup v w p + weightedSup v w q = ⊥
  · exact hb.le.trans bot_le
  obtain ⟨hp, hq⟩ := WithBot.add_ne_bot.mp hb
  let top (r : AddMonoidAlgebra A M) := r.coeff.support.filter
    fun i => v (r.coeff i) + ↑(w i) = weightedSup v w r
  have ne {r : AddMonoidAlgebra A M} (hr : weightedSup v w r ≠ ⊥) :
      (top r).Nonempty := by
    have hr' : r ≠ 0 := fun h => hr (h ▸ weightedSup_zero ..)
    obtain ⟨i, hi⟩ := exists_term_eq_weightedSup v w hr'
    exact ⟨i, Finset.mem_filter.mpr hi⟩
  obtain ⟨a, ha, b, hb', hu⟩ := UniqueSums.uniqueAdd_of_nonempty (ne hp) (ne hq)
  obtain ⟨haMem, haEq⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbMem, hbEq⟩ := Finset.mem_filter.mp hb'
  have he := mul_term v w p q (rfl : a + b = _)
  rw [haEq, hbEq] at he
  have hc : v ((p * q).coeff (a + b)) = v (p.coeff a * q.coeff b) := by
    simp only [coeff_mul, Finsupp.sum]
    rw [← Finset.sum_product']
    refine (v.map_sum_eq_of_lt (j := (a, b)) (Finset.mem_product.mpr ⟨haMem, hbMem⟩) ?_).trans ?_
    · rintro ⟨i, j⟩ hij hne
      dsimp only
      rw [ite_eq_left rfl]
      apply (WithBot.add_lt_add_iff_right (WithBot.coe_ne_bot (a := w (a + b)))).mp
      rw [he]
      split
      · next h =>
          rw [mul_term v w p q h]
          rcases (term_le v w p i).lt_or_eq with hlt | hi
          · exact lt_of_le_of_lt (add_le_add_right (term_le v w q j) _)
              (WithBot.add_lt_add_right hq hlt)
          rw [hi]
          rcases (term_le v w q j).lt_or_eq with hlt | hj
          · exact WithBot.add_lt_add_left hp hlt
          obtain ⟨iMem, jMem⟩ := Finset.mem_product.mp hij
          obtain ⟨h₁, h₂⟩ := hu
            (Finset.mem_filter.mpr ⟨iMem, hi⟩) (Finset.mem_filter.mpr ⟨jMem, hj⟩) h
          exact (hne (Prod.ext h₁ h₂)).elim
      · rw [v.map_zero, WithBot.bot_add]
        exact bot_lt_iff_ne_bot.mpr hb
    · simp
  rw [← he, ← hc]
  exact term_le ..

end MonoidGauss

open MonoidGauss

variable [UniqueSums M] {p : AddMonoidAlgebra A M}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def monoidGauss : LogValuation (AddMonoidAlgebra A M) Γ where
  toFun := weightedSup v w
  map_zero' := weightedSup_zero ..
  map_one' := by rw [one_def, weightedSup_single]; simp
  map_add' p q := by
    refine le_of_terms _ _ fun i => ?_
    rw [coeff_add, Finsupp.add_apply]
    refine (add_le_add_left (v.map_add _ _) _).trans ?_
    rw [← max_add_add_right]
    exact max_le_max (term_le ..) (term_le ..)
  map_mul' := weightedSup_mul v w

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem monoidGauss_apply (p : AddMonoidAlgebra A M) :
    v.monoidGauss w p = p.coeff.support.sup (fun i => v (p.coeff i) + ↑(w i)) := rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
@[simp]
theorem monoidGauss_single (i : M) (x : A) :
    v.monoidGauss w (single i x) = v x + ↑(w i) :=
  weightedSup_single ..

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem le_monoidGauss (p : AddMonoidAlgebra A M) (i : M) :
    v (p.coeff i) + ↑(w i) ≤ v.monoidGauss w p :=
  term_le ..

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem monoidGauss_le_iff :
    v.monoidGauss w p ≤ b ↔ ∀ i, v (p.coeff i) + ↑(w i) ≤ b :=
  ⟨fun h i => (v.le_monoidGauss w p i).trans h, le_of_terms v w⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem exists_mem_eq_monoidGauss (hp : p ≠ 0) :
    ∃ i ∈ p.coeff.support, v (p.coeff i) + ↑(w i) = v.monoidGauss w p :=
  exists_term_eq_weightedSup v w hp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem exists_eq_monoidGauss (p : AddMonoidAlgebra A M) :
    ∃ i, v (p.coeff i) + ↑(w i) = v.monoidGauss w p := by
  by_cases hp : p = 0
  · exact ⟨0, by simp [hp]⟩
  obtain ⟨i, _, h⟩ := v.exists_mem_eq_monoidGauss w hp
  exact ⟨i, h⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem monoidGauss_lt_iff :
    v.monoidGauss w p < b ↔ ∀ i, v (p.coeff i) + ↑(w i) < b := by
  refine ⟨fun h i => (v.le_monoidGauss w p i).trans_lt h, fun h => ?_⟩
  obtain ⟨i, hi⟩ := v.exists_eq_monoidGauss w p
  exact hi.symm.trans_lt (h i)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
instance [v.Faithful] : (v.monoidGauss w).Faithful where
  eq_bot_iff' {p} := by
    refine ⟨fun h => ?_, by rintro rfl; simp⟩
    by_contra hp
    obtain ⟨i, hi, he⟩ := v.exists_mem_eq_monoidGauss w hp
    exact WithBot.add_ne_bot.mpr ⟨v.ne_bot (Finsupp.mem_support_iff.mp hi),
      WithBot.coe_ne_bot⟩ (he.trans h)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem map_monoidGauss' (f : Γ →+o Δ) (w' : M →+ Δ) (hw : ∀ i, f (w i) = w' i) :
    (v.monoidGauss w).map f = (v.map f).monoidGauss w' := by
  apply LogValuation.ext
  intro p
  rw [map_apply]
  apply le_antisymm
  · obtain ⟨i, hi⟩ := v.exists_eq_monoidGauss w p
    rw [← hi, WithBot.map_add, WithBot.map_coe, hw, ← map_apply]
    exact le_monoidGauss ..
  · rw [monoidGauss_le_iff]
    intro i
    rw [map_apply, ← hw, ← WithBot.map_coe, ← WithBot.map_add]
    exact (OrderHomClass.monotone f).withBot_map (le_monoidGauss ..)

end Monoid

section Polynomial

open Polynomial

variable (g : Γ) {p : A[X]}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def gauss : LogValuation A[X] Γ :=
  (v.monoidGauss (multiplesHom Γ g)).comap (toFinsuppIso A).toRingHom

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem gauss_apply (p : A[X]) :
    v.gauss g p = p.support.sup fun i => v (p.coeff i) + ↑(i • g) := rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
@[simp]
theorem gauss_monomial (i : ℕ) (x : A) :
    v.gauss g (monomial i x) = v x + ↑(i • g) :=
  v.monoidGauss_single (multiplesHom Γ g) i x

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
@[simp]
theorem gauss_C (x : A) : v.gauss g (C x) = v x := by
  simpa using v.gauss_monomial g 0 x

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
@[simp]
theorem gauss_X : v.gauss g X = ↑g := by
  simpa only [← C_mul_X_pow_eq_monomial, map_one, one_mul, pow_one,
    one_smul, v.map_one, zero_add] using v.gauss_monomial g 1 1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
@[simp]
theorem comap_gauss_C : (v.gauss g).comap C = v :=
  LogValuation.ext fun x => v.gauss_C g x

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem le_gauss (p : A[X]) (i : ℕ) :
    v (p.coeff i) + ↑(i • g) ≤ v.gauss g p :=
  v.le_monoidGauss (multiplesHom Γ g) p.toFinsupp i

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem gauss_le_iff :
    v.gauss g p ≤ b ↔ ∀ i : ℕ, v (p.coeff i) + ↑(i • g) ≤ b :=
  v.monoidGauss_le_iff (multiplesHom Γ g) (p := p.toFinsupp)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem gauss_lt_iff :
    v.gauss g p < b ↔ ∀ i : ℕ, v (p.coeff i) + ↑(i • g) < b :=
  v.monoidGauss_lt_iff (multiplesHom Γ g) (p := p.toFinsupp)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem exists_mem_eq_gauss (hp : p ≠ 0) :
    ∃ i ∈ p.support, v (p.coeff i) + ↑(i • g) = v.gauss g p :=
  v.exists_mem_eq_monoidGauss (multiplesHom Γ g) (p := p.toFinsupp)
    hp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem exists_eq_gauss (p : A[X]) :
    ∃ i : ℕ, v (p.coeff i) + ↑(i • g) = v.gauss g p :=
  v.exists_eq_monoidGauss (multiplesHom Γ g) p.toFinsupp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
instance [v.Faithful] : (v.gauss g).Faithful :=
  (v.monoidGauss (multiplesHom Γ g)).faithful_comap _ (toFinsuppIso A).injective

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
instance [Algebra k A] [v.Trivial k] : (v.gauss g).Trivial k where
  eq_zero' x hx := by
    change v.gauss g (C (algebraMap k A x)) = 0
    rw [gauss_C, v.trivial hx]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem le_gauss_iff {w : LogValuation A[X] Γ} :
    w ≤ v.gauss g ↔ w.comap C ≤ v ∧ w X ≤ ↑g := by
  constructor
  · intro h
    exact ⟨fun x => (h (C x)).trans_eq (gauss_C ..), (h X).trans_eq (gauss_X ..)⟩
  · rintro ⟨hc, hx⟩ p
    conv_lhs => rw [← sum_monomial_eq p]
    rw [sum]
    refine w.map_sum_le fun i _ => le_trans ?_ (v.le_gauss g p i)
    rw [← C_mul_X_pow_eq_monomial, w.map_mul, w.map_pow, WithBot.coe_nsmul]
    exact add_le_add (hc _) (nsmul_le_nsmul_right hx _)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem gauss_mono {v w : LogValuation A Γ} {g h : Γ} (hvw : v ≤ w) (hgh : g ≤ h) :
    v.gauss g ≤ w.gauss h := by
  rw [le_gauss_iff, comap_gauss_C, gauss_X]
  exact ⟨hvw, WithBot.coe_le_coe.mpr hgh⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem map_gauss (f : Γ →+o Δ) : (v.gauss g).map f = (v.map f).gauss (f g) := by
  have h := v.map_monoidGauss' (multiplesHom Γ g) f (multiplesHom Δ (f g))
    (fun i => map_nsmul f i g)
  unfold gauss
  rw [← map_comap, h]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem gauss_map (f : B →+* A) (p : B[X]) :
    v.gauss g (p.map f) = (v.comap f).gauss g p := by
  apply le_antisymm
  · rw [gauss_le_iff]
    intro i
    rw [coeff_map]
    exact (v.comap f).le_gauss g p i
  · rw [gauss_le_iff]
    intro i
    rw [comap_apply, ← coeff_map]
    exact v.le_gauss g (p.map f) i

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem aeval_le_gauss [Algebra A B] {w : LogValuation B Γ}
    (h : w.comap (algebraMap A B) ≤ v) {x : B} (hx : w x ≤ ↑g) (p : A[X]) :
    w (aeval x p) ≤ v.gauss g p := by
  have e : w.comap (aeval (R := A) x).toRingHom ≤ v.gauss g := by
    rw [le_gauss_iff]
    refine ⟨fun y => ?_, ?_⟩
    · simpa using h y
    · simpa using hx
  exact e p

end Polynomial

section MvPolynomial

open MvPolynomial

variable {σ : Type*} (g : σ → Γ) {p : MvPolynomial σ A}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def mvGauss : LogValuation (MvPolynomial σ A) Γ :=
  v.monoidGauss (Finsupp.weight g)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem mvGauss_apply (p : MvPolynomial σ A) :
    v.mvGauss g p = p.support.sup fun i => v (p.coeff i) + ↑(Finsupp.weight g i) := rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
@[simp]
theorem mvGauss_monomial (i : σ →₀ ℕ) (x : A) :
    v.mvGauss g (monomial i x) = v x + ↑(Finsupp.weight g i) :=
  v.monoidGauss_single (Finsupp.weight g) i x

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
@[simp]
theorem mvGauss_C (x : A) : v.mvGauss g (C x) = v x := by
  simpa using v.mvGauss_monomial g 0 x

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
@[simp]
theorem mvGauss_X (i : σ) : v.mvGauss g (X i) = ↑(g i) := by
  rw [X, mvGauss_monomial, Finsupp.weight_single, one_smul, v.map_one, zero_add]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
@[simp]
theorem comap_mvGauss_C : (v.mvGauss g).comap C = v :=
  LogValuation.ext fun x => v.mvGauss_C g x

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem le_mvGauss (p : MvPolynomial σ A) (i : σ →₀ ℕ) :
    v (p.coeff i) + ↑(Finsupp.weight g i) ≤ v.mvGauss g p :=
  v.le_monoidGauss (Finsupp.weight g) p i

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem mvGauss_le_iff :
    v.mvGauss g p ≤ b ↔ ∀ i : σ →₀ ℕ, v (p.coeff i) + ↑(Finsupp.weight g i) ≤ b :=
  v.monoidGauss_le_iff (Finsupp.weight g) (p := p)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem mvGauss_lt_iff :
    v.mvGauss g p < b ↔ ∀ i : σ →₀ ℕ, v (p.coeff i) + ↑(Finsupp.weight g i) < b :=
  v.monoidGauss_lt_iff (Finsupp.weight g) (p := p)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem exists_mem_eq_mvGauss (hp : p ≠ 0) :
    ∃ i ∈ p.support, v (p.coeff i) + ↑(Finsupp.weight g i) = v.mvGauss g p :=
  v.exists_mem_eq_monoidGauss (Finsupp.weight g) (p := p) hp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem exists_eq_mvGauss (p : MvPolynomial σ A) :
    ∃ i : σ →₀ ℕ, v (p.coeff i) + ↑(Finsupp.weight g i) = v.mvGauss g p :=
  v.exists_eq_monoidGauss (Finsupp.weight g) p

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
instance [v.Faithful] : (v.mvGauss g).Faithful :=
  inferInstanceAs (v.monoidGauss (M := σ →₀ ℕ) (Finsupp.weight g)).Faithful

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
instance [Algebra k A] [v.Trivial k] : (v.mvGauss g).Trivial k where
  eq_zero' x hx := by
    change v.mvGauss g (C (algebraMap k A x)) = 0
    rw [mvGauss_C, v.trivial hx]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem le_mvGauss_iff {w : LogValuation (MvPolynomial σ A) Γ} :
    w ≤ v.mvGauss g ↔ w.comap C ≤ v ∧ ∀ i, w (X i) ≤ ↑(g i) := by
  constructor
  · intro h
    exact ⟨fun x => (h (C x)).trans_eq (mvGauss_C ..), fun i => (h (X i)).trans_eq (mvGauss_X ..)⟩
  · rintro ⟨hc, hx⟩ p
    conv_lhs => rw [as_sum p]
    refine w.map_sum_le fun i _ => le_trans ?_ (v.le_mvGauss g p i)
    rw [monomial_eq, w.map_mul]
    refine add_le_add (hc _) ?_
    rw [Finsupp.prod, w.map_prod, Finsupp.weight_apply, Finsupp.sum]
    generalize i.support = s
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, w.map_pow,
        WithBot.coe_add, WithBot.coe_nsmul]
      exact add_le_add (nsmul_le_nsmul_right (hx j) _) ih

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem mvGauss_mono {v w : LogValuation A Γ} {g h : σ → Γ} (hvw : v ≤ w) (hgh : g ≤ h) :
    v.mvGauss g ≤ w.mvGauss h := by
  rw [le_mvGauss_iff, comap_mvGauss_C]
  refine ⟨hvw, fun i => ?_⟩
  rw [mvGauss_X]
  exact WithBot.coe_le_coe.mpr (hgh i)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem map_mvGauss (f : Γ →+o Δ) : (v.mvGauss g).map f = (v.map f).mvGauss (f ∘ g) := by
  refine v.map_monoidGauss' (M := σ →₀ ℕ) (Finsupp.weight g) f
    (Finsupp.weight (f ∘ g)) fun i => ?_
  change f (Finsupp.weight g i) = Finsupp.weight (f ∘ g) i
  simp [Finsupp.weight_apply, Finsupp.sum]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem mvGauss_map (f : B →+* A) (p : MvPolynomial σ B) :
    v.mvGauss g (MvPolynomial.map f p) = (v.comap f).mvGauss g p := by
  apply le_antisymm
  · rw [mvGauss_le_iff]
    intro i
    rw [show coeff i (MvPolynomial.map f p) = f (coeff i p) from coeff_map f p i]
    exact (v.comap f).le_mvGauss g p i
  · rw [mvGauss_le_iff]
    intro i
    rw [comap_apply, ← show coeff i (MvPolynomial.map f p) = f (coeff i p) from coeff_map f p i]
    exact v.le_mvGauss g (MvPolynomial.map f p) i

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem aeval_le_mvGauss [Algebra A B] {w : LogValuation B Γ}
    (h : w.comap (algebraMap A B) ≤ v) {x : σ → B}
    (hx : ∀ i, w (x i) ≤ ↑(g i)) (p : MvPolynomial σ A) :
    w (aeval x p) ≤ v.mvGauss g p := by
  have e : w.comap (aeval (R := A) x).toRingHom ≤ v.mvGauss g := by
    rw [le_mvGauss_iff]
    refine ⟨fun y => ?_, ?_⟩
    · simpa using h y
    · simpa using hx
  exact e p

end MvPolynomial

end

end OAI.RingTheory.LogValuation
end
end

-- OAI.NumberTheory.ABC.Effective.Line.TranslatedGaussNorm
section


section
noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Line.Gauss

open ABC.Witt ABC.Zero OAI.RingTheory MvPolynomial

variable {σ K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {s : ℕ} (p : ℕ)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def wtNat (i : σ × Fin s) : ℕ := p ^ i.2.val

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma cast_weight_wtNat (m : σ × Fin s →₀ ℕ) :
    (Finsupp.weight (wtNat p) m : ℝ) = Finsupp.weight (wt p) m := by
  unfold wt
  simp [← ABC.Witt.weight_natCast, wtNat]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def radius (b : Γ) (n : ℕ) (i : σ × Fin s) : Γ :=
  if i.2.val < n then wtNat p i • (-b) else 0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma radius_nonpos {b : Γ} (hb : 0 ≤ b) (n : ℕ) (i : σ × Fin s) :
    radius p b n i ≤ 0 := by
  unfold radius
  split
  · rw [smul_neg, Left.neg_nonpos_iff]
    exact nsmul_nonneg hb _
  · exact le_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma weight_radius_nonpos {b : Γ} (hb : 0 ≤ b) (n : ℕ) (m : σ × Fin s →₀ ℕ) :
    Finsupp.weight (radius p b n) m ≤ 0 := by
  simpa [ABC.Witt.weight_zero] using ABC.Witt.weight_mono (v := 0) (radius_nonpos p hb n) m

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma weight_wtNat_smul (t : Γ) (m : σ × Fin s →₀ ℕ) :
    Finsupp.weight (fun i => wtNat p i • t) m = Finsupp.weight (wtNat p) m • t := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_smul, mul_smul]

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma weight_radius (b : Γ) (m : σ × Fin s →₀ ℕ) :
    Finsupp.weight (radius p b s) m = -(Finsupp.weight (wtNat p) m • b) := by
  have he : radius (σ := σ) p b s = fun i : σ × Fin s => wtNat p i • (-b) := by
    ext i
    rw [radius, ite_eq_left i.2.isLt]
  rw [he, weight_wtNat_smul, smul_neg]

variable [Fact p.Prime]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def translate : WP σ s K →+* WP σ s (WP σ s K) :=
  (shift (p := p) wx).toRingHom.comp (map (algebraMap K _))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma degree_translate {f : WP σ s K} {d : ℝ} (hf : Deg (wt p) d f) :
    Deg (wt p) d (translate p f) :=
  (hf.map _).shift wx

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma coeff_translate (m : σ × Fin s →₀ ℕ) (f : WP σ s K) :
    coeff m (translate p f) = invDeriv p m f := by
  unfold translate
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    ← waeval_invDeriv_self, ← map_invDeriv]
  rw [waeval, aeval_map_algebraMap]
  exact waeval_wx _

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma translate_D (i : σ) (k : Fin s) (f : WP σ s K) :
    translate p (D p i k f) = D p i k (translate p f) := by
  simp [translate, D_apply, map_invDeriv, shift_invDeriv]

variable (v : LogValuation (WP σ s K) Γ) (b : Γ)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def μ (n : ℕ) : LogValuation (WP σ s K) Γ :=
  (v.mvGauss (radius p b n)).comap (translate p)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma μ_le {n : ℕ} {f : WP σ s K} {c : WithBot Γ} (hb : 0 ≤ b)
    (h : ∀ m, v (invDeriv p m f) ≤ c) :
    μ p v b n f ≤ c := by
  rw [μ, LogValuation.comap_apply, v.mvGauss_le_iff]
  intro m
  change v (coeff m (translate p f)) + _ ≤ _
  rw [coeff_translate]
  exact (add_le_of_nonpos_right (by exact_mod_cast weight_radius_nonpos p hb n m)).trans (h m)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma le_μ (n : ℕ) : v ≤ μ p v b n := by
  intro f
  simpa [μ, coeff_translate] using v.le_mvGauss (radius p b n) (translate p f) 0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma μ_enlarge (hb : 0 ≤ b) (n : ℕ) :
    μ p v b s ≤ μ p v b n := by
  have h : radius (σ := σ) (s := s) p b s ≤ radius p b n := by
    intro i
    by_cases hi : i.2.val < n
    · simp [radius, hi, i.2.isLt]
    · exact (radius_nonpos p hb s i).trans (by rw [radius, ite_eq_right hi])
  exact fun f => LogValuation.mvGauss_mono (v := v) le_rfl h (translate p f)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma μ_faithful (n : ℕ) : (μ p v b n).Faithful := by
  constructor
  intro f
  refine ⟨?_, fun h => h.symm ▸ (μ p v b n).map_zero⟩
  intro hv
  by_contra h
  obtain ⟨m, hm, hd⟩ := f.support.exists_max_image (Finsupp.weight (wt p))
    (support_nonempty.mpr h)
  have hf : Deg (wt p) (Finsupp.weight (wt p) m) f := hd
  have hm' := hf.invDeriv m
  rw [sub_self] at hm'
  rw [μ, LogValuation.comap_apply] at hv
  have he := v.le_mvGauss (radius p b n) (translate p f) m
  change v (coeff m (translate p f)) + _ ≤ _ at he
  rw [hv, coeff_translate, eq_constant_of_degree (wt_pos p) hm', constantCoeff_invDeriv,
    le_bot_iff, WithBot.add_eq_bot] at he
  exact (v.comap C).ne_bot (mem_support_iff.mp hm) (he.resolve_right WithBot.coe_ne_bot)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma degree_invDeriv {d : ℝ} {f : WP σ s K} (hf : Deg (wt p) d f)
    (m : σ × Fin s →₀ ℕ) : Deg (wt p) d (invDeriv p m f) :=
  (hf.invDeriv m).mono (sub_le_self _ (ABC.Witt.weight_nonneg (wt_nonneg p) m))

variable [NeZero s]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def BaseGeneric : Prop :=
  ∀ {g : MvPolynomial σ K}, g ≠ 0 → v (rename (fun i => (i, 0)) g) = 0

variable {v} in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma BaseGeneric.C_eq (hv : BaseGeneric v) {c : K} (hc : c ≠ 0) :
    v (C c) = 0 := by
  simpa using hv (g := C c) (C_ne_zero.mpr hc)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma μ_base (hv : BaseGeneric v) (hb : 0 ≤ b) {f : WP σ s K} {d : ℝ}
    (hd : d < (p : ℝ)) (hf : f ≠ 0) (hdeg : Deg (wt p) d f) (n : ℕ) :
    μ p v b n f = 0 := by
  have h0 (g : WP σ s K) (hg : g ≠ 0) (hg' : Deg (wt p) d g) : v g = 0 := by
    obtain ⟨r, rfl, -⟩ := hg'.exists_base hd
    exact hv (by rintro rfl; exact hg (map_zero _))
  apply le_antisymm
  · apply μ_le p v b hb
    intro m
    by_cases hm : invDeriv p m f = 0
    · simp [hm]
    · exact (h0 _ hm (degree_invDeriv p hdeg m)).le
  · exact (h0 f hf hdeg).ge.trans (le_μ p v b n f)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma trivial_mvGauss_le (hv : BaseGeneric v) {w : σ × Fin s → Γ} {c : WithBot Γ}
    {f : WP σ s K} (h : ∀ m ∈ f.support, ↑(Finsupp.weight w m) ≤ c) :
    (v.comap C).mvGauss w f ≤ c := by
  rw [LogValuation.mvGauss_apply]
  apply Finset.sup_le
  intro m hm
  rw [LogValuation.comap_apply, hv.C_eq (mem_support_iff.mp hm), zero_add]
  exact h m hm

omit [Fact p.Prime] in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma val_le_of_degree (hv : BaseGeneric v) {t : Γ} (ht : 0 ≤ t)
    (hX : ∀ i, v (X i) ≤ ↑(wtNat p i • t)) {f : WP σ s K} {d : ℕ}
    (hf : Deg (wt p) d f) : v f ≤ ↑(d • t) := by
  have h : v ≤ (v.comap C).mvGauss (fun i => wtNat p i • t) :=
    (LogValuation.le_mvGauss_iff _ _).mpr ⟨le_rfl, hX⟩
  refine (h f).trans (trivial_mvGauss_le v hv ?_)
  intro m hm
  rw [weight_wtNat_smul, WithBot.coe_le_coe]
  apply nsmul_le_nsmul_left ht
  rw [← Nat.cast_le (α := ℝ), cast_weight_wtNat]
  exact hf m hm

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma μ_le_of_degree (hv : BaseGeneric v) (hb : 0 ≤ b) {t : Γ} (ht : 0 ≤ t)
    (hX : ∀ i, v (X i) ≤ ↑(wtNat p i • t)) {f : WP σ s K} {d : ℕ}
    (hf : Deg (wt p) d f) (n : ℕ) : μ p v b n f ≤ ↑(d • t) :=
  μ_le p v b hb fun m => val_le_of_degree p v hv ht hX (degree_invDeriv p hf m)

end OAI.NumberTheory.ABC.Effective.Line.Gauss
end
end
end

-- OAI.NumberTheory.ABC.Effective.Line.GaussDerivation
section


section
noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Line.Gauss

open ABC.Witt ABC.Zero OAI.RingTheory MvPolynomial

variable {σ K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {s : ℕ} (p : ℕ)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma mvGauss_derivation_le {A : Type*} [CommRing A] (v : LogValuation A Γ)
    (w : σ → Γ) (δ : Derivation A (MvPolynomial σ A) (MvPolynomial σ A)) (c : Γ)
    (hw : ∀ i, v.mvGauss w (δ (X i)) ≤ ↑(w i) + ↑c) (f : MvPolynomial σ A) :
    v.mvGauss w (δ f) ≤ v.mvGauss w f + ↑c := by
  let P (g) := v.mvGauss w (δ g) ≤ v.mvGauss w g + ↑c
  have hm (m : σ →₀ ℕ) (a : A) : P (monomial m a) := by
    refine induction_on_monomial (motive := P) ?_ ?_ _ _
    · intro x
      have hx : δ (C x) = 0 := δ.map_algebraMap x
      simp [P, hx]
    · intro g i hg
      unfold P
      rw [δ.leibniz]
      refine ((v.mvGauss w).map_add _ _).trans (max_le ?_ ?_)
      · rw [smul_eq_mul, LogValuation.map_mul, LogValuation.map_mul, v.mvGauss_X, add_assoc]
        exact add_le_add le_rfl (hw i)
      · rw [smul_eq_mul, LogValuation.map_mul, mul_comm g, LogValuation.map_mul, add_assoc]
        exact add_le_add le_rfl hg
  conv_lhs => rw [as_sum f, map_sum]
  apply LogValuation.map_sum_le
  intro m _
  refine (hm _ _).trans (add_le_add ?_ le_rfl)
  rw [LogValuation.mvGauss_monomial]
  exact v.le_mvGauss w f m

variable [Fact p.Prime] [NeZero s] (v : LogValuation (WP σ s K) Γ) (b : Γ)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma tangent_aux (hv : BaseGeneric v)
    (i : σ) (k : Fin s) (n : ℕ) (c : Γ)
    (hc : ∀ (x : σ × Fin s) (m : σ × Fin s →₀ ℕ),
      Finsupp.weight (wtNat p) m + p ^ k.val = wtNat p x →
      Finsupp.weight (radius p b n) m ≤ radius p b n x + c)
    (f : WP σ s K) :
    μ p v b n (D p i k f) ≤ μ p v b n f + ↑c := by
  simp only [μ, LogValuation.comap_apply, translate_D]
  apply mvGauss_derivation_le
  intro x
  have he : D (R := WP σ s K) p i k (X x) =
      map C (D p i k (X x : WP σ s K)) := by
    rw [D_apply, D_apply, map_invDeriv, map_X]
  rw [he, LogValuation.mvGauss_map]
  refine trivial_mvGauss_le v hv ?_
  intro m hm
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  apply hc
  have hX : Homog (wt p) ((p : ℝ) ^ x.2.val) (X x : WP σ s K) := Homog.X rfl
  have hm' := hX.invDeriv (Finsupp.single (i, k) 1) m hm
  rw [Finsupp.weight_single, one_smul, eq_sub_iff_add_eq] at hm'
  rw [← Nat.cast_inj (R := ℝ), Nat.cast_add, cast_weight_wtNat]
  simpa [wt, wtNat] using hm'

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma μ_tangent (hv : BaseGeneric v) (i : σ) (k : Fin s) (f : WP σ s K) :
    μ p v b s (D p i k f) ≤ μ p v b s f + ↑(p ^ k.val • b) := by
  apply tangent_aux p v b hv
  intro x m he
  rw [weight_radius, radius, ite_eq_left x.2.isLt, ← he, smul_neg, add_nsmul, neg_add, add_assoc, neg_add_cancel, add_zero]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma μ_free (hv : BaseGeneric v) (hb : 0 ≤ b) (i : σ) (k : Fin s) (f : WP σ s K) :
    μ p v b k.val (D p i k f) ≤ μ p v b k.val f := by
  refine (tangent_aux p v b hv i k k.val 0 ?_ f).trans (by simp)
  intro x m he
  have hk : p ^ k.val ≤ p ^ x.2.val := (Nat.le_add_left _ _).trans_eq he
  have hk' := (pow_right_strictMono₀ (Fact.out (p := p.Prime)).one_lt).le_iff_le.mp hk
  conv_rhs => rw [radius, ite_eq_right (not_lt.mpr hk'), add_zero]
  exact weight_radius_nonpos p hb k.val m

omit [Fact p.Prime] in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma le_mvGauss_pderiv [CharP K p] (hv : BaseGeneric v)
    (g : WP σ s (WP σ s K)) (x : σ × Fin s) {m : σ × Fin s →₀ ℕ}
    (w : σ × Fin s → Γ) (hne : m x ≠ 0) (hlt : m x < p) (hx : w x = 0) :
    v (coeff m g) + ↑(Finsupp.weight w m) ≤
      v.mvGauss w (pderiv x g) := by
  have h := v.le_mvGauss w (pderiv x g) (m - Finsupp.single x 1)
  have he := Finsupp.sub_add_single_one_cancel hne
  have ew := Finsupp.weight_sub_single_add (w := w) hne
  rw [hx, add_zero] at ew
  rw [show MvPolynomial.coeff (m - Finsupp.single x 1) (pderiv x g) = MvPolynomial.coeff (m - Finsupp.single x 1 + Finsupp.single x 1) g * (((m - Finsupp.single x 1 : σ × Fin s →₀ ℕ) x : WP σ s K) + 1) from MvPolynomial.coeff_pderiv (i := x) g (m - Finsupp.single x 1), he, ew, v.map_mul, ← Nat.cast_add_one] at h
  have en := DFunLike.congr_fun he x
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at en
  have hn : (m x : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact fun hd => hlt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd)
  have hz : v (m x) = 0 := by simpa using hv.C_eq hn
  rwa [en, hz, add_zero] at h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma recover_aux [CharP K p] (hv : BaseGeneric v) (k : Fin s)
    {g : WP σ s (WP σ s K)} {d : ℝ}
    (hg : Deg (wt p) d g) (hd : d < (p : ℝ) ^ (k.val + 1))
    (h : v.mvGauss (radius p b s) g < v.mvGauss (radius p b k.val) g) :
    ∃ i, v.mvGauss (radius p b k.val) g ≤
      v.mvGauss (radius p b k.val) (D p i k g) := by
  classical
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt
  have hvar : ∀ x ∈ g.vars, x.2 ≤ k := by
    intro x hx
    have hlt : (p : ℝ) ^ x.2.val < _ :=
      (hg.le_of_mem_vars (wt_nonneg p) hx).trans_lt hd
    exact Fin.le_def.mpr (Nat.lt_succ_iff.mp ((pow_right_strictMono₀ hp).lt_iff_lt.mp hlt))
  have hpderiv (i : σ) : D p i k g = pderiv (i, k) g := by
    apply derivation_eq_of_forall_mem_vars
    rintro ⟨i', j⟩ hx
    rw [D_X p _ _ _ _ (hvar _ hx), pderiv_X, Pi.single_apply]
  obtain ⟨m, hm, he⟩ := v.exists_mem_eq_mvGauss (radius p b k.val)
    (p := g) (by rintro rfl; simp at h)
  obtain ⟨i, hi⟩ : ∃ i, m (i, k) ≠ 0 := by
    by_contra! hn
    have ew : Finsupp.weight (radius p b k.val) m = Finsupp.weight (radius p b s) m := by
      rw [Finsupp.weight_apply, Finsupp.weight_apply]
      apply Finsupp.sum_congr
      rintro ⟨i, j⟩ hj
      have hjk : j < k := (hvar _ ((mem_vars_iff_mem_support _).mpr ⟨m, hm, hj⟩)).lt_of_ne (by
        rintro rfl
        exact (Finsupp.mem_support_iff.mp hj) (hn i))
      rw [radius, radius, ite_eq_left (Fin.lt_def.mp hjk), ite_eq_left j.isLt]
    rw [ew] at he
    exact h.not_ge (he.ge.trans (v.le_mvGauss _ _ m))
  refine ⟨i, ?_⟩
  rw [← he, hpderiv]
  refine le_mvGauss_pderiv p v hv g (i, k) _ hi ?_ (by simp [radius])
  have hlt := (ABC.Witt.nsmul_le_weight (wt_nonneg p) m (i, k)).trans_lt
    ((hg m hm).trans_lt hd)
  rw [wt, nsmul_eq_mul, pow_succ'] at hlt
  have e : (m (i, k) : ℝ) < p :=
    lt_of_mul_lt_mul_right hlt (by positivity)
  exact_mod_cast e

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma μ_recover [CharP K p] (hv : BaseGeneric v) (k : Fin s)
    {f : WP σ s K} {L : ℕ} (hL : L < p)
    (hd : Deg (wt p) (L * (p : ℝ) ^ k.val) f)
    (h : μ p v b s f < μ p v b k.val f) :
    ∃ i, μ p v b k.val f ≤ μ p v b k.val (D p i k f) := by
  simp only [μ, LogValuation.comap_apply, translate_D]
  refine recover_aux p v b hv k (degree_translate p hd) ?_ h
  rw [pow_succ']
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hL) (by positivity)

end OAI.NumberTheory.ABC.Effective.Line.Gauss
end
end
end

-- OAI.NumberTheory.ABC.Effective.Line.DerivativeEstimate
section


namespace OAI.NumberTheory.ABC.Effective.Line

open ABC.Witt OAI.RingTheory MvPolynomial Filter Gauss

section

variable {σ K Γ : Type} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {s : ℕ} [NeZero s] (p : ℕ) [Fact p.Prime]
variable {t : Γ}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private noncomputable def data [CharP K p] (M : ℕ)
    (v : LogValuation (WP σ s K) Γ) (hv : BaseGeneric v) (ht : 0 ≤ t)
    (hX : ∀ i, v (X i) ≤ ↑(wtNat p i • t)) :
    Valued.Data σ s M p K Γ where
  t := ↑t
  nonneg := by exact_mod_cast ht
  μ := μ p v (M • t)
  faithful _ := μ_faithful ..
  enlarge k := μ_enlarge p v _ (nsmul_nonneg ht _) k.val
  slot n x := by
    rw [← WithBot.coe_nsmul]
    apply μ_le_of_degree p v _ hv (nsmul_nonneg ht _) ht hX
    exact Deg.X (by rw [Nat.cast_pow]; exact le_rfl)
  tangent i k f := by
    rw [← WithBot.coe_nsmul, mul_comm M, mul_smul]
    exact μ_tangent p v _ hv i k f
  free := μ_free p v _ hv (nsmul_nonneg ht _)
  base hL hf hd := by
    have h := μ_base p v (M • t) hv (nsmul_nonneg ht _) (by exact_mod_cast hL) hf hd
    exact ⟨(h s).ge, (h 0).le⟩
  recover := μ_recover p v _ hv

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma weight_bound {T P w : ℕ} (ht : 0 < t) {a : WithBot Γ}
    (ha : a ≤ ↑((T * P) • t))
    (h : 0 ≤ a + ↑(-(w • (T + 1) • t)) + ↑(P • t)) :
    w ≤ P ∧ 0 ≤ a + ↑(P • t) := by
  constructor
  · replace h := h.trans (add_le_add (add_le_add ha le_rfl) le_rfl)
    rw [add_right_comm, ← WithBot.coe_add, ← WithBot.coe_add,
      ← WithBot.coe_zero, WithBot.coe_le_coe, ← sub_eq_add_neg, sub_nonneg] at h
    rw [smul_comm w, mul_smul, ← succ_nsmul,
      nsmul_le_nsmul_iff_right (Nat.succ_ne_zero T), nsmul_le_nsmul_iff_left ht] at h
    exact h
  · refine h.trans (add_le_add (add_le_of_nonpos_right ?_) le_rfl)
    rw [← WithBot.coe_zero, WithBot.coe_le_coe, Left.neg_nonpos_iff]
    exact nsmul_nonneg (nsmul_nonneg ht.le _) _

end

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem derivativeBound (h : Valued.Estimate) (σ : Type) [Fintype σ]
    (s T : ℕ) [NeZero s] : ∀ᶠ p in atTop, DerivativeBound σ s T p := by
  let k : Fin s := ⟨s - 1, Nat.sub_lt (NeZero.pos _) Nat.one_pos⟩
  refine (h σ s (T + 1) T k).mono ?_
  intro p hp _ K _ _ _ Γ _ _ _ t ht v hv hX f hf hd
  let P := p ^ (s - 1)
  have hμ : 0 ≤ μ p v ((T + 1) • t) s f + ↑(P • t) := by
    rw [WithBot.coe_nsmul]
    exact (le_max_left _ _).trans (hp (data p (T + 1) v hv ht.le hX) hf hd)
  obtain ⟨m, he⟩ := v.exists_eq_mvGauss (radius p ((T + 1) • t) s) (translate p f)
  change v (coeff m (translate p f)) + _ = _ at he
  rw [μ, LogValuation.comap_apply, ← he, weight_radius, Gauss.coeff_translate] at hμ
  have hdeg : Deg (wt p) (T * P : ℕ) (invDeriv p m f) := by
    rw [Nat.cast_mul, show (P : ℝ) = (p : ℝ) ^ (s - 1) by simp [P]]
    exact degree_invDeriv p hd m
  obtain ⟨hm, hb⟩ := weight_bound ht (val_le_of_degree p v hv ht.le hX hdeg) hμ
  rw [← Nat.cast_le (α := ℝ), cast_weight_wtNat] at hm
  exact ⟨m, by simpa [P] using hm, hb⟩

end OAI.NumberTheory.ABC.Effective.Line
end

-- OAI.NumberTheory.ABC.Effective.Line.GenericSpan
section


section
noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Line.Span
open ABC.Witt MvPolynomial

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def base (σ : Type*) (s : ℕ) [NeZero s] (K : Type*) [CommSemiring K] :
    Subalgebra K (MvPolynomial (σ × Fin s) K) :=
  (rename (fun i => (i, 0))).range

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def Identity (σ : Type) (s T p : ℕ) [NeZero s] : Prop :=
  ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    (y : σ) (G : Set (WP σ s K))
    {f : WP σ s K} (_ : f ≠ 0) (_ : Deg (wt p) (T * (p : ℝ) ^ (s-1)) f)
    (_ : ∀ m, Finsupp.weight (wt p) m ≤ (p : ℝ) ^ (s-1) → ∀ j : σ × Fin s, ∃ n : ℕ,
      X (y, 0) ^ n * X j ^ (p ^ (s-1-j.2.val)) * invDeriv p m f ∈ G)
    (S : ℕ),
    ∃ (n : ℕ) (h : WP σ s K), h ≠ 0 ∧ h ∈ base σ s K ∧
      h ∈ Submodule.span (base σ s K) {g | ∃ l : List (WP σ s K),
        (∀ a ∈ l, a ∈ G) ∧ p ^ n ≤ l.length ∧ S * l.length ≤ (S+1) * p ^ n ∧ g = l.prod}

end OAI.NumberTheory.ABC.Effective.Line.Span
end
end
end

-- OAI.RingTheory.LogValuation.Extension
section


section

open OAI.RingTheory

variable {K L Γ Δ : Type*}
  [Field K] [Field L]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]

namespace OAI.RingTheory.LogValuation

section

open ValuationSubring

open IsLocalRing

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem exists_subring_with_center {A : Type*} [CommRing A] (f : A →+* K)
    (P : Ideal A) [P.IsPrime] (h : RingHom.ker f ≤ P) :
    ∃ S : ValuationSubring K, (∀ x, f x ∈ S) ∧ (∀ x, f x ∈ S.nonunits ↔ x ∈ P) := by
  have hu : ∀ y : P.primeCompl, IsUnit (f y) :=
    fun y => isUnit_iff_ne_zero.mpr fun hy => y.property (h (RingHom.mem_ker.mpr hy))
  let g : Localization.AtPrime P →+* K := IsLocalization.lift hu
  have hfg (x) : g (algebraMap A _ x) = f x := IsLocalization.lift_eq hu _
  obtain ⟨S, hg, hg'⟩ := exists_factor_valuationRing g
  let φ : Localization.AtPrime P →+* S := g.codRestrict S hg
  have hφ : IsLocalHom φ := hg'
  refine ⟨S, fun x => hfg x ▸ (hg _ : g _ ∈ S), fun x => ?_⟩
  rw [← hfg]
  change ((φ _ : S) : K) ∈ S.nonunits ↔ _
  rw [coe_mem_nonunits_iff, ← IsLocalization.AtPrime.to_map_mem_maximal_iff
        (Localization.AtPrime P) P x]
  simp [mem_maximalIdeal]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem exists_subring_extension (R : ValuationSubring K) (f : K →+* L) :
    ∃ S : ValuationSubring L, S.comap f = R := by
  obtain ⟨S, h, h'⟩ := exists_subring_with_center (f.comp R.subtype) (maximalIdeal R)
    (by
      have h : Function.Injective (f.comp R.subtype) := f.injective.comp R.subtype_injective
      rw [RingHom.injective_iff_ker_eq_bot] at h
      rw [h]; exact bot_le)
  refine ⟨S, ValuationSubring.ext _ _ fun x => ⟨fun hx => ?_, fun hR => h ⟨x, hR⟩⟩⟩
  by_contra hxR
  have hinv := R.inv_mem_nonunits_iff.mpr (Or.inr hxR)
  obtain ⟨hx', hx''⟩ := mem_nonunits_iff_exists_mem_maximalIdeal.mp hinv
  have hf : f x⁻¹ ∈ S.nonunits := (h' _).mpr hx''
  rw [map_inv₀, inv_mem_nonunits_iff] at hf
  have heq := f.injective ((hf.resolve_right (not_not.mpr hx)).trans (map_zero f).symm)
  exact hxR (heq ▸ R.zero_mem)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
noncomputable def ofSubring (S : ValuationSubring K) :
    LogValuation K (Additive S.ValueGroupˣ) :=
  let e := (OrderMonoidIso.withZeroUnits (α := S.ValueGroup)).symm
  LogValuation.ofValuation (S.valuation.map ⟨e.toMonoidWithZeroHom, OrderHomClass.monotone e⟩)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem ofSubring_surjective (S : ValuationSubring K) :
    Function.Surjective (ofSubring S) :=
  let e := (OrderMonoidIso.withZeroUnits (α := S.ValueGroup)).symm
  e.toEquiv.surjective.comp S.valuation_surjective

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem ofSubring_le_zero_iff (S : ValuationSubring K) (x : K) :
    ofSubring S x ≤ 0 ↔ x ∈ S := by
  let e := (OrderMonoidIso.withZeroUnits (α := S.ValueGroup)).symm
  change e (S.valuation x) ≤ 1 ↔ _
  rw [← map_one e, map_le_map_iff, S.valuation_le_one_iff]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem ofSubring_lt_zero_iff (S : ValuationSubring K) (x : K) :
    ofSubring S x < 0 ↔ x ∈ S.nonunits := by
  let e := (OrderMonoidIso.withZeroUnits (α := S.ValueGroup)).symm
  change e (S.valuation x) < 1 ↔ _
  rw [← map_one e, map_lt_map_iff]
  rfl

end

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem exists_max_tie {A ι : Type*} [CommRing A] [LinearOrder ι]
    (v : LogValuation A Γ) {s : Finset ι} {f : ι → A}
    (h : ∃ k ∈ s, v (∑ i ∈ s, f i) < v (f k)) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ v (f i) = v (f j) ∧ ∀ k ∈ s, v (f k) ≤ v (f i) := by
  obtain ⟨k, hk, hlt⟩ := h
  obtain ⟨i, hi, hi'⟩ := s.exists_max_image (fun x => v (f x)) ⟨k, hk⟩
  have hni : ¬ ∀ j ∈ s, j ≠ i → v (f j) < v (f i) :=
    fun h => (hlt.trans_le (hi' k hk)).ne (v.map_sum_eq_of_lt hi h)
  push Not at hni
  obtain ⟨j, hj, hji, hj'⟩ := hni
  rcases lt_or_gt_of_ne hji with h | h
  · exact ⟨j, hj, i, hi, h, le_antisymm (hi' _ hj) hj', fun _ hk => (hi' _ hk).trans hj'⟩
  · exact ⟨i, hi, j, hj, h, le_antisymm hj' (hi' _ hj), hi'⟩

open Polynomial

variable [Algebra K L]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem exists_nsmul_value_of_root (w : LogValuation L Δ) {p : K[X]} (hp : p ≠ 0)
    {x : L} (hx : x ≠ 0) (h : aeval x p = 0) :
    ∃ n : ℕ, 0 < n ∧ n ≤ p.natDegree ∧
      ∃ y : K, y ≠ 0 ∧ n • w.value x = w.value (algebraMap K L y) := by
  rw [aeval_def, eval₂_eq_sum, sum_def] at h
  have hc {i} (hi : i ∈ p.support) : algebraMap K L (p.coeff i) ≠ 0 :=
    fun hzero => (mem_support_iff.mp hi) ((algebraMap K L).injective (hzero.trans (map_zero _).symm))
  obtain ⟨i, hi, j, hj, hij, heq, -⟩ := w.exists_max_tie (s := p.support)
    (f := fun i => algebraMap K L (p.coeff i) * x ^ i) (by
      obtain ⟨k, hk⟩ := support_nonempty.mpr hp
      refine ⟨k, hk, ?_⟩
      rw [h, w.map_zero]
      exact bot_lt_iff_ne_bot.mpr (w.ne_bot (mul_ne_zero (hc hk) (pow_ne_zero _ hx))))
  have heq' := congrArg (·.unbotD 0) heq
  change w.value _ = w.value _ at heq'
  rw [w.value_mul (hc hi) (pow_ne_zero _ hx), w.value_mul (hc hj) (pow_ne_zero _ hx),
      w.value_pow, w.value_pow] at heq'
  refine ⟨j - i, Nat.sub_pos_of_lt hij, (Nat.sub_le ..).trans (le_natDegree_of_mem_supp _ hj),
          p.coeff i / p.coeff j, div_ne_zero (mem_support_iff.mp hi) (mem_support_iff.mp hj), ?_⟩
  rw [map_div₀, w.value_div (hc hi) (hc hj), sub_nsmul _ hij.le, ← sub_eq_add_neg,
      sub_eq_sub_iff_add_eq_add]
  rw [add_comm, ← heq']

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem exists_nsmul_value_of_isAlgebraic (w : LogValuation L Δ)
    {x : L} (h : IsAlgebraic K x) :
    ∃ n : ℕ, 0 < n ∧ ∃ y : K, y ≠ 0 ∧ n • w.value x = w.value (algebraMap K L y) := by
  by_cases hx : x = 0
  · exact ⟨1, Nat.one_pos, 1, one_ne_zero, by simp [hx]⟩
  obtain ⟨p, hp, hp'⟩ := h
  obtain ⟨n, hn, -, hy⟩ := w.exists_nsmul_value_of_root hp hx hp'
  exact ⟨n, hn, hy⟩

variable [Module ℚ Γ]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem exists_embedding_of_span (w : LogValuation K Δ) (v : LogValuation K Γ)
    (hsame : ∀ x, w x ≤ 0 ↔ v x ≤ 0)
    (hspan : ∀ a : Δ, ∃ n : ℕ, 0 < n ∧ ∃ x : K, x ≠ 0 ∧ n • a = w.value x) :
    ∃ e : Δ →+o Γ, StrictMono e ∧ w.map e = v := by
  let R (a : Δ) (b : Γ) :=
    ∃ n : ℕ, 0 < n ∧ ∃ x : K, x ≠ 0 ∧ n • a = w.value x ∧ n • b = v.value x
  have sub {a b c d} : R a b → R c d → R (a - c) (b - d) := by
    rintro ⟨m, hm, x, hx, hxw, hxv⟩ ⟨n, hn, y, hy, hyw, hyv⟩
    have hx' := pow_ne_zero n hx
    have hy' := pow_ne_zero m hy
    refine ⟨m * n, mul_pos hm hn, x ^ n / y ^ m, div_ne_zero hx' hy', ?_, ?_⟩
    · rw [w.value_div hx' hy', w.value_pow, w.value_pow, ← hxw, ← hyw,
          nsmul_sub, smul_smul, smul_smul, mul_comm n m]
    · rw [v.value_div hx' hy', v.value_pow, v.value_pow, ← hxv, ← hyv,
          nsmul_sub, smul_smul, smul_smul, mul_comm n m]
  have le {a b c d} (hab : R a b) (hcd : R c d) : b ≤ d ↔ a ≤ c := by
    obtain ⟨n, hn, x, hx, hxw, hxv⟩ := sub hab hcd
    specialize hsame x
    rw [w.eq_value hx, v.eq_value hx, ← WithBot.coe_zero, ← WithBot.coe_zero,
        WithBot.coe_le_coe, WithBot.coe_le_coe, ← hxw, ← hxv] at hsame
    simpa only [nsmul_nonpos_iff hn.ne', sub_nonpos] using hsame.symm
  have uniq {a b c} (hab : R a b) (hac : R a c) : b = c :=
    le_antisymm ((le hab hac).mpr le_rfl) ((le hac hab).mpr le_rfl)
  have total (a) : ∃ b, R a b := by
    obtain ⟨n, hn, x, hx, hxw⟩ := hspan a
    exact ⟨(n : ℚ)⁻¹ • v.value x, n, hn, x, hx, hxw, by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]⟩
  choose f hf using total
  have hlt : StrictMono f := fun a b hab =>
    not_le.mp ((le (hf b) (hf a)).not.mpr (not_le.mpr hab))
  let e : Δ →+o Γ :=
    ⟨.ofMapSub f (fun x y => uniq (hf _) (sub (hf x) (hf y))), hlt.monotone⟩
  refine ⟨e, hlt, LogValuation.ext fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  rw [map_apply, v.eq_value hx, w.eq_value hx, WithBot.map_coe, WithBot.coe_eq_coe]
  exact uniq (hf _) ⟨1, Nat.one_pos, x, hx, one_smul .., one_smul ..⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem exists_extension_of_ring (v : LogValuation K Γ) [Algebra.IsAlgebraic K L]
    (S : ValuationSubring L)
    (h : S.comap (algebraMap K L) = v.toValuation.valuationSubring) :
    ∃ w : LogValuation L Γ, w.comap (algebraMap K L) = v ∧
      w.toValuation.valuationSubring = S := by
  obtain ⟨e, he, heq⟩ := ((ofSubring S).comap (algebraMap K L)).exists_embedding_of_span v
    (fun x => by
      rw [comap_apply, (ofSubring_le_zero_iff S), ← ValuationSubring.mem_comap, h]
      rfl)
    (fun a => by
      obtain ⟨x, hx⟩ := ofSubring_surjective S a
      rw [← (ofSubring S).value_eq hx]
      exact (ofSubring S).exists_nsmul_value_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic (R := K) x))
  refine ⟨(ofSubring S).map e, heq, ValuationSubring.ext _ _ fun x => ?_⟩
  change ((ofSubring S).map e) x ≤ 0 ↔ _
  rw [← ofSubring_le_zero_iff S]
  simpa only [map_apply, WithBot.map_zero, map_zero, WithBot.coe_zero] using
    (he.withBot_map.le_iff_le (a := ofSubring S x) (b := 0))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem exists_extension (v : LogValuation K Γ) (L : Type*) [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] :
    ∃ w : LogValuation L Γ, w.comap (algebraMap K L) = v := by
  obtain ⟨S, hS⟩ := exists_subring_extension v.toValuation.valuationSubring (algebraMap K L)
  obtain ⟨w, hw, -⟩ := v.exists_extension_of_ring S hS
  exact ⟨w, hw⟩

end OAI.RingTheory.LogValuation
end
end

-- OAI.NumberTheory.ABC.Effective.Line.ValuativeCriterion
section


namespace OAI.NumberTheory.ABC.Effective.Line.Span

open OAI.RingTheory MvPolynomial

universe u
variable (B : Type*) [CommRing B]
variable {R : Type u} [CommRing R] [Algebra B R] (G : Set R)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private def window (a b : ℕ) : Submodule B R :=
  Submodule.span B {x | ∃ l : List R, (∀ y ∈ l, y ∈ G) ∧
    a ≤ l.length ∧ l.length ≤ b ∧ x = l.prod}

variable {B G}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma word_mem {a b : ℕ} (l : List R) (hl : ∀ y ∈ l, y ∈ G)
    (ha : a ≤ l.length) (hb : l.length ≤ b) :
    l.prod ∈ window B G a b :=
  Submodule.subset_span ⟨l, hl, ha, hb, rfl⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma enlarge {a b c : ℕ} (h : b ≤ c) :
    window B G a b ≤ window B G a c :=
  Submodule.span_mono fun _ ⟨l, hl, ha, hb, e⟩ => ⟨l, hl, ha, hb.trans h, e⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma mul_mem_of_word {a b : ℕ} {x y : R} {M : Submodule B R}
    (hx : x ∈ window B G a b)
    (h : ∀ l : List R, (∀ z ∈ l, z ∈ G) → a ≤ l.length → l.length ≤ b →
      l.prod * y ∈ M) :
    x * y ∈ M := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨l, hl, ha, hb, rfl⟩ := hx; exact h l hl ha hb
  | zero => simp
  | add _ _ _ _ hx hx' => rw [add_mul]; exact M.add_mem hx hx'
  | smul _ _ _ hx => rw [smul_mul_assoc]; exact M.smul_mem _ hx

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma eval_mem (f : MvPolynomial G B) :
    ∃ d : ℕ, aeval ((↑) : G → R) f - algebraMap B R (constantCoeff f) ∈ window B G 1 d := by
  induction f using MvPolynomial.induction_on with
  | C => exact ⟨0, by simp⟩
  | add _ _ hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    use max a b
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact add_mem (enlarge (le_max_left _ _) ha) (enlarge (le_max_right _ _) hb)
  | mul_X f i hf =>
    obtain ⟨a, ha⟩ := hf
    use a + 1
    rw [map_mul, map_mul, constantCoeff_X, mul_zero, map_zero, sub_zero,
      aeval_X, ← sub_add_cancel (aeval _ f) (algebraMap B R (constantCoeff f)), add_mul]
    apply add_mem
    · apply mul_mem_of_word ha
      intro l hl _ h
      rw [mul_comm, ← List.prod_cons]
      apply word_mem
      · simpa only [List.forall_mem_cons] using And.intro i.property hl
      · simp
      · simpa using h
    · rw [← Algebra.smul_def]
      apply Submodule.smul_mem
      rw [show (i : R) = [(i : R)].prod from List.prod_singleton.symm]
      exact word_mem _ (by simp) (by simp) (by simp)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma pack {h : B} {d : ℕ} (hh : algebraMap B R h ∈ window B G 1 d) (a : ℕ) :
    algebraMap B R (h ^ a) ∈ window B G a (a + d) := by
  induction a with
  | zero =>
    rw [pow_zero, map_one]
    exact word_mem [] (by simp) (by simp) (by simp)
  | succ a ih =>
    rw [pow_succ, map_mul]
    apply mul_mem_of_word ih
    intro l hl ha hb
    rw [mul_comm]
    rcases ha.eq_or_lt with e|h'
    · apply mul_mem_of_word hh
      intro l' hl' ha' hb'
      rw [← List.prod_append]
      exact word_mem _ (List.forall_mem_append.mpr ⟨hl', hl⟩)
        (by rw [List.length_append]; omega)
        (by rw [List.length_append]; omega)
    · rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (word_mem _ hl h' (by omega))

variable (B G) [IsDomain B] [IsDomain R]
variable (hit : ∀ {Γ : Type u} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  (v : LogValuation R Γ), (∀ b : B, b ≠ 0 → v (algebraMap B R b) = 0) → ∃ x ∈ G, 0 ≤ v x)
include hit

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma relation :
    ∃ f : MvPolynomial G B, aeval ((↑) : G → R) f = 0 ∧ constantCoeff f ≠ 0 := by
  by_contra! fail
  let i := algebraMap R (FractionRing R)
  let j : MvPolynomial G B →+* FractionRing R := i.comp (aeval ((↑) : G → R)).toRingHom
  have ker : RingHom.ker j ≤ RingHom.ker constantCoeff := by
    intro f hf
    apply fail
    exact IsFractionRing.injective R (FractionRing R) (by rw [map_zero]; exact hf)
  have := RingHom.ker_isPrime (constantCoeff (R := B) (σ := G))
  obtain ⟨S, hS, hP⟩ := LogValuation.exists_subring_with_center _ _ ker
  let v := (LogValuation.ofSubring S).comap i
  have neg (f : MvPolynomial G B) :
      v (aeval ((↑) : G → R) f) < 0 ↔ constantCoeff f = 0 :=
    (LogValuation.ofSubring_lt_zero_iff S (j f)).trans (hP f)
  have trivial (b : B) (hb : b ≠ 0) : v (algebraMap B R b) = 0 := by
    rw [← aeval_C ((↑) : G → R)]
    refine le_antisymm ((LogValuation.ofSubring_le_zero_iff S _).mpr (hS (C b))) ?_
    rwa [← not_lt, neg, constantCoeff_C]
  obtain ⟨x, hx, hx'⟩ := hit v trivial
  apply hx'.not_gt
  simpa only [aeval_X] using (neg (X ⟨x, hx⟩)).mpr (constantCoeff_X _ _)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem packed_of_hit {p : ℕ} (hp : 1 < p) (S : ℕ) :
    ∃ (n : ℕ) (h : B), h ≠ 0 ∧
      algebraMap B R h ∈ Submodule.span B {x | ∃ l : List R, (∀ y ∈ l, y ∈ G) ∧
        p ^ n ≤ l.length ∧ S * l.length ≤ (S + 1) * p ^ n ∧ x = l.prod} := by
  obtain ⟨f, hf, hne⟩ := relation B G hit
  obtain ⟨d, hd⟩ := eval_mem f
  rw [hf, zero_sub, neg_mem_iff] at hd
  let n := S * d
  have bound : S * d ≤ p ^ n := (Nat.lt_pow_self hp).le
  refine ⟨n, constantCoeff f ^ (p ^ n), pow_ne_zero _ hne, ?_⟩
  refine Submodule.span_mono ?_ (pack hd (p ^ n))
  rintro x ⟨l, hl, hlo, hhi, rfl⟩
  refine ⟨l, hl, hlo, (Nat.mul_le_mul_left S hhi).trans ?_, rfl⟩
  rw [mul_add, add_mul, one_mul]
  gcongr

end OAI.NumberTheory.ABC.Effective.Line.Span
end

-- OAI.NumberTheory.ABC.Effective.Line.SpanIdentity
section


namespace OAI.NumberTheory.ABC.Effective.Line.Span

open OAI.RingTheory ABC.Witt MvPolynomial

section

variable {σ : Type} {s T p : ℕ} [NeZero s]
variable {K : Type} [Field K]
variable {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma at_scale (H : DerivativeBound σ s T p)
    [Fact p.Prime] [CharP K p] [PerfectRing K p]
    {t : Γ} (ht : 0 ≤ t)
    (v : LogValuation (WP σ s K) Γ)
    (base : ∀ {g : MvPolynomial σ K}, g ≠ 0 → v (rename (fun i => (i, 0)) g) = 0)
    (upper : ∀ i : σ × Fin s, p ^ (s - 1 - i.2.val) • v (X i) ≤ ↑t)
    {f : WP σ s K} (hf : f ≠ 0)
    (deg : Deg (wt p) (T * (p : ℝ) ^ (s - 1)) f) :
    ∃ m, Finsupp.weight (wt p) m ≤ (p : ℝ) ^ (s - 1) ∧
      0 ≤ v (invDeriv p m f) + ↑t := by
  let P := p ^ (s - 1)
  let t' : Γ ×ₗ ℤ := toLex (t, 1)
  have pos : 0 < t' := Prod.Lex.lt_iff'.mpr ⟨ht, fun _ => Int.zero_lt_one⟩
  let scale : Γ →+o Γ ×ₗ ℤ :=
    { toFun := fun x => toLex (P • x, 0)
      map_zero' := by simp
      map_add' := by intros; rw [smul_add]; rfl
      monotone' := fun _ _ h => Prod.Lex.toLex_mono ⟨nsmul_le_nsmul_right h _, le_rfl⟩ }
  let v' := v.map scale
  have base' {g : MvPolynomial σ K} (hg : g ≠ 0) :
      v' (rename (fun i => (i, 0)) g) = 0 := by
    rw [v.map_apply, base hg, ← WithBot.coe_zero, WithBot.map_coe, map_zero, WithBot.coe_zero]
  have upper' (i : σ × Fin s) : v' (X i) ≤ ↑(p ^ i.2.val • t') := by
    have bound := upper i
    rw [v.map_apply]
    generalize v (X i) = z at bound
    cases z with
    | bot => exact bot_le
    | coe z =>
      rw [← WithBot.coe_nsmul, WithBot.coe_le_coe] at bound
      have fst : P • z ≤ p ^ i.2.val • t := by
        have e : p ^ i.2.val * p ^ (s - 1 - i.2.val) = P := by
          unfold P
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [← e, mul_smul]
        exact nsmul_le_nsmul_right bound _
      rw [WithBot.map_coe, WithBot.coe_le_coe]
      exact Prod.Lex.le_iff'.mpr ⟨fst, fun _ => nsmul_nonneg (show (0 : ℤ) ≤ 1 by decide) _⟩
  obtain ⟨m, hm, hv⟩ := H _ pos v' base' upper' _ hf deg
  refine ⟨m, hm, ?_⟩
  rw [v.map_apply] at hv
  generalize v (invDeriv p m f) = z at hv
  cases z with
  | bot => simp at hv
  | coe z =>
    rw [WithBot.map_coe, ← WithBot.coe_add, WithBot.coe_nonneg] at hv
    have fst : 0 ≤ P • z + P • t := Prod.Lex.monotone_fst _ _ hv
    have ne : P ≠ 0 := pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero
    rw [← smul_add, nsmul_nonneg_iff ne] at fst
    rwa [← WithBot.coe_add, WithBot.coe_nonneg]

end

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem identity {σ : Type} [Fintype σ] {s T p : ℕ} [NeZero s]
    (h : DerivativeBound σ s T p) : Identity σ s T p := by
  intro _ K _ _ _ y G f hf deg mem S
  have hp := (Fact.out (p := p.Prime)).one_lt
  apply Exists.elim (packed_of_hit (base σ s K) G ?_ hp S)
  · rintro n ⟨a, ha, eq⟩
    exact ⟨n, a, fun e => ha (Subtype.ext e), a.property, eq⟩
  intro Γ _ _ _ v hv
  have vb {g : MvPolynomial σ K} (hg : g ≠ 0) :
      v (rename (fun i => (i, 0)) g) = 0 := by
    refine hv ⟨_, ⟨g, rfl⟩⟩ (fun e => hg ?_)
    exact rename_injective (fun i => (i, (0 : Fin s))) (by simp [Function.Injective])
      (by rw [map_zero]; exact congrArg Subtype.val e)
  have vy : v (X (y, 0)) = 0 := by
    simpa only [rename_X] using vb (X_ne_zero y)
  let weight (i : σ × Fin s) := p ^ (s - 1 - i.2.val) • v (X i)
  have : Nonempty (σ × Fin s) := ⟨(y, 0)⟩
  obtain ⟨j, hj⟩ := Finite.exists_max weight
  have nonneg : 0 ≤ weight j := by
    simpa only [weight, vy, smul_zero] using hj (y, 0)
  obtain ⟨t, ht⟩ := WithBot.ne_bot_iff_exists.mp
    ((show (⊥ : WithBot Γ) < 0 by simp).trans_le nonneg).ne'
  rw [← ht, WithBot.coe_nonneg] at nonneg
  rw [← ht] at hj
  obtain ⟨m, hm, ge⟩ := at_scale h nonneg v vb hj hf deg
  obtain ⟨n, hn⟩ := mem m hm j
  refine ⟨_, hn, ?_⟩
  rw [v.map_mul, v.map_mul, v.map_pow, v.map_pow, vy, smul_zero, zero_add, add_comm]
  rw [ht] at ge
  exact ge

end OAI.NumberTheory.ABC.Effective.Line.Span
end
