import Mathlib
import Conjectures.Goldbach.PrimeReciprocalFloorSixthEnergy.Arcs

/-! # Selecting maximal-weight bases with invariant determinant -/

/-! ### Weighted homogeneous components and column selection -/

noncomputable section
namespace ReciprocalFloor.Jet

open MvPolynomial
variable {σ ι F E : Type} [Field F] [Field E] [Algebra F E]

lemma power_in_ideal [Finite σ] [IsAlgClosed E]
    (R : ι → MvPolynomial σ F)
    (hz : ∀ x : σ → E, (∀ i, aeval x (R i) = 0) → x = 0) (i : σ) :
    ∃ b : ℕ, X i ^ b ∈ Ideal.span (Set.range R) := by
  apply Ideal.mem_radical_iff.mp
  rw [←vanishingIdeal_zeroLocus_eq_radical (K := E),mem_vanishingIdeal_iff]
  intro x hx
  have h : ∀ j, aeval x (R j) = 0 := fun j =>
    mem_zeroLocus_iff.mp hx (R j) (Ideal.subset_span (Set.mem_range_self j))
  rw [aeval_X,hz x h]
  rfl

lemma high_in_ideal [Fintype σ] [IsAlgClosed E]
    (w : σ → ℕ) (R : ι → MvPolynomial σ F)
    (hz : ∀ x : σ → E, (∀ i, aeval x (R i) = 0) → x = 0) :
    ∃ B : ℕ, ∀ a : σ →₀ ℕ, B < Finsupp.weight w a →
      monomial a 1 ∈ Ideal.span (Set.range R) := by
  classical
  choose b hb using power_in_ideal R hz
  refine ⟨∑ i, (b i - 1) * w i,fun a ha => ?_⟩
  have he : ∃ i, b i ≤ a i := by
    by_contra! h
    apply ha.not_ge
    rw [Finsupp.weight_eq_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (h i))
  obtain ⟨i,hi⟩ := he
  have hle : Finsupp.single i (b i) ≤ a := Finsupp.single_le_iff.mpr hi
  rw [←tsub_add_cancel_of_le hle,monomial_add_single]
  exact Ideal.mul_mem_left _ _ (hb i)

section Matrix

variable {J : Type} [Fintype J] [DecidableEq J]

def coeffMatrix (a : J → σ →₀ ℕ) (f : J → MvPolynomial σ F) : Matrix J J F :=
  Matrix.of fun i j => (f j).coeff (a i)

omit [Fintype J] in
lemma update_coeffMatrix (a : J → σ →₀ ℕ) (f : J → MvPolynomial σ F)
    (j : J) (g : MvPolynomial σ F) :
    coeffMatrix a (Function.update f j g) =
      (coeffMatrix a f).updateCol j (fun i => g.coeff (a i)) := by
  ext i k
  by_cases h : k = j
  · subst k
    rw [Matrix.updateCol_self]
    simp only [coeffMatrix,Matrix.of_apply,Function.update_self]
  · rw [Matrix.updateCol_ne h]
    simp only [coeffMatrix,Matrix.of_apply,Function.update_of_ne h]

lemma replace_column (a : J → σ →₀ ℕ) (M : Matrix J J F) (j : J)
    {S : Set (MvPolynomial σ F)} {f : MvPolynomial σ F}
    (hf : f ∈ Submodule.span F S)
    (hdet : (M.updateCol j (fun i => f.coeff (a i))).det ≠ 0) :
    ∃ g ∈ S, (M.updateCol j (fun i => g.coeff (a i))).det ≠ 0 := by
  by_contra! hn
  apply hdet
  clear hdet
  induction hf using Submodule.span_induction with
  | mem g hg => exact hn g hg
  | zero =>
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    rw [Matrix.updateCol_self]
    simp
  | add x y _ _ hx hy =>
    have he : (fun i => (x+y).coeff (a i)) =
        (fun i => x.coeff (a i)) + (fun i => y.coeff (a i)) := by
      funext i
      simp
    rw [he,Matrix.det_updateCol_add,hx,hy,zero_add]
  | smul b x _ hx =>
    have he : (fun i => (b • x).coeff (a i)) =
        b • (fun i => x.coeff (a i)) := by
      funext i
      exact coeff_smul _ _ _
    rw [he,Matrix.det_updateCol_smul,hx,mul_zero]

lemma select_columns (a : J → σ →₀ ℕ) (f : J → MvPolynomial σ F)
    (S : J → Set (MvPolynomial σ F)) (hf : ∀ j, f j ∈ Submodule.span F (S j))
    (hdet : (coeffMatrix a f).det ≠ 0) :
    ∃ g : J → MvPolynomial σ F, (∀ j, g j ∈ S j) ∧ (coeffMatrix a g).det ≠ 0 := by
  suffices step : ∀ s : Finset J, ∃ g : J → MvPolynomial σ F,
      (∀ j ∈ s, g j ∈ S j) ∧ (∀ j ∉ s, g j = f j) ∧ (coeffMatrix a g).det ≠ 0 by
    obtain ⟨g,hg,_,hd⟩ := step Finset.univ
    exact ⟨g,fun j => hg j (Finset.mem_univ _),hd⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨f,by simp,fun _ _ => rfl,hdet⟩
  | @insert j s hj ih =>
    obtain ⟨g,hg,he,hd⟩ := ih
    have h₀ : g j ∈ Submodule.span F (S j) := (he j hj).symm ▸ hf j
    have hd' : ((coeffMatrix a g).updateCol j (fun i => (g j).coeff (a i))).det ≠ 0 := by
      change ((coeffMatrix a g).updateCol j (fun i => (coeffMatrix a g) i j)).det ≠ 0
      rw [Matrix.updateCol_eq_self]
      exact hd
    obtain ⟨y,hy,hy'⟩ := replace_column a (coeffMatrix a g) j h₀ hd'
    refine ⟨Function.update g j y,?_,?_,by rwa [update_coeffMatrix]⟩
    · intro i hi
      by_cases hij : i = j
      · subst i; rwa [Function.update_self]
      · rw [Function.update_of_ne hij]
        exact hg i ((Finset.mem_insert.mp hi).resolve_left hij)
    · intro i hi
      rw [Finset.mem_insert,not_or] at hi
      rw [Function.update_of_ne hi.1]
      exact he i hi.2

lemma select_monomial_columns (a : J → σ →₀ ℕ) (ha : Function.Injective a)
    (S : J → Set (MvPolynomial σ F))
    (hf : ∀ j, monomial (a j) 1 ∈ Submodule.span F (S j)) :
    ∃ g : J → MvPolynomial σ F, (∀ j, g j ∈ S j) ∧ (coeffMatrix a g).det ≠ 0 := by
  classical
  refine select_columns a (fun j => monomial (a j) 1) S hf ?_
  have h : coeffMatrix a (fun j => monomial (a j) (1:F)) = 1 := by
    ext i j
    simp only [coeffMatrix,Matrix.of_apply,coeff_monomial,ha.eq_iff,Matrix.one_apply]
    simp only [eq_comm (a := j)]
  rw [h,Matrix.det_one]
  exact one_ne_zero

end Matrix

end ReciprocalFloor.Jet
end

/-! ### Maximal determinants and perturbations of higher score -/

noncomputable section
namespace ReciprocalFloor.Jet

open MvPolynomial Finset
variable {σ F J : Type} [Field F] [Fintype J] [DecidableEq J]

/-- A family of columns of maximal total score, with individual candidate sets at each score. -/
structure Best (a : J → σ →₀ ℕ) (P : J → ℕ → Set (MvPolynomial σ F))
    (f : J → MvPolynomial σ F) (s : J → ℕ) : Prop where
  mem : ∀ i, f i ∈ P i (s i)
  det : (coeffMatrix a f).det ≠ 0
  maximal : ∀ (g : J → MvPolynomial σ F) (t : J → ℕ),
    (∀ i, g i ∈ P i (t i)) → (coeffMatrix a g).det ≠ 0 → (∑ i, t i) ≤ ∑ i, s i

lemma exists_best (a : J → σ →₀ ℕ) (P : J → ℕ → Set (MvPolynomial σ F))
    (B : ℕ) (hb : ∀ i e p, p ∈ P i e → e ≤ B)
    (f : J → MvPolynomial σ F) (s : J → ℕ)
    (hm : ∀ i, f i ∈ P i (s i)) (hd : (coeffMatrix a f).det ≠ 0) :
    ∃ (g : J → MvPolynomial σ F) (t : J → ℕ), Best a P g t := by
  classical
  let Q := fun n : ℕ => ∃ (g : J → MvPolynomial σ F) (t : J → ℕ),
    (∀ i, g i ∈ P i (t i)) ∧ (coeffMatrix a g).det ≠ 0 ∧ (∑ i, t i) = n
  have h₀ : Q (∑ i, s i) := ⟨f,s,hm,hd,rfl⟩
  have hB (n : ℕ) (h : Q n) : n ≤ ∑ _ : J, B := by
    obtain ⟨g,t,hg,_,rfl⟩ := h
    exact sum_le_sum fun i _ => hb _ _ _ (hg i)
  obtain ⟨g,t,hg,ht,he⟩ := Nat.findGreatest_spec (P := Q) (hB _ h₀) h₀
  refine ⟨g,t,hg,ht,?_⟩
  intro y u hy hu
  rw [he]
  have h : Q (∑ i, u i) := ⟨y,u,hy,hu,rfl⟩
  exact le_of_not_gt fun hlt => Nat.findGreatest_is_greatest hlt (hB _ h) h

def above (P : ℕ → Set (MvPolynomial σ F)) (s : ℕ) : Set (MvPolynomial σ F) :=
  {p | ∃ t, s < t ∧ p ∈ P t}

def atLeast (P : ℕ → Set (MvPolynomial σ F)) (s : ℕ) : Set (MvPolynomial σ F) :=
  {p | ∃ t, s ≤ t ∧ p ∈ P t}

lemma above_le_atLeast (P : ℕ → Set (MvPolynomial σ F)) (s : ℕ) :
    Submodule.span F (above P s) ≤ Submodule.span F (atLeast P s) := by
  apply Submodule.span_mono
  rintro p ⟨t,h,hp⟩
  exact ⟨t,h.le,hp⟩

namespace Best

variable {a : J → σ →₀ ℕ} {P : J → ℕ → Set (MvPolynomial σ F)}
    {f : J → MvPolynomial σ F} {s : J → ℕ}

lemma weak (h : Best a P f s) (i : J) :
    f i ∈ Submodule.span F (atLeast (P i) (s i)) :=
  Submodule.subset_span ⟨s i,le_rfl,h.mem i⟩

lemma vanish (h : Best a P f s) (g : J → MvPolynomial σ F)
    (hg : ∀ j, g j ∈ Submodule.span F (atLeast (P j) (s j)))
    (i : J) (hi : g i ∈ Submodule.span F (above (P i) (s i))) :
    (coeffMatrix a g).det = 0 := by
  by_contra hd
  let S := fun j => if j = i then above (P j) (s j) else atLeast (P j) (s j)
  have he (j : J) : g j ∈ Submodule.span F (S j) := by
    unfold S
    split
    next hji => subst j; exact hi
    next => exact hg j
  obtain ⟨y,hy,hy'⟩ := select_columns a g S he hd
  have ht (j : J) : ∃ t, s j ≤ t ∧ (j = i → s j < t) ∧ y j ∈ P j t := by
    have h' := hy j
    unfold S at h'
    split at h'
    · obtain ⟨t,ht,ht'⟩ := h'
      exact ⟨t,ht.le,fun _ => ht,ht'⟩
    next hji =>
      obtain ⟨t,ht,ht'⟩ := h'
      exact ⟨t,ht,fun hn => (hji hn).elim,ht'⟩
  choose t hle hlt hm using ht
  have hsum : (∑ j, s j) < ∑ j, t j :=
    sum_lt_sum (fun j _ => hle j) ⟨i,mem_univ _,hlt i rfl⟩
  exact hsum.not_ge (h.maximal y t hm hy')

lemma not_above (h : Best a P f s) (i : J) :
    f i ∉ Submodule.span F (above (P i) (s i)) :=
  fun hi => h.det (h.vanish f h.weak i hi)

lemma add_above (h : Best a P f s) (g : J → MvPolynomial σ F)
    (hg : ∀ j, g j ∈ Submodule.span F (atLeast (P j) (s j)))
    (i : J) (v : MvPolynomial σ F) (hv : v ∈ Submodule.span F (above (P i) (s i))) :
    (coeffMatrix a (Function.update g i (g i + v))).det = (coeffMatrix a g).det := by
  have h₀ : (coeffMatrix a (Function.update g i v)).det = 0 := by
    refine h.vanish _ ?_ i ?_
    · intro j
      by_cases hj : j = i
      · subst j; rw [Function.update_self]; exact above_le_atLeast _ _ hv
      · rw [Function.update_of_ne hj]; exact hg j
    · rwa [Function.update_self]
  rw [update_coeffMatrix] at h₀ ⊢
  have he : (fun j => (g i + v).coeff (a j)) =
      (fun j => (coeffMatrix a g) j i) + (fun j => v.coeff (a j)) := by
    funext j
    simp [coeffMatrix]
  rw [he,Matrix.det_updateCol_add,Matrix.updateCol_eq_self,h₀,add_zero]

lemma triangular (h : Best a P f s) (g : J → MvPolynomial σ F)
    (hg : ∀ i, g i - f i ∈ Submodule.span F (above (P i) (s i))) :
    (coeffMatrix a g).det = (coeffMatrix a f).det := by
  let mix := fun (T : Finset J) (i : J) => if i ∈ T then g i else f i
  have hmix (T : Finset J) (i : J) : mix T i ∈ Submodule.span F (atLeast (P i) (s i)) := by
    unfold mix
    split
    · have he := Submodule.add_mem _ (above_le_atLeast _ _ (hg i)) (h.weak i)
      rwa [sub_add_cancel] at he
    · exact h.weak i
  suffices step : ∀ T, (coeffMatrix a (mix T)).det = (coeffMatrix a f).det by
    simpa only [mix,mem_univ,ite_true] using step univ
  intro T
  induction T using Finset.induction_on with
  | empty =>
    have he : mix ∅ = f := by funext i; simp [mix]
    rw [he]
  | @insert i T hi ih =>
    have he : mix (insert i T) = Function.update (mix T) i (mix T i + (g i - f i)) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [mix,hi,add_sub_cancel]
      · simp [mix,hj]
    rw [he,h.add_above (mix T) (hmix T) i _ (hg i),ih]

end Best
end ReciprocalFloor.Jet
end

/-! ### Positional scores for products of prescribed weight -/

namespace ReciprocalFloor.Jet

open Finset

def bulk (N : ℕ) (k s : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Icc 1 N, (k i + s i) * i

def radix (D t : ℕ) : ℕ := (D+2)^t

def rating (D N : ℕ) (k s : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Icc 1 N, (k i * radix D (2*i) + s i * radix D (2*i+1))

def bump (k : ℕ → ℕ) (j i : ℕ) : ℕ :=
  if i = j then k i + 1 else k i

def dropTo (k : ℕ → ℕ) (n i : ℕ) : ℕ :=
  if n ≤ i then k i else 0

lemma rating_zero (D N : ℕ) : rating D N 0 0 = 0 := by simp [rating]

lemma bulk_zero (N : ℕ) : bulk N 0 0 = 0 := by simp [bulk]

lemma radix_mono (D : ℕ) {i j : ℕ} (h : i ≤ j) : radix D i ≤ radix D j :=
  Nat.pow_le_pow_right (by omega) h

lemma radix_jump (D : ℕ) {i j : ℕ} (h : i < j) : D * radix D i < radix D j := by
  refine lt_of_lt_of_le ?_ (radix_mono D (Nat.succ_le_of_lt h))
  unfold radix
  rw [pow_succ']
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))

variable {D N j ℓ : ℕ} {k s k' s' : ℕ → ℕ}

lemma bulk_lower (N : ℕ) (k s : ℕ → ℕ) :
    (∑ i ∈ Icc 1 N, (k i + s i)) ≤ bulk N k s :=
  sum_le_sum fun _i hi => Nat.le_mul_of_pos_right _ (mem_Icc.mp hi).1

lemma rating_bound (hb : bulk N k s ≤ D)
    (hk : ∀ i ∈ Icc 1 N, ℓ < 2*i → k' i = k i)
    (hs : ∀ i ∈ Icc 1 N, ℓ < 2*i+1 → s' i = s i) :
    rating D N k s ≤ rating D N k' s' + D * radix D ℓ := by
  have aux (p q j : ℕ) (h : ℓ < j → q = p) :
      p * radix D j ≤ q * radix D j + p * radix D ℓ := by
    by_cases e : ℓ < j
    · rw [h e]
      exact Nat.le_add_right _ _
    · exact (Nat.mul_le_mul_left _ (radix_mono D (Nat.le_of_not_lt e))).trans
        (Nat.le_add_left _ _)
  have ht := (bulk_lower N k s).trans hb
  refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right (radix D ℓ) ht) _)
  rw [rating,rating,Finset.sum_mul,←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [add_mul,add_add_add_comm]
  exact Nat.add_le_add (aux _ _ _ (hk i hi)) (aux _ _ _ (hs i hi))

lemma rating_max (hb : bulk N k s ≤ D) :
    rating D N k s ≤ D * radix D (2*N+1) := by
  simpa only [rating_zero,zero_add] using
    (rating_bound (ℓ := 2*N+1) (k' := 0) (s' := 0) hb
      (fun i hi h => by have := (mem_Icc.mp hi).2; omega)
      (fun i hi h => by have := (mem_Icc.mp hi).2; omega))

lemma rating_bump_left (D : ℕ) (k s : ℕ → ℕ) (hj : j ∈ Icc 1 N) :
    rating D N (bump k j) s = rating D N k s + radix D (2*j) := by
  unfold rating
  rw [←add_sum_erase _ _ hj,←add_sum_erase _ (fun i => k i * _ + s i * _) hj]
  have he : (∑ i ∈ (Icc 1 N).erase j, (bump k j i * radix D (2*i) + s i * radix D (2*i+1))) =
      ∑ i ∈ (Icc 1 N).erase j, (k i * radix D (2*i) + s i * radix D (2*i+1)) :=
    sum_congr rfl fun i hi => by rw [bump,ite_eq_right (mem_erase.mp hi).1]
  rw [he,bump,ite_eq_left rfl,add_mul,one_mul]
  ac_rfl

lemma rating_bump_right (D : ℕ) (k s : ℕ → ℕ) (hj : j ∈ Icc 1 N) :
    rating D N k (bump s j) = rating D N k s + radix D (2*j+1) := by
  unfold rating
  rw [←add_sum_erase _ _ hj,←add_sum_erase _ (fun i => k i * _ + s i * _) hj]
  have he : (∑ i ∈ (Icc 1 N).erase j, (k i * radix D (2*i) + bump s j i * radix D (2*i+1))) =
      ∑ i ∈ (Icc 1 N).erase j, (k i * radix D (2*i) + s i * radix D (2*i+1)) :=
    sum_congr rfl fun i hi => by rw [bump,ite_eq_right (mem_erase.mp hi).1]
  rw [he,bump,ite_eq_left rfl,add_mul,one_mul]
  ac_rfl

lemma rating_raise (hb : bulk N k s ≤ D) (hj : j ∈ Icc 1 N) {n : ℕ} (hn : n < j) :
    rating D N k s < rating D N (bump k j) (Function.update s n 0) := by
  rw [rating_bump_left D _ _ hj]
  refine lt_of_le_of_lt ?_ (Nat.add_lt_add_left (radix_jump D (i := 2*n+1) (j := 2*j)
    (by omega)) _)
  exact rating_bound hb (fun _ _ _ => rfl) (fun i _ ht => Function.update_of_ne
    (by omega : i ≠ n) _ _)

lemma rating_shift (hb : bulk N k s ≤ D) (hj : j ∈ Icc 1 N) :
    rating D N k s <
      rating D N (dropTo k (j+1)) (bump (dropTo s j) j) := by
  rw [rating_bump_right D _ _ hj]
  refine lt_of_le_of_lt ?_ (Nat.add_lt_add_left (radix_jump D (Nat.lt_succ_self (2*j))) _)
  exact rating_bound hb (fun i _ ht => by rw [dropTo,ite_eq_left (by omega : j+1 ≤ i)])
    (fun i _ ht => by rw [dropTo,ite_eq_left (by omega : j ≤ i)])

end ReciprocalFloor.Jet

/-! ### Products of equations and initial segments of the auxiliary factors -/

noncomputable section
namespace ReciprocalFloor.Jet

open MvPolynomial Finset

variable {σ F : Type} [Field F]

def initial (L : ℕ → ℕ → MvPolynomial σ F) (n t : ℕ) :=
  ∏ i ∈ range t, L n i

def factors (N : ℕ) (A : ℕ → MvPolynomial σ F) (L : ℕ → ℕ → MvPolynomial σ F)
    (k s : ℕ → ℕ) :=
  ∏ i ∈ Icc 1 N, (A i ^ k i * initial L i (s i))

def layered (N : ℕ) (A : ℕ → MvPolynomial σ F) (L : ℕ → ℕ → MvPolynomial σ F)
    (β : σ →₀ ℕ) (k s : ℕ → ℕ) :=
  monomial β 1 * factors N A L k s

def shift (A : ℕ → MvPolynomial σ F) (L : ℕ → ℕ → MvPolynomial σ F)
    (h : ℕ → ℕ → F) (s : ℕ → ℕ) (i : ℕ) :=
  A i + C (h i (s i)) * L i (s i)

def Allowed (m : ℕ) (r s : ℕ → ℕ) : Prop :=
  (∀ i ∈ Icc 1 m, s i ≤ r i) ∧ ∀ i, m < i → s i = 0

def Proper (m : ℕ) (r s : ℕ → ℕ) : Prop :=
  (∀ i ∈ Icc 1 m, s i < r i) ∧ ∀ i, m < i → s i = 0

structure Layers (σ F : Type) [Field F] where
  m : ℕ
  N : ℕ
  w : σ → ℕ
  A : ℕ → MvPolynomial σ F
  L : ℕ → ℕ → MvPolynomial σ F
  r : ℕ → ℕ
  hm : m ≤ N
  hw : ∀ i, 0 < w i
  hr : ∀ i ∈ Icc 1 m, 0 < r i
  hA : ∀ i ∈ Icc 1 N, (A i).IsWeightedHomogeneous w i
  hL : ∀ i ∈ Icc 1 m, ∀ t < r i, (L i t).IsWeightedHomogeneous w i

variable {N m n j : ℕ} {k s r : ℕ → ℕ}

lemma allowed_zero (m : ℕ) (r : ℕ → ℕ) : Allowed m r 0 :=
  ⟨fun _ _ => Nat.zero_le _,fun _ _ => rfl⟩

lemma Allowed.erase (hs : Allowed m r s) (j : ℕ) :
    Allowed m r (Function.update s j 0) := by
  constructor
  · intro i hi
    by_cases h : i = j
    · subst i; rw [Function.update_self]; exact Nat.zero_le _
    · rw [Function.update_of_ne h]; exact hs.1 i hi
  · intro i hi
    by_cases h : i = j
    · subst i; rw [Function.update_self]
    · rw [Function.update_of_ne h]; exact hs.2 i hi

lemma Proper.allowed (hs : Proper m r s) : Allowed m r s :=
  ⟨fun i hi => (hs.1 i hi).le,hs.2⟩

lemma Proper.bump (hs : Proper m r s) (hj : j ∈ Icc 1 m) :
    Allowed m r (Jet.bump (dropTo s j) j) := by
  constructor
  · intro i hi
    by_cases he : i = j
    · subst i; rw [Jet.bump,ite_eq_left rfl,dropTo,ite_eq_left le_rfl]; exact hs.1 j hj
    · rw [Jet.bump,ite_eq_right he,dropTo]
      split
      · exact (hs.1 i hi).le
      · exact Nat.zero_le _
  · intro i hi
    have hji := (mem_Icc.mp hj).2.trans_lt hi
    rw [Jet.bump,ite_eq_right hji.ne',dropTo,ite_eq_left hji.le,hs.2 i hi]

lemma initial_zero (L : ℕ → ℕ → MvPolynomial σ F) (i : ℕ) : initial L i 0 = 1 :=
  Finset.prod_range_zero _

lemma initial_succ (L : ℕ → ℕ → MvPolynomial σ F) (i t : ℕ) :
    initial L i (t+1) = initial L i t * L i t :=
  Finset.prod_range_succ _ _

lemma factors_zero (N : ℕ) (A : ℕ → MvPolynomial σ F) (L : ℕ → ℕ → MvPolynomial σ F) :
    factors N A L 0 0 = 1 := by simp [factors,initial_zero]

lemma factors_bump (A : ℕ → MvPolynomial σ F) (L : ℕ → ℕ → MvPolynomial σ F)
    (k s : ℕ → ℕ) (hj : j ∈ Icc 1 N) :
    factors N A L (bump k j) s = A j * factors N A L k s := by
  unfold factors
  rw [←mul_prod_erase _ _ hj,←mul_prod_erase _ (fun i => A i ^ k i * initial L i (s i)) hj]
  have he : (∏ i ∈ (Icc 1 N).erase j, (A i ^ bump k j i * initial L i (s i))) =
      ∏ i ∈ (Icc 1 N).erase j, (A i ^ k i * initial L i (s i)) :=
    prod_congr rfl fun _ hi => by rw [bump,ite_eq_right (mem_erase.mp hi).1]
  rw [he,bump,ite_eq_left rfl,pow_succ']
  simp only [mul_assoc]

lemma factors_erase (A : ℕ → MvPolynomial σ F) (L : ℕ → ℕ → MvPolynomial σ F)
    (k s : ℕ → ℕ) (hj : j ∈ Icc 1 N) :
    factors N A L k s = initial L j (s j) * factors N A L k (Function.update s j 0) := by
  unfold factors
  rw [←mul_prod_erase _ _ hj,←mul_prod_erase _ (fun i => A i ^ k i *
    initial L i (Function.update s j 0 i)) hj]
  have he : (∏ i ∈ (Icc 1 N).erase j, (A i ^ k i * initial L i (Function.update s j 0 i))) =
      ∏ i ∈ (Icc 1 N).erase j, (A i ^ k i * initial L i (s i)) :=
    prod_congr rfl fun _ hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [he,Function.update_self,initial_zero,mul_one]
  ac_rfl

namespace Layers
variable (g : Layers σ F)

lemma layer_mem (hi : n ∈ Icc 1 g.m) : n ∈ Icc 1 g.N :=
  mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans g.hm⟩

lemma initial_homogeneous (hs : Allowed g.m g.r s) (i : ℕ) (hi : i ∈ Icc 1 g.N) :
    (initial g.L i (s i)).IsWeightedHomogeneous g.w (s i * i) := by
  have he : (∑ _ ∈ range (s i), i) = s i * i := by simp
  rw [←he]
  apply IsWeightedHomogeneous.prod _ _ (fun _ => i)
  intro j hj
  have hj' := mem_range.mp hj
  have hi' : i ∈ Icc 1 g.m := by
    refine mem_Icc.mpr ⟨(mem_Icc.mp hi).1,le_of_not_gt fun h => ?_⟩
    rw [hs.2 i h] at hj'
    exact Nat.not_lt_zero _ hj'
  exact g.hL i hi' j (hj'.trans_le (hs.1 i hi'))

lemma homogeneous_factors {U : ℕ → MvPolynomial σ F}
    (hu : ∀ i ∈ Icc 1 g.N, (U i).IsWeightedHomogeneous g.w i)
    (hs : Allowed g.m g.r s) (k : ℕ → ℕ) :
    (factors g.N U g.L k s).IsWeightedHomogeneous g.w (bulk g.N k s) := by
  apply IsWeightedHomogeneous.prod _ _ (fun i => (k i + s i) * i)
  intro i hi
  rw [add_mul]
  exact ((hu i hi).pow (k i)).mul (g.initial_homogeneous hs i hi)

lemma homogeneous_layered {U : ℕ → MvPolynomial σ F}
    (hu : ∀ i ∈ Icc 1 g.N, (U i).IsWeightedHomogeneous g.w i)
    (hs : Allowed g.m g.r s) (β : σ →₀ ℕ) (k : ℕ → ℕ) :
    (layered g.N U g.L β k s).IsWeightedHomogeneous g.w
      (Finsupp.weight g.w β + bulk g.N k s) :=
  (isWeightedHomogeneous_monomial _ β (1:F) rfl).mul (g.homogeneous_factors hu hs k)

end Layers
end ReciprocalFloor.Jet
end

/-! ### Ideal membership and improvements of a maximal family -/

noncomputable section
namespace ReciprocalFloor.Jet.Layers
open MvPolynomial Finset

variable {σ F : Type} [Field F]
variable (g : Layers σ F)
variable {N m D n t : ℕ} {k s : ℕ → ℕ} {β : σ →₀ ℕ}

/-- The ideal generated by strictly higher numbered equations. -/
def upper (n : ℕ) : Ideal (MvPolynomial σ F) :=
  Ideal.span (Set.range fun i : {i : ℕ // n < i ∧ i ≤ g.N} => g.A i.val)

/-- The candidates of a fixed weight n and a given score t. -/
def entries (D n t : ℕ) : Set (MvPolynomial σ F) :=
  {f | ∃ (β : σ →₀ ℕ) (k s : ℕ → ℕ), Allowed g.m g.r s ∧
    Finsupp.weight g.w β + bulk g.N k s = n ∧ rating D g.N k s = t ∧
    f = layered g.N g.A g.L β k s}

lemma entry_zero (D : ℕ) (a : σ →₀ ℕ) :
    monomial a 1 ∈ g.entries D (Finsupp.weight g.w a) 0 := by
  exact ⟨a,0,0,allowed_zero _ _,by rw [bulk_zero,add_zero],rating_zero _ _,
    by rw [layered,factors_zero,mul_one]⟩

lemma entry_bound (h : n ≤ D) {p : MvPolynomial σ F} (hp : p ∈ g.entries D n t) :
    t ≤ D * radix D (2*g.N+1) := by
  obtain ⟨β,k,s,_,he,rfl,_⟩ := hp
  exact rating_max ((Nat.le_add_left _ _).trans (he.le.trans h))

lemma best_entry {J : Type} [Fintype J] [DecidableEq J]
    (a : J → σ →₀ ℕ) (ha : Function.Injective a)
    (hd : ∀ j, Finsupp.weight g.w (a j) ≤ D) :
    ∃ (f : J → MvPolynomial σ F) (t : J → ℕ),
      Best a (fun i => g.entries D (Finsupp.weight g.w (a i))) f t := by
  let U := fun i => g.entries D (Finsupp.weight g.w (a i)) 0
  obtain ⟨f,hf,hdet⟩ := select_monomial_columns a ha U
    (fun j => Submodule.subset_span (g.entry_zero D (a j)))
  exact exists_best a _ (D * radix D (2*g.N+1)) (fun j _ _ => g.entry_bound (hd j)) f 0 hf hdet

lemma above_component (hs : Allowed g.m g.r s) (ht : t < rating D g.N k s)
    (p : MvPolynomial σ F) :
    weightedHomogeneousComponent g.w n (p * factors g.N g.A g.L k s) ∈
      Submodule.span F (above (g.entries D n) t) := by
  rw [p.as_sum,Finset.sum_mul,map_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  have hm := (isWeightedHomogeneous_monomial g.w b (p.coeff b) rfl).mul
    (g.homogeneous_factors g.hA hs k)
  by_cases he : Finsupp.weight g.w b + bulk g.N k s = n
  · have hg : layered g.N g.A g.L b k s ∈ Submodule.span F (above (g.entries D n) t) :=
      Submodule.subset_span ⟨_,ht,b,k,s,hs,he,rfl,rfl⟩
    rw [show weightedHomogeneousComponent g.w n
        (monomial b (p.coeff b) * factors g.N g.A g.L k s) = _ from
          (show (monomial b (p.coeff b) * factors g.N g.A g.L k s).IsWeightedHomogeneous
            g.w n from he ▸ hm).weightedHomogeneousComponent_same]
    simpa only [layered,←smul_mul_assoc,smul_monomial,smul_eq_mul,mul_one] using
      Submodule.smul_mem _ (p.coeff b) hg
  · rw [hm.weightedHomogeneousComponent_ne n (Ne.symm he)]
    exact Submodule.zero_mem _

lemma above_of_dvd (hs : Allowed g.m g.r s) (ht : t < rating D g.N k s)
    {p : MvPolynomial σ F} (hp : p.IsWeightedHomogeneous g.w n)
    (hd : factors g.N g.A g.L k s ∣ p) :
    p ∈ Submodule.span F (above (g.entries D n) t) := by
  obtain ⟨q,hq⟩ := hd
  rw [←hp.weightedHomogeneousComponent_same,hq,mul_comm]
  exact g.above_component hs ht q

lemma above_of_upper (hs : Allowed g.m g.r s) {ℓ : ℕ}
    (ht : ∀ j ∈ Icc 1 g.N, ℓ < j → t < rating D g.N (bump k j) s)
    {p : MvPolynomial σ F} (hp : p ∈ g.upper ℓ)
    (hh : (p * factors g.N g.A g.L k s).IsWeightedHomogeneous g.w n) :
    p * factors g.N g.A g.L k s ∈ Submodule.span F (above (g.entries D n) t) := by
  suffices h : ∀ q : MvPolynomial σ F, weightedHomogeneousComponent g.w n
      (q * p * factors g.N g.A g.L k s) ∈ Submodule.span F (above (g.entries D n) t) by
    simpa only [one_mul,hh.weightedHomogeneousComponent_same] using h 1
  clear hh
  change p ∈ Submodule.span (MvPolynomial σ F)
    (Set.range fun i : {i : ℕ // ℓ < i ∧ i ≤ g.N} => g.A i.val) at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨⟨j,hj,hj'⟩,rfl⟩ := hp
    intro q
    have hji : j ∈ Icc 1 g.N := mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (by omega),hj'⟩
    rw [mul_assoc,←factors_bump g.A g.L k s hji]
    exact g.above_component hs (ht j hji hj) q
  | zero => intro q; rw [mul_zero,zero_mul,map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    intro q
    rw [mul_add,add_mul,map_add]
    exact Submodule.add_mem _ (hx q) (hy q)
  | smul a x _ hx =>
    intro q
    rw [smul_eq_mul,←mul_assoc]
    exact hx _

lemma small_base (hs : Allowed g.m g.r s)
    (hx : layered g.N g.A g.L β k s ∉
      Submodule.span F (above (g.entries D (Finsupp.weight g.w β + bulk g.N k s))
        (rating D g.N k s)))
    {B : ℕ} (hB : ∀ a : σ →₀ ℕ, B < Finsupp.weight g.w a → monomial a 1 ∈ g.upper 0) :
    Finsupp.weight g.w β ≤ B := by
  by_contra! hn
  apply hx
  refine g.above_of_upper hs ?_ (hB β hn) (g.homogeneous_layered g.hA hs β k)
  intro j hj _
  rw [rating_bump_left D k s hj]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos (by omega))

lemma small_prefix (hs : Allowed g.m g.r s)
    (hb : bulk g.N k s ≤ D)
    (hx : layered g.N g.A g.L β k s ∉
      Submodule.span F (above (g.entries D (Finsupp.weight g.w β + bulk g.N k s))
        (rating D g.N k s)))
    (hfull : ∀ i ∈ Icc 1 g.m, initial g.L i (g.r i) ∈ g.upper i) :
    Proper g.m g.r s := by
  refine ⟨fun i hi => ?_,hs.2⟩
  apply lt_of_le_of_ne (hs.1 i hi)
  intro he
  apply hx
  have hP : monomial β 1 * initial g.L i (s i) ∈ g.upper i :=
    Ideal.mul_mem_left _ _ (he.symm ▸ hfull i hi)
  have heq : layered g.N g.A g.L β k s =
      monomial β 1 * initial g.L i (s i) * factors g.N g.A g.L k (Function.update s i 0) := by
    rw [layered,factors_erase _ _ _ _ (g.layer_mem hi),mul_assoc]
  have hm := g.homogeneous_layered g.hA hs β k
  rw [heq] at hm ⊢
  exact g.above_of_upper (hs.erase i) (fun _ hj hij => rating_raise hb hj hij) hP hm

end ReciprocalFloor.Jet.Layers
end

/-! ### The difference under each substitution admits a higher score -/

noncomputable section
namespace ReciprocalFloor.Jet
open MvPolynomial Finset

variable {σ F : Type} [Field F]
variable {N n j D : ℕ} {k s : ℕ → ℕ} {β : σ →₀ ℕ}

def partialShift (A U : ℕ → MvPolynomial σ F) (n i : ℕ) :=
  if i ≤ n then U i else A i

lemma partial_zero (A U : ℕ → MvPolynomial σ F) (L : ℕ → ℕ → MvPolynomial σ F)
    (k s : ℕ → ℕ) (N : ℕ) :
    factors N (partialShift A U 0) L k s = factors N A L k s := by
  apply prod_congr rfl
  intro i hi
  have h := (mem_Icc.mp hi).1
  rw [partialShift,ite_eq_right (by omega : ¬i ≤ 0)]

lemma step_dvd (A U : ℕ → MvPolynomial σ F) (L : ℕ → ℕ → MvPolynomial σ F)
    (k s : ℕ → ℕ) (hn : n ∈ Icc 1 N) (hj : j+1 = n) (hu : L n (s n) ∣ U n - A n) :
    factors N A L (dropTo k (n+1)) (bump (dropTo s n) n) ∣
      factors N (partialShift A U n) L k s - factors N (partialShift A U j) L k s := by
  let p := fun i => A i ^ dropTo k (n+1) i * initial L i (bump (dropTo s n) n i)
  let q := fun z i => partialShift A U z i ^ k i * initial L i (s i)
  let T := (Icc 1 N).erase n
  have hrest : (∏ i ∈ T, q n i) = ∏ i ∈ T, q j i := by
    refine prod_congr rfl fun i hi => ?_
    have hi' := (mem_erase.mp hi).1
    have h : i ≤ n ↔ i ≤ j := by omega
    simp only [q,partialShift,h]
  have hdiv : (∏ i ∈ T, p i) ∣ ∏ i ∈ T, q j i := by
    refine prod_dvd_prod_of_dvd _ _ fun i hi => ?_
    have hi' := (mem_erase.mp hi).1
    by_cases he : n < i
    · simp only [p,q,bump,ite_eq_right hi',dropTo,ite_eq_left he.le,
        ite_eq_left (Nat.succ_le_of_lt he),partialShift,ite_eq_right (by omega : ¬i ≤ j)]
      exact dvd_refl _
    · simp only [p,bump,ite_eq_right hi',dropTo,ite_eq_right (by omega : ¬n+1 ≤ i),
        ite_eq_right (by omega : ¬n ≤ i),initial_zero,pow_zero,mul_one]
      exact one_dvd _
  have htop : p n ∣ q n n - q j n := by
    have hpow := hu.trans (sub_dvd_pow_sub_pow (U n) (A n) (k n))
    simp only [p,q,bump,ite_true,dropTo,ite_eq_left le_rfl,
      ite_eq_right (by omega : ¬n+1 ≤ n),partialShift,ite_eq_right (by omega : ¬n ≤ j),
      pow_zero,one_mul]
    rw [initial_succ,←sub_mul,mul_comm (initial L n _)]
    exact mul_dvd_mul hpow (dvd_refl _)
  change (∏ i ∈ Icc 1 N, p i) ∣
    (∏ i ∈ Icc 1 N, q n i) - ∏ i ∈ Icc 1 N, q j i
  rw [←mul_prod_erase _ p hn,←mul_prod_erase _ (q n) hn,←mul_prod_erase _ (q j) hn,hrest,←sub_mul]
  exact mul_dvd_mul htop hdiv

namespace Layers
variable (g : Layers σ F)

lemma shift_homogeneous (hs : Proper g.m g.r s) (h : ℕ → ℕ → F)
    {j : ℕ} (hj : j ≤ g.m) (i : ℕ) (hi : i ∈ Icc 1 g.N) :
    (partialShift g.A (shift g.A g.L h s) j i).IsWeightedHomogeneous g.w i := by
  unfold partialShift
  split
  next hij =>
    have hi' : i ∈ Icc 1 g.m := mem_Icc.mpr ⟨(mem_Icc.mp hi).1,hij.trans hj⟩
    exact (g.hA i hi).add ((g.hL i hi' _ (hs.1 i hi')).C_mul _)
  next => exact g.hA i hi

lemma shift_above (hs : Proper g.m g.r s) (hb : bulk g.N k s ≤ D)
    (β : σ →₀ ℕ) (h : ℕ → ℕ → F) (hz : ∀ i, g.m < i → h i (s i) = 0) :
    layered g.N (shift g.A g.L h s) g.L β k s - layered g.N g.A g.L β k s ∈
      Submodule.span F (above (g.entries D (Finsupp.weight g.w β + bulk g.N k s))
        (rating D g.N k s)) := by
  let U := shift g.A g.L h s
  let f := fun j => layered g.N (partialShift g.A U j) g.L β k s
  have hm : f g.m = layered g.N (shift g.A g.L h s) g.L β k s := by
    have he : partialShift g.A U g.m = U := by
      funext i
      unfold partialShift
      split
      · rfl
      next hi => simp [U,shift,hz i (Nat.lt_of_not_ge hi)]
    unfold f
    rw [he]
  have h₀ : f 0 = layered g.N g.A g.L β k s := by
    unfold f layered
    rw [partial_zero]
  rw [←hm,←h₀,←sum_range_sub]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hj' := mem_range.mp hj
  have hjm : j+1 ∈ Icc 1 g.m := mem_Icc.mpr ⟨Nat.succ_pos _,hj'⟩
  have hw (i) (hi : i ≤ g.m) :
      (f i).IsWeightedHomogeneous g.w (Finsupp.weight g.w β + bulk g.N k s) :=
    g.homogeneous_layered (g.shift_homogeneous hs h hi) hs.allowed β k
  refine g.above_of_dvd (hs.bump hjm) (rating_shift hb (g.layer_mem hjm))
    ((hw _ hj').sub (hw _ hj'.le)) ?_
  unfold f layered
  rw [←mul_sub]
  apply dvd_mul_of_dvd_right
  refine step_dvd g.A U g.L k s (g.layer_mem hjm) rfl ?_
  unfold U shift
  rw [add_sub_cancel_left]
  exact dvd_mul_left _ _

end Layers
end ReciprocalFloor.Jet
end

/-! ### A bounded residual factor and simultaneous invariance of the determinant -/

noncomputable section
namespace ReciprocalFloor.Jet.Layers
open MvPolynomial Finset

variable {σ F E : Type} [Field F] [Fintype σ] [Field E] [Algebra F E] [IsAlgClosed E]

lemma exists_layered (g : Layers σ F)
    (hz : ∀ x : σ → E, (∀ i ∈ Icc 1 g.N, aeval x (g.A i) = 0) → x = 0)
    (hfull : ∀ i ∈ Icc 1 g.m, initial g.L i (g.r i) ∈ g.upper i) :
    ∃ B : ℕ, ∀ (D : ℕ) {J : Type} [Fintype J] [DecidableEq J] (a : J → σ →₀ ℕ),
      Function.Injective a → (∀ j, Finsupp.weight g.w (a j) ≤ D) →
      ∃ (β : J → σ →₀ ℕ) (k s : J → ℕ → ℕ),
        (∀ j, Proper g.m g.r (s j) ∧
          Finsupp.weight g.w (β j) + (∑ i ∈ Icc 1 g.m, s j i) ≤ B ∧
          Finsupp.weight g.w (β j) + bulk g.N (k j) (s j) = Finsupp.weight g.w (a j)) ∧
        (coeffMatrix a (fun j => layered g.N g.A g.L (β j) (k j) (s j))).det ≠ 0 ∧
        ∀ h : ℕ → ℕ → F, (∀ i t, g.m < i → h i t = 0) →
          (coeffMatrix a (fun j =>
            layered g.N (shift g.A g.L h (s j)) g.L (β j) (k j) (s j))).det =
          (coeffMatrix a (fun j => layered g.N g.A g.L (β j) (k j) (s j))).det := by
  let R := fun i : {i : ℕ // 0 < i ∧ i ≤ g.N} => g.A i.val
  have hz' (x : σ → E) (h : ∀ i, aeval x (R i) = 0) : x = 0 :=
    hz x fun i hi => h ⟨i,mem_Icc.mp hi⟩
  obtain ⟨B,hB⟩ := high_in_ideal g.w R hz'
  refine ⟨B + ∑ i ∈ Icc 1 g.m, g.r i,?_⟩
  intro D J _ _ a ha hd
  obtain ⟨f,t,hbest⟩ := g.best_entry a ha hd
  have hm := hbest.mem
  change ∀ j, ∃ (β : σ →₀ ℕ) (k s : ℕ → ℕ), Allowed g.m g.r s ∧
    Finsupp.weight g.w β + bulk g.N k s = Finsupp.weight g.w (a j) ∧
    rating D g.N k s = t j ∧ f j = layered g.N g.A g.L β k s at hm
  choose β k s hs hw hr hf using hm
  rw [funext hf,←funext hr] at hbest
  have hb (j : J) : bulk g.N (k j) (s j) ≤ D :=
    (Nat.le_add_left _ _).trans ((hw j).le.trans (hd j))
  have hx (j : J) : layered g.N g.A g.L (β j) (k j) (s j) ∉
      Submodule.span F (above (g.entries D (Finsupp.weight g.w (β j) + bulk g.N (k j) (s j)))
        (rating D g.N (k j) (s j))) := by
    rw [hw j]
    exact hbest.not_above j
  have hp (j : J) := g.small_prefix (hs j) (hb j) (hx j) hfull
  refine ⟨β,k,s,fun j => ⟨hp j,?_,hw j⟩,hbest.det,fun h hzero => ?_⟩
  · exact Nat.add_le_add (g.small_base (hs j) (hx j) hB) (sum_le_sum (hs j).1)
  · apply hbest.triangular
    intro j
    have h' := g.shift_above (hp j) (hb j) (β j) h (fun i hi => hzero i _ hi)
    rw [hw j] at h'
    exact h'

end ReciprocalFloor.Jet.Layers
end

noncomputable section
namespace ReciprocalFloor.Jet

open Finset

variable {F H J E : Type} [Field F] [Field H] [Algebra F H] [Fintype J] {m : ℕ}

private def copies : ℕ → List (Finset (Fin 6))
  | 0 => []
  | e+1 => proper.toList ++ copies e

private lemma copies_length (e : ℕ) : (copies e).length = 63 * e := by
  have hp : proper.card = 63 := by
    rw [proper,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_finset,Fintype.card_fin]
    decide
  induction e with
  | zero => simp [copies]
  | succ e ih =>
    rw [copies,List.length_append,length_toList,ih,hp,Nat.mul_succ,add_comm]

private lemma copies_mem {S : Finset (Fin 6)} {e : ℕ} (h : S ∈ copies e) : S ∈ proper := by
  induction e with
  | zero => simp [copies] at h
  | succ e ih =>
    rw [copies,List.mem_append,mem_toList] at h
    exact h.elim id ih

private def subsetAt (e : ℕ → ℕ) (n t : ℕ) := (copies (e n)).getD t ∅

private lemma subsetAt_ne (e : ℕ → ℕ) (n t : ℕ) : subsetAt e n t ≠ univ := by
  unfold subsetAt List.getD
  cases h : (copies (e n))[t]? with
  | none => exact (by decide : (∅ : Finset (Fin 6)) ≠ univ)
  | some S =>
    obtain ⟨ht,he⟩ := List.getElem?_eq_some_iff.mp h
    rw [←he]
    exact mem_proper.mp (copies_mem (List.getElem_mem ht))

private lemma prod_getD {T M : Type} [CommMonoid M] (f : T → M) (d : T) (l : List T) :
    (∏ i ∈ range l.length, f (l.getD i d)) = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,prod_range_succ',List.map_cons,List.prod_cons,mul_comm]
    simp only [List.getD_cons_zero,List.getD_cons_succ,ih]

private lemma initial_subsets {σ : Type} (e : ℕ → ℕ)
    (L : ℕ → Finset (Fin 6) → MvPolynomial σ H) (n : ℕ) :
    initial (fun i t => L i (subsetAt e i t)) n (63 * e n) = (∏ S ∈ proper, L n S) ^ e n := by
  simp only [subsetAt]
  rw [initial,←copies_length,prod_getD (L n) ∅ (copies (e n))]
  induction e n with
  | zero => simp [copies]
  | succ i ih => rw [copies,List.map_append,List.prod_append,prod_map_toList,ih,pow_succ']

def higher (m : ℕ) (d : J → Derivation F H H) (x : Fin 6 → H) (n : ℕ) :
    Ideal (V m J H) :=
  Ideal.span (Set.range fun i : {i : ℕ // n < i ∧ i ≤ 6*m} => prodA m d x i.val)

variable (d : J → Derivation F H H) (x : Fin 6 → H)

lemma prodA_in_higher {k n : ℕ} (h : n < k) :
    prodA m d x k ∈ higher m d x n := by
  by_cases hk : k ≤ 6*m
  · apply Ideal.subset_span
    exact ⟨⟨k,h,hk⟩,rfl⟩
  · rw [prodA_high d x (Nat.lt_of_not_ge hk)]
    exact Ideal.zero_mem _

lemma formL_power (hx : ∀ i, x i ≠ 0) {n : ℕ} (hn : 0 < n) :
    ∃ e : ℕ, 0 < e ∧ (∏ S ∈ proper, formL m d x n S)^e ∈ higher m d x n := by
  let f : H →+* V m J H := MvPolynomial.C
  let p := fun i => truncP m d (x i)
  obtain ⟨e,he,h⟩ := top_power p (fun i => f (x i)) (fun i => truncP_zero _ _)
    (fun i => (isUnit_iff_ne_zero.mpr (hx i)).map f) (higher m d x n) hn
    (fun _ hk => prodA_in_higher d x hk)
  refine ⟨e,he,?_⟩
  change (∏ S ∈ proper, (f (partA x S) * (jetB p).coeff n -
    f (partB x S) * (jetA p).coeff n))^e ∈ higher m d x n
  simp only [map_partA, map_partB]
  exact h

lemma prodA_no_zero [Field E] [Algebra H E] [CharZero H] [DecidableEq J]
    (hx : ∀ i, x i ≠ 0) (y : J → H) (hy : ∀ j, ∃ i, x i = y j)
    (hd : ∀ i j, d i (y j) = if i = j then 1 else 0)
    (u : Index m J → E) (h : ∀ i ∈ Icc 1 (6*m), MvPolynomial.aeval u (prodA m d x i) = 0) :
    u = 0 := by
  let p := fun i => truncP m d (x i)
  let f : V m J H →+* E := (MvPolynomial.aeval u).toRingHom
  let z := fun i => algebraMap H E (x i)
  have h₀ (i : Fin 6) : ((p i).map f).coeff 0 = z i := by
    rw [Polynomial.coeff_map,truncP_zero]
    exact MvPolynomial.aeval_C _ _
  have hz (i : Fin 6) : z i ≠ 0 := (map_ne_zero (algebraMap H E)).mpr (hx i)
  have hp (k : ℕ) (hk : 0 < k) :
      (jetA fun i => (p i).map f).coeff k = 0 := by
    rw [←map_jetA_coeff]
    change MvPolynomial.aeval u (prodA m d x k) = 0
    by_cases he : k ≤ 6*m
    · exact h _ (mem_Icc.mpr ⟨hk,he⟩)
    · rw [prodA_high d x (Nat.lt_of_not_ge he),map_zero]
  funext v
  obtain ⟨a,j⟩ := v
  obtain ⟨i,hi⟩ := hy j
  have hf := all_constant _ z h₀ hz hp i (a.val+1) (Nat.succ_pos _)
  rw [Polynomial.coeff_map] at hf
  change MvPolynomial.aeval u ((truncP m d (x i)).coeff (a.val+1)) = 0 at hf
  rw [truncP_coeff,ite_eq_left (show a.val+1 ≤ m from a.isLt),hi,tc_coord d y hd,
    xvar,dite_eq_left a.isLt,MvPolynomial.aeval_X] at hf
  exact hf

def forms (m : ℕ) (d : J → Derivation F H H) (x : Fin 6 → H)
    (S : ℕ → ℕ → Finset (Fin 6)) (n t : ℕ) : V m J H :=
  formL m d x n (S n t)

lemma exists_family [CharZero H] [DecidableEq J] (m : ℕ)
    (d : J → Derivation F H H) (x : Fin 6 → H)
    (hx : ∀ i, x i ≠ 0) (y : J → H) (hy : ∀ j, ∃ i, x i = y j)
    (hd : ∀ i j, d i (y j) = if i = j then 1 else 0) :
    ∃ (S : ℕ → ℕ → Finset (Fin 6)) (B : ℕ), (∀ n t, S n t ≠ univ) ∧
    ∀ (D : ℕ) {I : Type} [Fintype I] [DecidableEq I] (a : I → Index m J →₀ ℕ),
      Function.Injective a → (∀ j, Finsupp.weight wt (a j) ≤ D) →
      ∃ (β : I → Index m J →₀ ℕ) (k s : I → ℕ → ℕ),
        (∀ j, (∀ i, m < i → s j i = 0) ∧
          Finsupp.weight wt (β j) + (∑ i ∈ Icc 1 m, s j i) ≤ B ∧
          Finsupp.weight wt (β j) + bulk (6*m) (k j) (s j) = Finsupp.weight wt (a j)) ∧
        (coeffMatrix a (fun j =>
          layered (6*m) (prodA m d x) (forms m d x S) (β j) (k j) (s j))).det ≠ 0 ∧
        ∀ h : ℕ → ℕ → H, (∀ i t, m < i → h i t = 0) →
          (coeffMatrix a (fun j =>
            layered (6*m) (shift (prodA m d x) (forms m d x S) h (s j))
              (forms m d x S) (β j) (k j) (s j))).det =
          (coeffMatrix a (fun j =>
            layered (6*m) (prodA m d x) (forms m d x S) (β j) (k j) (s j))).det := by
  have hpow : ∀ n : ℕ, ∃ e : ℕ, 0 < e ∧
      (0 < n → (∏ S ∈ proper, formL m d x n S)^e ∈ higher m d x n) := by
    intro n
    by_cases hn : 0 < n
    · obtain ⟨e,he,he'⟩ := formL_power (m := m) d x hx hn
      exact ⟨e,he,fun _ => he'⟩
    · exact ⟨1,one_pos,fun h => (hn h).elim⟩
  choose e he htop using hpow
  let S := subsetAt e
  let g : Layers (Index m J) H := {
    m := m
    N := 6*m
    w := wt
    A := prodA m d x
    L := forms m d x S
    r := fun n => 63 * e n
    hm := by omega
    hw := fun _ => Nat.succ_pos _
    hr := fun n _ => Nat.mul_pos (by decide) (he n)
    hA := fun i _ => hom_prodA d x i
    hL := fun i _ t _ => hom_formL d x i (S i t)
  }
  have hz : ∀ u : Index m J → AlgebraicClosure H,
      (∀ i ∈ Icc 1 g.N, MvPolynomial.aeval u (g.A i) = 0) → u = 0 :=
    prodA_no_zero d x hx y hy hd
  have hfull (i : ℕ) (hi : i ∈ Icc 1 g.m) : initial g.L i (g.r i) ∈ g.upper i := by
    change initial (fun n t => formL m d x n (subsetAt e n t)) i (63 * e i) ∈ higher m d x i
    rw [initial_subsets e (formL m d x)]
    exact htop i (mem_Icc.mp hi).1
  obtain ⟨B,hB⟩ := g.exists_layered hz hfull
  refine ⟨S,B,subsetAt_ne e,?_⟩
  intro D I _ _ a ha hd'
  obtain ⟨β,k,s,hs,hdet,hshift⟩ := hB D a ha hd'
  exact ⟨β,k,s,fun j => ⟨(hs j).1.2,(hs j).2⟩,hdet,hshift⟩

end ReciprocalFloor.Jet
end
