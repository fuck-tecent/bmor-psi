import Conjectures.Goldbach.PolynomialTripleCollisions.AbcWitt
import Conjectures.Goldbach.PolynomialTripleCollisions.GeoBase
import Conjectures.Goldbach.PolynomialTripleCollisions.GeoJets
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Transvection

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI math 0a7d702ba75db81ba09de7600adeefcd637588c1.
The original files are identified below. Modified for version 4.36.0 by
combining sections, updating proof steps, and using explicit expressions
and standard instances. See the distributed license for details.
-/

-- Source lean/OAI/NumberTheory/Vojta/Geometry/WittTransition/ImplicitCriterion.lean
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

abbrev PosPoly (I : Type) (m : ℕ) (R : Type) [CommRing R] :=
  MvPolynomial (I × Fin m) R

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
  {I : Type} [Fintype I] [DecidableEq I]

def Elementary (s : Set R) (M : Matrix I I R) : Prop :=
  (∃ d : I → Rˣ, M = Matrix.diagonal (fun i => (d i : R)) ∧
    ∀ i, ((d i : Rˣ) : R) ∈ s ∧ (((d i)⁻¹ : Rˣ) : R) ∈ s) ∨
  (∃ (i j : I) (a : R), i ≠ j ∧ M = Matrix.transvection i j a ∧ a ∈ s)

def SmallMatrix (S : Finset R) (b : ℝ) : Matrix I I R → Prop :=
  Elementary (cost k S b : Set R)

def AdmitsPath (S : Finset R) {m : ℕ} (p D : ℕ) (H : ℝ) (len : ℕ)
    (u : I × Fin m → PosPoly I m R) (M : Matrix I I R) : Prop :=
  ∃ path : List (Module.End R (PosPoly I m R)),
    path.length ≤ len ∧
    (∀ t ∈ path, Move k S p D H t) ∧
    ∀ f, aeval u f = C (M.det ^ D) * path.prod f

def moveCost (b : ℝ) : ℝ := b*b + 4*b

def ImplicitWittTransition : Prop :=
  ∀ {I J A : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype A]
    {p m : ℕ} [Fact p.Prime]
    {k₀ R : Type} [Field k₀] [CommRing R] [CharP R p] [Algebra k₀ R]
    (S : Finset R) (b : ℝ) (_ : 1 ≤ b)
    (F : A → MvPolynomial J (W p (m + 1) k₀)) (_ : ∀ a, (F a).totalDegree ≤ b)
    (c : J → R) (_ : ∀ j, c j ∈ cost k₀ S b)
    (x y : I → J)
    (z : J → W p (m + 1) (PosPoly I m R))
    (_ : ∀ a, eval₂Hom (W.map (C.comp (algebraMap k₀ R))) z (F a) = 0)
    (_ : ∀ j, W.base (z j) = C (c j))
    (_ : ∀ i n, (z (x i)).slot n.succ = X (i, n))
    (B : J → I → R) (_ : ∀ j i, B j i ∈ cost k₀ S b)
    (L : J → A → R) (_ : ∀ j a, L j a ∈ cost k₀ S b)
    (_ : ∀ j t, (∑ a, L j a *
        eval₂Hom ((algebraMap k₀ R).comp W.base) c (pderiv t (F a))) =
      (if t = j then (1 : R) else 0) - ∑ i, if t = x i then B j i else 0)
    (g : I → R) (_ : ∀ i, g i ∈ cost k₀ S b)
    (M : Matrix I I R) (_ : ∀ i j, M i j = g i * B (y i) j)
    (N : Matrix I I R) (_ : M*N = 1) (_ : ∀ i j, N i j ∈ cost k₀ S b)
    (ls : List (Matrix I I R)) (_ : ls.prod = M) (_ : ∀ G ∈ ls, SmallMatrix k₀ S b G)
    (D : ℕ),
    AdmitsPath k₀ S p D (moveCost b) (ls.length + 1)
      (fun (i, n) => C (g i ^ (p ^ (n.val + 1))) * (z (y i)).slot n.succ) M

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

-- Source lean/OAI/NumberTheory/Vojta/Geometry/WittDifferential.lean
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.WittDifferential
open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {R A : Type*} [CommRing R] [CommRing A] {σ : Type*}

omit [NeZero s] in
theorem witt_mem (S : Subring R) (x : W p s R) :
    x ∈ (W.map S.subtype).range ↔ ∀ j, x.slot j ∈ S := by
  constructor
  · rintro ⟨y, rfl⟩ j; exact (y.slot j).property
  · intro h
    exact ⟨.mk fun j => ⟨x.slot j, h j⟩, rfl⟩

section
variable [CharP R p]

private theorem slot_mul_starts {j : Fin s} (x y : W p s R) (hx : x.Starts j.val) :
    (x*y).slot j = W.base y ^ (p ^ j.val) * x.slot j := by
  have hy : W.Starts 1 (y - W.teich (W.base y)) := W.starts_one_iff.mpr (by simp)
  have hs := hx.mul hy
  rw [← W.slot_teich_mul,
    show x*y = W.teich (W.base y) * x + x*(y-W.teich (W.base y)) by ring,
    W.slot_add_of_starts _ _ (hs.mono (Nat.le_succ _)), hs _ (Nat.lt_succ_self _), add_zero]

private theorem symbol_aux [Fintype σ] (φ : A →+* W p s R) (j : Fin s) (hj : 0 < j.val)
    (x y : σ → W p s R) (h : ∀ i, (x i - y i).Starts j.val) (f : MvPolynomial σ A) :
    (eval₂Hom φ x f - eval₂Hom φ y f).Starts j.val ∧
      (eval₂Hom φ x f - eval₂Hom φ y f).slot j =
      ∑ i, iterateFrobenius R p j.val (W.base (eval₂Hom φ x (pderiv i f))) *
        (x i - y i).slot j := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [W.Starts.zero]
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]
    refine ⟨hf.1.add hg.1, ?_⟩
    rw [W.slot_add_of_starts _ _ hg.1, hf.2, hg.2]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X f k hf =>
    have hxy : W.base (x k) = W.base (y k) :=
      sub_eq_zero.mp (by rw [← map_sub]; exact h k 0 hj)
    rw [map_mul, map_mul, eval₂Hom_X', eval₂Hom_X',
      show eval₂Hom φ x f * x k - eval₂Hom φ y f * y k =
        (eval₂Hom φ x f - eval₂Hom φ y f) * y k + (x k-y k) * eval₂Hom φ x f by ring]
    refine ⟨(hf.1.mul_right _).add ((h k).mul_right _), ?_⟩
    rw [W.slot_add_of_starts _ _ ((h k).mul_right _), slot_mul_starts _ _ hf.1,
      slot_mul_starts _ _ (h k), hf.2, Finset.mul_sum]
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, eval₂Hom_X', add_mul, Finset.sum_add_distrib]

    congr 1
    · rw [← hxy]
      exact Finset.sum_congr rfl fun _ _ => by rw [← iterateFrobenius_def]; ring
    · rw [Finset.sum_eq_single k]
      · simp [iterateFrobenius_def]
      · intro i _ ne; simp [Ne.symm ne]
      · simp

def cut (j : Fin s) (x : W p s R) : W p s R :=
  W.mk (fun k => if k.val < j.val then x.slot k else 0)

theorem symbol_cut [Fintype σ] (φ : A →+* W p s R) (j : Fin s) (hj : 0 < j.val)
    (x : σ → W p s R) (f : MvPolynomial σ A) :
    (eval₂Hom φ (fun i => cut j (x i)) f).slot j =
    (eval₂Hom φ x f).slot j -
      ∑ i, iterateFrobenius R p j.val (W.base (eval₂Hom φ x (pderiv i f))) * (x i).slot j := by
  have hsplit (i : σ) : x i - cut j (x i) =
      W.mk (fun k => if k.val < j.val then 0 else (x i).slot k) := by
    rw [sub_eq_iff_eq_add]
    apply W.ext; intro k
    rw [W.slot_add_of_disjoint]
    · by_cases h : k < j <;> simp [cut, h]
    · intro l
      by_cases h : l < j <;> simp [cut, h]
  have hs := symbol_aux φ j hj x (fun i => cut j (x i)) (fun i => by
    rw [hsplit]
    exact fun k hk => ite_eq_left hk) f
  rw [eq_sub_iff_add_eq]
  calc
    _ = (eval₂Hom φ (fun i => cut j (x i)) f).slot j +
        (eval₂Hom φ x f - eval₂Hom φ (fun i => cut j (x i)) f).slot j := by
      simp only [hs.2, hsplit, lt_self_iff_false, ↓reduceIte]
    _ = _ := by rw [← W.slot_add_of_starts _ _ hs.1, add_sub_cancel]

end
end OAI.NumberTheory.Vojta.Geometry.WittDifferential
end
end
end

-- Source lean/OAI/NumberTheory/Vojta/Geometry/WittTransition/ElementaryMatrices.lean
section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian

variable {I K T R : Type} [Fintype I] [DecidableEq I] [Field K] [CommRing T] [CommRing R]

private lemma map_transvection (φ : T →+* R) (i j : I) (a : T) :
    φ.mapMatrix (Matrix.transvection i j a) = Matrix.transvection i j (φ a) := by
  rw [Matrix.transvection, Matrix.transvection, map_add, map_one, RingHom.mapMatrix_apply,
    Matrix.map_single]

lemma Elementary.map (φ : T →+* R) {s : Set T} (s' : Set R)
    (h : ∀ x ∈ s, φ x ∈ s') {G : Matrix I I T} (hG : Elementary s G) :
    Elementary s' (φ.mapMatrix G) := by
  rcases hG with ⟨d, rfl, hd⟩ | ⟨i, j, x, hne, rfl, hx⟩
  · exact Or.inl ⟨fun i => Units.map φ.toMonoidHom (d i), Matrix.diagonal_map (map_zero φ),
      fun i => ⟨h _ (hd i).1, h _ (hd i).2⟩⟩
  · exact Or.inr ⟨i, j, φ x, hne, map_transvection .., h _ hx⟩

theorem factor_spread (M : Matrix I I K) (h : M.det ≠ 0) :
    ∃ (S : Finset K) (l : ℕ), ∀ {T : Type} [CommRing T]
      (ι : T →+* K) (_ : Function.Injective ι) (s : Set T) (_ : ↑S ⊆ ι '' s),
      ∃ ls : List (Matrix I I T), ls.length = l ∧ ι.mapMatrix ls.prod = M ∧
        ∀ G ∈ ls, Elementary s G := by
  classical
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero _ M h
  · intro d hd
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hd
    refine ⟨Finset.univ.image d ∪ Finset.univ.image (fun i => (d i)⁻¹), 1, ?_⟩
    intro T _ ι hι s hs
    choose x hx ex using fun i => show d i ∈ ι '' s from hs (by simp)
    choose y hy ey using fun i => show (d i)⁻¹ ∈ ι '' s from hs (by simp)
    have eq i : x i * y i = 1 := hι (by
      rw [map_mul, ex, ey, map_one, mul_inv_cancel₀ (hd i (Finset.mem_univ _))])
    refine ⟨[Matrix.diagonal x], rfl, ?_, ?_⟩
    · rw [List.prod_singleton, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero ι)]
      simp only [ex]
    · simp only [List.mem_singleton, forall_eq]
      exact Or.inl ⟨fun i => Units.mkOfMulEqOne _ _ (eq i), rfl, fun i => ⟨hx i, hy i⟩⟩
  · intro t
    refine ⟨{t.c}, 1, ?_⟩
    intro T _ ι _ s hs
    obtain ⟨x, hx, e⟩ := hs (Finset.mem_singleton_self _)
    refine ⟨[Matrix.transvection t.i t.j x], rfl, ?_, ?_⟩
    · rw [List.prod_singleton, map_transvection, e]; rfl
    · simp only [List.mem_singleton, forall_eq]
      exact Or.inr ⟨_, _, _, t.hij, rfl, hx⟩
  · intro A B _ _ ihA ihB
    obtain ⟨SA, lA, ha⟩ := ihA
    obtain ⟨SB, lB, hb⟩ := ihB
    refine ⟨SA ∪ SB, lA + lB, ?_⟩
    intro T _ ι hι s hs
    rw [Finset.coe_union, Set.union_subset_iff] at hs
    obtain ⟨as, la, ea, ha⟩ := ha ι hι s hs.1
    obtain ⟨bs, lb, eb, hb⟩ := hb ι hι s hs.2
    exact ⟨as ++ bs, by rw [List.length_append, la, lb],
      by rw [List.prod_append, map_mul, ea, eb],
      fun _ h' => (List.mem_append.mp h').elim (ha _) (hb _)⟩

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end

-- Source lean/OAI/NumberTheory/Vojta/Geometry/WittTransition/Filtration.lean
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt

structure EnergyFiltration (R : Type*) [CommRing R] where
  has : ℝ → R → Prop
  zero {d} : has d 0
  weaken {d e x} : has d x → d ≤ e → has e x
  add {d x y} : has d x → has d y → has d (x + y)
  neg {d x} : has d x → has d (-x)
  one : has 0 1
  mul {d e x y} : has d x → has e y → has (d + e) (x * y)

namespace EnergyFiltration
variable {R A σ ι : Type*} [CommRing R] [CommRing A] (F : EnergyFiltration R) {d e : ℝ}

lemma sub {x y} (hx : F.has d x) (hy : F.has d y) : F.has d (x - y) :=
  sub_eq_add_neg x y ▸ F.add hx (F.neg hy)

lemma pow {x} (hx : F.has d x) (n : ℕ) : F.has (n * d) (x ^ n) := by
  induction n with
  | zero => simpa using F.one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact F.mul ih hx

lemma sum {x : ι → R} {s : Finset ι} (h : ∀ i ∈ s, F.has d (x i)) :
    F.has d (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ => F.add) F.zero h

lemma prod {x : ι → R} {d : ι → ℝ} {s : Finset ι} (h : ∀ i ∈ s, F.has (d i) (x i)) :
    F.has (∑ i ∈ s, d i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F.one
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact F.mul h.1 (ih h.2)

lemma powerProduct {x : σ → R} {w : σ → ℝ}
    (h : ∀ i, F.has (w i) (x i)) (m : σ →₀ ℕ) :
    F.has (Finsupp.weight w m) (∏ i ∈ m.support, x i ^ m i) := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact F.prod (fun i _ => by rw [nsmul_eq_mul]; exact F.pow (h i) _)

lemma eval₂_of_degree (φ : A →+* R) (hc : ∀ a, F.has 0 (φ a)) {x : σ → R}
    (hd : 0 ≤ d) (hx : ∀ i, F.has d (x i)) {f : MvPolynomial σ A} (he : f.totalDegree ≤ e) :
    F.has (e * d) (eval₂Hom φ x f) := by
  change F.has _ (eval₂ ..)
  rw [eval₂_eq]
  refine F.sum fun m hm => F.weaken (F.mul (hc _) (F.powerProduct hx m)) ?_
  simpa [Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_mul] using
    mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (le_totalDegree hm)).trans he) hd

def poly (w : σ → ℝ) : EnergyFiltration (MvPolynomial σ R) where
  has d f := ∀ m, F.has (d - Finsupp.weight w m) (AddMonoidAlgebra.coeff f m)
  zero _ := by rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; exact F.zero
  weaken h le m := F.weaken (h m) (by gcongr)
  add h g m := by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact F.add (h m) (g m)
  neg h m := by rw [coeff_neg]; exact F.neg (h m)
  one m := by
    classical
    rw [coeff_one]
    split
    · subst m; simpa using F.one
    · exact F.zero
  mul h g m := by
    classical
    rw [coeff_mul]
    refine F.sum ?_
    rintro ⟨a, b⟩ hab
    obtain rfl : a+b = m := Finset.mem_antidiagonal.mp hab
    exact F.weaken (F.mul (h a) (g b)) (by rw [map_add]; linarith)

lemma poly_C (w : σ → ℝ) {x} (h : F.has d x) : (F.poly w).has d (C x) := by
  classical
  intro m
  rw [coeff_C]
  split
  · subst m; simpa using h
  · exact F.zero

lemma poly_X (w : σ → ℝ) (i : σ) : (F.poly w).has (w i) (X i) := by
  classical
  intro m
  rw [coeff_X]
  split
  · subst m; simpa [Finsupp.weight_apply] using F.one
  · exact F.zero

section
open AddMonoidAlgebra

private lemma single_rees (x : R) :
    (∀ a, F.has a ((single d x).coeff a)) ↔ F.has d x := by
  simp only [coeff_single]
  constructor
  · intro h; simpa using h d
  · intro h a
    rw [Finsupp.single_apply]
    split
    · subst a; exact h
    · exact F.zero

private def rees : Subring (AddMonoidAlgebra R ℝ) := {
  carrier := {x | ∀ a, F.has a (x.coeff a)}
  zero_mem' := fun _ => F.zero
  one_mem' := (F.single_rees (d := 0) 1).mpr F.one, add_mem' hx hy a := F.add (hx a) (hy a)
  neg_mem' hx a := F.neg (hx a)
  mul_mem' hx hy a := by
    rw [coeff_mul_apply_left]
    unfold Finsupp.sum
    refine F.sum fun b _ => ?_
    simpa using F.mul (hx b) (hy (-b+a))
}

variable {p s : ℕ} [Fact p.Prime]

private theorem witt_rees {x : W p s R} :
    (∀ j : Fin s, F.has (d * p ^ j.val) (x.slot j)) ↔
    W.teich (single d (1 : R)) * W.map (singleZeroRingHom (M := ℝ)) x ∈
      (W.map F.rees.subtype).range := by
  rw [WittDifferential.witt_mem]
  refine forall_congr' fun j => ?_
  rw [W.slot_teich_mul, single_pow, one_pow, W.slot_map]
  change _ ↔ single _ 1 * single 0 _ ∈ _
  rw [single_mul_single, add_zero, one_mul, nsmul_eq_mul, Nat.cast_pow, mul_comm _ d]
  exact (F.single_rees _).symm

end

structure Allowance where
  val : ℕ → ℝ
  nn : 0 ≤ val 0
  mono : Monotone val
  supadd : ∀ i j, val i + val j ≤ val (i+j)

lemma Allowance.nonneg (a : Allowance) (i : ℕ) :
    0 ≤ a.val i := a.nn.trans (a.mono i.zero_le)

variable {p s : ℕ} [Fact p.Prime]

open AddMonoidAlgebra in
private theorem witt_allowance {x : W p s R} (a : Allowance) :
    (∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) (x.slot j)) ↔
    ∀ i : Fin s, W.teich (single (d + a.val i.val) (1 : R)) *
      W.map (singleZeroRingHom (M := ℝ)) (W.trunc (t := i.val + 1) i.isLt x) ∈
        (W.map F.rees.subtype).range := by
  simp only [← witt_rees, W.slot_trunc]
  constructor
  · intro h i j
    refine F.weaken (h _) ?_
    rw [Fin.val_castLE]
    have : a.val j.val ≤ a.val i.val := a.mono (Nat.le_of_lt_succ j.isLt)
    gcongr
  · intro h j; exact h j (Fin.last _)

private theorem witt_sum {a : Allowance} {x : ι → W p s R} {u : Finset ι}
    (h : ∀ b ∈ u, ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) ((x b).slot j)) :
    ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) ((∑ b ∈ u, x b).slot j) := by
  simp only [witt_allowance] at h ⊢
  intro i
  rw [map_sum, map_sum, Finset.mul_sum]
  exact sum_mem fun b hb => h b hb i

variable [CharP R p]

def witt (a : Allowance) : EnergyFiltration (W p s R) where
  has d x := ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) (x.slot j)
  zero j := by rw [W.slot_zero]; exact F.zero
  weaken h le j := F.weaken (h j) (by gcongr)
  add hx hy := by
    simp only [witt_allowance] at hx hy ⊢
    intro i; rw [map_add, map_add, mul_add]; exact add_mem (hx i) (hy i)
  neg hx := by
    simp only [witt_allowance] at hx ⊢
    intro i; rw [map_neg, map_neg, mul_neg]; exact neg_mem (hx i)
  one j := by
    rw [← map_one W.teich, W.slot_teich]
    split
    · exact F.weaken F.one (by have := a.nonneg j.val; positivity)
    · exact F.zero
  mul {d e x y} hx hy := by
    rw [← W.sum_single x, ← W.sum_single y, Finset.sum_mul]
    refine F.witt_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine F.witt_sum fun j _ k => ?_
    rw [W.single_mul_single, W.slot_single]
    split
    · rename_i hk
      refine F.weaken (F.mul (F.pow (hx i) (p ^ j.val)) (F.pow (hy j) (p ^ i.val))) ?_
      rw [hk, pow_add]
      push_cast
      linarith only [mul_nonneg (sub_nonneg.mpr (a.supadd i.val j.val))
        (show 0 ≤ (p : ℝ)^i.val * p^j.val by positivity)]
    · exact F.zero

end EnergyFiltration
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

-- Source lean/OAI/NumberTheory/Vojta/Geometry/WittTransition/JacobianPolynomial.lean
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open OAI.NumberTheory.ABC.Witt

variable {I : Type} [Fintype I] [DecidableEq I]

def ChartRep (Z : MvPolynomial I ℤ) (N : I → MvPolynomial I ℤ)
    (δ : ℝ) (D : ℕ) {m p : ℕ} [Fact p.Prime]
    (F : WP I (m + 1) (ZMod p)) : Prop :=
  ∃ f : WP (I ⊕ I) (m + 1) (ZMod p),
    (∀ i j, (Sum.inl i, j) ∈ f.vars → j = 0) ∧
    Deg (scaledWt p (Sum.elim (fun _ => 1) (fun _ => 0))) (δ * D) f ∧
    (∀ i, Deg (scaledWt p (fun j => if j = Sum.inr i then 1 else 0)) ((1 + δ) * D) f) ∧
    ∀ (R : Type) [CommRing R] [CharP R p] [Algebra (ZMod p) R]
      (x y : I → W p (m + 1) R),
      IsUnit (W.base (MvPolynomial.aeval x Z)) →
      (∀ i, MvPolynomial.aeval x (N i) = MvPolynomial.aeval x Z * y i) →
      (W.base (MvPolynomial.aeval x Z)) ^ (2 * Fintype.card I * D) *
        waeval (Sum.elim x y) f =
      (W.base (MvPolynomial.aeval x (clearedJacobian Z N))) ^ D *
        waeval x F

def HasChartPoly {A : Type} (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ)
    (δ : ℝ) (m D p : ℕ) [Fact p.Prime] : Prop :=
  ∃ F : WP I (m + 1) (ZMod p), F ≠ 0 ∧ Deg (wt p) (((Fintype.card I : ℝ) + 1) * D) F ∧
    ∀ a, ChartRep Z (N a) δ D F

def RationalCertificate : Prop :=
  ∀ (I A : Type) [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A]
    (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ),
    Z ≠ 0 → (∀ a, clearedJacobian Z (N a) ≠ 0) →
    ∀ δ : ℝ, 0 < δ → ∀ M : ℕ, ∃ m ≥ M, ∃ T₀ : ℕ, 0 < T₀ ∧
      ∀ T : ℕ, T₀ ∣ T → 0 < T →
      ∀ᶠ p : ℕ in Filter.atTop, ∀ _ : Fact p.Prime, HasChartPoly Z N δ m (T * p ^ m) p

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

-- Source lean/OAI/NumberTheory/Vojta/Geometry/WittTransition/SlotEnergy.lean
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt WittDifferential

variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {R A : Type*} [CommRing R] [CommRing A] {σ : Type*}

private def capped (j : ℕ) (M : ℝ) (hM : 0 ≤ M) (hj : 0 < j) : EnergyFiltration.Allowance where
  val i := M * ((2 * i - (if i = j then 2 else 1) : ℕ) : ℝ)
  nn := by positivity
  mono := by
    intro a b h
    apply mul_le_mul_of_nonneg_left _ hM
    apply Nat.cast_le.mpr
    split_ifs <;> omega
  supadd a b := by
    rw [← mul_add, ← Nat.cast_add]
    apply mul_le_mul_of_nonneg_left _ hM
    apply Nat.cast_le.mpr
    split_ifs <;> omega

def shiftRate (j : ℕ) : ℝ := ((2 * j - 1 : ℕ) : ℝ)

theorem slot_residual [Fintype σ] [CharP R p] (H : EnergyFiltration R)
    (φ : A →+* W p s R) (hc : ∀ a i, H.has 0 ((φ a).slot i))
    (f : MvPolynomial σ A) (D : ℝ) (hd : f.totalDegree ≤ D)
    (j : Fin s) (hj : 0 < j.val) (M b : ℝ) (hM : 0 ≤ M) (hb : 0 ≤ b)
    (x : σ → W p s R)
    (hx : ∀ i k, k < j → H.has ((b + M * shiftRate k.val) * p ^ k.val) ((x i).slot k)) :
    H.has ((D*b + M * (shiftRate j.val - 1)) * p ^ j.val)
      ((eval₂Hom φ x f).slot j -
        ∑ i, iterateFrobenius R p j.val (W.base (eval₂Hom φ x (pderiv i f))) * (x i).slot j) := by
  rw [← symbol_cut φ j hj x f]
  let a := capped j.val M hM hj
  have hx' (i) : (H.witt a).has b (cut j (x i)) := by
    intro k
    change H.has ((b + M * ((2 * k.val - (if k.val = j.val then 2 else 1) : ℕ) : ℝ)) * _)
      (if _ then _ else _)
    split
    next he =>
      rw [ite_eq_right (by omega)]; exact H.zero
    next =>
      split
      next hkj => exact hx i k hkj
      · exact H.zero
  have hc' (c) : (H.witt a).has 0 (φ c) := by
    intro i; exact H.weaken (hc _ _) (by have := a.nonneg i.val; positivity)
  have hr : shiftRate j.val - 1 = ((2*j.val - 2 : ℕ) : ℝ) := by
    unfold shiftRate
    exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (show 2*j.val-1 = 2*j.val-2+1 by omega))
  rw [hr, show M * ((2*j.val - 2 : ℕ) : ℝ) = a.val j.val by simp [a, capped]]
  exact (H.witt a).eval₂_of_degree φ hc' hb hx' hd j

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

-- Source lean/OAI/NumberTheory/Vojta/Geometry/WittTransition/UnipotentSubstitution.lean
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
    (S : Finset R) {σ I : Type} {p m : ℕ}

def costFil : EnergyFiltration R where
  has d x := x ∈ cost k S d
  zero := Submodule.zero_mem _
  weaken h le := cost_mono le h
  add := Submodule.add_mem _
  neg := Submodule.neg_mem _
  one := one_mem_cost le_rfl
  mul := mul_mem_cost

lemma exps_induction {P : (σ →₀ ℕ) → Prop} (e : σ →₀ ℕ)
    (zero : P 0) (step : ∀ e i, P e → P (e + Finsupp.single i 1)) : P e := by
  refine Finsupp.induction₂ e zero ?_
  intro i n e _ hn ih
  clear hn
  induction n with
  | zero => simpa using ih
  | succ n ih' =>
    rw [Finsupp.single_add, ← add_assoc]
    exact step _ _ ih'

lemma monomial_succ (e : σ →₀ ℕ) (i : σ) :
    monomial (e + Finsupp.single i 1) (1 : R) = monomial e 1 * X i := by
  rw [X, monomial_mul_monomial, mul_one]

section
variable (w : σ → ℝ) (u : σ → MvPolynomial σ R)

lemma subst_monomial_cost (hu : ∀ i, (EnergyFiltration.poly (costFil k S) w).has (w i) (u i)) (e : σ →₀ ℕ) :
    (EnergyFiltration.poly (costFil k S) w).has (Finsupp.weight w e) (aeval (R := R) u (monomial e 1)) := by
  induction e using exps_induction with
  | zero => simpa using (EnergyFiltration.poly (costFil k S) w).one
  | step e i ih =>
    rw [monomial_succ, map_mul, aeval_X, map_add]
    exact (EnergyFiltration.poly (costFil k S) w).mul ih (by simpa [Finsupp.weight_apply] using hu i)

private lemma subst_diff (hu : ∀ i, (EnergyFiltration.poly (costFil k S) w).has (w i - 1) (u i - X i)) (e : σ →₀ ℕ) :
    (EnergyFiltration.poly (costFil k S) w).has (Finsupp.weight w e - 1) (aeval (R := R) u (monomial e 1) - monomial e 1) := by
  have hu' (i) : (EnergyFiltration.poly (costFil k S) w).has (w i) (u i) := by
    rw [← sub_add_cancel (u i) (X i)]
    exact (EnergyFiltration.poly (costFil k S) w).add ((EnergyFiltration.poly (costFil k S) w).weaken (hu i) (by linarith)) ((costFil k S).poly_X _ _)
  induction e using exps_induction with
  | zero =>
    rw [monomial_zero', C_1, map_one, sub_self]
    exact (EnergyFiltration.poly (costFil k S) w).zero
  | step e i ih =>
    rw [monomial_succ, map_mul, aeval_X, map_add]
    have h := subst_monomial_cost k S w u hu' e
    rw [show Finsupp.weight w (Finsupp.single i 1) = w i by simp [Finsupp.weight_apply],
      ← sub_add_sub_cancel _ (aeval (R := R) u (monomial e 1) * (X i : MvPolynomial _ R)),
      ← mul_sub, ← sub_mul]
    exact (EnergyFiltration.poly (costFil k S) w).add ((EnergyFiltration.poly (costFil k S) w).weaken ((EnergyFiltration.poly (costFil k S) w).mul h (hu i)) (by linarith))
      ((EnergyFiltration.poly (costFil k S) w).weaken ((EnergyFiltration.poly (costFil k S) w).mul ih ((costFil k S).poly_X _ _)) (by linarith))

lemma subst_injective (hu : ∀ i, (EnergyFiltration.poly (costFil k S) w).has (w i - 1) (u i - X i)) :
    Function.Injective (aeval (R := R) u) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  by_contra hn
  classical
  obtain ⟨m, hm, hmax⟩ := f.support.exists_max_image (Finsupp.weight w)
    (Finset.nonempty_iff_ne_empty.mpr (by simpa))
  have h : AddMonoidAlgebra.coeff (aeval u f - f) m = 0 := by
    rw [f.as_sum, map_sum, ← Finset.sum_sub_distrib, coeff_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    have hb := subst_diff k S w u hu e m
    change _ ∈ cost k S _ at hb
    rw [cost_eq_bot, Submodule.mem_bot] at hb
    swap
    · linarith [hmax e he]
    rw [show monomial e (AddMonoidAlgebra.coeff f e) = AddMonoidAlgebra.coeff f e • monomial e (1 : R) by
        rw [← map_smul, smul_eq_mul, mul_one],
      map_smul, ← smul_sub, coeff_smul, hb, smul_zero]
  rw [hf, zero_sub, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_eq_zero] at h
  exact mem_support_iff.mp hm h

end

def price (p : ℕ) (H : ℝ) (s : I × Fin m) : ℝ :=
  H * ((2 * (s.2.val : ℝ) + 1) * (p : ℝ) ^ (s.2.val + 1))

lemma price_weight (p : ℕ) (H : ℝ) (e : Exps I m) :
    Finsupp.weight (price p H) e = H * shiftEn p e := by
  simp only [shiftEn, Finsupp.weight_apply, Finsupp.sum, price, nsmul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma dev_nn [Fintype I] (p : ℕ) (D : ℝ) (e : Exps I m) :
    0 ≤ dev p D e := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma move_nonlinear [Fintype I] (D H : ℝ) (hH : 0 < H)
    (u : I × Fin m → PosPoly I m R)
    (hu : ∀ i, ((costFil k S).poly (price p H)).has (price p H i - 1) (u i - X i)) :
    Move k S p D H (aeval u).toLinearMap := by
  have hc (e f : Exps I m) : AddMonoidAlgebra.coeff (aeval u (monomial e (1 : R))) f ∈
      cost k S (H * (shiftEn p e - shiftEn p f)) := by
    let F := (costFil k S).poly (price (I := I) (m := m) p H)
    have hx (i) : F.has (price p H i) (u i) := by
      rw [← sub_add_cancel (u i) (X i)]
      exact F.add (F.weaken (hu i) (by linarith)) ((costFil k S).poly_X _ _)

    have hb := subst_monomial_cost k S _ u hx e f
    rw [price_weight, price_weight, ← mul_sub] at hb
    exact hb
  refine ⟨subst_injective k S _ u hu, ?_, ?_⟩
  · intro e f hf
    by_contra! he
    have := hc e f
    rw [cost_eq_bot (mul_neg_of_pos_of_neg hH (by linarith)), Submodule.mem_bot] at this
    exact mem_support_iff.mp hf this
  · intro e f
    refine cost_mono ?_ (hc e f)
    gcongr; linarith [dev_nn p D e, dev_nn p D f]

variable (p) [Fact p.Prime] [CharP R p] [Fintype I]

def mix (M : Matrix I I R) (u : I × Fin m → PosPoly I m R)
    (s : I × Fin m) : PosPoly I m R :=
  ∑ j, C (iterateFrobenius R p (s.2.val + 1) (M s.1 j)) * u (j, s.2)

lemma mix_mul (M N : Matrix I I R) (u : I × Fin m → PosPoly I m R) :
    mix p (M * N) u = mix p M (mix p N u) := by
  funext s
  simp only [mix, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private lemma mix_aeval (M : Matrix I I R) (u : I × Fin m → PosPoly I m R)
    (f : PosPoly I m R) :
    aeval (mix p M u) f = aeval u (aeval (mix p M X) f) := by
  suffices aeval (R := R) (mix p M u) = (aeval u).comp (aeval (mix p M X)) by rw [this]; rfl
  ext s
  simp [mix]

open OAI.NumberTheory.ABC.Witt in
private lemma mix_energy (M : Matrix I I R) (e f : Exps I m)
    (hf : f ∈ (aeval (mix p M X) (monomial e (1 : R))).support) :
    shiftEn p f ≤ shiftEn p e := by
  unfold shiftEn
  refine Deg.aeval (Deg.monomial le_rfl) ?_ _ hf
  intro s
  refine Deg.sum fun j _ => ?_
  simpa only [zero_add] using (Deg.mul (Deg.C le_rfl) (Deg.X le_rfl))

variable [DecidableEq I]

lemma mix_one (u : I × Fin m → PosPoly I m R) : mix p 1 u = u := by
  funext s; simp [mix, Matrix.one_apply]

private lemma mix_injective (M : Matrix I I R) (hd : IsUnit M.det) :
    Function.Injective (aeval (R := R) (mix (m := m) p M X)) := by
  suffices Function.LeftInverse (aeval (mix p M⁻¹ X)) (aeval (R := R) (mix (m := m) p M X))
    from this.injective
  intro f
  rw [← mix_aeval, ← mix_mul, Matrix.mul_nonsing_inv _ hd, mix_one]
  simp

private lemma move_shear (D H : ℝ) (hH : 0 ≤ H)
    (i j : I) (hij : i ≠ j) (x : R) (hx : x ∈ cost k S H) :
    Move k S p D H
      (aeval (mix (m := m) p (Matrix.transvection i j x) X)).toLinearMap := by
  let M := Matrix.transvection i j x
  refine ⟨mix_injective p M (by rw [Matrix.det_transvection_of_ne _ _ hij]; exact isUnit_one),
    mix_energy p M, ?_⟩
  intro e f
  change AddMonoidAlgebra.coeff (aeval (mix p M X) (monomial e (1 : R))) f ∈ _
  by_cases hn : f ∈ (aeval (mix p M X) (monomial e (1 : R))).support
  swap
  · rw [mem_support_iff, not_not] at hn
    rw [hn]; exact Submodule.zero_mem _

  let w (s : I × Fin m) := H * (if s.1 = i then (p : ℝ) ^ (s.2.val + 1) else 0)
  have ww (g) : Finsupp.weight w g = H * rowWt p i g := by
    simp only [rowWt, w, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
  let F := (costFil k S).poly w
  have hu (s) : F.has (w s) (mix p M X s) := by
    have hrep : mix p M X s =
        (X s : PosPoly I m R) +
        ∑ a, C (iterateFrobenius R p (s.2.val + 1)
          ((Matrix.single i j x : Matrix I I R) s.1 a)) * X (a, s.2) := by
      simp [mix, M, Matrix.transvection, Matrix.one_apply, add_mul, Finset.sum_add_distrib]

    rw [hrep]
    refine F.add ((costFil k S).poly_X _ _) (F.sum fun a _ => ?_)
    rw [Matrix.single, Matrix.of_apply]
    split
    next he =>
      rw [iterateFrobenius_def]
      exact F.weaken
        (F.mul ((costFil k S).poly_C _ (pow_mem_cost hx _)) ((costFil k S).poly_X _ _))
        (by simp [w, ←he.1, ←he.2, Ne.symm hij, mul_comm])
    · rw [map_zero, map_zero, zero_mul]; exact F.zero
  have h := subst_monomial_cost k S w _ hu e f
  rw [ww, ww, ← mul_sub] at h
  have hd (g) : |rowWt p i g - D| ≤ dev p D (m := m) g :=
    Finset.single_le_sum (f := fun j => |rowWt p j g - D|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  refine cost_mono ?_ h
  exact mul_le_mul_of_nonneg_left (by
    linarith only [(abs_le.mp (hd e)).2, (abs_le.mp (hd f)).1, mix_energy p M e f hn]) hH

private def zrow (i : I) : Exps I m →+ ℤ :=
  Finsupp.weight fun s => if s.1 = i then (p : ℤ) ^ (s.2.val + 1) else 0

omit [Fact p.Prime] [Fintype I] in
private lemma zrow_cast (i : I) (e : Exps I m) :
    (zrow p i e : ℝ) = rowWt p i e := by
  simp [zrow, rowWt, Finsupp.weight_apply, Finsupp.sum]

variable (d : I → Rˣ)

private lemma diag_monomial (e : Exps I m) :
    aeval (mix p (Matrix.diagonal (fun i => (d i : R))) X)
      (monomial e (1 : R)) = monomial e (((∏ i, d i ^ zrow p i e) : Rˣ) : R) := by
  induction e using exps_induction with
  | zero => simp
  | step e s ih =>
    have h : mix p (Matrix.diagonal (fun i => (d i : R))) X s =
        monomial (Finsupp.single s 1)
          (((∏ i, d i ^ zrow p i (Finsupp.single s 1)) : Rˣ) : R) := by
      suffices C (iterateFrobenius R p (s.2.val + 1) (d s.1)) * X s =
          monomial (Finsupp.single s 1) ((d s.1 ^ ((p : ℤ) ^ (s.2.val + 1)) : Rˣ) : R) by
        simpa [mix, Matrix.diagonal_apply, zrow, Finsupp.weight_apply, apply_ite]
      rw [iterateFrobenius_def, ← Int.natCast_pow, zpow_natCast, Units.val_pow_eq_pow_val]
      rw [X, C_mul_monomial, mul_one]
    rw [monomial_succ, map_mul, ih, aeval_X, h, monomial_mul_monomial]
    rw [← Units.val_mul, ← Finset.prod_mul_distrib]
    simp only [map_add, zpow_add]

private lemma path_diag (D : ℕ) (H : ℝ) (hH : 0 ≤ H)
    (hd : ∀ i, (d i : R) ∈ cost k S H ∧ ((d i)⁻¹ : Rˣ).val ∈ cost k S H) :
    AdmitsPath k S p D H 1
      (mix (m := m) p (Matrix.diagonal (fun i => (d i : R))) X)
      (Matrix.diagonal (fun i => (d i : R))) := by
  let M := Matrix.diagonal (fun i => (d i : R))
  let u := ∏ i, d i
  have he : M.det = (u : R) := by simp [M, u, Units.coe_prod]
  let v : R := ((u ^ D)⁻¹ : Rˣ).val
  let t : Module.End R (PosPoly I m R) := v • (aeval (mix p M X)).toLinearMap
  have htrep (f : PosPoly I m R) : aeval (mix p M X) f = C (M.det ^ D) * t f := by
    rw [he, ← smul_eq_C_mul]
    dsimp [t]
    rw [smul_smul, show (u : R) ^ D * v = 1 from Units.mul_inv (u ^ D), one_smul]
  refine ⟨[t], le_rfl, ?_, by simpa only [List.prod_singleton] using htrep⟩
  simp only [List.mem_singleton, forall_eq]
  have htmon (e : Exps I m) :
      t (monomial e 1) = monomial e (((∏ i, d i ^ (zrow p i e - D)) : Rˣ) : R) := by
    change v • aeval (mix p M X) (monomial e (1 : R)) = _
    rw [diag_monomial, ← map_smul, smul_eq_mul, mul_comm]
    simp only [v, u, zpow_sub, zpow_natCast, Finset.prod_mul_distrib, ← Finset.prod_pow,
      Finset.prod_inv_distrib, Units.val_mul]

  classical
  constructor
  · intro f g h
    exact mix_injective p M (by rw [he]; exact u.isUnit)
      (by rw [htrep f, h, ← htrep g])
  · intro e f hf
    rw [mem_support_iff, htmon, coeff_monomial] at hf
    split at hf
    · subst f; exact le_rfl
    · exact (hf rfl).elim
  · intro e f
    rw [htmon, coeff_monomial]
    split
    swap
    · exact Submodule.zero_mem _
    subst f
    have hz (i) (z : ℤ) :
        ((d i ^ z : Rˣ) : R) ∈ cost k S (H * |(z : ℝ)|) := by
      rw [mul_comm]
      cases z with
      | ofNat n => simpa using pow_mem_cost (hd i).1 n
      | negSucc n =>
        rw [show (Int.negSucc n : ℝ) = -((n+1 : ℕ) : ℝ) by simp, abs_neg,
          abs_of_nonneg (Nat.cast_nonneg _)]
        simpa [zpow_negSucc, ← inv_pow] using pow_mem_cost (hd i).2 (n+1)
    refine cost_mono (show H * dev p D e ≤ _ from ?_) ?_
    · rw [sub_self, add_zero]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (dev_nn p D e)) hH
    · rw [dev, Finset.mul_sum, Units.coe_prod]
      exact prod_mem_cost fun i _ => by
        simpa only [Int.cast_sub, Int.cast_natCast, zrow_cast]
          using hz i (zrow p i e - D)

private lemma path_comp (D : ℕ) (H : ℝ) (n l : ℕ) (M N : Matrix I I R)
    (u : I × Fin m → PosPoly I m R)
    (hM : AdmitsPath k S p D H n (mix (m := m) p M X) M)
    (hN : AdmitsPath k S p D H l u N) :
    AdmitsPath k S p D H (n+l) (mix p M u) (M*N) := by
  obtain ⟨q, hq, mq, eq⟩ := hM
  obtain ⟨r, hr, mr, er⟩ := hN
  refine ⟨r ++ q, by rw [List.length_append]; omega, ?_, ?_⟩
  · intro t ht; exact (List.mem_append.mp ht).elim (mr _) (mq _)
  · intro f
    rw [mix_aeval, eq, map_mul, aeval_C, er, Matrix.det_mul, mul_pow, map_mul,
      List.prod_append, Module.End.mul_apply, mul_assoc]
    rfl

lemma path_of_unitriangular (D : ℕ) (b H : ℝ) (hH : 0 < H) (hb : b ≤ H)
    (u : I × Fin m → PosPoly I m R)
    (hu : ∀ i, ((costFil k S).poly (price p H)).has (price p H i - 1) (u i - X i))
    (ls : List (Matrix I I R)) (hl : ∀ G ∈ ls, SmallMatrix k S b G) :
    AdmitsPath k S p D H (ls.length+1) (mix p ls.prod u) ls.prod := by
  induction ls with
  | nil =>
    rw [List.prod_nil, mix_one]
    refine ⟨[(aeval u).toLinearMap], le_rfl, ?_, ?_⟩
    · simpa using move_nonlinear k S D H hH u hu
    · simp
  | cons G ls ih =>
    simp only [List.prod_cons, List.length_cons, mix_mul]
    rw [show ls.length + 1 + 1 = 1 + (ls.length + 1) by omega]
    simp only [List.forall_mem_cons] at hl
    refine path_comp k S p D H _ _ _ _ _ ?_ (ih hl.2)
    rcases hl.1 with ⟨d, rfl, hd⟩ | ⟨i, j, x, hij, rfl, hx⟩
    · exact path_diag k S p d D H hH.le fun i =>
        ⟨cost_mono hb (hd i).1, cost_mono hb (hd i).2⟩
    · refine ⟨[(aeval (mix p (Matrix.transvection i j x) X)).toLinearMap], le_rfl, ?_, ?_⟩
      · simpa using move_shear k S p D H hH.le i j hij x (cost_mono hb hx)
      · simp [Matrix.det_transvection_of_ne _ _ hij]

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

-- Source lean/OAI/NumberTheory/Vojta/Geometry/WittTransition/ChartModels.lean
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count MvPolynomial

variable {I : Type} [Fintype I] [DecidableEq I]

section chart
variable (Z : MvPolynomial I ℤ) (N : I → MvPolynomial I ℤ)

def jac {R : Type} [CommRing R] (f : MvPolynomial I ℤ →+* R) (q : R) :
    Matrix I I R :=
  Matrix.of fun i j => (q ^ 2) * f (Z * pderiv j (N i) - N i * pderiv j Z)

lemma det_jac {R : Type} [CommRing R] (f : MvPolynomial I ℤ →+* R) (q : R) :
    (jac Z N f q).det = q ^ (2 * Fintype.card I) * f (clearedJacobian Z N) := by
  rw [clearedJacobian, f.map_det, pow_mul, ← Matrix.det_smul]
  congr 1

omit [Fintype I] [DecidableEq I] in
private lemma map_jac {T R : Type} [CommRing T] [CommRing R]
    (f : MvPolynomial I ℤ →+* T) (q : T) (φ : T →+* R) :
    (jac Z N f q).map φ = jac Z N (φ.comp f) (φ q) := by
  ext
  simp [jac]

def GoodChart
    (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
    (f : MvPolynomial I ℤ →+* R) (G : Finset R) (b : ℝ) (l : ℕ) : Prop :=
  ∃ q : R, f Z * q = 1 ∧ q ∈ cost k G b ∧
    (∀ i, f (X i) ∈ cost k G b) ∧
    (∀ i, f (N i) * q ∈ cost k G b) ∧
    (∀ i j, jac Z N f q i j ∈ cost k G b) ∧
    (∃ B, jac Z N f q * B = 1 ∧ ∀ i j, B i j ∈ cost k G b) ∧
    ∃ ls : List (Matrix I I R), ls.length = l ∧ ls.prod = jac Z N f q ∧
      ∀ A ∈ ls, SmallMatrix k G b A

private lemma goodChart_spread {K : Type} [Field K] (u : MvPolynomial I ℤ →+* K)
    (hZ : u Z ≠ 0) (hJ : u (clearedJacobian Z N) ≠ 0) :
    ∃ (S : Finset K) (l : ℕ),
    ∀ {T k R : Type} [CommRing T] [Field k] [CommRing R] [Algebra k R]
      (ι : T →+* K) (_ : Function.Injective ι) (t : MvPolynomial I ℤ →+* T)
      (_ : ι.comp t = u) (φ : T →+* R) (G : Finset R) (b : ℝ)
      (_ : ∀ a ∈ S, ∃ r, ι r = a ∧ φ r ∈ cost k G b),
      GoodChart Z N k (φ.comp t) G b l := by
  classical
  let q := (u Z)⁻¹
  let M := jac Z N u q
  have hd : M.det ≠ 0 := by
    rw [det_jac]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hZ)) hJ
  obtain ⟨S, l, h⟩ := factor_spread M hd
  let entry (A : Matrix I I K) := Finset.univ.image fun i : I × I => A i.1 i.2
  have ment (A : Matrix I I K) i j : A i j ∈ entry A :=
    Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  let S' := insert q (S ∪ entry M ∪ entry M⁻¹ ∪
    Finset.univ.image (fun i => u (X i)) ∪ Finset.univ.image (fun i => u (N i) * q))
  refine ⟨S', l, ?_⟩
  intro T k R _ _ _ _ ι hι t ht φ G b lifts
  obtain ⟨r, hr, hr'⟩ := lifts q (by simp [S'])
  have mem (a : T) (ha : ι a ∈ S') : φ a ∈ cost k G b := by
    obtain ⟨a', h', h''⟩ := lifts _ ha
    rwa [← hι h']
  have htu (P) : ι (t P) = u P := DFunLike.congr_fun ht P
  have hM : (jac Z N t r).map ι = M := by rw [map_jac, ht, hr]
  refine ⟨φ r, ?_, hr', ?_, ?_, ?_⟩
  · have : t Z * r = 1 := hι (by rw [map_mul, htu, hr, mul_inv_cancel₀ hZ, map_one])
    rw [RingHom.comp_apply, ← map_mul, this, map_one]
  · exact fun i => mem _ (by rw [htu]; simp [S'])
  · intro i
    rw [RingHom.comp_apply, ← map_mul]
    apply mem
    rw [map_mul, htu, hr]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  rw [← map_jac]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    apply mem
    change (jac Z N t r).map ι i j ∈ S'
    rw [hM]
    simp [S', ment]
  · choose c hc hc' using fun i j => lifts (M⁻¹ i j) (by simp [S', ment])
    have hic : (Matrix.of c).map ι = M⁻¹ := Matrix.ext hc
    have : jac Z N t r * Matrix.of c = 1 :=
      Matrix.map_injective hι (by
        beta_reduce
        rw [Matrix.map_mul, hM, hic, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)]
        simp)
    exact ⟨(Matrix.of c).map φ, by rw [← Matrix.map_mul, this]; simp, hc'⟩
  · let s := {x | φ x ∈ cost k G b}
    have inc : ↑S ⊆ ι '' s := by
      intro a ha
      change a ∈ S at ha
      obtain ⟨x, hxa, hxc⟩ := lifts a (by simp [S', ha])
      exact ⟨x, hxc, hxa⟩
    obtain ⟨as, la, ea, ha⟩ := h ι hι s inc
    rw [Matrix.map_injective hι (hM.trans ea.symm)]
    refine ⟨as.map φ.mapMatrix, by rw [List.length_map, la], (map_list_prod _ _).symm, ?_⟩
    intro A hA
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
    exact (ha B hB).map φ _ (fun _ => id)

end chart

section clearing
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

def Clears (u : MvPolynomial I k →ₐ[k] R)
    (G : Finset R) (d : ℕ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ q : R, q ≠ 0 ∧ ∀ a ∈ cost k G t,
    ∃ P, u P = q * a ∧ (P.totalDegree : ℝ) ≤ d * t

omit [Fintype I] [DecidableEq I] in
open scoped Pointwise in
private lemma clears_of_gens [NoZeroDivisors R] (u : MvPolynomial I k →ₐ[k] R)
    (G : Finset R) (d : ℕ) (q : R) (hq : q ≠ 0)
    (h : ∀ a ∈ insert 1 (G : Set R), ∃ P, u P = q * a ∧ P.totalDegree ≤ d) :
    Clears u G d := by
  have prod (n : ℕ) (a) (ha : a ∈ (insert 1 (G : Set R)) ^ n) :
      ∃ P, u P = q ^ n * a ∧ P.totalDegree ≤ d * n := by
    induction n generalizing a with
    | zero =>
      rw [pow_zero, Set.mem_one] at ha
      exact ⟨1, by simp [ha], by simp⟩
    | succ n ih =>
      rw [pow_succ] at ha
      obtain ⟨x, hx, y, hy, rfl⟩ := ha
      obtain ⟨P, hu, hd⟩ := ih x hx
      obtain ⟨P', hu', hd'⟩ := h y hy
      refine ⟨P * P', ?_, ?_⟩
      · rw [map_mul, hu, hu', mul_mul_mul_comm, pow_succ]
      · rw [Nat.mul_succ]
        exact (totalDegree_mul _ _).trans (Nat.add_le_add hd hd')
  intro t ht
  refine ⟨q ^ ⌊t⌋₊, pow_ne_zero _ hq, ?_⟩
  have le : cost k G t ≤
      ((restrictTotalDegree I k (d * ⌊t⌋₊)).map u.toLinearMap).comap
        (LinearMap.mulLeft k (q ^ ⌊t⌋₊)) := by
    rw [cost_eq_pow ht, Submodule.span_pow, Submodule.span_le]
    rintro a ha
    obtain ⟨P, hu, hd⟩ := prod _ a ha
    exact ⟨P, (mem_restrictTotalDegree ..).mpr hd, hu⟩
  intro a ha
  obtain ⟨P, hd, hu⟩ := le ha
  replace hd := (mem_restrictTotalDegree I (d * ⌊t⌋₊) P).mp hd
  exact ⟨P, hu, (Nat.cast_le.mpr hd).trans
    (by rw [Nat.cast_mul]; gcongr; exact Nat.floor_le ht)⟩

end clearing

open Filter

omit [Fintype I] [DecidableEq I] in
private lemma survives (P : MvPolynomial I ℤ) (h : P ≠ 0) :
    ∀ᶠ p : ℕ in atTop, map (Int.castRingHom (ZMod p)) P ≠ 0 := by
  have : ∃ e, AddMonoidAlgebra.coeff P e ≠ 0 := by
    by_contra! hn
    exact h (MvPolynomial.ext _ _ (by simp [hn]))
  obtain ⟨e, he⟩ := this
  filter_upwards [eventually_gt_atTop (AddMonoidAlgebra.coeff P e).natAbs] with p hp heq
  replace heq := congrArg (fun P => AddMonoidAlgebra.coeff P e) heq
  rw [coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Int.coe_castRingHom,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at heq
  exact hp.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero heq he)

def integral {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (u : MvPolynomial I k →ₐ[k] R) : MvPolynomial I ℤ →+* R :=
  u.toRingHom.comp (map (Int.castRingHom k))

lemma map_totalDegree_le {σ R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (P : MvPolynomial σ R) : (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset f P)

private def Model {K : Type} [Field K] (v : MvPolynomial I ℤ →+* K) (S : Finset K)
    {k R : Type} [Field k] [Field R] [Algebra k R] (u : MvPolynomial I k →ₐ[k] R) (G : Finset R)
    : Prop :=
  ∃ (T : Type) (_ : CommRing T) (t : MvPolynomial I ℤ →+* T)
    (ι : T →+* K) (φ : T →+* R),
    Function.Injective ι ∧ ι.comp t = v ∧ φ.comp t = integral u ∧
    ∀ a ∈ S, ∃ r, ι r = a ∧ φ r ∈ G

open scoped nonZeroDivisors
omit [Fintype I] [DecidableEq I] in
private lemma models (K : Type) [Field K] [Algebra (MvPolynomial I ℤ) K]
    [IsFractionRing (MvPolynomial I ℤ) K] (S : Finset K) :
    ∃ d : ℕ, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (R : Type) [Field R] [Algebra (ZMod p) R]
      (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R) (_ : Function.Injective u),
      ∃ G : Finset R, G.card ≤ S.card ∧ Clears u G d ∧ Model (algebraMap _ K) S u G := by
  classical
  obtain ⟨⟨P, hP⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (MvPolynomial I ℤ)⁰ (fun a : S => (a : K))
  let v := algebraMap (MvPolynomial I ℤ) K
  simp only [Algebra.smul_def] at h
  choose Q hQ using show ∀ a : S, ∃ Q, v Q = v P * a from h
  refine ⟨max P.totalDegree (Finset.univ.sup fun a => (Q a).totalDegree), ?_⟩
  have hp0 := nonZeroDivisors.ne_zero hP
  filter_upwards [survives P hp0] with p hp
  intro _ R _ _ u hu
  let f := integral u
  have hfp : f P ≠ 0 := (map_ne_zero_iff _ hu).mpr hp
  let g (a : S) := f (Q a) / f P
  refine ⟨Finset.univ.image g, Finset.card_image_le.trans (by simp), ?_, ?_⟩
  · apply clears_of_gens _ _ _ _ hfp
    rintro _ (rfl | ha)
    · exact ⟨_, (mul_one _).symm, (map_totalDegree_le _ _).trans (le_max_left ..)⟩
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨_, (mul_div_cancel₀ _ hfp).symm,
      (map_totalDegree_le _ _).trans
        ((Finset.le_sup (f := fun a => (Q a).totalDegree) (Finset.mem_univ a)).trans
          (le_max_right ..))⟩
  have hv : Function.Injective v := IsFractionRing.injective ..
  have hvp := (map_ne_zero_iff v hv).mpr hp0
  let T := Localization.Away P
  let t := algebraMap (MvPolynomial I ℤ) T
  let ι : T →+* K := IsLocalization.Away.lift P (isUnit_iff_ne_zero.mpr hvp)
  let φ : T →+* R := IsLocalization.Away.lift P (isUnit_iff_ne_zero.mpr hfp)
  have hi A : ι (t A) = v A := IsLocalization.Away.lift_eq ..
  have hf A : φ (t A) = f A := IsLocalization.Away.lift_eq ..
  refine ⟨T, inferInstance, t, ι, φ, ?_, DFunLike.ext _ _ hi, DFunLike.ext _ _ hf, ?_⟩
  · apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers P)
    intro A hA
    change ι (t A) = 0 at hA
    rw [hi, ← map_zero v] at hA
    rw [hv hA, map_zero]
  intro a ha
  let r := IsLocalization.Away.invSelf P * t (Q ⟨a, ha⟩)
  have hr : t P * r = t (Q ⟨a, ha⟩) := by
    dsimp only [r, t]
    rw [← mul_assoc, IsLocalization.Away.mul_invSelf, one_mul]
  refine ⟨r, mul_left_cancel₀ hvp ?_, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, ?_⟩⟩
  · conv_lhs => rw [← hi P, ← map_mul, hr, hi]
    exact hQ ⟨a, ha⟩
  · dsimp only [g]
    rw [div_eq_iff hfp, mul_comm]
    rw [← hf, ← hf P, ← map_mul, hr]

lemma goodCharts {A : Type} [Fintype A]
    (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ)
    (hZ : Z ≠ 0) (hJ : ∀ a, clearedJacobian Z (N a) ≠ 0) (b : ℝ) (hb : 1 ≤ b) :
    ∃ (d C : ℕ) (l : A → ℕ),
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (R : Type) [Field R] [Algebra (ZMod p) R]
        (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R) (_ : Function.Injective u),
        ∃ G : Finset R, G.card ≤ C ∧ Clears u G d ∧
          ∀ a, GoodChart Z (N a) (ZMod p) (integral u) G b (l a) := by
  classical
  let K := FractionRing (MvPolynomial I ℤ)
  let v := algebraMap (MvPolynomial I ℤ) K
  have hv P : v P ≠ 0 ↔ P ≠ 0 := map_ne_zero_iff v (IsFractionRing.injective ..)
  choose S l hs using fun a => goodChart_spread Z (N a) v ((hv _).mpr hZ) ((hv _).mpr (hJ a))
  obtain ⟨d, hd⟩ := models (I := I) K (Finset.univ.biUnion S)
  refine ⟨d, (Finset.univ.biUnion S).card, l, ?_⟩
  filter_upwards [hd] with p hp
  intro _ R _ _ u hu
  obtain ⟨G, hG, hc, T, _, t, ι, φ, hi, hv, hf, lifts⟩ := hp R u hu
  refine ⟨G, hG, hc, ?_⟩
  intro a
  rw [← hf]
  apply hs a ι hi t hv
  intro x hx
  obtain ⟨r, hr, hr'⟩ := lifts x (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hx⟩)
  exact ⟨r, hr, cost_mono hb (gen_mem_cost hr')⟩

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
end
end

-- Source lean/OAI/NumberTheory/Vojta/Geometry/WittTransition/ImplicitCoordinates.lean
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Count OAI.NumberTheory.ABC.Witt

private lemma combine
    {I J A R P : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype A]
    [CommRing R] [CommRing P] (φ : R →+* P) (j : J)
    (x : I → J) (z : J → P)
    (B : I → R) (L : A → R) (d : A → J → R)
    (h : ∀ t, (∑ a, L a * d a t) =
      (if t = j then (1 : R) else 0) - ∑ i, if t = x i then B i else 0) :
    z j - ∑ i, φ (B i) * z (x i) =
      ∑ a, φ (L a) * ∑ t, φ (d a t) * z t := by
  simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_sum, h]
  simp_rw [map_sub, map_sum, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [apply_ite]

variable {I J A R P C₀ : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype A]
    [CommRing R] [CommRing P] [CommRing C₀] {p m : ℕ} [Fact p.Prime]
    [CharP P p]

section

private lemma residuals
    (H : EnergyFiltration P)
    (φ : C₀ →+* W p (m+1) P) (hc : ∀ a i, H.has 0 ((φ a).slot i))
    (b : ℝ) (hb : 1 ≤ b)
    (F : A → MvPolynomial J C₀) (hd : ∀ a, (F a).totalDegree ≤ b)
    (x : I → J) (z : J → W p (m+1) P) (he : ∀ a, eval₂Hom φ z (F a) = 0)
    (hz : ∀ j, H.has b (W.base (z j)))
    (hx : ∀ i (n : Fin m),
      H.has (price p (moveCost b) (i, n)) ((z (x i)).slot n.succ))
    (B : J → I → P) (hB : ∀ j i, H.has b (B j i))
    (L : J → A → P) (hL : ∀ j a, H.has b (L j a))
    (heq : ∀ j t, (∑ a, L j a * W.base (eval₂Hom φ z (pderiv t (F a)))) =
      (if t = j then (1 : P) else 0) - ∑ i, if t = x i then B j i else 0) :
    ∀ (l : Fin (m+1)),
      let q := (p : ℝ) ^ l.val
      let w := moveCost b * shiftRate l.val
      let Fr := iterateFrobenius P p l.val
      (∀ j, H.has ((b+w)*q) ((z j).slot l)) ∧
      (0 < l.val → ∀ j, H.has ((w - 3*b)*q)
        ((z j).slot l - ∑ i, Fr (B j i) * (z (x i)).slot l)) := by
  have hb0 : 0 ≤ b := by linarith
  have hmc : 0 ≤ moveCost b := by unfold moveCost; positivity
  intro l
  induction l using WellFoundedLT.induction with
  | ind l ih =>
    intro q w Fr
    by_cases h : l = 0
    · subst l
      simpa [q, w, shiftRate, W.base_apply] using hz
    have hl : 0 < l.val := Nat.pos_of_ne_zero fun h' => h (Fin.ext h')
    let sym (j) := ∑ i, Fr (B j i) * (z (x i)).slot l
    have err (j) : H.has ((w - 3*b)*q) ((z j).slot l - sym j) := by
      unfold sym
      rw [combine Fr j x (fun t => (z t).slot l) (B j) (L j)
        (fun a t => W.base (eval₂Hom φ z (pderiv t (F a)))) (heq j)]
      refine H.sum fun a _ => ?_
      have r := slot_residual H φ hc (F a) b (hd a) l hl (moveCost b) b hmc hb0 z
        (fun i n hn => (ih n hn).1 i)
      rw [he, W.slot_zero, zero_sub] at r
      have r' := H.neg r
      rw [neg_neg] at r'
      refine H.weaken (H.mul (H.pow (hL j a) (p ^ l.val)) r') ?_
      dsimp [w, q, moveCost]
      push_cast
      exact le_of_eq (by ring)
    refine ⟨fun j => ?_, fun _ => err⟩
    rw [← sub_add_cancel ((z j).slot l) (sym j)]
    refine H.add (H.weaken (err j) ?_) (H.sum fun i _ => ?_)
    · exact mul_le_mul_of_nonneg_right (by linarith) (by unfold q; positivity)
    · obtain ⟨n, rfl⟩ := Fin.exists_succ_eq_of_ne_zero h
      refine H.weaken (H.mul (H.pow (hB j i) (p ^ n.succ.val)) (hx i n)) ?_
      have sh : shiftRate (n.val + 1) = 2*(n.val : ℝ)+1 := by
        unfold shiftRate; exact_mod_cast (show 2*(n.val+1)-1 = 2*n.val + 1 by omega)
      dsimp [w, q, price]
      rw [sh]
      push_cast
      exact le_of_eq (by ring)

end

section

variable {k : Type} [Field k] [Algebra k R] [CharP R p]

private lemma undo [DecidableEq I] (S : Finset R) (b : ℝ) (hb : 1 ≤ b) (D : ℕ)
    (M : Matrix I I R) (ls : List (Matrix I I R))
    (hls : ls.prod = M) (hl : ∀ G ∈ ls, SmallMatrix k S b G)
    (N : Matrix I I R) (inv : M*N = 1) (hN : ∀ i j, N i j ∈ cost k S b)
    (v : I × Fin m → PosPoly I m R)
    (herr : ∀ i n, ((costFil k S).poly (price p (moveCost b))).has
      (price p (moveCost b) (i, n) - 2*b*(p : ℝ)^(n.val+1))
      (v (i, n) - mix p M X (i, n))) :
    AdmitsPath k S p D (moveCost b) (ls.length+1) v M := by
  let H := (costFil k S).poly (price (I := I) (m := m) p (moveCost b))
  have err (s : I × Fin m) :
      H.has (price p (moveCost b) s - 1) (mix p N v s - X s) := by
    have xm : mix p N (mix p M X) s = X s := by
      rw [← mix_mul, mul_eq_one_comm.mp inv, mix_one]
    rw [← xm]
    rw [mix, mix, ← Finset.sum_sub_distrib]
    refine H.sum fun j _ => ?_
    rw [← mul_sub]
    refine H.weaken (H.mul
      ((costFil k S).poly_C _ (pow_mem_cost (hN s.1 j) (p ^ (s.2.val+1))))
      (herr j s.2)) ?_
    have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have h : 1 ≤ b * (p : ℝ)^(s.2.val+1) :=
      one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hp)
    dsimp [price]
    push_cast
    linarith only [h]
  have mc : b ≤ moveCost b := by unfold moveCost; nlinarith
  have path := path_of_unitriangular k S p D b (moveCost b) (by linarith) mc
    (mix p N v) err ls hl
  rw [hls, ← mix_mul, inv, mix_one] at path
  exact path

end

end OAI.NumberTheory.Vojta.Geometry.Jacobian

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Count OAI.NumberTheory.ABC.Witt

theorem implicitWittTransition : ImplicitWittTransition := by
  intro I J A _ _ _ _ _ p m _ k R _ _ _ _
    S b hb F hd c hc x y z he hz hx B hB L hL hid g hg M hM N hmn hN ls hls hl D
  let P := PosPoly I m R
  let H := (costFil k S).poly (price (I := I) (m := m) p (moveCost b))
  let ι : R →+* P := C
  let φ : W p (m+1) k →+* W p (m+1) P := W.map (ι.comp (algebraMap k R))
  let evalBase := eval₂Hom ((algebraMap k R).comp W.base) c
    (σ := J) (R := W p (m+1) k)
  have heval (f) : W.base (eval₂Hom φ z f) = ι (evalBase f) := by
    suffices W.base.comp (eval₂Hom φ z) = ι.comp evalBase from DFunLike.congr_fun this f
    apply MvPolynomial.ringHom_ext
    · intro; simp [evalBase, φ, W.base_apply]
    · intro; simp [evalBase, hz]; rfl

  have step := residuals H φ
    (fun _ _ => (costFil k S).poly_C _ (algebraMap_mem_cost le_rfl _))
    b hb F hd x z he
    (fun j => by rw [hz]; exact (costFil k S).poly_C _ (hc j))
    (fun i n => by rw [hx]; exact (costFil k S).poly_X _ _)
    (fun j i => ι (B j i)) (fun j i => (costFil k S).poly_C _ (hB j i))
    (fun j a => ι (L j a)) (fun j a => (costFil k S).poly_C _ (hL j a))
    (fun j t => by
      simp only [heval, ← map_mul, ← map_sum]
      dsimp only [evalBase]
      rw [hid]; simp [apply_ite])
  refine undo S b hb D M ls hls hl N hmn hN _ ?_
  intro i n
  have e := (step n.succ).2 (Nat.zero_lt_succ _) (y i)
  simp only [hx] at e
  have emix : mix p M X (i, n) =
      ι (g i ^ (p ^ (n.val+1))) *
        ∑ j, iterateFrobenius P p n.succ.val (ι (B (y i) j)) * X (j, n) := by
    simp only [mix, hM, map_mul, mul_assoc]
    refine Eq.trans ?_ (Finset.mul_sum ..).symm
    simp [iterateFrobenius_def, ι]
  rw [emix]
  change H.has _ (ι (g i ^ (p ^ (n.val+1))) * _ - ι _ * _)
  rw [← mul_sub]
  refine H.weaken (H.mul ((costFil k S).poly_C _ (pow_mem_cost (hg i) (p ^ (n.val+1)))) e) ?_
  have sh : shiftRate (n.val+1) = 2*(n.val : ℝ)+1 := by
    unfold shiftRate; exact_mod_cast (show 2*(n.val+1)-1 = 2*n.val+1 by omega)
  simp only [price, Fin.val_succ, sh, Nat.cast_pow]
  exact le_of_eq (by ring)

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end

-- Source lean/OAI/NumberTheory/Vojta/Geometry/WittTransition/UniversalIdentity.lean
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {I : Type} {p m : ℕ} [Fact p.Prime]

variable {R S : Type} [CommRing R] [CommRing S]

private lemma int_eval
    (x : I → R) (φ : R →+* S) (f : MvPolynomial I ℤ →+* S)
    (h : ∀ i, φ (x i) = f (X i)) (P : MvPolynomial I ℤ) :
    φ (aeval x P) = f P := by
  have : φ.toIntAlgHom.comp (aeval x) = f.toIntAlgHom :=
    MvPolynomial.algHom_ext (fun i => by rw [AlgHom.comp_apply, aeval_X]; exact h i)
  exact DFunLike.congr_fun this P

private lemma map_waeval [Algebra (ZMod p) R] [Algebra (ZMod p) S]
    (x : I → W p (m+1) R) (x' : I → W p (m+1) S)
    (φ : R →+* S) (h : ∀ i, W.map φ (x i) = x' i)
    (P : WP I (m+1) (ZMod p)) :
    φ (waeval x P) = waeval x' P := by
  let f : R →ₐ[ZMod p] S := ⟨φ, DFunLike.congr_fun (Subsingleton.elim
    (φ.comp (algebraMap (ZMod p) R)) (algebraMap (ZMod p) S))⟩
  have : f.comp (waeval x) = waeval x' := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, n⟩
    rw [AlgHom.comp_apply, waeval, aeval_X, waeval, aeval_X]
    change φ ((x i).slot n) = _
    rw [← W.slot_map, h]
  exact DFunLike.congr_fun this P

variable (Z : MvPolynomial I ℤ) (N : I → MvPolynomial I ℤ)

def OnGraph (x y : I → W p (m+1) R) : Prop :=
  IsUnit (W.base (aeval x Z)) ∧ ∀ i, aeval x (N i) = aeval x Z * y i

def diff [Fintype I] [DecidableEq I] [Algebra (ZMod p) R]
    (D : ℕ) (F : WP I (m+1) (ZMod p)) (G : WP (I ⊕ I) (m+1) (ZMod p))
    (x y : I → W p (m+1) R) : R :=
  W.base (aeval x Z) ^ (2 * Fintype.card I * D) * waeval (Sum.elim x y) G -
    W.base (aeval x (clearedJacobian Z N)) ^ D * waeval x F

private lemma map_diff [Fintype I] [DecidableEq I] [Algebra (ZMod p) R]
    [Algebra (ZMod p) S] [CharP S p]
    (φ : R →+* S) (D : ℕ) (F : WP I (m+1) (ZMod p)) (G : WP (I ⊕ I) (m+1) (ZMod p))
    {x y : I → W p (m+1) R} (h : OnGraph Z N x y)
    {x' y' : I → W p (m+1) S} (h' : OnGraph Z N x' y')
    (hx : ∀ i, W.map φ (x i) = x' i) :
    φ (diff Z N D F G x y) = diff Z N D F G x' y' := by
  have hh (P : MvPolynomial I ℤ) : W.map φ (aeval x P) = aeval x' P :=
    int_eval x (W.map φ) (aeval x').toRingHom (by simpa using hx) P
  have hy i : W.map φ (y i) = y' i := by
    apply ((W.isUnit_iff _).mpr h'.1).mul_right_inj.mp
    rw [← h'.2, ← hh, ← map_mul, ← h.2, hh]
  have hh' (P : MvPolynomial I ℤ) :
      φ (W.base (aeval x P)) = W.base (aeval x' P) := by
    rw [← hh]
    rfl
  unfold diff
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, hh', hh',
    map_waeval _ _ _ hx, map_waeval _ (Sum.elim x' y')]
  exact fun j => by cases j with
    | inl i => exact hx i
    | inr i => exact hy i

section symbolic

variable [Algebra (ZMod p) R] (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R)

def symbolic (m : ℕ) (i : I) : W p (m+1) (PosPoly I m R) :=
  W.mk (Fin.cases (C (u (X i))) (fun n => X (i, n)))

lemma symbolic_base (i : I) :
    W.base (symbolic u m i) = C (u (X i)) := rfl

lemma symbolic_slot (i : I) (n : Fin m) :
    (symbolic u m i).slot n.succ = X (i, n) := rfl

private lemma integral_X (i : I) : integral u (X i) = u (X i) := by simp [integral]

lemma symbolic_base_eval (m : ℕ) (P : MvPolynomial I ℤ) :
    W.base (aeval (symbolic u m) P) = C (integral u P) :=
  int_eval _ W.base (C.comp (integral u)) (by simp [symbolic_base, integral_X]) P

lemma symbolic_graph [CharP R p] (h : IsUnit (integral u Z)) (m : ℕ) :
    ∃ y, OnGraph Z N (symbolic u m) y := by
  have h' : IsUnit (W.base (aeval (symbolic u m) Z)) := by
    rw [symbolic_base_eval]
    exact h.map C
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp ((W.isUnit_iff _).mpr h')
  exact ⟨fun i => a * aeval (symbolic u m) (N i), h',
    fun i => by rw [← mul_assoc, ha, one_mul]⟩

private lemma symbolic_ext (φ : PosPoly I m R →+* S) (x : I → W p (m+1) S)
    (hb : ∀ i, φ (C (u (X i))) = W.base (x i))
    (hn : ∀ i n, φ (X (i, n)) = (x i).slot n.succ) (i : I) :
    W.map φ (symbolic u m i) = x i :=
  W.ext (Fin.cases (hb i) (hn i))

variable [Fintype I] [DecidableEq I] [Algebra (ZMod p) S]
  (D : ℕ) (F : WP I (m+1) (ZMod p)) (G : WP (I ⊕ I) (m+1) (ZMod p))
  {y : I → W p (m+1) (PosPoly I m R)}
  (hy : OnGraph Z N (symbolic u m) y)
include hy

private lemma diff_descend [CharP R p] (v : MvPolynomial I (ZMod p) →ₐ[ZMod p] S)
    {ys : I → W p (m+1) (PosPoly I m S)} (hs : OnGraph Z N (symbolic v m) ys)
    (φ : S →+* R) (hi : Function.Injective φ) (h : ∀ P, φ (v P) = u P)
    (h0 : diff Z N D F G (symbolic u m) y = 0) :
    diff Z N D F G (symbolic v m) ys = 0 := by
  apply map_injective φ hi
  rw [map_zero, map_diff Z N _ D F G hs hy, h0]
  apply symbolic_ext
  · simp [h, symbolic_base]
  · simp [symbolic_slot]

private lemma diff_specialize [CharP S p]
    {x' y' : I → W p (m+1) S} (hs : OnGraph Z N x' y')
    (φ : R →+* S) (h : ∀ i, φ (u (X i)) = W.base (x' i))
    (h0 : diff Z N D F G (symbolic u m) y = 0) :
    diff Z N D F G x' y' = 0 := by
  let ψ : PosPoly I m R →+* S := eval₂Hom φ (fun j => (x' j.1).slot j.2.succ)
  rw [← map_diff Z N ψ D F G hy hs, h0, map_zero]
  exact symbolic_ext _ _ _ (by simpa [ψ]) (by simp [ψ])

lemma diff_universal [CharP S p] [CharP R p] [Nontrivial R]
    (hu : Function.Injective u) (hzu : IsUnit (integral u Z))
    {x' y' : I → W p (m+1) S} (hs : OnGraph Z N x' y')
    (h0 : diff Z N D F G (symbolic u m) y = 0) :
    diff Z N D F G x' y' = 0 := by
  let w : MvPolynomial I (ZMod p) →ₐ[ZMod p] S := aeval (fun i => W.base (x' i))
  have hw : W.base (aeval x' Z) = integral w Z :=
    int_eval _ _ _ (by simp [integral_X, w]) _
  have hzw : IsUnit (integral w Z) := hw ▸ hs.1
  let z := map (Int.castRingHom (ZMod p)) Z
  let T := Localization.Away z
  let v := IsScalarTower.toAlgHom (ZMod p) (MvPolynomial I (ZMod p)) T
  have hzv : IsUnit (integral v Z) := IsLocalization.Away.algebraMap_isUnit z
  let ι : T →+* R := IsLocalization.Away.lift z (g := u.toRingHom) hzu
  let φ : T →+* S := IsLocalization.Away.lift z (g := w.toRingHom) hzw
  have hi P : ι (v P) = u P := IsLocalization.Away.lift_eq ..
  have hf P : φ (v P) = w P := IsLocalization.Away.lift_eq ..
  have inj : Function.Injective ι := by
    apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers z)
    intro P hP
    change ι (v P) = 0 at hP
    rw [hi, ← map_zero u] at hP
    rw [hu hP, map_zero]
  have : Nontrivial T := ι.domain_nontrivial
  have : CharP T p := CharP.of_ringHom_of_ne_zero
    (algebraMap (ZMod p) T) p (Fact.out (p := p.Prime)).ne_zero
  obtain ⟨yT, hT⟩ := symbolic_graph Z N v hzv m
  apply diff_specialize Z N v D F G hT hs φ (by simp [hf, w])
  exact diff_descend Z N u D F G hy v hT ι inj hi h0

end symbolic

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

private lemma int_eval_map (φ : S →+* R) (c : I → R) (P : MvPolynomial I ℤ) :
    eval₂Hom φ c (map (Int.castRingHom S) P) = aeval c P := by
  change eval₂ φ c _ = eval₂ (algebraMap ℤ R) c P
  rw [eval₂_map, Subsingleton.elim (φ.comp _) (algebraMap ℤ R)]

def equations (i : I) : MvPolynomial (I ⊕ I) ℤ :=
  rename Sum.inl Z * X (Sum.inr i) - rename Sum.inl (N i)

variable [DecidableEq I]

private def clift (f : MvPolynomial I ℤ →+* R) (q : R) : I ⊕ I → R :=
  Sum.elim (fun i => f (X i)) (fun i => f (N i) * q)

private def Blift (M : Matrix I I R) : I ⊕ I → I → R :=
  Sum.elim (fun i j => if j = i then 1 else 0) (fun i => M i)

private def Llift (q : R) : I ⊕ I → I → R :=
  Sum.elim (fun _ _ => 0) (fun i j => if j = i then q else 0)

variable [Fintype I]

private lemma jacobian (f : MvPolynomial I ℤ →+* R) (q : R) (hq : f Z * q = 1)
    (j t : I ⊕ I) :
    (∑ a, Llift q j a * aeval (clift N f q) (pderiv t (equations Z N a))) =
      (if t = j then (1 : R) else 0) -
        ∑ i, if t = Sum.inl i then Blift (jac Z N f q) j i else 0 := by
  rcases j with j|j
  · cases t <;> simp [Blift, Llift]
  have he (P) : aeval (clift N f q) (rename Sum.inl P) = f P := by
    rw [aeval_rename]
    exact int_eval _ (RingHom.id _) f (fun _ => rfl) P
  have hc i : clift N f q (Sum.inr i) = f (N i) * q := rfl
  simp only [Llift, Sum.elim_inr, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [equations, map_sub, pderiv_mul, pderiv_X, Pi.single_apply]
  rcases t with i|i
  · rw [pderiv_rename Sum.inl_injective, pderiv_rename Sum.inl_injective]
    simp [Blift, jac, he, hc]
    linear_combination q * f (pderiv i (N j)) * hq
  · have he' (P : MvPolynomial I ℤ) :
        pderiv (Sum.inr i) (rename Sum.inl P) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro h
      simpa using vars_rename _ _ h
    rw [he', he']
    by_cases e : i = j
    · simp [e, he, mul_comm q, hq]
    · simp [e, Ne.symm e]

def positive (y : I → W p (m+1) S) (j : I × Fin m) : S :=
  (y j.1).slot j.2.succ

variable [CharP R p] [Algebra (ZMod p) R]

lemma path (h : ImplicitWittTransition)
    (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R)
    (G : Finset R) (b : ℝ) (hb : 1 ≤ b)
    (hd : ∀ a, (equations Z N a).totalDegree ≤ b) (l : ℕ)
    (hg : GoodChart Z N (ZMod p) (integral u) G b l)
    (m D : ℕ) :
    ∃ ls : List (Module.End R (PosPoly I m R)), ls.length ≤ l + 1 ∧
      (∀ t ∈ ls, Move (ZMod p) G p D (moveCost b) t) ∧ IsUnit (integral u Z) ∧
      ∃ y, OnGraph Z N (symbolic u m) y ∧
        ∀ g, C (integral u Z) ^ (2 * Fintype.card I * D) * aeval (positive y) g =
          C (integral u (clearedJacobian Z N)) ^ D * ls.prod g := by
  let f := integral u
  obtain ⟨q, hq, hqc, hx, hY, hM, ⟨B, hm, hB⟩, ls, hl, hp, hs⟩ := hg
  have hz : IsUnit (integral u Z) := isUnit_iff_exists_inv.mpr ⟨q, hq⟩
  obtain ⟨y, hy⟩ := symbolic_graph Z N u hz m
  let M := jac Z N f q
  let F (a) := map (Int.castRingHom (W p (m+1) (ZMod p))) (equations Z N a)
  let z := Sum.elim (symbolic u m) y
  have hu : positive y = fun (i, n) => C ((1 : R) ^ (p ^ (n.val + 1))) *
      (z (Sum.inr i)).slot n.succ := by
    funext ⟨i, n⟩
    simp [positive, z]
  have one : (1 : R) ∈ cost (ZMod p) G b := one_mem_cost (zero_le_one.trans hb)
  have H : AdmitsPath (ZMod p) G p D (moveCost b) (l+1) (positive y) M := by
    rw [hu, ← hl]
    refine h G b hb F ?_ (clift N f q) ?_ Sum.inl Sum.inr z ?_ ?_
      (fun i n => symbolic_slot u i n)
      (Blift M) ?_ (Llift q) ?_ ?_ (fun _ => 1) (fun _ => one)
      M (fun i j => (one_mul _).symm) B hm hB ls hp hs D
    · exact fun i => (Nat.cast_le.mpr (map_totalDegree_le _ _)).trans (hd i)
    · rintro (i|i)
      · exact hx i
      · exact hY i
    · intro i
      dsimp only [F]
      rw [int_eval_map, equations, map_sub, map_mul, aeval_rename, aeval_rename, aeval_X]
      exact sub_eq_zero.mpr (hy.2 i).symm
    · rintro (i|i)
      · rw [clift, Sum.elim_inl]
        dsimp only [f]
        rw [integral_X]
        rfl
      · change W.base (y i) = C (integral u (N i) * q)
        have hh := congrArg W.base (hy.2 i)
        rw [map_mul, symbolic_base_eval, symbolic_base_eval] at hh
        rw [map_mul, hh, mul_right_comm, ← map_mul, hq, map_one, one_mul]
    · rintro (i|i) j
      · rw [Blift, Sum.elim_inl]
        split
        · exact one
        · exact Submodule.zero_mem _
      · exact hM _ _
    · rintro (i|i) j
      · exact Submodule.zero_mem _
      · rw [Llift, Sum.elim_inr]
        split
        · exact hqc
        · exact Submodule.zero_mem _
    · intro j t
      simp only [F, pderiv_map, int_eval_map]
      exact jacobian Z N f q hq j t
  obtain ⟨path, hlen, moves, eval⟩ := H
  refine ⟨path, hlen, moves, hz, y, hy, ?_⟩
  have eq : (integral u Z) ^ (2 * Fintype.card I) * M.det = integral u (clearedJacobian Z N) := by
    dsimp only [M, f]
    rw [det_jac, ← mul_assoc, ← mul_pow, hq, one_pow, one_mul]
  intro g
  rw [eval, ← mul_assoc, ← map_pow, ← map_mul, pow_mul _ _ D, ← mul_pow, eq, map_pow]

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
end
end

-- Source lean/OAI/NumberTheory/Vojta/Geometry/WittTransition/RationalChart.lean
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Vojta.Geometry.Jacobian.Count Transition

variable {I : Type} [Fintype I] {m p : ℕ}

private lemma decompose_weight (v : I → ℝ) (e : Exps I m) :
    Finsupp.weight (fun j => v j.1 * (p : ℝ) ^ (j.2.val + 1)) e =
    ∑ i, v i * rowWt p i e := by
  classical
  simp only [rowWt, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  rw [Finset.sum_comm (s := Finset.univ)]
  simp [mul_ite, mul_left_comm]

variable [Fact p.Prime] {R : Type} [Field R] [Algebra (ZMod p) R]
  {G : Finset R} {D ε : ℝ}

private lemma present
    (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R)
    (d : ℕ) (q : R)
    (hq : ∀ a ∈ cost (ZMod p) G (ε * D), ∃ P, u P = q * a ∧
      (P.totalDegree : ℝ) ≤ d * (ε * D))
    (g : PosPoly I m R) (hg : Typical (ZMod p) G p D ε g)
    {J : Type} (x y : I → J) (z : J → W p (m+1) (PosPoly I m R))
    (hz : ∀ i, W.base (z (x i)) = C (u (X i))) :
    ∃ F : WP J (m+1) (ZMod p),
      (∀ k ∈ F.vars, k.2 = 0 ∨ k.1 ∈ Set.range y) ∧
      waeval z F = C q * aeval (positive (z ∘ y)) g ∧
      ∀ (v : J → ℝ) (_ : ∀ j, 0 ≤ v j) (c : ℝ) (_ : 0 ≤ c) (_ : ∀ i, v (x i) ≤ c),
        Deg (scaledWt p v) (c * (d * (ε * D)) +
          (∑ i, v (y i)) * ((1 + ε) * D)) F := by
  choose P hP hd using fun e => hq _ (hg.coeff_mem e)
  let xb (i) : J × Fin (m+1) := (x i, 0)
  let yp (j : I × Fin m) : J × Fin (m+1) := (y j.1, j.2.succ)
  refine ⟨∑ e ∈ g.support, rename xb (P e) * rename yp (monomial e 1), ?_, ?_, ?_⟩
  · classical
    intro k hk
    obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hk)
    rcases Finset.mem_union.mp (vars_mul _ _ he) with h|h
    · obtain ⟨_, _, rfl⟩ := mem_vars_rename _ _ h
      exact Or.inl rfl
    · obtain ⟨j, _, rfl⟩ := mem_vars_rename _ _ h
      exact Or.inr ⟨j.1, rfl⟩
  · conv_rhs => rw [g.as_sum, map_sum, Finset.mul_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro e _
    have base : (waeval z).comp (rename xb) =
        (IsScalarTower.toAlgHom (ZMod p) R (PosPoly I m R)).comp u :=
      MvPolynomial.algHom_ext fun i => by
        rw [AlgHom.comp_apply, rename_X, waeval, aeval_X]
        exact hz i
    have he : waeval z (rename xb (P e)) = C (u (P e)) :=
      DFunLike.congr_fun base (P e)
    rw [map_mul, he, hP, map_mul, waeval, aeval_rename, aeval_monomial, aeval_monomial,
      map_one, one_mul, mul_assoc]
    rfl
  · intro v hv c hc hx
    apply Deg.sum
    intro e he
    apply Deg.mul
    · exact (((Deg.total _).mono (hd e)).scaled hc).rename
        (by simpa [xb, scaledWt, wt] using hx)
    · let w (j : I × Fin m) := v (y j.1) * (p : ℝ) ^ (j.2.val + 1)
      refine (Deg.monomial (w := w) ?_).rename (fun _ => le_refl _)
      rw [show Finsupp.weight w e = _ from decompose_weight (v ∘ y) e, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hv _)
      linarith [(abs_le.mp (hg.wt e he i)).2]

private lemma certificate [DecidableEq I] {A : Type} [Fintype A]
    (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ) (b : ℝ) (hb : 1 ≤ b)
    (hd : ∀ a i, (equations Z (N a) i).totalDegree ≤ b)
    (d D : ℕ) (δ : ℝ) (hε : 0 < ε)
    (hε₁ : ε ≤ δ) (hε₂ : d * ε ≤ δ)
    (hε₃ : ((d : ℝ) + Fintype.card I) * ε ≤ 1)
    (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R) (hu : Function.Injective u)
    (l : A → ℕ) (hclear : Clears u G d)
    (hcharts : ∀ a, GoodChart Z (N a) (ZMod p) (integral u) G b (l a))
    (L : ℕ) (hL : G.card ≤ L) (hA : Fintype.card A ≤ L) (hl : ∀ a, l a + 1 ≤ L)
    (hi : ImplicitWittTransition) (hc : AtScale I m p D L (moveCost b) ε) :
    HasChartPoly Z N δ m D p := by
  have : CharP R p := CharP.of_ringHom_of_ne_zero
    (algebraMap (ZMod p) R) p (Fact.out (p := p.Prime)).ne_zero
  choose ls len moves hzu y hy twist using fun a =>
    Transition.path Z (N a) hi u G b hb (hd a) (l a) (hcharts a) m D
  obtain ⟨f, hf, htyp, charts⟩ := hc _ G hL hA ls (fun a => (len a).trans (hl a)) moves
  obtain ⟨q, hq, clear⟩ := hclear (ε * D) (by positivity)
  obtain ⟨F, _, evalF, degF⟩ := present u d q clear f htyp id id
    (symbolic u m) (symbolic_base u)
  have hx : positive (symbolic u m ∘ id) = X :=
    funext fun ⟨i, n⟩ => symbolic_slot u i n
  rw [hx, aeval_X_left_apply] at evalF
  refine ⟨F, ?_, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at evalF
    exact (mul_ne_zero (C_ne_zero.mpr hq) hf) evalF.symm
  · have hw : wt p = scaledWt p (fun _ : I => 1) (s := m+1) := by
      funext; simp [scaledWt]
    rw [hw]
    apply (degF _ (fun _ => zero_le_one) 1 zero_le_one (fun _ => le_rfl)).mono
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right hε₃ (Nat.cast_nonneg (α := ℝ) D)]
  intro a
  obtain ⟨g, hg, hgf⟩ := charts a
  obtain ⟨F', varsF', evalF', degF'⟩ := present u d q clear g hg Sum.inl Sum.inr
    (Sum.elim (symbolic u m) (y a)) (symbolic_base u)
  refine ⟨F', ?_, ?_, ?_, ?_⟩
  · intro i j h
    simpa using varsF' _ h
  · refine (degF' _ ?_ 1 zero_le_one (fun _ => le_rfl)).mono ?_
    · rintro (_|_)
      · exact zero_le_one
      · exact le_rfl
    · simpa [← mul_assoc] using
        (mul_le_mul_of_nonneg_right hε₂ (Nat.cast_nonneg (α := ℝ) D))
  · intro i
    refine (degF' _ ?_ 0 le_rfl ?_).mono ?_
    · intro; split <;> norm_num
    · simp
    · simpa using (mul_le_mul_of_nonneg_right (add_le_add_right hε₁ 1)
        (Nat.cast_nonneg (α := ℝ) D))
  · intro S _ _ _ xs ys hxs hys
    refine sub_eq_zero.mp (diff_universal Z (N a) u D F F' (hy a) hu (hzu a)
      (show OnGraph Z (N a) xs ys from ⟨hxs, hys⟩) ?_)
    rw [Transition.diff, symbolic_base_eval, symbolic_base_eval, evalF, evalF']
    have : Sum.elim (symbolic u m) (y a) ∘ Sum.inr = y a := rfl
    rw [this, mul_left_comm _ (C q), twist a g, hgf,
      mul_left_comm (C q), sub_self]

theorem rationalCertificate (hi : ImplicitWittTransition) (hc : LongJets) :
    RationalCertificate := by
  intro I A _ _ _ _ Z N hZ hJ δ hδ M
  let deg (j : A × I) := (equations Z (N j.1) j.2).totalDegree
  let b := ((Finset.univ.sup deg : ℕ) : ℝ) + 1
  have hb : 1 ≤ b := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hd a i : (equations Z (N a) i).totalDegree ≤ b :=
    (Nat.cast_le.mpr (Finset.le_sup (f := deg) (Finset.mem_univ (a, i)))).trans
      (le_add_of_nonneg_right zero_le_one)
  obtain ⟨d, C, l, hgood⟩ := goodCharts Z N hZ hJ b hb
  let L := max (max C (Fintype.card A)) (Finset.univ.sup l + 1)
  have hl a : l a + 1 ≤ L :=
    (Nat.succ_le_succ (Finset.le_sup (f := l) (Finset.mem_univ a))).trans (le_max_right ..)
  let ε := min δ 1 / ((d : ℝ) + Fintype.card I + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have hbound (t : ℝ) (ht : t ≤ (d : ℝ) + Fintype.card I + 1) : t * ε ≤ min δ 1 := by
    refine (mul_le_mul_of_nonneg_right ht hε.le).trans ?_
    exact le_of_eq (mul_div_cancel₀ _ (by positivity))
  have hm : 0 ≤ moveCost b := by
    have : 0 ≤ b := zero_le_one.trans hb
    unfold moveCost; positivity
  obtain ⟨m₀, h⟩ := hc I L (moveCost b) hm ε hε
  let m := max M m₀
  obtain ⟨T₀, hscale⟩ := h m (le_max_right ..)
  refine ⟨m, le_max_left .., T₀ + 1, Nat.succ_pos _, ?_⟩
  intro T div hT
  filter_upwards [hgood] with p hp
  intro inst
  have hcount : AtScale I m p ((T * p ^ m : ℕ) : ℝ) L (moveCost b) ε := by
    rw [Nat.cast_mul, Nat.cast_pow]
    exact hscale T p (Nat.le_of_succ_le (Nat.le_of_dvd hT div)) inst.out.pos
  let R := FractionRing (MvPolynomial I (ZMod p))
  let u := IsScalarTower.toAlgHom (ZMod p) (MvPolynomial I (ZMod p)) R
  have hu : Function.Injective u := IsFractionRing.injective _ _
  obtain ⟨G, hG, clear, charts⟩ := hp R u hu
  refine certificate Z N b hb hd d _ δ hε ?_ ?_ ?_ u hu l clear charts L
    (hG.trans (le_max_of_le_left (le_max_left ..)))
    (le_max_of_le_left (le_max_right ..)) hl hi hcount
  · simpa using (hbound 1 (by linarith)).trans (min_le_left ..)
  · exact (hbound _ (by linarith)).trans (min_le_left ..)
  · exact (hbound _ (by linarith)).trans (min_le_right ..)

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
