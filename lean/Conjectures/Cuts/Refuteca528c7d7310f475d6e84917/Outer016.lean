import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer003
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

private alias outerBase_map_dvd := map_dvd

private alias outerBase_map_prod := map_prod

section Src160

noncomputable section
namespace Singmaster.Transport
open MvPolynomial Singmaster.Graph OAI.NumberTheory.Transcendence.PolyAction
open scoped Pointwise

variable {σ : Type*} [DecidableEq σ] {s : ℕ} [NeZero s]

def Efficient (s : ℕ) [NeZero s] (a : σ →₀ ℕ) (w : ℕ) (c : ℤ) (C N : ℕ) : Prop :=
  ∀ (L M A : ℕ), 0 < M → 0 < A → ∀ k : ℤ, k.natAbs ≤ A → ∀ z : ℕ, z ≤ M^w →
    Writes s L (C*A*M) N (monomial a (c*k*(z:ℤ)*(L:ℤ)^w))

theorem efficient_top (a : σ →₀ ℕ) (ha : a.degree + 1 = s) :
    Efficient s a 1 1 1 1 := by
  intro L M A _ _ k hk z hz
  let d : Direction σ s := .inr ⟨a,ha⟩
  let t := k*(z:ℤ)
  refine ⟨line d ((L:ℤ)*t), ?_, rfl, ?_⟩
  · rw [pow_one]
    refine ⟨d,t,?_,rfl⟩
    rw [pow_one] at hz
    simpa [t, Int.natAbs_mul] using Nat.mul_le_mul hk hz
  · change monomial a ((L:ℤ)*t) = _
    congr 1
    dsimp [t]; ring

def weightBound (s : ℕ) : ℕ := (Finset.univ.sup fun j => (wt s j).natAbs)+1

private theorem bound_wt (s : ℕ) (j : Fin (s+2)) : (wt s j).natAbs ≤ weightBound s :=
  (Finset.le_sup (f:=fun j => (wt s j).natAbs) (Finset.mem_univ j)).trans (Nat.le_succ _)

variable {a : σ →₀ ℕ} {w C N : ℕ} {c : ℤ}

theorem Efficient.multiply (i : σ) (ha : a.degree < s)
    (h : Efficient s (a + Finsupp.single i 1) w c C N)
    (L M A : ℕ) (hM : 0 < M) (hA : 0 < A) (k : ℤ) (hk : k.natAbs ≤ A)
    (z y : ℕ) (hz : z ≤ M^w) (hy : y ≤ M) :
    Writes s L ((C * weightBound s + (s+2))*A*M) ((s+2)*(1+N+1))
      (monomial a ((scale s * (a i + 1 : ℤ) * c)*k*((z*y:ℕ):ℤ)*(L:ℤ)^(w+1))) := by
  have : Nonempty σ := ⟨i⟩
  let b := c*k*(z:ℤ)*(L:ℤ)^w
  have he : (scale s * (a i + 1 : ℤ) * c)*k*((z*y:ℕ):ℤ)*(L:ℤ)^(w+1) =
      scale s * (a i + 1 : ℤ) * b * ((L:ℤ)*y) := by
    dsimp [b]; rw [pow_succ]; ring
  have hcard : (Finset.univ : Finset (Fin (s+2))).card = s+2 := by simp
  rw [he, ← extract_monomial _ _ _ _ ha, ← (congrArg (· * (1+N+1)) hcard)]
  apply Writes.sum
  intro j _
  rw [show wt s j * b = c*(wt s j*k)*(z:ℤ)*(L:ℤ)^w by dsimp [b]; ring,
    show (j.val:ℤ)*((L:ℤ)*y) = (L:ℤ)*((j.val:ℤ)*y) by ring]
  have hb : 0 < weightBound s * A := Nat.mul_pos (by unfold weightBound; omega) hA
  have hw := h L M (weightBound s * A) hM hb (wt s j*k)
    (by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (bound_wt _ _) hk) z hz
  refine (hw.mono ?_ le_rfl).translate_single i _ ?_
  · rw [← mul_assoc C (weightBound s) A]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  · have hj : j.val ≤ (C * weightBound s + (s+2))*A :=
      j.isLt.le.trans ((Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ hA))
    simpa [Int.natAbs_mul] using Nat.mul_le_mul hj hy

theorem Efficient.down (i : σ) (ha : a.degree < s)
    (h : Efficient s (a + Finsupp.single i 1) w c C N) :
    Efficient s a (w+1) (scale s * (a i + 1 : ℤ) * c)
      (C * weightBound s + (s+2)) ((s+2)*(1+N+1)+(s+2)*(1+N+1)) := by
  intro L M A hM hA k hk z hz
  have hq : z / M ≤ M^w := Nat.div_le_of_le_mul (by rw [← pow_succ']; exact hz)
  have h₁ := h.multiply i ha L M A hM hA k hk (z/M) M hq le_rfl
  have h₂ := h.multiply i ha L M A hM hA k hk 1 (z % M) (Nat.one_le_pow _ _ hM) (Nat.mod_lt z hM).le
  have he : z = z/M*M+1*(z % M) := by rw [one_mul, Nat.div_add_mod']
  rw [he, Nat.cast_add, mul_add (_ : ℤ) _ _, add_mul (_ : ℤ) _ _, map_add]
  exact h₁.add h₂

theorem exists_efficient [Nonempty σ] (a : σ →₀ ℕ) (ha : a.degree < s) :
    ∃ (c : ℤ) (C N : ℕ), c ≠ 0 ∧ Efficient s a (s-a.degree) c C N := by
  obtain ⟨i⟩ := ‹Nonempty σ›
  have h (w : ℕ) (a : σ →₀ ℕ) (hw : a.degree + (w+1) = s) :
      ∃ (c : ℤ) (C N : ℕ), c ≠ 0 ∧ Efficient s a (w+1) c C N := by
    induction w generalizing a with
    | zero => exact ⟨1,1,1,one_ne_zero,efficient_top a hw⟩
    | succ w ih =>
      obtain ⟨c,C,N,hc,he⟩ := ih (a + Finsupp.single i 1) (by
        rw [map_add, Finsupp.degree_single]; omega)
      exact ⟨_,_,_,mul_ne_zero (mul_ne_zero (scale_ne_zero s) (by positivity)) hc,
        he.down i (by omega)⟩
  rw [show s - a.degree = (s-a.degree-1)+1 by omega]
  exact h _ a (by omega)

variable [Fintype σ]

structure UniformMonomials (σ : Type*) [DecidableEq σ] (s : ℕ) [NeZero s]
    (c₀ C N : ℕ) : Prop where
  pos : 0 < c₀
  cost : ∀ (a : Mon σ (s-1)) (L M : ℕ), 0 < M → ∀ z : ℤ, z.natAbs ≤ M^(s-a.val.degree) →
    Writes s L (C*M) N (monomial a.val ((c₀:ℤ)*z*(L:ℤ)^(s-a.val.degree)))

theorem exists_uniform_monomials (σ : Type*) [DecidableEq σ] [Nonempty σ] [Fintype σ]
    (s : ℕ) [NeZero s] : ∃ c₀ C N, UniformMonomials σ s c₀ C N := by
  have h (a : Mon σ (s-1)) := exists_efficient a.val
    (a.le.trans_lt (Nat.sub_one_lt (NeZero.ne s)))
  choose c C N hc he using h
  let c₀ := (∏ a, c a).natAbs
  have hp : 0 < c₀ := Nat.pos_of_ne_zero <| Int.natAbs_ne_zero.mpr <|
    Finset.prod_ne_zero_iff.mpr fun a _ => hc a
  have hd (a : Mon σ (s-1)) : c a ∣ (c₀:ℤ) :=
    Int.dvd_natAbs.mpr (Finset.dvd_prod_of_mem c (Finset.mem_univ a))
  choose k hk using hd
  let A (a : Mon σ (s-1)) := (k a).natAbs+1
  refine ⟨c₀, Finset.univ.sup (fun a => C a * A a), Finset.univ.sup N, hp, ?_⟩
  intro a L M hM z hz
  have hka : (k a*z.sign).natAbs ≤ A a := by
    rw [Int.natAbs_mul, Int.natAbs_sign]
    unfold A
    split <;> simp
  have h' := he a L M (A a) hM (Nat.succ_pos _) _ hka z.natAbs hz
  have eq : (c₀:ℤ)*z = c a*(k a*z.sign)*(z.natAbs:ℤ) := by
    rw [hk, mul_assoc (c a) (k a) z, mul_assoc, mul_assoc, Int.sign_mul_natAbs]
  rw [eq]
  exact h'.mono (Nat.mul_le_mul_right _ (Finset.le_sup (f:=fun a => C a * A a)
    (Finset.mem_univ a))) (Finset.le_sup (f:=N) (Finset.mem_univ a))

variable {c₀ : ℕ}

theorem UniformMonomials.writes (h : UniformMonomials σ s c₀ C N)
    (L M : ℕ) (hL : 0 < L) (hM : 0 < M) (p : MvPolynomial σ ℤ) (hp : p.totalDegree < s)
    (hd : ∀ a : Mon σ (s-1), (c₀:ℤ)*(L:ℤ)^(s-a.val.degree) ∣ p.coeff a.val)
    (hb : ∀ a : Mon σ (s-1), (p.coeff a.val).natAbs ≤ (L*M)^(s-a.val.degree)) :
    Writes s L (C*M) (Fintype.card (Mon σ (s-1))*N) p := by
  have hsum : p = ∑ a : Mon σ (s-1), monomial a.val (p.coeff a.val) := by
    simpa [fromCoeffs, coeffVec_apply] using
      (fromCoeffs_coeffVec (Nat.le_sub_one_of_lt hp)).symm
  rw [hsum, ← Finset.card_univ]
  apply Writes.sum
  intro a _
  obtain ⟨z,hz⟩ := hd a
  have hzb : z.natAbs ≤ M^(s-a.val.degree) := by
    have h₁ := hb a
    rw [hz, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
        Int.natAbs_natCast, mul_pow] at h₁
    refine Nat.le_of_mul_le_mul_left (le_trans ?_ h₁) (pow_pos hL _)
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ h.pos)
  rw [hz, mul_right_comm]
  exact h.cost a L M hM z hzb

end Singmaster.Transport
end

end Src160

section Src161

noncomputable section
namespace Singmaster.Transport
open MvPolynomial Singmaster.Graph OAI.NumberTheory.Transcendence.PolyAction
open scoped Pointwise

variable {σ : Type*} {s L M c₀ C N : ℕ} [NeZero s]

def Bounded (M : ℕ) (g : G σ s ℤ) : Prop :=
  ∀ r, (entry g r).natAbs ≤ M ^ step r

omit [NeZero s] in
theorem Bounded.mono {g : G σ s ℤ} {M' : ℕ} (h : Bounded M g) (hle : M ≤ M') :
    Bounded M' g := fun r => (h r).trans (Nat.pow_le_pow_left hle _)

omit [NeZero s] in
theorem Bounded.u {g : G σ s ℤ} (h : Bounded M g) (i : σ) : (g.u i).natAbs ≤ M := by
  simpa [step] using h (.inl i)

omit [NeZero s] in
theorem Bounded.poly {g : G σ s ℤ} (h : Bounded M g) (a : Mon σ (s-1)) :
    (g.poly.coeff a.val).natAbs ≤ M^(s-a.val.degree) := h (.inr a)

def hor (s : ℕ) [NeZero s] (u : σ → ℤ) : G σ s ℤ :=
  ⟨u,0,by simpa using Nat.pos_of_ne_zero (NeZero.ne s)⟩

@[simp] theorem hor_zero : hor s (0 : σ → ℤ) = 1 := rfl

theorem hor_add (u v : σ → ℤ) : hor s (u+v) = hor s u * hor s v := by
  apply G.ext <;> simp [hor]

def reduce (d : ℕ) : G σ s ℤ →* G σ s (ZMod d) := Graph.map (Int.castRingHom (ZMod d))

theorem reduce_entry (d : ℕ) (g : G σ s ℤ) (r : Root σ s) :
    entry (reduce d g) r = ↑(entry g r) := entry_map _ _ _

theorem reduce_eq_iff (d : ℕ) (g h : G σ s ℤ) :
    reduce d g = reduce d h ↔ ∀ r, (d:ℤ) ∣ entry h r - entry g r := by
  rw [← entry_injective.eq_iff, funext_iff]
  simp only [reduce_entry, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]

theorem entry_one {R : Type*} [CommRing R] (r : Root σ s) :
    entry (1 : G σ s R) r = 0 := by
  cases r <;> simp

theorem reduce_one_iff (d : ℕ) (g : G σ s ℤ) :
    reduce d g = 1 ↔ ∀ r, (d:ℤ) ∣ entry g r := by
  rw [eq_comm]
  simpa [entry_one] using (reduce_eq_iff d 1 g)

theorem reduce_of_dvd {d k : ℕ} (hd : d ∣ k) {g h : G σ s ℤ}
    (e : reduce k g = reduce k h) : reduce d g = reduce d h :=
  (reduce_eq_iff ..).mpr fun r => (show (d:ℤ) ∣ (k:ℤ) by exact_mod_cast hd).trans
    ((reduce_eq_iff ..).mp e r)

variable [DecidableEq σ]

theorem hor_word [Fintype σ] (u : σ → ℤ)
    (hd : ∀ i, (L:ℤ) ∣ u i) (hL : 0 < L) (hu : ∀ i, (u i).natAbs ≤ L*M) :
    hor s u ∈ letters σ s L M ^ Fintype.card σ := by
  let x (i : σ) : σ → ℤ := Pi.single i (u i)
  have hsum (X : Finset σ) : hor s (∑ i ∈ X, x i) ∈ letters σ s L M ^ X.card := by
    induction X using Finset.induction_on with
    | empty => simp
    | insert i X hi ih =>
      rw [Finset.card_insert_of_notMem hi, pow_succ', Finset.sum_insert hi, hor_add]
      apply Set.mul_mem_mul _ ih
      obtain ⟨t,ht⟩ := hd i
      have hb := hu i
      rw [ht,Int.natAbs_mul,Int.natAbs_natCast] at hb
      exact ⟨.inl i,t,Nat.le_of_mul_le_mul_left hb hL,by rw [← ht]; rfl⟩
  have h : (∑ i, x i) = u := by
    funext i
    simp only [Finset.sum_apply,x,Finset.sum_pi_single,Finset.mem_univ,ite_true]
  simpa [h] using hsum Finset.univ

variable [Fintype σ]

theorem hor_mem (u : σ → ℤ) : hor s u ∈ lattice σ s :=
  word_mem (hor_word (L:=1) (M:=Finset.univ.sup (fun i => (u i).natAbs)) u
    (by simp) one_pos (by
      intro i
      rw [one_mul]
      exact Finset.le_sup (f:=fun i => (u i).natAbs) (Finset.mem_univ i)))

theorem UniformMonomials.poly_mem (h : UniformMonomials σ s c₀ C N)
    (p : MvPolynomial σ ℤ) (hp : p.totalDegree < s)
    (hd : ∀ a : Mon σ (s-1), (c₀:ℤ) ∣ p.coeff a.val) :
    ∃ g ∈ lattice σ s, g.u = 0 ∧ g.poly = p := by
  let M := (Finset.univ.sup (fun a : Mon σ (s-1) => (p.coeff a.val).natAbs))+1
  have hb (a : Mon σ (s-1)) : (p.coeff a.val).natAbs ≤ (1*M)^(s-a.val.degree) := by
    rw [one_mul]
    refine le_trans (b:=M) ?_ (Nat.le_self_pow (step_pos (Sum.inr a : Root σ s)).ne' _)
    exact (Finset.le_sup (f:=fun a : Mon σ (s-1) => (p.coeff a.val).natAbs)
      (Finset.mem_univ a)).trans (Nat.le_succ _)
  obtain ⟨g,hg,hx⟩ := h.writes 1 M one_pos (Nat.succ_pos _) p hp (by simpa using hd) hb
  exact ⟨g,word_mem hg,hx⟩

theorem UniformMonomials.mem (h : UniformMonomials σ s c₀ C N)
    (g : G σ s ℤ) (hd : ∀ a : Mon σ (s-1), (c₀:ℤ) ∣ g.poly.coeff a.val) :
    g ∈ lattice σ s := by
  obtain ⟨x,hx,hxu,hxp⟩ := h.poly_mem g.poly g.degree_lt hd
  have h₁ : g = hor s g.u * x := by apply G.ext <;> simp [hor,hxu,hxp]
  rw [h₁]
  exact (lattice σ s).mul_mem (hor_mem _) hx

theorem UniformMonomials.mem_of_reduce (h : UniformMonomials σ s c₀ C N)
    {g x : G σ s ℤ} (hg : g ∈ lattice σ s) (he : reduce c₀ g = reduce c₀ x) :
    x ∈ lattice σ s := by
  have hx : g⁻¹*x ∈ lattice σ s := by
    apply h.mem
    have hh : reduce c₀ (g⁻¹*x) = 1 := by rw [map_mul,map_inv,he,inv_mul_cancel]
    exact fun a => (reduce_one_iff ..).mp hh (.inr a)
  simpa using (lattice σ s).mul_mem hg hx

theorem UniformMonomials.graph_mem (h : UniformMonomials σ s c₀ C N)
    (D : MvPolynomial σ ℤ) (u : σ → ℤ) :
    graph s ((c₀:ℤ) • D) u ∈ lattice σ s := by
  apply h.mem
  intro a
  have ha := a.le.trans_lt (Nat.sub_one_lt (NeZero.ne s))
  rw [graph_poly, coeff_trunc, ite_eq_left ha, map_smul, coeff_smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

def small (c₀ d : ℕ) (g : G σ s ℤ) : G σ s ℤ :=
  ofEntry fun r => entry g r % ((c₀*d:ℕ):ℤ)

omit [DecidableEq σ] in
theorem small_reduce (c₀ d : ℕ) (g : G σ s ℤ) :
    reduce (c₀*d) (small c₀ d g) = reduce (c₀*d) g := by
  apply (reduce_eq_iff ..).mpr
  intro r
  rw [small, entry_ofEntry]
  exact Int.modEq_iff_dvd.mp (Int.mod_modEq _ _)

theorem UniformMonomials.small_mem (h : UniformMonomials σ s c₀ C N)
    (d : ℕ) {g : G σ s ℤ} (hg : g ∈ lattice σ s) : small c₀ d g ∈ lattice σ s :=
  h.mem_of_reduce hg (reduce_of_dvd (dvd_mul_right ..) (small_reduce c₀ d g).symm)

omit [DecidableEq σ] in
theorem small_range {d : ℕ} (hc : 0 < c₀) (hd : 0 < d) (g : G σ s ℤ)
    (r : Root σ s) :
    0 ≤ entry (small c₀ d g) r ∧ entry (small c₀ d g) r < ((c₀*d:ℕ):ℤ) := by
  rw [small,entry_ofEntry]
  have h : 0 < ((c₀*d:ℕ):ℤ) := by positivity
  exact ⟨Int.emod_nonneg _ h.ne',Int.emod_lt_of_pos _ h⟩

end Singmaster.Transport
end

end Src161

section Src162

noncomputable section
namespace Singmaster.Roots
open Polynomial Finset

def node (a u : ℕ) : ℤ := (a : ℤ) + u

def grid (a U : ℕ) : ℤ[X] := ∏ u ∈ range U, (X - C (node a u))

theorem monic_grid (a U : ℕ) : (grid a U).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

@[simp] theorem natDegree_grid (a U : ℕ) : (grid a U).natDegree = U := by
  unfold grid
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]

theorem node_inj (a : ℕ) : Function.Injective (node a) := by
  intro u v h
  simp only [node, add_right_inj, Nat.cast_inj] at h
  exact h

@[simp] theorem eval_grid {u U : ℕ} (a : ℕ) (hu : u < U) :
    (grid a U).eval (node a u) = 0 := by
  unfold grid
  rw [eval_prod]
  exact prod_eq_zero (mem_range.mpr hu) (by simp)

theorem derivative_grid {u U : ℕ} (a : ℕ) (hu : u < U) :
    (derivative (grid a U)).eval (node a u) =
      ∏ j ∈ (range U).erase u, (node a u - node a j) := by
  unfold grid
  rw [← mul_prod_erase _ _ (mem_range.mpr hu), derivative_mul]
  simp [eval_prod]

theorem derivative_grid_ne_zero {u U : ℕ} (a : ℕ) (hu : u < U) :
    (derivative (grid a U)).eval (node a u) ≠ 0 := by
  rw [derivative_grid a hu]
  apply prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun h => (mem_erase.mp hj).1 ((node_inj a h).symm))

theorem grid_dvd_grid (a : ℕ) {n m : ℕ} (h : n ≤ m) : grid a n ∣ grid a m :=
  prod_dvd_prod_of_subset _ _ _ (range_mono h)

theorem map_falling_eval {R : Type*} [CommRing R] (φ : ℤ →+* R) (x : R) (n : ℕ) :
    ((grid 0 n).map φ).eval x = ∏ j : Fin n, (x - (j.val : R)) := by
  simp only [grid, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eval_prod,
    eval_sub, eval_X, eval_C]
  simp only [node, Nat.cast_zero, zero_add, map_natCast]
  exact (Fin.prod_univ_eq_prod_range (fun j : ℕ => x - (j : R)) n).symm

theorem exists_shift (a U : ℕ) (P : ℤ[X]) :
    ∃ t : ℕ, t ≤ U ∧ ∀ u < U, (P + C (t:ℤ)).eval (node a u) ≠ 0 := by
  let bad := (range U).image (fun u => (P.eval (node a u)).natAbs)
  have h : bad.card < (range (U + 1)).card := by
    have hb : bad.card ≤ (range U).card := card_image_le
    rw [card_range] at hb ⊢
    omega
  obtain ⟨t, ht, hbad⟩ := exists_mem_notMem_of_card_lt_card h
  refine ⟨t,Nat.le_of_lt_succ (mem_range.mp ht),?_⟩
  intro u hu he
  rw [eval_add, eval_C] at he
  apply hbad
  refine mem_image.mpr ⟨u,mem_range.mpr hu,?_⟩
  rw [eq_neg_of_add_eq_zero_left he, Int.natAbs_neg, Int.natAbs_natCast]

structure Star (a U : ℕ) where
  V : ℤ[X]
  t : ℕ
  small : t ≤ U
  defn : V = grid 0 (3*U) /ₘ grid a U + C (t:ℤ)
  good : ∀ u < U, V.eval (node a u) ≠ 0

def makeStar (a U : ℕ) : Star a U :=
  let h := exists_shift a U (grid 0 (3*U) /ₘ grid a U)
  ⟨_,h.choose,h.choose_spec.1,rfl,h.choose_spec.2⟩

namespace Star
variable {a U : ℕ} (S : Star a U)

def F : ℤ[X] := grid a U * S.V

theorem short : (S.F - grid 0 (3*U)).natDegree ≤ U := by
  have id : S.F - grid 0 (3*U) =
      grid a U * C (S.t:ℤ) - (grid 0 (3*U) %ₘ grid a U) := by
    rw [F,S.defn,modByMonic_eq_sub_mul_div]
    ring
  rw [id]
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ?_)
  · simp
  · simpa only [natDegree_grid] using
      natDegree_modByMonic_le (grid 0 (3*U)) (monic_grid a U)

theorem degree_V (hU : 0 < U) : S.V.natDegree = 2*U := by
  have hd : (grid 0 (3*U) /ₘ grid a U).natDegree = 2*U := by
    rw [natDegree_divByMonic _ (monic_grid a U),natDegree_grid,natDegree_grid]
    omega
  rw [S.defn,natDegree_add_eq_left_of_natDegree_lt (by rw [hd,natDegree_C]; omega),hd]

theorem monic_V (hU : 0 < U) : S.V.Monic := by
  rw [S.defn]
  apply Monic.add_of_left
  · have d : (grid a U).degree ≤ (grid 0 (3*U)).degree :=
      (degree_lt_degree (by simp; omega)).le
    exact (leadingCoeff_divByMonic_of_monic (monic_grid a U) d).trans (monic_grid 0 (3*U))
  · apply degree_lt_degree
    rw [natDegree_C, natDegree_divByMonic _ (monic_grid a U), natDegree_grid,natDegree_grid]
    omega

theorem monic_F (hU : 0 < U) : S.F.Monic := (monic_grid _ _).mul (S.monic_V hU)

theorem degree_F (hU : 0 < U) : S.F.natDegree = 3*U := by
  rw [F,natDegree_mul (monic_grid a U).ne_zero (S.monic_V hU).ne_zero,
    natDegree_grid,S.degree_V hU]
  omega

@[simp] theorem eval_F {u : ℕ} (hu : u < U) : S.F.eval (node a u) = 0 := by
  rw [F,eval_mul,eval_grid a hu,zero_mul]

theorem derivative_F {u : ℕ} (hu : u < U) :
    (derivative S.F).eval (node a u) =
      (derivative (grid a U)).eval (node a u) * S.V.eval (node a u) := by
  rw [F,derivative_mul,eval_add,eval_mul,eval_mul,eval_grid a hu,zero_mul,add_zero]

theorem simple {u : ℕ} (hu : u < U) : (derivative S.F).eval (node a u) ≠ 0 := by
  rw [S.derivative_F hu]
  exact mul_ne_zero (derivative_grid_ne_zero a hu) (S.good u hu)

end Star

end Singmaster.Roots
end

end Src162

section Src163

noncomputable section
namespace Singmaster.Roots
open Polynomial Finset

abbrev red (M : ℕ) : ℤ →+* ZMod M := Int.castRingHom (ZMod M)

def smallLift {M : ℕ} (f : (ZMod M)[X]) : ℤ[X] :=
  ∑ j ∈ f.support, monomial j ((f.coeff j).val : ℤ)

theorem coeff_smallLift {M : ℕ} (f : (ZMod M)[X]) (j : ℕ) :
    (smallLift f).coeff j = ((f.coeff j).val : ℤ) := by
  unfold smallLift
  rw [finsetSum_coeff, sum_eq_single j]
  · simp [coeff_monomial]
  · intro k _ hkj
    simp [coeff_monomial, hkj]
  · intro hj
    simp [notMem_support_iff.mp hj]

theorem degree_smallLift {M : ℕ} (f : (ZMod M)[X]) :
    (smallLift f).natDegree ≤ f.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_smallLift,coeff_eq_zero_of_natDegree_lt hj]
  simp

theorem map_smallLift {M : ℕ} [NeZero M] (f : (ZMod M)[X]) :
    (smallLift f).map (red M) = f := by
  ext j
  rw [coeff_map, coeff_smallLift, map_natCast, ZMod.natCast_zmod_val]

theorem smallLift_bounds {M : ℕ} [NeZero M] (f : (ZMod M)[X]) (j : ℕ) :
    0 ≤ (smallLift f).coeff j ∧ (smallLift f).coeff j < (M:ℤ) := by
  rw [coeff_smallLift]
  exact ⟨Int.natCast_nonneg _,by exact_mod_cast ZMod.val_lt _⟩

theorem map_red_eq_zero_iff {M : ℕ} {f : ℤ[X]} :
    f.map (red M) = 0 ↔ C (M:ℤ) ∣ f := by
  rw [C_dvd_iff_dvd_coeff, Polynomial.ext_iff]
  simp only [coeff_map, coeff_zero, red, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem isUnit_mod {G M : ℕ} (h : G.Coprime M) : IsUnit (G:ZMod M) :=
  ⟨ZMod.unitOfCoprime G h, ZMod.coe_unitOfCoprime G h⟩

def perturb {G M : ℕ} (h : G.Coprime M) (f : ℤ[X]) : ℤ[X] :=
  C (G:ℤ) * smallLift (C (↑(ZMod.unitOfCoprime G h)⁻¹ : ZMod M) * f.map (red M))

theorem perturb_bound {G M : ℕ} [NeZero M] (h : G.Coprime M) (hG : 0 < G)
    (f : ℤ[X]) (j : ℕ) :
    0 ≤ (perturb h f).coeff j ∧ (perturb h f).coeff j < (G:ℤ) * M := by
  unfold perturb
  rw [coeff_C_mul]
  exact ⟨mul_nonneg (by positivity) (smallLift_bounds _ _).1,
    mul_lt_mul_of_pos_left (smallLift_bounds _ _).2 (by positivity)⟩

theorem degree_perturb {G M : ℕ} (h : G.Coprime M) (f : ℤ[X]) :
    (perturb h f).natDegree ≤ f.natDegree :=
  (natDegree_C_mul_le _ _).trans ((degree_smallLift _).trans
    ((natDegree_C_mul_le _ _).trans natDegree_map_le))

theorem map_perturb {G M : ℕ} [NeZero M] (h : G.Coprime M) (f : ℤ[X]) :
    (perturb h f).map (red M) = f.map (red M) := by
  rw [perturb, Polynomial.map_mul, map_C, map_natCast, map_smallLift,
    ← ZMod.coe_unitOfCoprime G h, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem map_perturb_zero {G M : ℕ} (h : G.Coprime M) (f : ℤ[X]) :
    (perturb h f).map (red G) = 0 :=
  map_red_eq_zero_iff.mpr (dvd_mul_right _ _)

namespace Star
variable {a U G M : ℕ} (S : Star a U) (h : G.Coprime M)

def E : ℤ[X] := perturb h (S.F - grid 0 (3*U))
def sim : ℤ[X] := grid 0 (3*U) + S.E h

theorem degree_E : (S.E h).natDegree ≤ U :=
  (degree_perturb _ _).trans S.short

theorem degree_sim (hU : 0 < U) : (S.sim h).natDegree = 3*U := by
  have hd : (S.E h).natDegree < (grid 0 (3*U)).natDegree := by
    rw [natDegree_grid]
    exact (S.degree_E h).trans_lt (by omega)
  rw [sim,natDegree_add_eq_left_of_natDegree_lt hd,natDegree_grid]

theorem monic_sim (hU : 0 < U) : (S.sim h).Monic := by
  apply (monic_grid 0 (3*U)).add_of_left
  apply degree_lt_degree
  rw [natDegree_grid]
  exact (S.degree_E h).trans_lt (by omega)

theorem map_sim [NeZero M] : (S.sim h).map (red M) = S.F.map (red M) := by
  rw [sim, E, Polynomial.map_add, map_perturb, Polynomial.map_sub, add_sub_cancel]

theorem map_sim_G : (S.sim h).map (red G) = (grid 0 (3*U)).map (red G) := by
  rw [sim, E, Polynomial.map_add, map_perturb_zero, add_zero]

theorem divides_rem (hU : 0 < U) {m : ℕ} (hm : 3*U ≤ m) :
    C (G:ℤ) ∣ grid 0 m %ₘ S.sim h := by
  rw [← map_red_eq_zero_iff,map_modByMonic _ (S.monic_sim h hU),S.map_sim_G h]
  exact (modByMonic_eq_zero_iff_dvd ((monic_grid _ _).map _)).mpr
    (Polynomial.map_dvd _ (grid_dvd_grid _ hm))

def P (hU : 0 < U) {m : ℕ} (hm : 3*U ≤ m) : ℤ[X] :=
  (S.divides_rem h hU hm).choose

theorem P_spec (hU : 0 < U) {m : ℕ} (hm : 3*U ≤ m) :
    grid 0 m %ₘ S.sim h = C (G:ℤ) * S.P h hU hm :=
  (S.divides_rem h hU hm).choose_spec

theorem degree_P (hU : 0 < U) (hG : 0 < G) {m : ℕ} (hm : 3*U ≤ m) :
    (S.P h hU hm).natDegree < 3*U := by
  have hne : S.sim h ≠ 1 := by
    intro h1
    have h2 := S.degree_sim h hU
    rw [h1,natDegree_one] at h2
    omega
  have ht := natDegree_modByMonic_lt (grid 0 m) (S.monic_sim h hU) hne
  rw [S.P_spec h hU hm,S.degree_sim h hU,natDegree_C_mul (by positivity)] at ht
  exact ht

theorem eval_P {R : Type*} [CommRing R] (φ : ℤ →+* R)
    (hU : 0 < U) {m : ℕ} (hm : 3*U ≤ m) {t : R}
    (ht : ((S.sim h).map φ).eval t = 0) :
    (∏ j : Fin m, (t - (j.val:R))) = (G:R) * ((S.P h hU hm).map φ).eval t := by
  rw [← map_falling_eval φ t m]
  have he := eval₂_modByMonic_eq_self_of_root (p:=grid 0 m) ((eval_map φ t).symm.trans ht)
  rw [S.P_spec h hU hm,eval₂_eq_eval_map,eval₂_eq_eval_map,
    Polynomial.map_mul,map_C,map_natCast,eval_mul,eval_C] at he
  exact he.symm

end Star

end Singmaster.Roots
end

end Src163

section Src164

noncomputable section
namespace Singmaster.Roots
open Polynomial Finset

theorem left_factorial (a u : ℕ) :
    ∏ j ∈ range u, (node a u - node a j) = (u.factorial : ℤ) := by
  rw [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod,
    ← prod_range_reflect (fun j : ℕ => node a u - node a j) u]
  apply prod_congr rfl
  intro j hj
  have h := mem_range.mp hj
  simp only [node]
  omega

theorem num_factorial (a u U : ℕ) (hu : u < U) :
    (∏ j ∈ (range U).erase u, (node a u - node a j)).natAbs =
      u.factorial * (U - 1 - u).factorial := by
  induction U with
  | zero => omega
  | succ n ih =>
    rw [range_add_one]
    by_cases he : n = u
    · subst n
      rw [erase_insert notMem_range_self,left_factorial,Int.natAbs_natCast]
      simp
    · have hlu : u < n := by omega
      have hn : n ∉ (range n).erase u := by simp
      rw [erase_insert_of_ne he,prod_insert hn,Int.natAbs_mul,ih hlu]
      have hab : (node a u - node a n).natAbs = n-u := by unfold node; omega
      rw [hab,Nat.add_sub_cancel,show n-u=(n-1-u)+1 by omega,Nat.factorial_succ]
      ring

theorem denominator_dvd (a : ℕ) {u U : ℕ} (hu : u < U) :
    (derivative (grid a U)).eval (node a u) ∣ ((U-1).factorial : ℤ) := by
  rw [derivative_grid a hu, ← Int.natAbs_dvd_natAbs,
    num_factorial a u U hu, Int.natAbs_natCast]
  exact Nat.factorial_mul_factorial_dvd_factorial (by omega)

def omitNode (a U u : ℕ) : ℤ[X] :=
  ∏ j ∈ (range U).erase u, (X - C (node a j))

theorem omit_degree (a : ℕ) {u U : ℕ} (hu : u < U) :
    (omitNode a U u).natDegree = U - 1 := by
  unfold omitNode
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one,
    card_erase_of_mem (mem_range.mpr hu),card_range]

theorem omit_own (a : ℕ) {u U : ℕ} (hu : u < U) :
    (omitNode a U u).eval (node a u) = (derivative (grid a U)).eval (node a u) := by
  rw [derivative_grid a hu,omitNode,eval_prod]
  simp only [eval_sub,eval_X,eval_C]

theorem omit_other (a : ℕ) {u U j : ℕ} (hu : u < U) (hne : u ≠ j) :
    (omitNode a U j).eval (node a u) = 0 := by
  rw [omitNode, eval_prod]
  exact prod_eq_zero (mem_erase.mpr ⟨hne,mem_range.mpr hu⟩) (by simp)

def interpolate (a U : ℕ) (c : ℤ) (f : ℕ → ℤ) : ℤ[X] :=
  ∑ u ∈ range U,
    C (c / (derivative (grid a U)).eval (node a u) * f u) * omitNode a U u

theorem degree_interpolate (a U : ℕ) (c : ℤ) (f : ℕ → ℤ) :
    (interpolate a U c f).natDegree ≤ U-1 := by
  apply natDegree_sum_le_of_forall_le
  intro u hu
  exact (natDegree_C_mul_le _ _).trans (omit_degree a (mem_range.mp hu)).le

theorem eval_interpolate (a : ℕ) {u U : ℕ} (hu : u < U) {c : ℤ}
    (hc : ((U-1).factorial:ℤ) ∣ c) (f : ℕ → ℤ) :
    (interpolate a U c f).eval (node a u) = c * f u := by
  rw [interpolate,eval_finsetSum,sum_eq_single_of_mem u (mem_range.mpr hu)]
  · rw [eval_mul,eval_C,omit_own a hu,mul_comm (_ * f u),← mul_assoc,
      Int.mul_ediv_cancel' ((denominator_dvd a hu).trans hc)]
  · intro j _ hj
    rw [eval_mul,omit_other a hu (Ne.symm hj),mul_zero]

end Singmaster.Roots
end

end Src164

section Src165

noncomputable section
namespace Singmaster.Roots
open Polynomial Finset

def raw (c e e' : ℤ) (P : ℤ[X]) : ℤ[X] := C c * (C e * X + C e' * P)

def val (a : ℕ) (e e' : ℤ) (y : ℕ → ℤ) (u : ℕ) : ℤ :=
  e * node a u + e' * y u

namespace Star

variable {a U G M m : ℕ} (S : Star a U) (h : G.Coprime M)

def bad : ℕ := ∏ u ∈ range U, ((derivative S.F).eval (node a u)).natAbs

theorem bad_pos : 0 < S.bad := by
  apply prod_pos
  intro u hu
  exact Int.natAbs_pos.mpr (S.simple (mem_range.mp hu))

def Good (M : ℕ) : Prop :=
  ∀ u < U, IsUnit (red M ((derivative S.F).eval (node a u)))

theorem good_of_coprime (hc : S.bad.Coprime M) : S.Good M := by
  intro u hu
  apply isUnit_of_dvd_unit _ (isUnit_mod hc)
  rw [← map_natCast (red M)]
  apply outerBase_map_dvd
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact dvd_prod_of_mem _ (mem_range.mpr hu)

theorem good_power {ℓ : ℕ} (hℓ : ℓ.Prime) (hbad : ¬ ℓ ∣ S.bad) (b : ℕ) :
    S.Good (ℓ ^ b) :=
  S.good_of_coprime ((hℓ.coprime_iff_not_dvd.mpr hbad).symm.pow_right b)

theorem good_V (hS : S.Good M) {u : ℕ} (hu : u < U) :
    IsUnit (red M (S.V.eval (node a u))) := by
  have ht := hS u hu
  rw [S.derivative_F hu,map_mul] at ht
  exact isUnit_of_dvd_unit (dvd_mul_left _ _) ht

theorem good_grid (hS : S.Good M) {u : ℕ} (hu : u < U) :
    IsUnit (red M ((derivative (grid a U)).eval (node a u))) := by
  have ht := hS u hu
  rw [S.derivative_F hu,map_mul] at ht
  exact isUnit_of_dvd_unit (dvd_mul_right _ _) ht

theorem good_diff (hS : S.Good M) {u j : ℕ} (hu : u < U) (hj : j < U) (hne : u ≠ j) :
    IsUnit (red M (node a u) - red M (node a j)) := by
  have ht := S.good_grid hS hu
  rw [derivative_grid a hu,outerBase_map_prod] at ht
  rw [← map_sub]
  exact isUnit_of_dvd_unit (dvd_prod_of_mem (fun i => red M (node a u - node a i)) (mem_erase.mpr ⟨hne.symm,mem_range.mpr hj⟩)) ht

theorem grid_dvd_of_vanish (hS : S.Good M) {P : (ZMod M)[X]}
    (hv : ∀ u < U, P.eval (red M (node a u)) = 0) :
    (grid a U).map (red M) ∣ P := by
  simp only [grid, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  apply prod_dvd_of_coprime
  · intro u hu j hj hne
    exact isCoprime_X_sub_C_of_isUnit_sub
      (S.good_diff hS (mem_range.mp hu) (mem_range.mp hj) hne)
  · intro u hu
    exact dvd_iff_isRoot.mpr (hv u (mem_range.mp hu))

theorem eval_P_red [NeZero M] (hU : 0 < U) (hm : 3*U ≤ m) {u : ℕ} (hu : u < U)
    {N y : ℤ} (hN : red M N = (G:ZMod M))
    (hy : (grid 0 m).eval (node a u) = N*y) :
    ((S.P h hU hm).map (red M)).eval (red M (node a u)) = red M y := by
  have ht : ((S.sim h).map (red M)).eval (red M (node a u)) = 0 := by
    rw [S.map_sim h,eval_map_apply,S.eval_F hu,map_zero]
  have hh := S.eval_P h (red M) hU hm ht
  rw [← map_falling_eval (red M) _ m,eval_map_apply,hy,map_mul,hN] at hh
  exact (isUnit_mod h).mul_left_cancel hh.symm

theorem raw_match [NeZero M] (hU : 0 < U) (hm : 3*U ≤ m)
    {N c : ℤ} (hN : red M N = (G:ZMod M)) (hc : ((U-1).factorial:ℤ) ∣ c)
    (e e' : ℤ) (y : ℕ → ℤ) (hy : ∀ u < U, (grid 0 m).eval (node a u) = N * y u)
    {u : ℕ} (hu : u < U) :
    ((raw c e e' (S.P h hU hm)).map (red M)).eval (red M (node a u)) =
      ((interpolate a U c (val a e e' y)).map (red M)).eval (red M (node a u)) := by
  rw [eval_map_apply,eval_map_apply,eval_interpolate a hu hc]
  simp only [raw, eval_mul,eval_C,eval_add,eval_X,val,map_mul,map_add]
  rw [← eval_map_apply, S.eval_P_red h hU hm hu hN (hy _ hu)]

def denom (M : ℕ) := smallLift (S.V.map (red M))

theorem denom_map [NeZero M] : (S.denom M).map (red M) = S.V.map (red M) :=
  map_smallLift _

theorem denom_degree (hU : 0 < U) : (S.denom M).natDegree ≤ 2*U :=
  (degree_smallLift _).trans (natDegree_map_le.trans (S.degree_V hU).le)

def adjust (a U M : ℕ) (H H' : ℤ[X]) :=
  smallLift ((H' - H).map (red M) /ₘ (grid a U).map (red M))

theorem adjust_spec [NeZero M] (hS : S.Good M) {H H' : ℤ[X]}
    (hval : ∀ u < U, (H'.map (red M)).eval (red M (node a u)) =
      (H.map (red M)).eval (red M (node a u))) :
    (grid a U).map (red M) * (adjust a U M H H').map (red M) =
      (H' - H).map (red M) := by
  have hd : (grid a U).map (red M) ∣ (H' - H).map (red M) := by
    apply S.grid_dvd_of_vanish hS
    intro u hu
    rw [Polynomial.map_sub,eval_sub,hval u hu, sub_self]
  rw [adjust,map_smallLift]
  obtain ⟨P,hP⟩ := hd
  rw [hP, mul_divByMonic_cancel_left _ ((monic_grid _ _).map _)]

theorem adjust_degree [Nontrivial (ZMod M)] {H H' : ℤ[X]} :
    (adjust a U M H H').natDegree ≤ max H'.natDegree H.natDegree - U := by
  apply (degree_smallLift _).trans
  rw [natDegree_divByMonic _ ((monic_grid a U).map _)]
  have hde : ((grid a U).map (red M)).natDegree = U := by
    rw [((monic_grid a U).natDegree_map _),natDegree_grid]
  rw [hde]
  exact Nat.sub_le_sub_right (natDegree_map_le.trans (natDegree_sub_le _ _)) _

def num (H H' : ℤ[X]) := S.denom M * H' - adjust a U M H H' * S.sim h

theorem num_map [NeZero M] (hS : S.Good M) {H H' : ℤ[X]}
    (hval : ∀ u < U, (H'.map (red M)).eval (red M (node a u)) =
      (H.map (red M)).eval (red M (node a u))) :
    (S.num h H H').map (red M) = (S.V * H).map (red M) := by
  have he := S.adjust_spec hS hval
  rw [Polynomial.map_sub] at he
  rw [num, Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul, S.denom_map,
    S.map_sim h,F,Polynomial.map_mul,Polynomial.map_mul]
  linear_combination -S.V.map (red M) * he

theorem num_eval {R : Type*} [CommRing R] (φ : ℤ →+* R) (H H' : ℤ[X])
    {t : R} (ht : ((S.sim h).map φ).eval t = 0) :
    ((S.num h H H').map φ).eval t =
      ((S.denom M).map φ).eval t * (H'.map φ).eval t := by
  rw [num,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
    eval_sub,eval_mul,eval_mul,ht,mul_zero,sub_zero]

theorem degree_raw (hU : 0 < U) (hG : 0 < G) (hm : 3*U ≤ m) (c e e' : ℤ) :
    (raw c e e' (S.P h hU hm)).natDegree ≤ 3*U-1 := by
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_C_mul_le _ _).trans ?_) ((natDegree_C_mul_le _ _).trans ?_)
  · rw [natDegree_X]; omega
  · have := S.degree_P h hU hG hm
    omega

theorem degree_num [Nontrivial (ZMod M)] (hU : 0 < U) {H H' : ℤ[X]}
    (h₁ : H.natDegree ≤ 3*U-1) (h₂ : H'.natDegree ≤ 3*U-1) :
    (S.num h H H').natDegree ≤ 5*U-1 := by
  apply (natDegree_sub_le _ _).trans
  refine max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
  · have hh := S.denom_degree (M:=M) hU
    omega
  · have hh := adjust_degree (a:=a) (M:=M) (U:=U) (H:=H) (H':=H')
    rw [S.degree_sim h hU]
    omega

end Star

structure Chart where
  F : ℤ[X]
  V : ℤ[X]
  J : ℤ[X]

namespace Chart
variable (D : Chart)

def A := D.V * D.F
def Q := D.J * derivative D.F
def D₁ := derivative D.A

theorem derivative_eval {R : Type*} [CommRing R] (φ : ℤ →+* R) {t : R}
    (ht : (D.F.map φ).eval t = 0) :
    (D.D₁.map φ).eval t = (D.V.map φ).eval t * ((derivative D.F).map φ).eval t := by
  rw [D₁,A,derivative_mul,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
    eval_add,eval_mul,eval_mul,ht,mul_zero,zero_add]

theorem root_eval {R : Type*} [CommRing R] (φ : ℤ →+* R) {t : R}
    (ht : (D.F.map φ).eval t = 0) : (D.A.map φ).eval t = 0 := by
  rw [A,Polynomial.map_mul,eval_mul,ht,mul_zero]

theorem value_eval {R : Type*} [CommRing R] (φ : ℤ →+* R) {t y : R}
    (ht : (D.F.map φ).eval t = 0) (hy : (D.J.map φ).eval t = (D.V.map φ).eval t * y) :
    (D.Q.map φ).eval t = (D.D₁.map φ).eval t * y := by
  rw [Q,D.derivative_eval φ ht,Polynomial.map_mul,eval_mul,hy]
  ring

theorem derivative_unit {R : Type*} [CommRing R] (φ : ℤ →+* R) {t : R}
    (ht : (D.F.map φ).eval t = 0) (hV : IsUnit ((D.V.map φ).eval t))
    (hd : IsUnit (((derivative D.F).map φ).eval t)) : IsUnit ((D.D₁.map φ).eval t) := by
  rw [D.derivative_eval φ ht]
  exact hV.mul hd

theorem degrees {U : ℕ} (hf : D.F.natDegree ≤ 3*U)
    (hv : D.V.natDegree ≤ 2*U) (hj : D.J.natDegree ≤ 5*U) :
    D.A.natDegree ≤ 5*U ∧ D.Q.natDegree ≤ 8*U := by
  constructor
  · exact natDegree_mul_le.trans (by omega)
  · have := natDegree_derivative_le D.F
    exact natDegree_mul_le.trans (by omega)

end Chart

namespace Star
variable {a U G M m : ℕ} (S : Star a U) (h : G.Coprime M)

def base (H : ℤ[X]) : Chart := ⟨S.F, S.V, S.V * H⟩
def aux (H H' : ℤ[X]) : Chart := ⟨S.sim h,S.denom M,S.num h H H'⟩

theorem base_eq {u : ℕ} (hu : u < U) (H : ℤ[X]) :
    (S.base H).Q.eval (node a u) =
      (S.base H).D₁.eval (node a u) * H.eval (node a u) := by
  simp only [base,Chart.Q,Chart.D₁,Chart.A,derivative_mul,eval_add,eval_mul,S.eval_F hu]
  ring

theorem base_unit (hS : S.Good M) {u : ℕ} (hu : u < U) (H : ℤ[X]) :
    IsUnit (red M ((S.base H).D₁.eval (node a u))) := by
  simp only [base,Chart.D₁,Chart.A,derivative_mul,eval_add,eval_mul,S.eval_F hu,
    mul_zero,zero_add,map_mul]
  exact (S.good_V hS hu).mul (hS u hu)

theorem aux_eq {R : Type*} [CommRing R] (φ : ℤ →+* R) (H H' : ℤ[X])
    {t : R} (ht : ((S.sim h).map φ).eval t = 0) :
    ((S.aux h H H').Q.map φ).eval t =
      ((S.aux h H H').D₁.map φ).eval t * (H'.map φ).eval t :=
  (S.aux h H H').value_eval φ ht (S.num_eval h φ H H' ht)

theorem aux_A [NeZero M] (H H' : ℤ[X]) :
    (S.aux h H H').A.map (red M) = (S.base H).A.map (red M) := by
  simp only [aux,base,Chart.A,Polynomial.map_mul,S.map_sim h,S.denom_map]

theorem aux_D₁ [NeZero M] (H H' : ℤ[X]) :
    (S.aux h H H').D₁.map (red M) = (S.base H).D₁.map (red M) := by
  rw [Chart.D₁,Chart.D₁,← derivative_map,← derivative_map,S.aux_A]

theorem aux_Q [NeZero M] (hS : S.Good M) {H H' : ℤ[X]}
    (hval : ∀ u < U, (H'.map (red M)).eval (red M (node a u)) =
      (H.map (red M)).eval (red M (node a u))) :
    (S.aux h H H').Q.map (red M) = (S.base H).Q.map (red M) := by
  unfold aux base Chart.Q
  dsimp only
  rw [Polynomial.map_mul,S.num_map h hS hval,← derivative_map,S.map_sim h,
    derivative_map,← Polynomial.map_mul]

end Star

end Singmaster.Roots
end

end Src165

section Src166

noncomputable section
namespace Singmaster.Roots
open Polynomial Finset

section Nil
variable {R T : Type*} [CommRing R] [CommRing T] (φ : R →+* T)
variable {b : ℕ} {t : T} {x : R}

theorem nil_eval (h : (t - φ x)^b = 0) (P : R[X]) (hP : P.eval x = 0) :
    ((P.map φ).eval t)^b = 0 := by
  have hh := pow_dvd_pow_of_dvd (sub_dvd_eval_sub t (φ x) (P.map φ)) b
  rw [eval_map_apply, hP, map_zero, sub_zero, h, zero_dvd_iff] at hh
  exact hh

def mask (b : ℕ) (P : R[X]) := 1 - (1 - P^b)^b

theorem mask_zero (h : (t - φ x)^b = 0) (P : R[X])
    (hP : P.eval x = 0) : ((mask b P).map φ).eval t = 0 := by
  simp only [mask, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_one, eval_sub,
    eval_one, eval_pow, nil_eval φ h P hP, sub_zero, one_pow, sub_self]

theorem mask_one (h : (t - φ x)^b = 0) (P : R[X]) (hP : P.eval x = 1) :
    ((mask b P).map φ).eval t = 1 := by
  have he := nil_eval φ h (1-P^b) (by rw [eval_sub,eval_one,eval_pow,hP,one_pow,sub_self])
  rw [mask,Polynomial.map_sub,Polynomial.map_one,eval_sub,eval_one,
    Polynomial.map_pow,eval_pow,he,sub_zero]

def localInv (b : ℕ) (x : R) (D : R[X]) : R[X] :=
  C (Ring.inverse (D.eval x)) * ∑ j ∈ range b, (1 - D * C (Ring.inverse (D.eval x)))^j

theorem localInv_spec (h : (t - φ x)^b = 0) (D : R[X]) (hD : IsUnit (D.eval x)) :
    (D.map φ).eval t * ((localInv b x D).map φ).eval t = 1 := by
  let E := 1 - D * C (Ring.inverse (D.eval x))
  have he := nil_eval φ h E (by
    rw [show E = _ from rfl,eval_sub,eval_one,eval_mul,eval_C,
      Ring.mul_inverse_cancel _ hD, sub_self])
  have hs : D * localInv b x D = 1 - E^b := by
    rw [localInv,← mul_assoc]
    change _ * ∑ j ∈ range b, E^j = _
    conv_lhs =>
      lhs
      rw [← sub_sub_cancel (1:R[X]) (D * C (Ring.inverse (D.eval x)))]
    exact mul_neg_geom_sum E b
  rw [← eval_mul,← Polynomial.map_mul,hs,Polynomial.map_sub,Polynomial.map_one,
    Polynomial.map_pow,eval_sub,eval_one,eval_pow,he,sub_zero]

theorem ringInverse_unique {a z : T} (he : a * z = 1) : Ring.inverse a = z :=
  (IsUnit.of_mul_eq_one _ he).mul_left_cancel
    ((Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ he)).trans he.symm)

theorem map_inverse (a : R) (ha : IsUnit a) : φ (Ring.inverse a) = Ring.inverse (φ a) :=
  (ringInverse_unique (by rw [← map_mul, Ring.mul_inverse_cancel _ ha,map_one])).symm

theorem localInv_eq (h : (t - φ x)^b = 0) (D : R[X]) (hD : IsUnit (D.eval x)) :
    ((localInv b x D).map φ).eval t = Ring.inverse ((D.map φ).eval t) :=
  (ringInverse_unique (localInv_spec φ h D hD)).symm

end Nil

variable {a U N M G b u : ℕ} {R : Type*} [CommRing R] (φ : ZMod N →+* R)

def sel (a U N i : ℕ) : (ZMod N)[X] :=
  C (Ring.inverse (red N ((derivative (grid a U)).eval (node a i)))) *
    (omitNode a U i).map (red N)

theorem sel_self {S : Star a U} (hS : S.Good N) (hu : u < U) :
    (sel a U N u).eval (red N (node a u)) = 1 := by
  rw [sel,eval_mul,eval_C,eval_map_apply,omit_own a hu]
  exact Ring.inverse_mul_cancel _ (S.good_grid hS hu)

theorem sel_other {i : ℕ} (hu : u < U) (h : u ≠ i) :
    (sel a U N i).eval (red N (node a u)) = 0 := by
  rw [sel,eval_mul,eval_map_apply,omit_other a hu h,map_zero,mul_zero]

def patch (a U b : ℕ) (f : ℕ → (ZMod N)[X]) :=
  ∑ i ∈ range U, mask b (sel a U N i) * f i

theorem patch_eval {S : Star a U} (hS : S.Good N) (hu : u < U)
    (f : ℕ → (ZMod N)[X]) {t : R} (ht : (t - φ (red N (node a u)))^b = 0) :
    ((patch a U b f).map φ).eval t = ((f u).map φ).eval t := by
  rw [patch, Polynomial.map_sum, eval_finsetSum, sum_eq_single_of_mem u (mem_range.mpr hu)]
  · rw [Polynomial.map_mul, eval_mul, mask_one φ ht _ (sel_self hS hu),one_mul]
  · intro i _ hne
    rw [Polynomial.map_mul, eval_mul, mask_zero φ ht _ (sel_other hu hne.symm), zero_mul]

def correct (a U b : ℕ) (F : ℤ[X]) (f : ℕ → (ZMod N)[X]) : ℤ[X] :=
  smallLift (patch a U b f %ₘ F.map (red N))

theorem correct_eval [NeZero N] {S : Star a U} (hS : S.Good N)
    (hu : u < U) {F : ℤ[X]} {t : R} (hF : (F.map (φ.comp (red N))).eval t = 0)
    (ht : (t - φ (red N (node a u)))^b = 0) (f : ℕ → (ZMod N)[X]) :
    ((correct a U b F f).map (φ.comp (red N))).eval t = ((f u).map φ).eval t := by
  rw [correct, ← Polynomial.map_map, map_smallLift, eval_map]
  rw [← Polynomial.map_map, eval_map] at hF
  rw [eval₂_modByMonic_eq_self_of_root hF,eval₂_eq_eval_map]
  exact patch_eval φ hS hu f ht

theorem correct_degree [Nontrivial (ZMod N)] (a U b : ℕ) {F : ℤ[X]} (hm : F.Monic)
    (hd : 0 < F.natDegree) (f : ℕ → (ZMod N)[X]) :
    (correct a U b F f).natDegree < F.natDegree := by
  have he : (F.map (red N)).natDegree = F.natDegree := hm.natDegree_map _
  have hn : F.map (red N) ≠ 1 := by
    intro h
    rw [h, natDegree_one] at he
    omega
  exact (degree_smallLift _).trans_lt
    ((natDegree_modByMonic_lt _ (hm.map (red N)) hn).trans_le he.le)

theorem correct_bounds [NeZero N] (a U b : ℕ) (F : ℤ[X]) (f : ℕ → (ZMod N)[X]) (j : ℕ) :
    0 ≤ (correct a U b F f).coeff j ∧ (correct a U b F f).coeff j < (N:ℤ) :=
  smallLift_bounds _ _

def onX (a N : ℕ) (e : ℤ) (l i : ℕ) : (ZMod N)[X] :=
  (C (red N e) * (C (red N (node a i)) - X))^l

def onW (a N b : ℕ) (e : ℤ) (l : ℕ) (D D' : ℤ[X]) (i : ℕ) : (ZMod N)[X] :=
  (C (red N e) * (C (Ring.inverse (red N (D.eval (node a i)))) -
    localInv b (red N (node a i)) (D'.map (red N))))^l

theorem correct_X [NeZero N] {S : Star a U} (hS : S.Good N)
    (hu : u < U) {F : ℤ[X]} {t : R} (hF : (F.map (φ.comp (red N))).eval t = 0)
    (ht : (t - φ (red N (node a u)))^b = 0) (e : ℤ) (l : ℕ) :
    ((correct a U b F (onX a N e l)).map (φ.comp (red N))).eval t =
      (φ (red N e) * (φ (red N (node a u)) - t))^l := by
  rw [correct_eval φ hS hu hF ht,onX, Polynomial.map_pow,Polynomial.map_mul,
    Polynomial.map_sub,map_C,map_C,map_X,eval_pow,eval_mul,eval_sub,eval_C,eval_C,eval_X]

theorem correct_W [NeZero N] {S : Star a U} (hS : S.Good N)
    (hu : u < U) {F : ℤ[X]} {t : R} (hF : (F.map (φ.comp (red N))).eval t = 0)
    (ht : (t - φ (red N (node a u)))^b = 0) (e : ℤ) (l : ℕ) (D D' : ℤ[X])
    (hD : IsUnit (red N (D.eval (node a u)))) (hD' : IsUnit (red N (D'.eval (node a u)))) :
    ((correct a U b F (onW a N b e l D D')).map (φ.comp (red N))).eval t =
      (φ (red N e) * (Ring.inverse (φ (red N (D.eval (node a u)))) -
       Ring.inverse ((D'.map (φ.comp (red N))).eval t)))^l := by
  have hu' : IsUnit ((D'.map (red N)).eval (red N (node a u))) := by
    rw [eval_map_apply]
    exact hD'
  rw [correct_eval φ hS hu hF ht,onW,Polynomial.map_pow,Polynomial.map_mul,
    Polynomial.map_sub,map_C,map_C,eval_pow,eval_mul,eval_sub,eval_C,eval_C,
    map_inverse φ _ hD,localInv_eq φ ht _ hu',Polynomial.map_map]

theorem unit_change_power {ℓ r : ℕ} [Fact ℓ.Prime] {z : ℤ} (hr : 0 < r)
    (hz : IsUnit (red (ℓ^r) z)) (k : ℕ) : IsUnit (red (ℓ^k) z) := by
  let φ₀ := ZMod.castHom (dvd_pow_self ℓ hr.ne') (ZMod ℓ)
  have hn : red ℓ z ≠ 0 := by
    rw [RingHom.ext_int (red ℓ) (φ₀.comp (red (ℓ^r)))]
    exact (hz.map φ₀).ne_zero
  have hco : z.natAbs.Coprime ℓ := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd (Fact.out : ℓ.Prime)).mpr
    intro hd
    apply hn
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd z ℓ).mpr
      (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd))
  apply isUnit_of_dvd_unit _ (isUnit_mod (hco.pow_right k))
  rw [← map_natCast (red (ℓ^k))]
  exact outerBase_map_dvd _ (Int.dvd_natAbs.mpr (dvd_refl z))

namespace Star
variable {ℓ r : ℕ} [Fact ℓ.Prime] (S : Star a U) (h : G.Coprime (ℓ^r))

theorem aux_unit (hr : 0 < r) (hbad : ¬ ℓ ∣ S.bad) (hu : u < U)
    (H H' : ℤ[X]) (k : ℕ) :
    IsUnit (red (ℓ^k) ((S.aux h H H').D₁.eval (node a u))) := by
  apply unit_change_power hr
  rw [← eval_map_apply,S.aux_D₁,eval_map_apply]
  exact S.base_unit (S.good_power Fact.out hbad r) hu H

theorem all_matches_W (hr : 0 < r) (hbad : ¬ ℓ ∣ S.bad) (hu : u < U)
    (ψ : ZMod (ℓ^b) →+* R) {t : R}
    (hF : ((S.sim h).map (ψ.comp (red (ℓ^b)))).eval t = 0)
    (ht : (t - ψ (red (ℓ^b) (node a u)))^b = 0) (e : ℤ) (l : ℕ) (H H' : ℤ[X]) :
    ((correct a U b (S.sim h)
      (onW a (ℓ^b) b e l (S.base H).D₁ (S.aux h H H').D₁)).map
        (ψ.comp (red (ℓ^b)))).eval t =
      (ψ (red (ℓ^b) e) * (Ring.inverse (ψ (red (ℓ^b) ((S.base H).D₁.eval (node a u)))) -
       Ring.inverse (((S.aux h H H').D₁.map (ψ.comp (red (ℓ^b)))).eval t)))^l :=
  correct_W ψ (S.good_power Fact.out hbad b) hu hF ht e l _ _
    (S.base_unit (S.good_power Fact.out hbad b) hu H) (S.aux_unit h hr hbad hu H H' b)

end Star

end Singmaster.Roots
end

end Src166
