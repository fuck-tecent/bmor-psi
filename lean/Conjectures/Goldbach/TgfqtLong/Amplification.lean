import Conjectures.Goldbach.TgfqtLong.SignedTraces

/-!
# Amplification by repeated sections

Combine one-variable bounds with orthogonality on the intervening rows.
High powers of the sum with a common sign yield the square-root estimate.
-/

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open Polynomial UniqueFactorizationMonoid Shift
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

variable [Fintype K] (ψ : AddChar K ℂ)

theorem one_weil [DecidableEq K] (ho : Odd (Fintype.card K)) {f : K[X]}
    (hm : f.Monic) (hs : f.Separable) (hd : 0 < f.natDegree) :
    ‖∑ x : K, (quadraticChar K (f.eval x):ℂ)‖ ≤
      (f.natDegree:ℝ) * Real.sqrt (Fintype.card K) := by
  let S := (normalizedFactors f).toFinset
  have hp : nice S := by
    intro P hP
    obtain ⟨hi,hM,_⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp
      (Multiset.mem_toFinset.mp hP)
    exact ⟨hM,hi⟩
  have he : full S = f := by
    have hnd := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs.squarefree
    have hh := leadingCoeff_mul_prod_normalizedFactors f
    rw [hm.leadingCoeff,map_one,one_mul] at hh
    unfold full S
    rw [prod_eq_multiset_prod,Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr hnd]
    simpa using hh
  have hn : S.Nonempty := by
    by_contra! h
    rw [h,full,prod_empty] at he
    simp [← he] at hd
  have hb := Euler.monic_bound ho hp hn 1
  rw [← (Euler.prod_props hp hn).2.2.1,he,Nat.choose_one_right,pow_one] at hb
  have hlog := Euler.log_relation f 1 (by decide)
  simp [Euler.coeffA_zero] at hlog
  have hf := Euler.orbit_sum (L:=K) ho f
  simp only [Module.finrank_self,aeval_def,Algebra.algebraMap_self,eval₂_id] at hf
  rwa [← hf,← hlog]

def art (p : ℕ) (z : K) := X^p - (X - C z)

omit [Fintype K] in
theorem art_props [CharP K p] (z : K) :
    (art p z).Monic ∧ (art p z).natDegree = p ∧ (art p z).Separable := by
  have hl : (X - C z).natDegree < (X^p : K[X]).natDegree := by
    rw [natDegree_X_sub_C,natDegree_X_pow]
    exact (Fact.out : p.Prime).one_lt
  refine ⟨(monic_X_pow _).sub_of_left (degree_lt_degree hl),?_,?_⟩
  · rw [art,natDegree_sub_eq_left_of_natDegree_lt hl,natDegree_X_pow]
  · unfold Separable art
    simp only [derivative_sub,derivative_X_pow,CharP.cast_eq_zero K p,
      map_zero,zero_mul,derivative_X,derivative_C,sub_zero,zero_sub]
    exact ⟨0,-1,by ring⟩

theorem mix_pure [CharP K p] (ho : Odd (Fintype.card K)) (z h : K) (hh : h ≠ 0) :
    ‖∑ y : K, (chi (z + (y^p-y)) : ℂ) * chi (z + (y^p-y) + h)‖ ≤
      (2*p:ℝ) * Real.sqrt (Fintype.card K) := by
  obtain ⟨ha,hda,hsa⟩ := art_props (p:=p) z
  obtain ⟨hb,hdb,hsb⟩ := art_props (p:=p) (z+h)
  have hc : IsCoprime (art p z) (art p (z+h)) := by
    refine ⟨-C h⁻¹,C h⁻¹,?_⟩
    have he : C h⁻¹ * C h = 1 := by rw [← map_mul,inv_mul_cancel₀ hh,map_one]
    unfold art
    rw [map_add]
    linear_combination he
  have hb' := one_weil ho (ha.mul hb) (hsa.mul hsb hc) (by
    rw [natDegree_mul ha.ne_zero hb.ne_zero,hda,hdb];exact Nat.add_pos_left (Fact.out : p.Prime).pos _)
  rw [natDegree_mul ha.ne_zero hb.ne_zero,hda,hdb,← two_mul,Nat.cast_mul,Nat.cast_ofNat] at hb'
  apply le_trans _ hb'
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun y _ => ?_
  have hev (a : K) : (art p a).eval y = a + (y^p-y) := by simp [art];ring
  rw [eval_mul,hev,hev,add_right_comm z h,map_mul,Int.cast_mul]
  simp [chi]

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open Polynomial UniqueFactorizationMonoid Shift
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

variable [Fintype K] (ψ : AddChar K ℂ)

theorem psi_p (x : FF p d n) : psi p d n (x^p) = psi p d n x := by
  have he : fqTrace p d n (x^p) = fqTrace p d n x := by
    apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
    have hp := congrArg (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
      (ZMod.pow_card (fqTrace p d n x))
    rw [map_pow,algebraMap_fqTrace] at hp
    rw [algebraMap_fqTrace,algebraMap_fqTrace,← hp,sum_pow_char]
    exact sum_congr rfl fun j _ => by
      change ((x:AlgebraicClosure (ZMod p))^p)^(p^j) = _
      rw [← pow_mul,← pow_mul,mul_comm]
  rw [psi_apply,psi_apply,EvalSum.add,canonicalAddChar_apply,
    canonicalAddChar_apply,he]

def arc (h z : K) := (chi z : ℂ) * chi (z+h)

theorem first_arc [CharP K p] (ho : Odd (Fintype.card K))
    (hp : ∀ x, ψ (x^p) = ψ x) (h : K) (hh : h ≠ 0) :
    ‖∑ y : K, arc h y * ψ y‖ ≤ (2*p:ℝ) * Real.sqrt (Fintype.card K) := by
  have hb (y : K) : (∑ z : K, arc h (z+(y^p-y)) * ψ z) = ∑ z : K, arc h z * ψ z := by
    apply Fintype.sum_equiv (Equiv.addRight (y^p-y))
    intro z
    have hy : ψ y ≠ 0 := norm_pos_iff.mp (by simp)
    change _ = arc h (z + (y^p-y)) * ψ (z + (y^p-y))
    rw [AddChar.map_add_eq_mul,AddChar.map_sub_eq_div,hp,
      div_self hy,mul_one]
  have hq : 0 < (Fintype.card K : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hq
  rw [← Complex.norm_natCast,← norm_mul,← nsmul_eq_mul,← card_univ,← sum_const]
  rw [← sum_congr (s₁:=univ) rfl (fun y _ => hb y),sum_comm]
  apply (norm_sum_le _ _).trans
  rw [Complex.norm_natCast,card_univ,← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun z _ => ?_
  rw [← sum_mul,norm_mul,AddChar.norm_apply,mul_one]
  exact mix_pure (p:=p) ho z h hh

theorem arc_fourier [CharP K p] (ho : Odd (Fintype.card K))
    (hp : ∀ x, ψ (x^p) = ψ x) (h : K) (hh : h ≠ 0) (t : K) :
    ‖∑ y : K, arc h y * ψ (t*y)‖ ≤ (2*p:ℝ) * Real.sqrt (Fintype.card K) := by
  by_cases ht : t = 0
  · have hc := chi_corr ho 0 (-h)
    simp only [sub_zero, sub_neg_eq_add, ite_eq_right (by simpa using hh : 0 ≠ -h),
      zero_sub] at hc
    simp only [arc,ht,zero_mul,AddChar.map_zero_eq_one,mul_one,← Complex.ofReal_mul,
      ← Complex.ofReal_sum,hc,Complex.ofReal_neg,Complex.ofReal_one,norm_neg,norm_one]
    have hq : 1 ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α:=K)
    have hy : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    exact one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.mpr hq)
  apply le_trans _ (first_arc ψ ho hp (t*h) (mul_ne_zero ht hh))
  apply le_of_eq
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft₀ t ht)
  intro y
  rw [Equiv.mulLeft₀_apply,arc,arc,← mul_add,chi_mul,chi_mul,← Complex.ofReal_mul,
    ← Complex.ofReal_mul,mul_mul_mul_comm (chi t),← sq,chi_sq_one ht,one_mul]

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

variable [Fintype K] (ψ : AddChar K ℂ)

open Sign
variable (L' R' : (I → K) → (I → K)) {k : ℕ}

def facet (e : (I → K) → (I → K)) (t x : I → K) := ψ (t ⬝ᵥ e x)

theorem facet_orth (hp : ψ.IsPrimitive) {e : (I → K) → (I → K)}
    (he : Function.Injective e) : orthogonal (facet ψ e) := by
  intro x y
  simp only [facet,← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg,← dotProduct_sub]
  simp_rw [dotProduct_comm _ (e x - e y)]
  simp only [char_orth ψ hp,Fintype.card_fun,Nat.cast_pow,sub_eq_zero,he.eq_iff]

def slant (F : (I → K) → ℂ) (x y : I → K) := F (L' x + R' y)

theorem slant_apply (hL : Function.Bijective L') (F f : (I → K) → ℂ) (t : I → K) :
    applyRow (facet ψ L') (applyRow (slant L' R' F) f) t =
      applyRow (facet ψ id) F t * applyRow (facet ψ (fun y => -R' y)) f t := by
  unfold applyRow
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_mul]
  refine Fintype.sum_equiv ((Equiv.ofBijective L' hL).trans (Equiv.addRight (R' y))) _ _
    (fun x => ?_)
  change ψ (t ⬝ᵥ L' x) * (F (L' x + R' y) * f y) =
    ψ (t ⬝ᵥ (L' x + R' y)) * F (L' x + R' y) * (ψ (t ⬝ᵥ -R' y) * f y)
  rw [mul_mul_mul_comm,← AddChar.map_add_eq_mul,← dotProduct_add,add_neg_cancel_right]

theorem slant_bound (hp : ψ.IsPrimitive) (hL : Function.Bijective L')
    (hR : Function.Injective R') (F : (I → K) → ℂ) {C : ℝ}
    (hs : ∀ t, ‖applyRow (facet ψ id) F t‖ ≤ C) (f : (I → K) → ℂ) :
    energy (applyRow (slant L' R' F) f) ≤ C^2 * energy f := by
  have ho := facet_orth ψ hp (e:=fun y => -R' y) (fun _ _ h => hR (neg_injective h))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card (I → K) : ℝ))
  rw [← parseval (facet_orth ψ hp hL.1),mul_left_comm,← parseval ho,energy,energy,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [slant_apply ψ L' R' hL,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hs _) _) (by positivity)

def rays (h z : I → K) := ∏ i, arc (h i) (z i)

theorem rays_bound [CharP K p] (ho : Odd (Fintype.card K))
    (hp : ∀ x, ψ (x^p) = ψ x) {h : I → K} (hh : ∀ i, h i ≠ 0) (t : I → K) :
    ‖applyRow (facet ψ id) (rays h) t‖ ≤ (2*p:ℝ)^Fintype.card I *
      Sign.rootScale (Fintype.card K) (Fintype.card I) := by
  simp only [applyRow,facet,id_eq,dotProduct,Sign.map_adds,rays,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=fun _ => K) (fun i z => ψ (t i*z) * arc (h i) z),norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (g:=fun _ => (2*p:ℝ) *
    Real.sqrt (Fintype.card K)) (fun i _ => ?_)).trans_eq ?_
  · simpa only [mul_comm (arc _ _)] using arc_fourier ψ ho hp _ (hh i) (t i)
  · rw [prod_const,card_univ,mul_pow,Sign.rootScale]

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

variable [Fintype K] (ψ : AddChar K ℂ)

open Sign
variable (L' R' : (I → K) → (I → K)) {k : ℕ}

variable {V : Type} [Fintype V] {C : ℝ}

theorem first_energy (w : Fin (k+1) → V → ℂ) (M : Fin k → V → V → ℂ)
    (hw : ∀ i x, ‖w i x‖ ≤ 1)
    (hm : ∀ i f, energy (applyRow (M i) f) ≤ C^2 * energy f) :
    energy (firstRow w M) ≤ (C^2)^k * (Fintype.card V:ℝ) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul]
    apply (sum_le_sum (g:=fun _ => (1:ℝ)) (fun i _ => ?_)).trans_eq (by simp)
    simpa [firstRow,Sign.weight] using pow_le_one₀ (norm_nonneg _) (hw 0 i) (n:=2)
  | succ k ih =>
    let g := firstRow (fun i : Fin (k+1) => w i.succ) (fun i : Fin k => M i.succ)
    have h1 : energy g ≤ (C^2)^k * (Fintype.card V:ℝ) :=
      ih _ _ (fun i => hw i.succ) (fun i => hm i.succ)
    rw [pow_succ',mul_assoc]
    apply le_trans _ ((hm 0 g).trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)))
    refine sum_le_sum fun i _ => ?_
    rw [firstRow_next,norm_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (hw _ _)) _

theorem rail_bound (w : Fin (k+1) → V → ℂ) (M : Fin k → V → V → ℂ)
    (hw : ∀ i x, ‖w i x‖ ≤ 1) (hc : 0 ≤ C)
    (hm : ∀ i f, energy (applyRow (M i) f) ≤ C^2 * energy f) :
    ‖∑ x, Sign.weight w M x‖ ≤ (Fintype.card V:ℝ) * C^k := by
  rw [Sign.sum_cons]
  change ‖∑ a, firstRow w M a‖ ≤ _
  apply (norm_sum_le _ _).trans
  apply le_of_sq_le_sq _ (by positivity)
  have hh := sum_mul_sq_le_sq_mul_sq (univ:Finset V) (fun _ => (1:ℝ))
    (fun a => ‖firstRow w M a‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ] at hh
  apply hh.trans
  apply (mul_le_mul_of_nonneg_left (first_energy w M hw hm)
    (by positivity : (0:ℝ) ≤ Fintype.card V)).trans_eq
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm 2 k]
  ring

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

variable [Fintype K] (ψ : AddChar K ℂ)

open Sign
variable (L' R' : (I → K) → (I → K)) {k : ℕ}

variable {V : Type} [Fintype V] {C : ℝ}

variable {z : Fin k × I → Fin (k+1) × I → K}
    {δ : Fin k × I → K}

def port (z : Fin k × I → Fin (k+1) × I → K) (i : Fin k) (j : Fin (k+1)) (u t : I) :=
  z (i,u) (j,t)

structure Paths (z : Fin k × I → Fin (k+1) × I → K) : Prop where
  localize : ∀ i j, j ≠ i.castSucc → j ≠ i.succ → ∀ u t, port z i j u t = 0
  left : ∀ i, covers (port z i i.castSucc)
  right : ∀ i, covers (port z i i.succ)

omit [Fintype K] in
theorem path_map : Paths (rows σ z) ↔ Paths z := by
  have he (i j) : port (rows σ z) i j = rows σ (port z i j) := rfl
  constructor
  · intro h
    refine ⟨fun i j h1 h2 u t => (map_eq_zero_iff σ σ.injective).mp
      (h.localize i j h1 h2 u t), fun i => ?_,fun i => ?_⟩
    · exact (carry_span σ).mp (h.left i)
    · exact (carry_span σ).mp (h.right i)
  intro h
  refine ⟨fun i j h1 h2 u t => ?_,fun i => ?_,fun i => ?_⟩
  · change σ (port z i j u t) = _
    rw [h.localize i j h1 h2 u t,map_zero]
  · rw [he,covers,carry_span];exact h.left i
  · rw [he,covers,carry_span];exact h.right i

omit [Fintype K] in
theorem Paths.dot (h : Paths z) (i : Fin k) (u : I) (x : Fin (k+1) → I → K) :
    z (i,u) ⬝ᵥ Function.uncurry x =
      port z i i.castSucc u ⬝ᵥ x i.castSucc + port z i i.succ u ⬝ᵥ x i.succ := by
  have hne : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
  rw [dotProduct,Fintype.sum_prod_type]
  rw [← Finset.sum_subset (s₁:={i.castSucc,i.succ}) (subset_univ _) (fun j _ hj => ?_)]
  · rw [sum_pair hne];rfl
  · simp only [mem_insert,mem_singleton,not_or] at hj
    exact sum_eq_zero fun t _ => by
      change port z i j u t * _ = 0
      rw [h.localize i j hj.1 hj.2 u t,zero_mul]

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

variable [Fintype K] (ψ : AddChar K ℂ)

open Sign
variable (L' R' : (I → K) → (I → K)) {k : ℕ}

variable {V : Type} [Fintype V] {C : ℝ}

variable {z : Fin k × I → Fin (k+1) × I → K}
    {δ : Fin k × I → K}

def wire (z : Fin k × I → Fin (k+1) × I → K) (δ : Fin k × I → K) (h : K) (i : Fin k) :=
  slant (Matrix.of (port z i i.castSucc)).mulVec (Matrix.of (port z i i.succ)).mulVec
    (rays (fun u => δ (i,u) * h))

theorem Paths.estimate [CharP K p] (hp : ψ.IsPrimitive) (ho : Odd (Fintype.card K))
    (ht : ∀ x, ψ (x^p) = ψ x) (hz : Paths z) (hδ : ∀ i, δ i ≠ 0)
    {h : K} (hh : h ≠ 0) (i : Fin k) (f : (I → K) → ℂ) :
    energy (applyRow (wire z δ h i) f) ≤
      ((2*p:ℝ)^Fintype.card I * rootScale (Fintype.card K) (Fintype.card I))^2 * energy f := by
  have hl : Function.Injective (Matrix.of (port z i i.castSucc)).mulVec :=
    (inj_cols _).mp (hz.left i)
  exact slant_bound ψ _ _ hp (Finite.injective_iff_bijective.mp hl)
    ((inj_cols _).mp (hz.right i)) _ (rays_bound ψ ho ht
      (fun u => mul_ne_zero (hδ (i,u)) hh)) f

def threads (z : Fin k × I → Fin (k+1) × I → K) (δ : Fin k × I → K) (h : K)
    (x : Fin (k+1) × I → K) := ∏ j, arc (δ j * h) (z j ⬝ᵥ x)

theorem Paths.wire (hz : Paths z) (δ : Fin k × I → K) (h : K) (x : Fin (k+1) → I → K) :
    threads z δ h (Function.uncurry x) =
      ∏ i, wire z δ h i (x i.castSucc) (x i.succ) := by
  rw [threads,Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => prod_congr rfl fun u _ => ?_
  rw [hz.dot];rfl

theorem term_norm (b : J → K) (a : I → K) (x : I → K) : ‖term ψ v b a x‖ ≤ 1 := by
  rw [term,norm_mul,AddChar.norm_apply,mul_one,shade,norm_prod]
  apply prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro j _
  rw [Complex.norm_real,Real.norm_eq_abs];exact chi_abs_le_one _

def pane {R : Type} [Zero R] (u : U) (x : I → R) (j : U × I) :=
  if u = j.1 then x j.2 else 0

def arrayed {R : Type} [Zero R] (U : Type) (v : J → I → R) (j : U × J) := pane j.1 (v j.2)
def copied {R : Type} (U : Type) (a : I → R) (j : U × I) := a j.2

omit [Fintype I] [Fintype J] [Fintype K] [Fintype U] in
theorem arrayed_map {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) :
    ∀ (A : J → I → R), rows σ (arrayed U A) = arrayed U (rows σ A) := by
  intro A
  funext j i
  by_cases h : j.1 = i.1 <;> simp [rows,arrayed,pane,h]

omit [Fintype K] in
theorem pane_dot (u : U) (x : I → K) (y : U × I → K) :
    pane u x ⬝ᵥ y = x ⬝ᵥ (fun i => y (u,i)) := by
  rw [dotProduct,Fintype.sum_prod_type,sum_eq_single u]
  · simp [pane,dotProduct]
  · intro j _ hj; simp [pane,Ne.symm hj]
  simp

theorem copies (b : J → K) (a : I → K) (x : U → I → K) :
    term ψ (arrayed U v) (copied U b) (copied U a) (Function.uncurry x) =
      ∏ j, term ψ v b a (x j) := by
  have hdot : copied U a ⬝ᵥ Function.uncurry x = ∑ j, a ⬝ᵥ x j := by
    rw [dotProduct,Fintype.sum_prod_type];rfl
  simp only [term,prod_mul_distrib,hdot,map_adds,shade,Pi.add_apply,mulVec_apply]
  rw [Fintype.prod_prod_type]
  congr 1
  refine prod_congr rfl fun j _ => prod_congr rfl fun i _ => ?_
  change (chi (b i + pane j (v i) ⬝ᵥ Function.uncurry x):ℂ) = _
  rw [pane_dot];rfl

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

variable [Fintype K] (ψ : AddChar K ℂ)

open Sign
variable (L' R' : (I → K) → (I → K)) {k : ℕ}

variable {V : Type} [Fintype V] {C : ℝ}

variable {z : Fin k × I → Fin (k+1) × I → K}
    {δ : Fin k × I → K}

def layer (v : J → I → K) (b : J → K) (a : I → K) (r : U → I → K) (w : U → K) (h : K) :=
  (∑ x, term ψ v b a x * ∏ j, arc (w j * h) (r j ⬝ᵥ x)) * ψ h

theorem copies_sum (b : J → K) (a : I → K) (k : ℕ) :
    orbit ψ (arrayed (Fin k) v) (copied (Fin k) b) (copied (Fin k) a) = (orbit ψ v b a)^k := by
  let : DecidableEq (Fin k × I) := Classical.typeDecidableEq _
  rw [orbit,orbit,Fintype.sum_pow]
  exact (Fintype.sum_equiv (Equiv.curry (Fin k) I K).symm _ _
    (fun x => (copies ψ (v:=v) b a x).symm)).symm

theorem layer_eq (hz : Paths z) (b : J → K) (a : I → K) (δ : Fin k × I → K) (h : K) :
    layer ψ (arrayed (Fin (k+1)) v) (copied (Fin (k+1)) b) (copied (Fin (k+1)) a) z δ h =
    (∑ x, Sign.weight (fun _ => term ψ v b a) (wire z δ h) x) * ψ h := by
  let : DecidableEq (Fin (k+1) × I) := Classical.typeDecidableEq _
  rw [layer]
  congr 1
  symm
  apply Fintype.sum_equiv (Equiv.curry (Fin (k+1)) I K).symm
  intro x
  exact congrArg₂ (· * ·) (copies ψ (v:=v) b a x).symm (hz.wire δ h x).symm

theorem root_square (q d : ℕ) : rootScale q d ^ 2 = (q:ℝ)^d := by
  rw [rootScale,← pow_mul,mul_comm d,pow_mul,Real.sq_sqrt (by positivity)]

theorem layer_bound [CharP K p] (hp : ψ.IsPrimitive) (ho : Odd (Fintype.card K))
    (ht : ∀ x, ψ (x^p) = ψ x) (hz : Paths z) (hδ : ∀ i, δ i ≠ 0)
    (b : J → K) (a : I → K) {h : K} (hh : h ≠ 0) :
    ‖layer ψ (arrayed (Fin (k+1)) v) (copied (Fin (k+1)) b) (copied (Fin (k+1)) a) z δ h‖ ≤
      ((2*p:ℝ)^Fintype.card I)^k * rootScale (Fintype.card K) (Fintype.card I)^(k+1+1) := by
  rw [layer_eq ψ hz,norm_mul,AddChar.norm_apply,mul_one]
  apply (rail_bound _ _ (fun _ x => term_norm ψ _ _ x) (by unfold rootScale;positivity)
    (Paths.estimate ψ hp ho ht hz hδ hh)).trans_eq
  rw [Fintype.card_fun,Nat.cast_pow,← root_square,mul_pow,
    show k+1+1=k+2 by omega,pow_add]
  ring

def outside (v : J → I → K) (b : J → K) (a : I → K) (r : U → I → K) (w : U → K) :=
  ∑ h ∈ univ.erase (0:K), layer ψ v b a r w h

theorem rootScale_pow (q d n : ℕ) : rootScale (q^n) d = rootScale q d ^ n := by
  apply (sq_eq_sq₀ (by unfold rootScale;positivity) (by unfold rootScale;positivity)).mp
  rw [root_square,Nat.cast_pow,← pow_mul,← pow_mul,mul_comm n 2,pow_mul _ 2 n,root_square,
    ← pow_mul,mul_comm]

theorem outside_bound [CharP K p] (hp : ψ.IsPrimitive) (ho : Odd (Fintype.card K))
    (ht : ∀ x, ψ (x^p) = ψ x) (hz : Paths z) (hδ : ∀ i, δ i ≠ 0)
    (b : J → K) (a : I → K) {q n : ℕ} (hq : Fintype.card K = q^n) :
    ‖outside ψ (arrayed (Fin (k+1)) v) (copied (Fin (k+1)) b)
      (copied (Fin (k+1)) a) z δ‖ ≤
      ((2*p:ℝ)^Fintype.card I)^k *
        (rootScale q (Fintype.card I)^(k+1) * ((q:ℝ)*rootScale q (Fintype.card I)))^n := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun h he => layer_bound ψ (v:=v) hp ho ht hz hδ b a
      (mem_erase.mp he).1).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _))
    (by unfold rootScale;positivity)).trans_eq
  rw [hq,Nat.cast_pow,rootScale_pow,pow_succ _ (k+1),← pow_mul _ n (k+1),
    mul_comm n (k+1),pow_mul,mul_pow _ _ n,mul_pow _ _ n]
  ring

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

variable [Fintype K] (ψ : AddChar K ℂ)

variable {r : U → I → K} {δ : U → K} {b : J → K}

def roof {R : Type} (x : I → R) (h : R) : I ⊕ Unit → R := Sum.elim x (fun _ => h)

def joinRows {R : Type} (v : J → I → R) (r : U → I → R) : J ⊕ U → I → R :=
  Sum.elim v r

def hung {R : Type} [Zero R] (v : J → I → R) (r : U → I → R) (δ : U → R) :=
  joinRows (fun j => roof (joinRows v r j) 0) (fun j => roof (r j) (δ j))

def paint {R : Type} [Zero R] (b : J → R) (U : Type) : (J ⊕ U) ⊕ U → R :=
  Sum.elim (Sum.elim b 0) 0

omit [Fintype K] in
theorem roof_dot (a x : I → K) (s t : K) :
    roof a s ⬝ᵥ roof x t = a ⬝ᵥ x + s*t := by
  simp [dotProduct,Fintype.sum_sum_type,roof]

def topEquiv (I K : Type) : K × (I → K) ≃ (I ⊕ Unit → K) where
  toFun p := roof p.2 p.1
  invFun f := (f (.inr ()),fun i => f (.inl i))
  left_inv _ := rfl
  right_inv f := funext fun j => by cases j <;> rfl

omit [Fintype I] [Fintype J] [Fintype U] [Fintype K] in
theorem hung_map :
    rows σ (hung v r δ) = hung (rows σ v) (rows σ r) (σ ∘ δ) := by
  funext i j
  rcases i with (i|i) <;> cases j <;> try cases i
  all_goals simp [rows,hung,roof,joinRows]

theorem hung_term (x : I → K) (h : K) :
    term ψ (hung v r δ) (paint b U) (roof a 1) (roof x h) =
      (term ψ v b a x * ∏ j, arc (δ j*h) (r j ⬝ᵥ x)) * ψ h := by
  simp only [term,roof_dot,one_mul,AddChar.map_add_eq_mul,shade,
    Fintype.prod_sum_type,Pi.add_apply,arc,prod_mul_distrib]
  have he {A B : Type} [Fintype B] (u : A → B → K) (x : B → K) (j : A) :
      (Matrix.of u *ᵥ x) j = u j ⬝ᵥ x := rfl
  simp only [he,hung,paint,joinRows,Sum.elim_inl,Sum.elim_inr,roof_dot,Pi.zero_apply,
    zero_add,zero_mul,add_zero]
  ring

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

variable [Fintype K] (ψ : AddChar K ℂ)

variable {r : U → I → K} {δ : U → K} {b : J → K}

theorem hung_orbit (v : J → I → K) (b : J → K) (a : I → K) (r : U → I → K) (δ : U → K) :
    orbit ψ (hung v r δ) (paint b U) (roof a 1) =
    outside ψ v b a r δ + layer ψ v b a r δ 0 := by
  let : DecidableEq (I ⊕ Unit) := Classical.typeDecidableEq _
  rw [outside,sum_erase_add _ _ (mem_univ _),orbit]
  erw [← Equiv.sum_comp (topEquiv I K) (term ψ (hung v r δ) (paint b U) (roof a 1)),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => ?_
  rw [layer,sum_mul]
  exact sum_congr rfl fun x _ => hung_term ψ x h

def cut (v : J → I → K) (b : J → K) (a : I → K) (r : U → I → K) :=
  ∑ x : I → K, if ∀ j, r j ⬝ᵥ x = 0 then term ψ v b a x else 0

def pick {R : Type} (r : U → R) (T : Finset U) (j : T) := r j

theorem cut_pick (T : Finset U) :
    cut ψ v b a (pick r T) =
      ∑ x, if ∀ j ∈ T, r j ⬝ᵥ x = 0 then term ψ v b a x else 0 := by
  simp [cut,pick]

theorem layer_zero (v : J → I → K) (b : J → K) (a : I → K) (r : U → I → K) (δ : U → K) :
    layer ψ v b a r δ 0 =
      ∑ T ∈ (univ : Finset U).powerset, (-1:ℂ)^T.card * cut ψ v b a (pick r T) := by
  have he (y : K) : arc 0 y = 1 + if y = 0 then (-1:ℂ) else 0 := by
    by_cases h : y = 0
    · simp [h,arc,chi]
    simp only [arc,add_zero,← sq,← Complex.ofReal_pow,chi_sq_one h,Complex.ofReal_one,
      h,↓reduceIte,add_zero]
  simp only [layer,mul_zero,he,prod_one_add,AddChar.map_zero_eq_one,mul_one,cut_pick,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => sum_congr rfl fun x _ => ?_
  rw [prod_ite_zero,prod_const]
  split <;> simp [mul_comm]

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

variable {D : Type} [Fintype D] {r : U → I → K} {f : I → D → K}
    {ι : K →+* Resid p}

omit [Fintype I] [Fintype J] [Fintype U] in
theorem join_flat (v : J → I → K) (r : U → I → K) (T : Finset J) (S : Finset U) :
    flat K (joinRows v r) (T.disjSum S) = flat K v T ⊔ flat K r S := by
  unfold flat
  rw [← Submodule.span_union]
  congr 1
  ext x
  simp [Set.mem_image,Sum.exists,joinRows]

omit [Fintype I] [Fintype J] [Fintype U] in
theorem apart (T : Finset (J ⊕ U)) : T.toLeft.disjSum T.toRight = T := by
  ext i;cases i <;> simp

def flipRows {R : Type} (r : U → I → R) (i : I) (j : U) := r j i

def project {R : Type} [CommRing R] (v : J → I → R) (f : I → D → R) (j : J) :=
  v j ᵥ* Matrix.of f

omit [Fintype J] [Fintype D] in
theorem project_map {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S)
    (v : J → I → R) (f : I → D → R) :
    rows σ (project v f) = project (rows σ v) (rows σ f) := by
  funext j i;simp [project,rows,vecMul_apply,dotProduct]

theorem flipRows_covers (hr : LinearIndependent K r) : covers (flipRows r) := by
  apply (inj_cols (Matrix.of r).transpose).mpr
  intro x y he
  rw [mulVec_transpose,mulVec_transpose] at he
  apply sub_eq_zero.mp
  have hh : LinearIndepOn K r (↑(univ:Finset U) : Set U) := by simpa using hr
  exact (li_coeff.mp hh) _ (by simp) (by rw [sub_vecMul,he,sub_self])

omit [Fintype J] in
theorem project_ker (e : Gale (flipRows r) f) :
    (Matrix.of f).transpose.mulVecLin.ker = flat K r univ := by
  rw [← e.swap.exact_space,flat,coe_univ,Set.image_univ]
  exact (across (Matrix.of r)).symm

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

variable {D : Type} [Fintype D] {r : U → I → K} {f : I → D → K}
    {ι : K →+* Resid p}

omit [Fintype J] in
theorem project_comap (e : Gale (flipRows r) f) (T : Finset J) :
    Submodule.comap (Matrix.of f).transpose.mulVecLin (flat K (project v f) T) =
      flat K (joinRows v r) (T.disjSum univ) := by
  have hm : flat K (project v f) T = Submodule.map (Matrix.of f).transpose.mulVecLin (flat K v T) := by
    rw [flat,flat,Submodule.map_span,Set.image_image]
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec_transpose]
    rfl
  rw [hm,Submodule.comap_map_eq,project_ker e,join_flat]

omit [Fintype J] in
theorem project_full (e : Gale (flipRows r) f) :
    flat K (project v f) T = ⊤ ↔ flat K (joinRows v r) (T.disjSum univ) = ⊤ := by
  have hs : Function.Surjective (Matrix.of f).transpose.mulVecLin := by
    intro y
    obtain ⟨x,hx⟩ := row_preimage e.tgt y
    exact ⟨x,by rw [mulVecLin_apply,mulVec_transpose,hx]⟩
  rw [← project_comap e]
  exact (Submodule.comap_injective_of_surjective hs).eq_iff.symm.trans (by rw [Submodule.comap_top])

omit [Fintype J] in
theorem project_transverse (e : Gale (flipRows r) f)
    (ha : transverse (joinRows v r) a) :
    transverse (project v f) (a ᵥ* Matrix.of f) := by
  intro T h
  rw [project_full e]
  apply ha
  rw [← project_comap e,Submodule.mem_comap,mulVecLin_apply,mulVec_transpose]
  exact h

theorem project_cover (e : Gale (flipRows r) f) (hv : covers v) :
    covers (project v f) := by
  have ht : flat K v univ = ⊤ := by rw [flat,coe_univ,Set.image_univ]; exact hv
  have hh : flat K (project v f) univ = ⊤ := by rw [project_full e,join_flat,ht,top_sup_eq]
  simpa only [covers,flat,coe_univ,Set.image_univ] using hh

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

variable {D : Type} [Fintype D] {r : U → I → K} {f : I → D → K}
    {ι : K →+* Resid p}

omit [Fintype I] [Fintype J] [Fintype U] in
theorem join_map {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S)
    (v : J → I → R) (r : U → I → R) :
    rows σ (joinRows v r) = joinRows (rows σ v) (rows σ r) := by
  funext j;cases j <;> rfl

omit [Fintype I] [Fintype J] [Fintype U] in
theorem join_eta {R : Type} (u : J ⊕ U → I → R) :
    joinRows (u ∘ Sum.inl) (u ∘ Sum.inr) = u := by
  funext j;cases j <;> rfl

omit [Fintype J] in
theorem project_rep (e : Gale (flipRows r) f)
    (hv : representable ι (joinRows v r)) : representable ι (project v f) := by
  obtain ⟨u,hu⟩ := hv
  let y := u ∘ Sum.inl
  let z := u ∘ Sum.inr
  have hy : rows (padicRed p) y = rows ι v := funext fun j => congrFun hu.reduce (.inl j)
  have hz : rows (padicRed p) z = rows ι r := funext fun j => congrFun hu.reduce (.inr j)
  have he : Gale (rows (padicRed p) (flipRows z)) (rows ι f) := by
    change Gale (flipRows (rows (padicRed p) z)) _
    rw [hz];exact e.map ι
  obtain ⟨g,hg,hc⟩ := keep_gale he
  refine ⟨project y g,?_,fun T ht => ?_⟩
  · rw [project_map,hy,hg,project_map]
  rw [project_full e]
  apply hu.keep
  rw [project_map] at ht
  have hh := (project_full (r:=rows (inside p) z) hc).mp ht
  rw [← join_map,show joinRows y z = u from join_eta u] at hh
  exact hh

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

variable {D : Type} [Fintype D] {r : U → I → K} {f : I → D → K}
    {ι : K →+* Resid p}

omit [Fintype J] in
theorem flip_solve (e : Gale (flipRows r) f) (y : I → K) :
    (∀ i, r i ⬝ᵥ y = 0) ↔ ∃ x : D → K, (Matrix.of f) *ᵥ x = y := by
  rw [← e.solve,← Matrix.mulVec_transpose,funext_iff]
  rfl

theorem cut_project [Fintype K] (ψ : AddChar K ℂ) (e : Gale (flipRows r) f) (b : J → K) (a : I → K) :
    cut ψ v b a r = orbit ψ (project v f) b (a ᵥ* Matrix.of f) := by
  rw [cut,← sum_filter,orbit]
  symm
  refine sum_bij (fun x _ => Matrix.of f *ᵥ x) (fun x _ =>
    mem_filter.mpr ⟨mem_univ _,(flip_solve e _).mpr ⟨x,rfl⟩⟩)
    (fun _ _ _ _ h => (inj_cols (Matrix.of f)).mp e.tgt h) ?_ ?_
  · intro y hy
    obtain ⟨x,hx⟩ := (flip_solve e y).mp (mem_filter.mp hy).2
    exact ⟨x,mem_univ _,hx⟩
  · intro x _
    have he : Matrix.of (project v f) = Matrix.of v * Matrix.of f := rfl
    rw [term,term,he,Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec]

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

variable {D : Type} [Fintype D] {r : U → I → K} {f : I → D → K}
    {ι : K →+* Resid p}

omit [Fintype D] [Fintype I] [Fintype J] in
theorem flat_comp (v : J → I → K) (t : D → J) (T : Finset D) :
    flat K (v ∘ t) T = flat K v (T.image t) := by
  rw [flat,flat,coe_image,Set.image_image];rfl

omit [Fintype D] [Fintype I] [Fintype J] in
theorem representable.comp (hv : representable ι v) (t : D → J) :
    representable ι (v ∘ t) := by
  obtain ⟨u,hu⟩ := hv
  refine ⟨u ∘ t,funext (fun i => congrFun hu.reduce (t i)),fun T ht => ?_⟩
  rw [flat_comp]
  apply hu.keep
  rw [← flat_comp]; exact ht

omit [Fintype D] [Fintype I] [Fintype J] in
theorem transverse.comp (ha : transverse v a) (t : D → J) :
    transverse (v ∘ t) a := by
  intro T ht
  rw [flat_comp] at ht ⊢
  exact ha _ ht

omit [Fintype I] [Fintype J] [Fintype U] [Field K] in
theorem subjoin (v : J → I → K) (r : U → I → K) (T : Finset U) :
    joinRows v (pick r T) = joinRows v r ∘ Sum.map id Subtype.val := by
  funext i;cases i <;> rfl

omit [Fintype I] [Fintype U] in
theorem pick_li (hr : LinearIndependent K r) (T : Finset U) : LinearIndependent K (pick r T) :=
  hr.comp _ Subtype.val_injective

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Matrix Family
variable [Fintype I] [Fintype J] [Fintype U]
variable {v : J → I → FF p d 1} {w : J → U → FF p d 1}
variable {b c : J → FF p d 1} {a : I → FF p d 1}

variable {r : U → I → FF p d 1} {δ : U → FF p d 1}
open Sign Euler

def positive (s : ℕ → ℂ) := ∃ m, Traces s m

theorem positive_of {s : ℕ → ℂ} {V : Type} [Fintype V] (z : V → ℂ)
    (h : ∀ n, 0 < n → s n = tracePow z n) : positive s := by
  let e := Fintype.equivFin V
  refine ⟨_,_,le_rfl,z ∘ e.symm,fun n hn => ?_⟩
  rw [h n hn,tracePow,tracePow]
  exact Fintype.sum_equiv e _ _ (by simp)

theorem positive.plus {s t : ℕ → ℂ} (hs : positive s) (ht : positive t) :
    positive (fun n => s n + t n) := by
  obtain ⟨_,_,_,z,hz⟩ := hs
  obtain ⟨_,_,_,w,hw⟩ := ht
  apply positive_of (Sum.elim z w)
  intro n hn
  rw [hz _ hn,hw _ hn,tracePow,tracePow,tracePow,Fintype.sum_sum_type];rfl

theorem positive_sum {V : Type} (S : Finset V) (g : V → ℕ → ℂ)
    (h : ∀ i, positive (g i)) : positive (fun n => ∑ i ∈ S, g i n) := by
  induction S using Finset.induction_on with
  | empty =>
    exact positive_of (fun _ : Fin 0 => (0:ℂ)) (by simp [tracePow])
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i).plus ih

def sliver (v : J → I → FF p d 1) (b : J → FF p d 1) (a : I → FF p d 1)
    (r : U → I → FF p d 1) (n : ℕ) :=
  let σ := fqSubfieldIncl p d n
  (-1:ℂ) ^ Fintype.card I * ((-1:ℂ) ^ Fintype.card U *
    cut (psi p d n) (rows σ v) (σ ∘ b) (σ ∘ a) (rows σ r))

theorem sliver_eq {D : Type} [Fintype D] {f : I → D → FF p d 1}
    (e : Gale (flipRows r) f) (b : J → FF p d 1) (a : I → FF p d 1) :
    sliver v b a r = source (project v f) b (a ᵥ* Matrix.of f) := by
  funext n
  have he : (-1:ℂ)^Fintype.card I * (-1:ℂ)^Fintype.card U = (-1:ℂ)^Fintype.card D := by
    rw [← pow_add,← e.dim,
      show Fintype.card U + Fintype.card D + Fintype.card U =
        2 * Fintype.card U + Fintype.card D by omega,pow_add,pow_mul];simp
  let σ := fqSubfieldIncl p d n
  have hf : Gale (flipRows (rows σ r)) (rows σ f) := e.map σ
  rw [sliver,← mul_assoc,he,cut_project _ hf,source,flight,project_map,vm_map]
  rfl

theorem sliver_pos (ho : Odd p) (hd : 0 < d) (hj : Fintype.card I < Fintype.card J)
    (hv : covers v) (hr : LinearIndependent (FF p d 1) r)
    (hu : representable (subFF p d 1) (joinRows v r)) (ha : transverse (joinRows v r) a)
    (b : J → FF p d 1) : positive (sliver v b a r) := by
  have hs := flipRows_covers hr
  have := covers_dim hs
  obtain ⟨f,e⟩ := exists_gale (U:=Fin (Fintype.card I - Fintype.card U)) hs
    (by rw [Fintype.card_fin];omega)
  rw [sliver_eq e]
  exact ⟨_,source_powers ho hd (by rw [Fintype.card_fin];omega)
    (project_rep e hu) (project_cover e hv) (project_transverse e ha) b⟩

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Matrix Family
variable [Fintype I] [Fintype J] [Fintype U]
variable {v : J → I → FF p d 1} {w : J → U → FF p d 1}
variable {b c : J → FF p d 1} {a : I → FF p d 1}

variable {r : U → I → FF p d 1} {δ : U → FF p d 1}
open Sign Euler

variable (v b a r δ)

def extras (n : ℕ) :=
  ∑ T ∈ (univ : Finset U).powerset.erase ∅, sliver v b a (pick r T) n

def border (n : ℕ) :=
  let σ := fqSubfieldIncl p d n
  outside (psi p d n) (rows σ v) (σ ∘ b) (σ ∘ a) (rows σ r) (σ ∘ δ)

def gardenSum :=
  source (hung v r δ) (paint b U) (roof a 1)

theorem extras_eq (n : ℕ) :
    source v b a n + extras v b a r n = (-1:ℂ)^Fintype.card I *
      layer (psi p d n) (rows (fqSubfieldIncl p d n) v) (fqSubfieldIncl p d n ∘ b)
      (fqSubfieldIncl p d n ∘ a) (rows (fqSubfieldIncl p d n) r)
      (fqSubfieldIncl p d n ∘ δ) 0 := by
  rw [layer_zero,mul_sum,← add_sum_erase _ _ (mem_powerset.mpr (empty_subset _))]
  congr 1
  · simp [source,flight,orbit,cut,pick]
  · refine sum_congr rfl fun T _ => ?_
    rw [sliver,Fintype.card_coe];rfl

theorem border_eq (n : ℕ) :
    source v b a n + (extras v b a r n + gardenSum v b a r δ n) =
    -((-1:ℂ)^Fintype.card I * border v b a r δ n) := by
  let σ := fqSubfieldIncl p d n
  have hb : σ ∘ paint b U = paint (σ ∘ b) U := by
    funext i; rcases i with (i|i)
    · cases i <;> simp [paint]
    simp [paint]
  have ha : σ ∘ roof a 1 = roof (σ ∘ a) 1 := by funext i;cases i <;> simp [roof]
  rw [← add_assoc,extras_eq v b a r δ,gardenSum,source,flight,hung_map,hb,ha,hung_orbit,
    Fintype.card_sum,Fintype.card_unit,pow_succ,border]
  ring

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Matrix Family
variable [Fintype I] [Fintype J] [Fintype U]
variable {v : J → I → FF p d 1} {w : J → U → FF p d 1}
variable {b c : J → FF p d 1} {a : I → FF p d 1}

variable {r : U → I → FF p d 1} {δ : U → FF p d 1}
open Sign Euler

variable (v b a r δ)

variable {v r δ a}

theorem extras_pos (ho : Odd p) (hd : 0 < d) (hj : Fintype.card I < Fintype.card J)
    (hv : covers v) (hr : LinearIndependent (FF p d 1) r)
    (hu : representable (subFF p d 1) (joinRows v r)) (ha : transverse (joinRows v r) a) :
    positive (extras v b a r) := by
  apply positive_sum _ (fun T => sliver v b a (pick r T))
  intro T
  apply sliver_pos ho hd hj hv (pick_li hr T)
  · rw [subjoin]; exact hu.comp _
  · rw [subjoin]; exact ha.comp _

theorem garden_pos [Nonempty U] (ho : Odd p) (hd : 0 < d)
    (hj : Fintype.card I < Fintype.card J) (hv : covers (hung v r δ))
    (hu : representable (subFF p d 1) (hung v r δ))
    (ha : transverse (hung v r δ) (roof a 1)) :
    positive (gardenSum v b a r δ) := by
  have hi : 0 < Fintype.card U := Fintype.card_pos
  exact ⟨_,source_powers ho hd (by simp only [Fintype.card_sum,Fintype.card_unit];omega)
    hu hv ha _⟩

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

variable {D : Type} [Fintype D] {r : U → I → K} {f : I → D → K}
    {ι : K →+* Resid p}

variable {k : ℕ} {z : Fin k × I → Fin (k+1) × I → K} {δ : Fin k × I → K}

structure Sound (ι : K →+* Resid p) (v : J → I → K) (a : I → K) : Prop where
  hit : covers v
  lift : representable ι v
  phase : transverse v a

structure Rig (ι : K →+* Resid p) (v : J → I → K) (a : I → K)
    (z : Fin k × I → Fin (k+1) × I → K) (δ : Fin k × I → K) : Prop where
  paths : Paths z
  indep : LinearIndependent K z
  nz : ∀ j, δ j ≠ 0
  horizontal : Sound ι (joinRows (arrayed (Fin (k+1)) v) z) (copied (Fin (k+1)) a)
  extend : Sound ι (hung (arrayed (Fin (k+1)) v) z δ) (roof (copied (Fin (k+1)) a) 1)

theorem array_hit (h : covers v) (U : Type) [Fintype U] : covers (arrayed U v) := by
  apply covers_iff.mpr
  intro y hy
  funext ⟨u,i⟩
  have he (j) : v j ⬝ᵥ (fun l => y (u,l)) = 0 := by
    rw [← pane_dot];exact hy (u,j)
  exact congrFun (covers_iff.mp h _ he) i

theorem source_array {v : J → I → FF p d 1} (b : J → FF p d 1) (a : I → FF p d 1)
    (k n : ℕ) :
    source (arrayed (Fin k) v) (copied (Fin k) b) (copied (Fin k) a) n =
      (source v b a n)^k := by
  rw [source,source,flight,flight,arrayed_map,Fintype.card_prod,Fintype.card_fin,
    mul_comm k,pow_mul,mul_pow]
  congr 1
  exact copies_sum (psi p d n) (v:=rows (fqSubfieldIncl p d n) v)
    (fqSubfieldIncl p d n ∘ b) (fqSubfieldIncl p d n ∘ a) k

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Matrix Family
variable [Fintype I] [Fintype J] [Fintype U]
variable {v : J → I → FF p d 1} {w : J → U → FF p d 1}
variable {b c : J → FF p d 1} {a : I → FF p d 1}

open Sign
variable {k : ℕ} {z : Fin k × I → Fin (k+1) × I → FF p d 1} {δ : Fin k × I → FF p d 1}

theorem border_bound (ho : Odd p) (hd : 0 < d) (hn : 0 < n)
    (hz : Paths z) (hδ : ∀ i, δ i ≠ 0) (b : J → FF p d 1) (a : I → FF p d 1) :
    ‖border (arrayed (Fin (k+1)) v) (copied (Fin (k+1)) b) (copied (Fin (k+1)) a) z δ n‖ ≤
      ((2*p:ℝ)^Fintype.card I)^k *
        (rootScale (p^d) (Fintype.card I)^(k+1) *
          (((p^d:ℕ):ℝ) * rootScale (p^d) (Fintype.card I)))^n := by
  let σ := fqSubfieldIncl p d n
  have he : Fintype.card (FF p d n) = (p^d)^n := by
    rw [card_fqSubfield p d n hd hn,pow_mul]
  have ht : ∀ i, (σ ∘ δ) i ≠ 0 := fun i => (map_ne_zero_iff σ σ.injective).mpr (hδ i)
  rw [border,arrayed_map]
  exact outside_bound (psi p d n) (v:=rows σ v) (psi_prim ..) (odd_ff ho d n) psi_p
    ((path_map σ).mpr hz) ht (σ ∘ b) (σ ∘ a) he

theorem rig_bound [Nonempty I] (ho : Odd p) (hd : 0 < d) (hk : 0 < k)
    (hj : Fintype.card I < Fintype.card J) (hv : covers v)
    (g : Rig (subFF p d 1) v a z δ) (b : J → FF p d 1) :
    ∃ t : ℕ → ℂ, positive t ∧ ∀ n, 0 < n →
      ‖source v b a n ^ (k+1) + t n‖ ≤ ((2*p:ℝ)^Fintype.card I)^k *
        (rootScale (p^d) (Fintype.card I)^(k+1) *
          (((p^d:ℕ):ℝ) * rootScale (p^d) (Fintype.card I)))^n := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have hj' : Fintype.card (Fin (k+1) × I) < Fintype.card (Fin (k+1) × J) := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_lt_mul_of_pos_left hj (by omega)
  let B := copied (Fin (k+1)) b
  have he := extras_pos B ho hd hj' (array_hit hv _) g.indep g.horizontal.lift g.horizontal.phase
  have hf := garden_pos B ho hd hj' g.extend.hit g.extend.lift g.extend.phase
  refine ⟨_,he.plus hf,fun n hn => ?_⟩
  rw [← source_array,border_eq,norm_neg,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact border_bound (v:=v) ho hd hn g.paths g.nz b a

end Glass

end Forms

end TgfqtLongProof.Polar
end
