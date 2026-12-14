import Conjectures.Goldbach.FermatSeventeenthDistinctPrimeEnergy.Differential
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Card
import Conjectures.Goldbach.FermatSeventeenthDistinctPrimeEnergy.Counting
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic
import Conjectures.Goldbach.FermatSeventeenthDistinctPrimeEnergy.Height
import Conjectures.Goldbach.FermatSeventeenthDistinctPrimeEnergy.Selection
import Mathlib.Algebra.MvPolynomial.Equiv

-- EComplete
section
namespace Energy44

def Complete {K : Type} [Field K] [CharZero K] (x : Fin 6 → K) : Prop :=
  ∀ i j k l m n : Fin 6, Function.Injective ![i,j,k,l,m,n] →
    ∃ u v w : K, x i + x j + x k + u + v + w = 0 ∧
      AlgebraicIndependent ℚ ![x i,x l,x m,x n,u] ∧
      AlgebraicIndependent ℚ ![x i,x j,x k,u] ∧
      AlgebraicIndependent ℚ ![x i,u,v,w] ∧
      ¬ AlgebraicIndependent ℚ ![x i,x j,x k,u,v] ∧
      ¬ AlgebraicIndependent ℚ ![x l,x m,x n,-u,-v] ∧
      ¬ AlgebraicIndependent ℚ ![x i,u,v,w,x j]

end Energy44
end

-- EGradient
section
namespace Energy44

open MvPolynomial
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem tangent (z : Fin n → K) (P : MvPolynomial (Fin n) ℚ) (D : Derivation ℚ K K) :
    D (aeval z P) = ∑ i, aeval z (pderiv i P) * D (z i) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp only [aeval_C, Derivation.map_algebraMap, pderiv_C, map_zero, zero_mul,
      Finset.sum_const_zero]
  | add P Q hP hQ =>
    simp only [map_add, add_mul, Finset.sum_add_distrib, hP, hQ]
  | mul_X P j hP =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul,
      map_add, add_mul, Finset.sum_add_distrib, hP, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        rw [pderiv_X_of_ne hij.symm, map_zero, mul_zero, zero_mul]
      · simp
    · exact Finset.sum_congr rfl fun i _ => by ring

theorem homogeneous_tangent {P : MvPolynomial (Fin n) ℚ} {d : ℕ} (hd : P.IsHomogeneous d)
    (z : Fin n → K) : ∑ i, aeval z (pderiv i P) * z i = (d : K) * aeval z P := by
  have h := congrArg (aeval z) hd.sum_X_mul_pderiv
  rw [map_nsmul, nsmul_eq_mul] at h
  simpa only [map_sum, map_mul, aeval_X, mul_comm] using h

private theorem pdeg (P : MvPolynomial (Fin n) ℚ) (i : Fin n) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
  rw [totalDegree_eq]
  apply Finset.sup_le
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have hs := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hm))
  change (m + Finsupp.single i 1).sum (fun _ => id) ≤ P.totalDegree at hs
  rw [← Finsupp.card_toMultiset, Finsupp.toMultiset_add,
    Finsupp.toMultiset_single, one_smul, Multiset.card_add, Multiset.card_singleton] at hs
  omega

private theorem nonconstant_grad (z : Fin n → K)
    (P : MvPolynomial (Fin n) ℚ) (hp : P ≠ 0) (he : aeval z P = 0) :
    ∃ i, pderiv i P ≠ 0 := by
  by_contra! h
  have hC : P = C (P.coeff 0) := by
    ext m
    rw [coeff_C]
    by_cases hm : m = 0
    · simp [hm]
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm
    have hi' := Finsupp.mem_support_iff.mp hi
    have hc := coeff_pderiv (i := i) P (m - Finsupp.single i 1)
    rw [h i, Finsupp.sub_add_single_one_cancel hi'] at hc
    simp only [AddMonoidAlgebra.coeff_zero] at hc
    simpa [hm, Ne.symm hm] using (mul_eq_zero.mp hc.symm).resolve_right (by positivity)
  rw [hC, aeval_C, map_eq_zero] at he
  exact hp (hC.trans (by rw [he, map_zero]))

theorem regular_poly (z : Fin n → K) (P : MvPolynomial (Fin n) ℚ)
    (hp : P ≠ 0) (he : aeval z P = 0) :
    ∃ Q : MvPolynomial (Fin n) ℚ, aeval z Q = 0 ∧
      (∃ i, aeval z (pderiv i Q) ≠ 0) ∧
      ((∃ d, P.IsHomogeneous d) → ∃ d, Q.IsHomogeneous d) := by
  induction h : P.totalDegree using Nat.strong_induction_on generalizing P with
  | ind d ih =>
    obtain ⟨i, hi⟩ := nonconstant_grad z P hp he
    by_cases hq : aeval z (pderiv i P) = 0
    · have hd : 0 < P.totalDegree := by
        by_contra! hn
        rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hn), pderiv_C] at hi
        exact hi rfl
      have hlt := pdeg P i
      obtain ⟨Q, heQ, hnQ, hdeg⟩ := ih _ (by exact show (pderiv i P).totalDegree < d by omega)
        _ hi hq rfl
      refine ⟨Q, heQ, hnQ, ?_⟩
      rintro ⟨e, he'⟩
      exact hdeg ⟨e - 1, he'.pderiv⟩
    · exact ⟨P, he, ⟨i,hq⟩, fun h => h⟩

end Energy44
end

-- EDepend
section
namespace Energy44

open MvPolynomial
variable {K : Type} [Field K] [CharZero K]

def FreeFour (a b c d : K) : Prop :=
  ∀ r s t u : K, ∃ D : Derivation ℚ K K, D a = r ∧ D b = s ∧ D c = t ∧ D d = u

theorem free_four {a b c d : K} (h : AlgebraicIndependent ℚ ![a,b,c,d]) :
    FreeFour a b c d := by
  intro r s t u
  obtain ⟨D,hD⟩ := derivExtend _ h ![r,s,t,u]
  exact ⟨D,hD 0,hD 1,hD 2,hD 3⟩

theorem free_five {a b c d e : K} (h : AlgebraicIndependent ℚ ![a,b,c,d,e])
    (r s t u v : K) : ∃ D : Derivation ℚ K K,
      D a = r ∧ D b = s ∧ D c = t ∧ D d = u ∧ D e = v := by
  obtain ⟨D,hD⟩ := derivExtend _ h ![r,s,t,u,v]
  exact ⟨D,hD 0,hD 1,hD 2,hD 3,hD 4⟩

omit [CharZero K] in
theorem sum_five (f : Fin 5 → K) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Fin.sum_univ_succ]
  ring

theorem dep_kill {a b c d z : K}
    (h : FreeFour a b c d) (h5 : ¬ AlgebraicIndependent ℚ ![a,b,c,d,z])
    (D : Derivation ℚ K K) (ha : D a = 0) (hb : D b = 0) (hc : D c = 0) (hd : D d = 0) :
    D z = 0 := by
  rw [algebraicIndependent_iff, not_forall] at h5
  obtain ⟨P,hP⟩ := h5
  obtain ⟨he,hne⟩ := not_imp.mp hP
  obtain ⟨Q,hQ,⟨j,hj⟩,_⟩ := regular_poly _ _ hne he
  let r : Fin 5 → K := fun i => aeval ![a,b,c,d,z] (pderiv i Q)
  have hr (E : Derivation ℚ K K) :
      r 0 * E a + r 1 * E b + r 2 * E c + r 3 * E d + r 4 * E z = 0 := by
    have ht := tangent ![a,b,c,d,z] Q E
    rw [hQ,map_zero,sum_five] at ht
    exact ht.symm
  by_contra hz
  have hz' : r 4 = 0 := (mul_eq_zero.mp
    (show r 4 * D z = 0 by simpa [ha,hb,hc,hd] using hr D)).resolve_right hz
  have hr' (s t u v : K) : r 0 * s + r 1 * t + r 2 * u + r 3 * v = 0 := by
    obtain ⟨E,hs,ht,hu,hv⟩ := h s t u v
    simpa only [hs,ht,hu,hv,hz',zero_mul,add_zero] using hr E
  apply hj
  change r j = 0
  fin_cases j
  · simpa using hr' 1 0 0 0
  · simpa using hr' 0 1 0 0
  · simpa using hr' 0 0 1 0
  · simpa using hr' 0 0 0 1
  · exact hz'

end Energy44
end

-- ESix
section
namespace Energy44

private theorem vec_injective {n : ℕ} (a : Fin 6) (s : Fin n → Fin 6) :
    Function.Injective (Matrix.vecCons a s) ↔ a ∉ Set.range s ∧ Function.Injective s :=
  Fin.cons_injective_iff

theorem perm_triple (i j k : Fin 6) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ l m n : Fin 6, Function.Injective ![i,j,k,l,m,n] := by
  let T := (Finset.univ : Finset (Fin 6)) \ {i,j,k}
  have ht : T.card = 3 := by
    unfold T
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [hij,hik,hjk]
  obtain ⟨l,m,n,hlm,hln,hmn,he⟩ := Finset.card_eq_three.mp ht
  have h (a : Fin 6) (ha : a ∈ T) : i ≠ a ∧ j ≠ a ∧ k ≠ a := by
    simpa [T,ne_comm] using ha
  obtain ⟨hil,hjl,hkl⟩ := h l (by simp [he])
  obtain ⟨him,hjm,hkm⟩ := h m (by simp [he])
  obtain ⟨hin,hjn,hkn⟩ := h n (by simp [he])
  refine ⟨l,m,n,?_⟩
  have hempty : Function.Injective (![] : Fin 0 → Fin 6) := Function.injective_of_subsingleton _
  simp [vec_injective, Matrix.range_cons, hempty, hij,hik,hjk,hlm,hln,hmn,
    hil,hjl,hkl,him,hjm,hkm,hin,hjn,hkn]

theorem perm_ne {i j k l m n : Fin 6} (h : Function.Injective ![i,j,k,l,m,n]) :
    i ≠ l ∧ i ≠ m ∧ i ≠ n ∧ l ≠ m ∧ l ≠ n ∧ m ≠ n :=
  ⟨h.ne (show (0:Fin 6) ≠ 3 by decide), h.ne (show (0:Fin 6) ≠ 4 by decide),
    h.ne (show (0:Fin 6) ≠ 5 by decide), h.ne (show (3:Fin 6) ≠ 4 by decide),
    h.ne (show (3:Fin 6) ≠ 5 by decide), h.ne (show (4:Fin 6) ≠ 5 by decide)⟩

theorem perm_all {i j k l m n : Fin 6} (h : Function.Injective ![i,j,k,l,m,n])
    (P : Fin 6 → Prop) (hi : P i) (hj : P j) (hk : P k) (hl : P l) (hm : P m) (hn : P n) :
    ∀ a, P a := by
  intro a
  obtain ⟨b,rfl⟩ := h.bijective_of_finite.surjective a
  fin_cases b
  · exact hi
  · exact hj
  · exact hk
  · exact hl
  · exact hm
  · exact hn

theorem sum_six {K : Type} [Field K] (f : Fin 6 → K) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ]
  ring

theorem perm_six {K : Type} [Field K] {i j k l m n : Fin 6}
    (h : Function.Injective ![i,j,k,l,m,n]) (f : Fin 6 → K) :
    ∑ r, f r = f i + f j + f k + f l + f m + f n := by
  let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective _ h.bijective_of_finite
  rw [← e.sum_comp f, sum_six]
  rfl

variable {K : Type} [Field K] [CharZero K]

def Four (x : Fin 6 → K) : Prop :=
  ∀ i j k l : Fin 6, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    FreeFour (x i) (x j) (x k) (x l)

end Energy44
end

-- EOrth
section
namespace Energy44

variable {K : Type} [Field K] [CharZero K] {x g : Fin 6 → K}

theorem sum_derived (hs : ∑ i, x i = 0) (D : Derivation ℚ K K) :
    ∑ i, D (x i) = 0 := by rw [← map_sum, hs, map_zero]

theorem orth_eq_const {i j : Fin 6} (hs : ∑ i, x i = 0) (h4 : Four x)
    (ho : ∀ D : Derivation ℚ K K, ∑ i, g i * D (x i) = 0)
    (hij : i ≠ j) (he : g i = g j) : ∀ k, g k = g i := by
  intro k
  by_cases hki : k = i
  · rw [hki]
  by_cases hkj : k = j
  · rw [hkj, he]
  obtain ⟨l,m,n,h⟩ := perm_triple k i j hki hkj hij
  obtain ⟨hkl,hkm,hkn,hlm,hln,hmn⟩ := perm_ne h
  obtain ⟨D,hk,hl,hm,hn⟩ := h4 k l m n hkl hkm hkn hlm hln hmn 1 0 0 0
  have hS := sum_derived hs D
  have hO := ho D
  rw [perm_six h] at hS hO
  simp only [hk, hl, hm, hn, ← he, mul_one, mul_zero, add_zero] at hS hO
  linear_combination hO - g i * hS

structure BaseNormal (x g : Fin 6 → K) : Prop where
  hg0 : g 0 = 0
  hg1 : g 1 = 1
  hginj : Function.Injective g
  hxsum : ∑ i, x i = 0
  hgsum : ∑ i, g i * x i = 0
  hdg : ∀ D : Derivation ℚ K K, ∑ i, g i * D (x i) = 0
  hquad : Four x

theorem BaseNormal.fixed (h : BaseNormal x g) (D : Derivation ℚ K K)
    (hd : (∀ i, D (x i) = 0) ∨ (∀ i, D (x i) = x i)) : ∀ i, D (g i) = 0 := by
  have h0 : D (g 0) = 0 := by rw [h.hg0, map_zero]
  have h1 : D (g 1) = 0 := by rw [h.hg1, Derivation.map_one_eq_zero]
  have ho (E : Derivation ℚ K K) : ∑ i, D (g i) * E (x i) = 0 := by
    have hu := congrArg D (h.hdg E)
    have hv := h.hdg ⁅D,E⁆
    simp only [map_sum, Derivation.leibniz, smul_eq_mul,
      Finset.sum_add_distrib, map_zero] at hu
    simp only [Derivation.commutator_apply, mul_sub, Finset.sum_sub_distrib] at hv
    have hz : ∑ i, g i * E (D (x i)) = 0 := by
      rcases hd with h'|h'
      · simp [h']
      · simp only [h', h.hdg E]
    rw [hz,sub_zero] at hv
    rw [hv,zero_add] at hu
    simpa only [mul_comm] using hu
  intro i
  exact (orth_eq_const (g := fun j => D (g j)) h.hxsum h.hquad ho
    (show (0 : Fin 6) ≠ 1 by decide) (h0.trans h1.symm) i).trans h0

omit [CharZero K] in
theorem vanish_six {i j k l m n : Fin 6} (p : Function.Injective ![i,j,k,l,m,n])
    (hg : Function.Injective g) (y : Fin 6 → K) (hs : ∑ i, y i = 0)
    (ho : ∑ i, g i * y i = 0) (hi : y i = 0) (hl : y l = 0) (hm : y m = 0)
    (hn : y n = 0) : ∀ a, y a = 0 := by
  rw [perm_six p] at hs ho
  simp only [hi,hl,hm,hn,mul_zero,zero_add,add_zero] at hs ho
  have hjk : j ≠ k := p.ne (show (1:Fin 6) ≠ 2 by decide)
  have hgjk := sub_ne_zero.mpr (hg.ne hjk)
  have hj : y j = 0 := by
    apply (mul_eq_zero.mp (show (g j - g k) * y j = 0 by
      linear_combination ho - g k * hs)).resolve_left hgjk
  have hk : y k = 0 := by simpa only [hj,zero_add] using hs
  exact perm_all p (fun a => y a = 0) hi hj hk hl hm hn

theorem BaseNormal.radial (h : BaseNormal x g) :
    ∃ D : Derivation ℚ K K, (∀ i, D (x i) = x i) ∧ ∀ i, D (g i) = 0 := by
  have hinj : Function.Injective ![(0:Fin 6),1,2,3,4,5] := by
    intro a b hab
    have he : ![(0:Fin 6),1,2,3,4,5] = id := by funext i; fin_cases i <;> rfl
    rw [he] at hab
    exact hab
  obtain ⟨D,h0,h3,h4,h5⟩ := h.hquad 0 3 4 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (x 0) (x 3) (x 4) (x 5)
  have he : ∀ i, D (x i) = x i := by
    have he := vanish_six hinj h.hginj (fun i => D (x i) - x i)
      (by rw [Finset.sum_sub_distrib, sum_derived h.hxsum D, h.hxsum, sub_zero])
      (by simp only [mul_sub, Finset.sum_sub_distrib, h.hdg D, h.hgsum, sub_zero])
      (sub_eq_zero.mpr h0) (sub_eq_zero.mpr h3) (sub_eq_zero.mpr h4) (sub_eq_zero.mpr h5)
    exact fun i => sub_eq_zero.mp (he i)
  exact ⟨D,he,h.fixed D (.inr he)⟩

end Energy44
end

-- EProject
section
namespace Energy44

variable {K : Type} [Field K] [CharZero K] {x g : Fin 6 → K}

private theorem transfer {a b c u v w : K} (hs : a + b + c + u + v + w = 0)
    (h4 : AlgebraicIndependent ℚ ![a,b,c,u]) (h4' : AlgebraicIndependent ℚ ![a,u,v,w])
    (ha : ¬ AlgebraicIndependent ℚ ![a,b,c,u,v])
    (hb : ¬ AlgebraicIndependent ℚ ![a,u,v,w,b])
    (A : Derivation ℚ K K) (haa : A a = 1) (has : A a + A b + A c = 0)
    (hau : A u = 0) (hav : A v = 0) (D : Derivation ℚ K K)
    (hda : D a = 0) (hdb : D b = 0) (hdc : D c = 0) (hdu : D u = 0) :
    D (A b) = 0 := by
  have hdv := dep_kill (free_four h4) ha D hda hdb hdc hdu
  have haw : A w = 0 := by
    have h := congrArg A hs
    simpa only [map_add,map_zero,has,hau,hav,zero_add] using h
  have hdw : D w = 0 := by
    have h := congrArg D hs
    simpa only [map_add,map_zero,hda,hdb,hdc,hdu,hdv,zero_add] using h
  have hb' := dep_kill (free_four h4') hb ⁅D,A⁆
    (by rw [Derivation.commutator_apply,haa,hda,Derivation.map_one_eq_zero,map_zero,sub_zero])
    (by rw [Derivation.commutator_apply,hau,hdu,map_zero,map_zero,sub_zero])
    (by rw [Derivation.commutator_apply,hav,hdv,map_zero,map_zero,sub_zero])
    (by rw [Derivation.commutator_apply,haw,hdw,map_zero,map_zero,sub_zero])
  simpa only [Derivation.commutator_apply,hdb,map_zero,sub_zero] using hb'

private theorem BaseNormal.ratio {i j k l m n : Fin 6} (h : BaseNormal x g)
    (p : Function.Injective ![i,j,k,l,m,n]) (A : Derivation ℚ K K)
    (hi : A (x i) = 1) (hl : A (x l) = 0) (hm : A (x m) = 0) (hn : A (x n) = 0) :
    (A (x i) + A (x j) + A (x k) = 0) ∧ (g i-g k)/(g j-g k) = - A (x j) := by
  have hs := sum_derived h.hxsum A
  have ho := h.hdg A
  rw [perm_six p] at hs ho
  simp only [hl,hm,hn,add_zero,mul_zero] at hs ho
  refine ⟨hs, ?_⟩
  rw [hi] at hs ho
  have hjk : j ≠ k := p.ne (show (1:Fin 6) ≠ 2 by decide)
  apply (div_eq_iff (sub_ne_zero.mpr (h.hginj.ne hjk))).mpr
  linear_combination ho - g k * hs

theorem BaseNormal.project (h : BaseNormal x g) (hc : Complete x)
    (i j k : Fin 6) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (D : Derivation ℚ K K) (hi : D (x i) = 0) (hj : D (x j) = 0) (hk : D (x k) = 0) :
    D ((g i-g k)/(g j-g k)) = 0 := by
  obtain ⟨l,m,n,p⟩ := perm_triple i j k hij hik hjk
  obtain ⟨u,v,w,hs,h5,h4,h4',ha,hb,hc'⟩ := hc i j k l m n p
  have hf : FreeFour (x l) (x m) (x n) (-u) := by
    intro s t b c
    obtain ⟨E,_,hl,hm,hn,hu⟩ := free_five h5 0 s t b (-c)
    exact ⟨E,hl,hm,hn,by rw [map_neg,hu,neg_neg]⟩
  obtain ⟨A,hai,hal,ham,han,hau⟩ := free_five h5 1 0 0 0 0
  have hav : A v = 0 := by
    have hv := dep_kill hf hb A hal ham han (by rw [map_neg,hau,neg_zero])
    simpa only [map_neg,neg_eq_zero] using hv
  obtain ⟨has,hr⟩ := h.ratio p A hai hal ham han
  obtain ⟨B,hbi,hbl,hbm,hbn,hbu⟩ := free_five h5 0 0 0 0 1
  have hbx := vanish_six p h.hginj (fun a => B (x a)) (sum_derived h.hxsum B)
    (h.hdg B) hbi hbl hbm hbn
  have hbg := h.fixed B (.inl hbx)
  have hbr : B ((g i-g k)/(g j-g k)) = 0 := by
    simp only [Derivation.leibniz_div,map_sub,hbg,sub_zero,smul_zero]
  let E : Derivation ℚ K K := D - (D u) • B
  have he (a : Fin 6) (hda : D (x a) = 0) : E (x a) = 0 := by
    simp only [E, sub_apply, smul_apply, hbx, hda, smul_zero, sub_zero]
  have heu : E u = 0 := by
    simp only [E, sub_apply, smul_apply, hbu, smul_eq_mul, mul_one, sub_self]
  have her : E ((g i-g k)/(g j-g k)) = 0 := by
    rw [hr, map_neg, neg_eq_zero]
    exact transfer hs h4 h4' ha hc' A hai has hau hav E (he i hi) (he j hj) (he k hk) heu
  simpa only [E, sub_apply, smul_apply, hbr, smul_zero, sub_zero] using her

end Energy44
end

-- ERegular
section
namespace Energy44

open MvPolynomial
variable {K : Type} [Field K] [CharZero K] {x : Fin 6 → K}

omit [CharZero K] in
private theorem normalize_sum {r y : Fin 6 → K} (hs : ∑ i, y i = 0)
    (hr : ∑ i, r i * y i = 0) : ∑ i, (r i - r 0) / (r 1 - r 0) * y i = 0 := by
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hs, hr, mul_zero, sub_zero, zero_div]

private theorem normalize (hs : ∑ i, x i = 0) (h4 : Four x)
    (r : Fin 6 → K) (hr : ∃ k, r k ≠ r 5)
    (he : ∑ i, r i * x i = 0) (ho : ∀ D : Derivation ℚ K K, ∑ i, r i * D (x i) = 0) :
    ∃ g, BaseNormal x g := by
  have hinj : Function.Injective r := by
    obtain ⟨k,hk⟩ := hr
    intro i j hij
    by_contra hi
    have hconst := orth_eq_const hs h4 ho hi hij
    exact hk ((hconst k).trans (hconst 5).symm)
  let g : Fin 6 → K := fun i => (r i - r 0) / (r 1 - r 0)
  have hd : r 1 - r 0 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have gi : Function.Injective g := by
    intro i j hij
    exact hinj (sub_left_inj.mp ((div_left_inj₀ hd).mp hij))
  exact ⟨g, by simp [g], div_self hd, gi, hs, normalize_sum hs he,
    fun D => normalize_sum (sum_derived hs D) (ho D), h4⟩

theorem make_base (hs : ∑ i, x i = 0) (h4 : Four x)
    (hP : ∃ (P : MvPolynomial (Fin 5) ℚ) (d : ℕ), P ≠ 0 ∧ P.IsHomogeneous d ∧
      aeval ![x 0,x 1,x 2,x 3,x 4] P = 0) :
    ∃ g, BaseNormal x g := by
  obtain ⟨P,d,hp,hd,he⟩ := hP
  obtain ⟨Q,hq,⟨j,hj⟩,hdeg⟩ := regular_poly _ _ hp he
  obtain ⟨e,he'⟩ := hdeg ⟨d,hd⟩
  let z : Fin 5 → K := ![x 0,x 1,x 2,x 3,x 4]
  let b : Fin 5 → K := fun i => aeval z (pderiv i Q)
  let r : Fin 6 → K := ![b 0,b 1,b 2,b 3,b 4,0]
  have hr : ∃ k, r k ≠ r 5 := by
    refine ⟨j.castSucc, ?_⟩
    fin_cases j <;> exact hj
  refine normalize hs h4 r hr ?_ ?_
  · have h := homogeneous_tangent he' z
    rw [sum_five, show aeval z Q = 0 from hq, mul_zero] at h
    rw [sum_six, show r 5 = 0 from rfl, zero_mul, add_zero]
    exact h
  · intro D
    have h := tangent z Q D
    rw [show aeval z Q = 0 from hq, map_zero, sum_five] at h
    rw [sum_six, show r 5 = 0 from rfl, zero_mul, add_zero]
    exact h.symm

end Energy44
end

-- ENormal
section
namespace Energy44

theorem normal {K : Type} [Field K] [CharZero K] (x : Fin 6 → K)
    (hs : ∑ i, x i = 0)
    (h4 : ∀ i j k l : Fin 6, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      AlgebraicIndependent ℚ ![x i,x j,x k,x l])
    (hP : ∃ (P : MvPolynomial (Fin 5) ℚ) (d : ℕ), P ≠ 0 ∧ P.IsHomogeneous d ∧
      MvPolynomial.aeval ![x 0,x 1,x 2,x 3,x 4] P = 0)
    (hc : Complete x) : ∃ g, Normal x g := by
  have hq : Four x := fun i j k l hij hik hil hjk hjl hkl =>
    free_four (h4 i j k l hij hik hil hjk hjl hkl)
  obtain ⟨g,h⟩ := make_base hs hq hP
  exact ⟨g, h.hg0,h.hg1,h.hginj,hs,h.hgsum,h.hdg,h.hquad,h.project hc,h.radial⟩

end Energy44
end

-- EXDef
section
noncomputable section
namespace Energy44
open Filter MvPolynomial

abbrev XT {I : Type} (l : Ultrafilter I) (v : I → Row) (j : Slot) :
    Germ (l : Filter I) ℚ := ↑(fun i => term (v i) j)

def More {I : Type} (l : Ultrafilter I) (v : I → Row) : Prop :=
  ∀ e : Order6, ∃ y : I → Row,
    (∀ i j, (y i j).Prime) ∧ (∀ i, Function.Injective (y i)) ∧
    (∀ n : ℕ, ∀ᶠ i in (l : Filter I), ∀ j, n ≤ y i j) ∧
    (∀ i, ∑ j, term (y i) j = 0) ∧
    (∀ E : Order6, AlgebraicIndependent ℚ ![XT l y (E 0),XT l y (E 1),XT l y (E 2),XT l y (E 3)]) ∧
    (∀ i, first3 e (y i) = first3 e (v i)) ∧
    (∀ i (j : Slot), 3 ≤ j.val → ∀ k, y i (e j) ≠ v i k) ∧
    AlgebraicIndependent ℚ ![XT l v (e 0),XT l v (e 3),XT l v (e 4),XT l v (e 5),XT l y (e 3)]

theorem evalGerm {I : Type} {n : ℕ} (l : Ultrafilter I) (f : I → Fin n → ℚ)
    (P : MvPolynomial (Fin n) ℚ) :
    aeval (fun j => (↑(fun i => f i j) : Germ (l : Filter I) ℚ)) P =
      Germ.ofFun (fun i => eval (f i) P) := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    simp only [aeval_C,eval_C]
    let e : ℚ →+* Germ (l : Filter I) ℚ :=
      (Germ.coeRingHom (l : Filter I)).comp (Pi.constRingHom I ℚ)
    rw [RingHom.ext_rat (algebraMap ℚ (Germ (l : Filter I) ℚ)) e]
    rfl
  | add P Q hP hQ =>
    simp only [map_add,hP,hQ]
    rfl
  | mul_X P i hP =>
    simp only [map_mul,aeval_X,eval_X,hP]
    rfl

end Energy44

end
end

-- EXLift
section
noncomputable section
namespace Energy44
open Filter MvPolynomial
namespace XForms

variable {I : Type}

def Relation {K : Type} [Field K] [CharZero K] (a b c d e : K) : Prop :=
  ∃ (P : MvPolynomial (Fin 5) ℚ) (r : ℕ), P ≠ 0 ∧ P.IsHomogeneous r ∧
    aeval ![a,b,c,d,e] P = 0

theorem Relation.dep {K : Type} [Field K] [CharZero K] {a b c d e : K}
    (h : Relation a b c d e) : ¬AlgebraicIndependent ℚ ![a,b,c,d,e] := by
  obtain ⟨P,_,hp,_,he⟩ := h
  exact fun hi => hp (hi.eq_zero_of_aeval_eq_zero P he)

abbrev val (l : Ultrafilter I) (x : I → Slot → ℚ) (j : Slot) :
    Germ (l : Filter I) ℚ := ↑(fun i => x i j)

theorem lift_packet (l : Ultrafilter I) (p : I → Row) (x : I → Slot → ℚ)
    (hp : ∀ i, Forms.Packet (p i) (x i))
    (hb : ∀ n : ℕ, ∀ᶠ i in (l : Filter I), n ≤ p i 0)
    (hs : ∀ i, ∑ j, x i j = 0) :
    Relation (val l x 0) (val l x 1) (val l x 2) (val l x 3) (val l x 4) := by
  obtain ⟨P,d,T,hne,hd,h⟩ := Forms.exceptional
  refine ⟨P,d,hne,hd,?_⟩
  let f : I → Fin 5 → ℚ := fun i => ![x i 0,x i 1,x i 2,x i 3,x i 4]
  have he : ![val l x 0,val l x 1,val l x 2,val l x 3,val l x 4] =
      fun j => (↑(fun i => f i j) : Germ (l : Filter I) ℚ) := by
    funext j; fin_cases j <;> rfl
  rw [he, evalGerm]
  exact (Germ.coe_eq (f := fun i => eval (f i) P) (g := fun _ => 0)).mpr
    ((hb T).mono fun i hi => h (p i) (x i) (hp i) hi (hs i))

theorem term_power (v : Row) (j : Slot) :
    term v j = (v j:ℚ)^17 ∨ term v j = -(v j:ℚ)^17 := by
  unfold term sign
  split <;> simp

theorem relation (l : Ultrafilter I) (v : I → Row)
    (hp : ∀ i j, (v i j).Prime) (hi : ∀ i, Function.Injective (v i))
    (hbig : ∀ n : ℕ, ∀ᶠ i in (l:Filter I), ∀ j, n ≤ v i j)
    (hs : ∀ i, ∑ j, term (v i) j = 0) (e : Order6) :
    Relation (XT l v (e 0)) (XT l v (e 1)) (XT l v (e 2)) (XT l v (e 3)) (XT l v (e 4)) := by
  refine lift_packet l (fun i j => v i (e j)) (fun i j => term (v i) (e j)) ?_ ?_ ?_
  · exact fun i => ⟨fun j => hp i (e j), (hi i).comp e.injective,
      fun j => term_power (v i) (e j)⟩
  · exact fun n => (hbig n).mono (fun _ hn => hn (e 0))
  · exact fun i => (Equiv.sum_comp e (term (v i))).trans (hs i)

theorem sum_X (l : Ultrafilter I) (v : I → Row) (hs : ∀ i, ∑ j, term (v i) j = 0) :
    ∑ j, XT l v j = 0 := by
  rw [sum_six]
  exact (Germ.coe_eq (f := fun i => term (v i) 0 + term (v i) 1 + term (v i) 2 +
    term (v i) 3 + term (v i) 4 + term (v i) 5) (g := fun _ => 0)).mpr
    (Eventually.of_forall fun i => (sum_six (term (v i))).symm.trans (hs i))

end XForms
end Energy44

end
end

-- EXMixed
section
noncomputable section
namespace Energy44.XForms
open Filter

private def mixed (e : Order6) (x y : Row) (j : Slot) : ℕ :=
  if j.val < 3 then x (e (j + 3)) else y (e j)

private def mixedValue (e : Order6) (x y : Row) (j : Slot) : ℚ :=
  if j.val < 3 then term x (e (j + 3)) else -term y (e j)

private theorem mixed_packet (e : Order6) (x y : Row)
    (hp : ∀ j, (x j).Prime) (hi : Function.Injective x)
    (hp' : ∀ j, (y j).Prime) (hi' : Function.Injective y)
    (hd : ∀ j : Slot, 3 ≤ j.val → ∀ k, y (e j) ≠ x k) :
    Forms.Packet (mixed e x y) (mixedValue e x y) := by
  constructor
  · intro j
    unfold mixed
    split
    · exact hp _
    · exact hp' _
  · intro j k he
    unfold mixed at he
    split_ifs at he with hj hk hk
    · exact add_right_cancel (e.injective (hi he))
    · exact (hd k (Nat.le_of_not_lt hk) _ he.symm).elim
    · exact (hd j (Nat.le_of_not_lt hj) _ he).elim
    · exact e.injective (hi' he)
  · intro j
    unfold mixedValue mixed
    split
    · exact term_power x _
    · rcases term_power y (e j) with h|h
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h,neg_neg])

private theorem same_terms (e : Order6) (x y : Row) (he : first3 e y = first3 e x) :
    term y (e 0) = term x (e 0) ∧ term y (e 1) = term x (e 1) ∧
    term y (e 2) = term x (e 2) := by
  have h0 : y (e 0) = x (e 0) := congrFun he 0
  have h1 : y (e 1) = x (e 1) := congrFun he 1
  have h2 : y (e 2) = x (e 2) := congrFun he 2
  simp only [term,h0,h1,h2,and_self]

private theorem mixed_sum (e : Order6) (x y : Row)
    (hs : ∑ j, term x j = 0) (hs' : ∑ j, term y j = 0) (he : first3 e y = first3 e x) :
    ∑ j, mixedValue e x y j = 0 := by
  have hx := ordered e hs
  have hy := ordered e hs'
  obtain ⟨h0,h1,h2⟩ := same_terms e x y he
  rw [h0,h1,h2] at hy
  rw [sum_six]
  change term x (e 3) + term x (e 4) + term x (e 5) + -term y (e 3) +
    -term y (e 4) + -term y (e 5) = 0
  linear_combination hx - hy

variable {I : Type}

theorem same_X (l : Ultrafilter I) (e : Order6) (x y : I → Row)
    (he : ∀ i, first3 e (y i) = first3 e (x i)) :
    XT l y (e 0) = XT l x (e 0) ∧ XT l y (e 1) = XT l x (e 1) ∧ XT l y (e 2) = XT l x (e 2) := by
  have hh (j : Slot) (ha : ∀ i, term (y i) j = term (x i) j) : XT l y j = XT l x j := by
    unfold XT
    rw [funext ha]
  exact ⟨hh _ (fun i => (same_terms e _ _ (he i)).1),
    hh _ (fun i => (same_terms e _ _ (he i)).2.1),
    hh _ (fun i => (same_terms e _ _ (he i)).2.2)⟩

theorem mixed_relation (l : Ultrafilter I) (e : Order6) (x y : I → Row)
    (hp : ∀ i j, (x i j).Prime) (hi : ∀ i, Function.Injective (x i))
    (hbig : ∀ n : ℕ, ∀ᶠ i in (l:Filter I), ∀ j, n ≤ x i j)
    (hs : ∀ i, ∑ j, term (x i) j = 0)
    (hp' : ∀ i j, (y i j).Prime) (hi' : ∀ i, Function.Injective (y i))
    (hs' : ∀ i, ∑ j, term (y i) j = 0)
    (he : ∀ i, first3 e (y i) = first3 e (x i))
    (hd : ∀ i (j : Slot), 3 ≤ j.val → ∀ k, y i (e j) ≠ x i k) :
    Relation (XT l x (e 3)) (XT l x (e 4)) (XT l x (e 5)) (-XT l y (e 3)) (-XT l y (e 4)) :=
  lift_packet l (fun i => mixed e (x i) (y i)) (fun i => mixedValue e (x i) (y i))
    (fun i => mixed_packet e _ _ (hp i) (hi i) (hp' i) (hi' i) (hd i))
    (fun n => (hbig n).mono (fun _ hn => hn (e 3)))
    (fun i => mixed_sum e _ _ (hs i) (hs' i) (he i))

end Energy44.XForms

end
end

-- EXNormal
section
noncomputable section
namespace Energy44
open Filter XForms

private def rotateX : Order6 :=
  Equiv.ofBijective ![(0:Slot),3,4,5,1,2] (Function.Injective.bijective_of_finite
    (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all))

variable {I : Type}

private theorem completeX (l : Ultrafilter I) (v : I → Row)
    (hp : ∀ i j, (v i j).Prime) (hi : ∀ i, Function.Injective (v i))
    (hbig : ∀ n : ℕ, ∀ᶠ i in (l:Filter I), ∀ j, n ≤ v i j)
    (hs : ∀ i, ∑ j, term (v i) j = 0) (more : More l v) : Complete (XT l v) := by
  intro a b c d e f hinj
  let E : Order6 := Equiv.ofBijective _ hinj.bijective_of_finite
  obtain ⟨y,hp',hi',hbig',hs',h4',he,hd,h5⟩ := more E
  obtain ⟨h0,h1,h2⟩ := same_X l E v y he
  change XT l y a = XT l v a at h0
  change XT l y b = XT l v b at h1
  change XT l y c = XT l v c at h2
  refine ⟨XT l y d, XT l y e, XT l y f, ?_, h5, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h0,← h1,← h2]
    exact ordered E (sum_X l y hs')
  · rw [← h0,← h1,← h2]
    exact h4' E
  · rw [← h0]
    exact h4' (rotateX.trans E)
  · rw [← h0,← h1,← h2]
    exact (relation l y hp' hi' hbig' hs' E).dep
  · exact (mixed_relation l E v y hp hi hbig hs hp' hi' hs' he hd).dep
  · rw [← h0,← h1]
    exact (relation l y hp' hi' hbig' hs' (rotateX.trans E)).dep

theorem takeNormal (l : Ultrafilter I) (v : I → Row)
    (hp : ∀ i j, (v i j).Prime) (hi : ∀ i, Function.Injective (v i))
    (hbig : ∀ n : ℕ, ∀ᶠ i in (l:Filter I), ∀ j, n ≤ v i j)
    (hs : ∀ i, ∑ j, term (v i) j = 0)
    (h4 : ∀ e : Order6, AlgebraicIndependent ℚ ![XT l v (e 0),XT l v (e 1),XT l v (e 2),XT l v (e 3)])
    (more : More l v) : ∃ g, Normal (XT l v) g := by
  refine normal (XT l v) (sum_X l v hs) ?_ (relation l v hp hi hbig hs (Equiv.refl _))
    (completeX l v hp hi hbig hs more)
  intro a b c d hab hac had hbc hbd hcd
  obtain ⟨e,h0,h1,h2,h3⟩ := extend4 a b c d hab hac had hbc hbd hcd
  rw [← h0,← h1,← h2,← h3]
  exact h4 e

end Energy44

end
end

-- EXSelect
section
noncomputable section
namespace Energy44
open Filter MvPolynomial
open scoped Classical

variable {l : Ultrafilter Stage} {v y : Stage → Row}

private theorem stage_ne {n : ℕ} (f : Stage → Fin n → ℚ) (P : MvPolynomial (Fin n) ℚ)
    (h : ∀ᶠ i in (l : Filter Stage), eval (f i) P ≠ 0) :
    aeval (fun j => (↑(fun i => f i j) : Germ (l : Filter Stage) ℚ)) P ≠ 0 := by
  rw [evalGerm]
  intro he
  have hz : ∀ᶠ i in (l : Filter Stage), eval (f i) P = 0 :=
    (Germ.coe_eq (f := fun i => eval (f i) P) (g := fun _ => 0)).mp he
  obtain ⟨i,hn,hz⟩ := (h.and hz).exists
  exact hn hz

theorem selectedBig (hl : (l : Filter Stage) ≤ atTop) (hv : ∀ t, Select t (v t))
    (n : ℕ) : ∀ᶠ i in (l : Filter Stage), ∀ j, n ≤ v i j := by
  refine ((eventually_ge_atTop ((n,∅,∅) : Stage)).filter_mono hl).mono ?_
  intro t ht j
  exact le_trans ht.1 (Nat.le_of_not_lt (fun hj => (hv t).avoid (.inl ⟨j,hj⟩)))

theorem selectedAvoid (hl : (l : Filter Stage) ≤ atTop) (hv : ∀ t, Select t (v t))
    (R : Row → Prop) (hR : Sparse R) : ∀ᶠ i in (l : Filter Stage), ¬R (v i) := by
  let b : Exception := ⟨R,hR⟩
  refine ((eventually_ge_atTop ((0,{b},∅) : Stage)).filter_mono hl).mono ?_
  intro t ht h
  exact (hv t).avoid (.inr ⟨b,ht.2.1 (Finset.mem_singleton_self _),h⟩)

theorem selectedFour (hl : (l : Filter Stage) ≤ atTop) (hv : ∀ t, Select t (v t))
    (e : Order6) :
    AlgebraicIndependent ℚ ![XT l v (e 0),XT l v (e 1),XT l v (e 2),XT l v (e 3)] := by
  rw [algebraicIndependent_iff]
  intro P he
  by_contra hp
  have h := selectedAvoid hl hv _ (sparsePoly e P hp)
  apply stage_ne (fun i => first4 e (v i)) P h
  have hh : ![XT l v (e 0),XT l v (e 1),XT l v (e 2),XT l v (e 3)] =
      fun j => (↑(fun i => first4 e (v i) j) : Germ (l : Filter Stage) ℚ) := by
    funext j; fin_cases j <;> rfl
  rw [← hh]
  exact he

theorem selectedFive (hl : (l : Filter Stage) ≤ atTop) (hv : ∀ t, Select t (v t))
    (e : Order6) (hy : ∀ t, Extend t e (v t) (y t)) :
    AlgebraicIndependent ℚ ![XT l v (e 0),XT l v (e 3),XT l v (e 4),XT l v (e 5),XT l y (e 3)] := by
  obtain ⟨E,h0,h1,h2,h3⟩ := extend4 (e 0) (e 3) (e 4) (e 5) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide))
  let f : Stage → Fin 5 → ℚ := fun t => Fin.cons (term (y t) (e 3)) (side e (v t))
  have ha : AlgebraicIndependent ℚ (fun j => (↑(fun i => f i j) : Germ (l : Filter Stage) ℚ)) := by
    rw [algebraicIndependent_iff]
    intro P he
    by_contra hp
    let p := finSuccEquiv ℚ 4 P
    have hp' : p ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv ℚ 4).injective).mpr hp
    have hn := selectedAvoid hl hv _ (sparsePoly E p.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hp'))
    have hm : ∀ᶠ t in (l : Filter Stage), p ∈ t.2.2 :=
      ((eventually_ge_atTop ((0,∅,{p}) : Stage)).filter_mono hl).mono
        fun _ ht => ht.2.2 (Finset.mem_singleton_self _)
    refine stage_ne f P ?_ he
    filter_upwards [hn,hm] with t ht hpt
    change eval (first4 E (v t)) p.leadingCoeff ≠ 0 at ht
    simp only [first4,h0,h1,h2,h3] at ht
    unfold f
    rw [eval_eq_eval_mv_eval']
    apply (hy t).escape p hpt
    intro hz
    have hcoeff := congrArg (fun q : Polynomial ℚ => q.coeff p.natDegree) hz
    simp only [specialize,Polynomial.coeff_map,Polynomial.coeff_zero] at hcoeff
    exact ht hcoeff
  let u : Fin 5 → Fin 5 := ![1,2,3,4,0]
  have hu : Function.Injective u := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [u]
  have hi := ha.comp u hu
  have he : ![XT l v (e 0),XT l v (e 3),XT l v (e 4),XT l v (e 5),XT l y (e 3)] =
      (fun j => (↑(fun i => f i j) : Germ (l : Filter Stage) ℚ)) ∘ u := by
    funext j; fin_cases j <;> rfl
  exact he.symm ▸ hi

theorem selectedMore (hl : (l : Filter Stage) ≤ atTop) (hv : ∀ t, Select t (v t))
    (he : ∀ t e, ∃ y, Extend t e (v t) y) : More l v := by
  intro e
  choose y hy using fun t => he t e
  have hs : ∀ t, Select t (y t) := fun t => (hy t).toSelect
  exact ⟨y, fun t => (hs t).prime, fun t => (hs t).inj, selectedBig hl hs,
    fun t => (hs t).he, selectedFour hl hs, fun t => (hy t).eq, fun t => (hy t).new,
    selectedFive hl hv e hy⟩

theorem selectedNormal (hl : (l : Filter Stage) ≤ atTop) (hv : ∀ t, Select t (v t))
    (he : ∀ t e, ∃ y, Extend t e (v t) y) : ∃ g, Normal (XT l v) g :=
  takeNormal l v (fun t => (hv t).prime) (fun t => (hv t).inj) (selectedBig hl hv)
    (fun t => (hv t).he) (selectedFour hl hv) (selectedMore hl hv he)

end Energy44

end
end
