import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace PlanarFiniteInverse
noncomputable section
open MvPolynomial Finsupp
variable {k : Type*} [Field k]
private abbrev A (k : Type*) [Field k] := MvPolynomial (Fin 2) k

private theorem quotient_bound (g s : Polynomial k) (hs : s ≠ 0)
    (x : AdjoinRoot g) (ann : Polynomial.aeval x s = 0)
    (p : Polynomial k) (gen : Polynomial.aeval x p = AdjoinRoot.root g) :
    g.natDegree ≤ s.natDegree := by
  classical
  let f := AdjoinRoot.liftAlgHom s (Algebra.ofId k (AdjoinRoot g)) x ann
  have hr : AdjoinRoot.root g ∈ f.range := ⟨AdjoinRoot.mk s p,gen⟩
  have ht : f.range = ⊤ := top_unique (by
    rw [← AdjoinRoot.adjoinRoot_eq_top]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hr))
  letI : Module.Finite k (AdjoinRoot s) := Module.Finite.of_basis (AdjoinRoot.powerBasisAux hs)
  have h := LinearMap.finrank_le_finrank_of_surjective (f := f.toLinearMap) (show Function.Surjective f from fun y => show y ∈ f.range from ht.symm ▸ (show y ∈ (⊤ : Subalgebra k (AdjoinRoot g)) from trivial))
  rw [← finrank_quotient_span_eq_natDegree (f := g), ← finrank_quotient_span_eq_natDegree (f := s)]
  exact h

private def ray (v : Fin 2 → k) : A k →ₐ[k] Polynomial k :=
  aeval (fun i => Polynomial.C (v i) * Polynomial.X)

private theorem ray_monomial (v : Fin 2 → k) (e : Fin 2 →₀ ℕ) (a : k) :
    ray v (monomial e a) =
      Polynomial.C (a*v 0^e 0*v 1^e 1)*Polynomial.X^(e 0+e 1) := by
  classical
  simp [ray,aeval_monomial,Finsupp.prod_fintype,Fin.prod_univ_two,mul_pow,pow_add]
  ring

private theorem ray_coeff (v : Fin 2 → k) (F : A k) (n : ℕ) :
    (ray v F).coeff n = eval v (homogeneousComponent n F) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add P Q hp hq => simp [hp,hq]
  | monomial e a =>
    rw [ray_monomial]
    have hh := isHomogeneous_monomial (σ := Fin 2) a (show e.degree = e.degree from rfl)
    rw [homogeneousComponent_of_mem hh]
    simp only [Finsupp.degree_eq_sum,Fin.sum_univ_two,Polynomial.coeff_C_mul_X_pow]
    by_cases h : n=e 0+e 1
    · simp [h,eval_monomial,Finsupp.prod_fintype,Fin.prod_univ_two,mul_assoc]
    · simp [h,Ne.symm h]

private theorem ray_bound (v : Fin 2 → k) (F : A k) : (ray v F).natDegree ≤ F.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [ray_coeff,homogeneousComponent_eq_zero _ _ hn,map_zero]

private theorem ray_select [Infinite k] (F : A k) (hF : F ≠ 0) (i : Fin 2) :
    ∃ v : Fin 2 → k, v i ≠ 0 ∧ (ray v F).natDegree = F.totalDegree := by
  classical
  let T := homogeneousComponent F.totalDegree F
  have ht : T ≠ 0 := by
    obtain ⟨e,he,hm⟩ := F.support.exists_mem_eq_sup (by simpa) (fun e => e.degree)
    change F.totalDegree = e.degree at hm
    intro hz
    have hh := congrArg (fun P : A k => P.coeff e) hz
    exact (MvPolynomial.mem_support_iff.mp he) (by simpa [T,coeff_homogeneousComponent,hm] using hh)
  have ne : X i * T ≠ 0 := mul_ne_zero (X_ne_zero i) ht
  have ex : ∃ v : Fin 2 → k, eval v (X i*T) ≠ 0 := by
    by_contra! h
    apply ne
    apply MvPolynomial.funext
    simpa using h
  obtain ⟨v,hv⟩ := ex
  rw [map_mul,eval_X] at hv
  refine ⟨v,left_ne_zero_of_mul hv,le_antisymm (ray_bound ..) ?_⟩
  apply Polynomial.le_natDegree_of_ne_zero
  rw [ray_coeff]
  exact right_ne_zero_of_mul hv

private theorem ray_one (v : Fin 2 → k) (P : A k) :
    (ray v P).coeff 1 = v 0 * constantCoeff (pderiv 0 P) + v 1 * constantCoeff (pderiv 1 P) := by
  let H := homogeneousComponent 1 P
  have hh : H.IsHomogeneous 1 := homogeneousComponent_isHomogeneous .. 
  have der (j) : pderiv j H = C (constantCoeff (pderiv j P)) := by
    have h₀ : (pderiv j H).IsHomogeneous 0 := hh.pderiv
    rw [totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous _).mpr h₀)]
    congr 1
    change (pderiv j H).coeff 0 = (pderiv j P).coeff 0
    simp [H,coeff_pderiv,coeff_homogeneousComponent,Finsupp.degree_single]
  have eu := hh.sum_X_mul_pderiv
  simp only [Fin.sum_univ_two,one_smul] at eu
  rw [ray_coeff]
  change eval v H = _
  rw [← eu,der,der]
  simp

private theorem inverse_bound [Infinite k] (F G : Fin 2 → A k) (D : ℕ)
    (hf : ∀ i, (F i).totalDegree ≤ D)
    (normal : ∀ i j, constantCoeff (pderiv j (F i)) = if i=j then 1 else 0)
    (inv : ∀ i, bind₁ G (F i) = X i) (i : Fin 2) : (G i).totalDegree ≤ D := by
  classical
  by_cases hG : G i = 0
  · simp [hG]
  obtain ⟨v,hv,top⟩ := ray_select (G i) hG i
  let j : Fin 2 := 1-i
  have neq : i ≠ j := by fin_cases i <;> decide
  have cases₂ (a : Fin 2) : a=i ∨ a=j := by fin_cases i <;> fin_cases a <;> decide
  let u : Fin 2 → k := fun a => if a=i then 0 else 1
  let g := ray v (G i)
  let h := ray v (G j)
  let x := AdjoinRoot.mk g h
  let f := fun a => ray u (F a)
  let s := Polynomial.C (v i) * f j - Polynomial.C (v j) * f i
  have hlin (a) : (f a).coeff 1 = u a := by
    rw [show f a = ray u (F a) from rfl,ray_one]
    simp only [normal]
    fin_cases a <;> simp
  have hs : s ≠ 0 := by
    intro hz
    have h₁ := congrArg (fun p : Polynomial k => p.coeff 1) hz
    simp [s,Polynomial.coeff_C_mul,hlin,u,neq.symm,hv] at h₁
  have eqhom : (Polynomial.aeval x).comp (ray u) =
      ((AdjoinRoot.mkₐ g).comp (ray v)).comp (bind₁ G) := by
    apply MvPolynomial.algHom_ext
    intro a
    change Polynomial.aeval x (ray u (X a)) = AdjoinRoot.mk g (ray v (bind₁ G (X a)))
    rw [bind₁_X_right,show ray u (X a) = Polynomial.C (u a)*Polynomial.X from aeval_X ..]
    rcases cases₂ a with hi | hj
    · subst a
      change _ = AdjoinRoot.mk g g
      simp [u,AdjoinRoot.mk_self]
    · subst a
      change _ = x
      simp [u,neq.symm]
  have img (a) : Polynomial.aeval x (f a) = AdjoinRoot.of g (v a)*AdjoinRoot.root g := by
    have eq := DFunLike.congr_fun eqhom (F a)
    simpa [f,AlgHom.comp_apply,inv,ray] using eq
  have ann : Polynomial.aeval x s = 0 := by
    simp only [s,map_sub,map_mul,Polynomial.aeval_C,img,AdjoinRoot.algebraMap_eq]
    ring
  have gen : Polynomial.aeval x (Polynomial.C (v i)⁻¹ * f i) = AdjoinRoot.root g := by
    rw [map_mul,Polynomial.aeval_C,img,AdjoinRoot.algebraMap_eq,← mul_assoc,← map_mul,inv_mul_cancel₀ hv,map_one,one_mul]
  have deg := quotient_bound g s hs x ann _ gen
  rw [← top]
  apply deg.trans
  apply (Polynomial.natDegree_sub_le ..).trans
  apply max_le
  · exact (Polynomial.natDegree_C_mul_le ..).trans ((ray_bound ..).trans (hf j))
  · exact (Polynomial.natDegree_C_mul_le ..).trans ((ray_bound ..).trans (hf i))

private abbrev I (k : Type*) [Field k] := idealOfVars (Fin 2) k
private theorem maps_I (A : Fin 2 → MvPolynomial (Fin 2) k) (ha : ∀ i,A i ∈ I k) :
    I k ≤ (I k).comap (bind₁ A).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change bind₁ A (X i) ∈ I k
  simpa using ha i

private theorem bind_diff {A B : Fin 2 → MvPolynomial (Fin 2) k} {n : ℕ}
    (hd : ∀ i, A i-B i ∈ I k ^ n) (P : MvPolynomial (Fin 2) k) :
    bind₁ A P-bind₁ B P ∈ I k ^ n := by
  let J := I k ^ n
  apply (Ideal.Quotient.eq (I := J)).mp
  let π := Ideal.Quotient.mkₐ k J
  have hh : π.comp (bind₁ A) = π.comp (bind₁ B) := by
    apply MvPolynomial.algHom_ext
    intro i
    change π (bind₁ A (X i)) = π (bind₁ B (X i))
    rw [bind₁_X_right,bind₁_X_right]
    exact (Ideal.Quotient.eq (I := J)).mpr (hd i)
  exact DFunLike.congr_fun hh P

private theorem quadratic_diff {A B : Fin 2 → MvPolynomial (Fin 2) k} {n : ℕ}
    (ha : ∀ i,A i ∈ I k) (hb : ∀ i,B i ∈ I k) (hd : ∀ i,A i-B i ∈ I k ^ n)
    {P : MvPolynomial (Fin 2) k} (hp : P ∈ I k ^ 2) :
    bind₁ A P-bind₁ B P ∈ I k ^ (n+1) := by
  rw [pow_two] at hp
  rw [pow_succ]
  refine Submodule.mul_induction_on hp ?_ ?_
  · intro p hP q hQ
    rw [map_mul,map_mul,show bind₁ A p * bind₁ A q - bind₁ B p * bind₁ B q =
      (bind₁ A p-bind₁ B p)*bind₁ A q + (bind₁ A q-bind₁ B q)*bind₁ B p by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul (bind_diff hd p) (maps_I A ha hQ))
      (Ideal.mul_mem_mul (bind_diff hd q) (maps_I B hb hP))
  · intro p q ep eq
    simp only [map_add]
    rw [show bind₁ A p+bind₁ A q-(bind₁ B p+bind₁ B q) =
      (bind₁ A p-bind₁ B p)+(bind₁ A q-bind₁ B q) by ring]
    exact Ideal.add_mem _ ep eq

private theorem deepen {P : A k} {n : ℕ} (hp : P ∈ I k ^ n) :
    P-homogeneousComponent n P ∈ I k ^ (n+1) := by
  apply (mem_pow_idealOfVars_iff' ..).mpr
  intro e he
  rw [coeff_sub,coeff_homogeneousComponent]
  split_ifs with h
  · exact sub_self _
  · simp [(mem_pow_idealOfVars_iff' ..).mp hp e (by omega)]

private theorem normal_mem (P : A k) (h₀ : constantCoeff P = 0)
    (h₁ : ∀ j, constantCoeff (pderiv j P) = 0) : P ∈ I k ^ 2 := by
  apply (mem_pow_idealOfVars_iff' ..).mpr
  intro e he
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_two] at he
  have h (j) : P.coeff (Finsupp.single j 1) = 0 := by
    have hz := h₁ j
    change (pderiv j P).coeff 0 = 0 at hz
    simpa [coeff_pderiv] using hz
  have cases : e = 0 ∨ e = Finsupp.single 0 1 ∨ e = Finsupp.single 1 1 := by
    by_cases h0 : e 0=0
    · by_cases h1 : e 1=0
      · left; ext i; fin_cases i <;> simp_all
      · right; right; ext i; fin_cases i <;> simp_all <;> omega
    · right; left; ext i; fin_cases i <;> simp_all <;> omega
  rcases cases with rfl | rfl | rfl
  · exact h₀
  · exact h 0
  · exact h 1

private theorem bind_degree (B : Fin 2 → A k) {d : ℕ} (hb : ∀ i,(B i).totalDegree ≤ d) (P : A k) :
    (bind₁ B P).totalDegree ≤ P.totalDegree*d := by
  classical
  conv_lhs => rw [P.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [bind₁_monomial]
  change (C _ * e.prod (fun i n => B i^n)).totalDegree ≤ _
  rw [Finsupp.prod_fintype,Fin.prod_univ_two]
  · apply (totalDegree_mul ..).trans
    rw [totalDegree_C,zero_add]
    apply (totalDegree_mul ..).trans
    have h₀ := (totalDegree_pow (B 0) (e 0)).trans (Nat.mul_le_mul_left _ (hb 0))
    have h₁ := (totalDegree_pow (B 1) (e 1)).trans (Nat.mul_le_mul_left _ (hb 1))
    have h : e 0+e 1 ≤ P.totalDegree := by
      simpa [Finsupp.degree_eq_sum,Fin.sum_univ_two] using
        (show e.degree ≤ P.totalDegree from le_totalDegree he)
    exact (Nat.add_le_add h₀ h₁).trans (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right d h)
  · simp

private theorem xmem (i : Fin 2) : (X i : A k) ∈ I k :=
  Ideal.subset_span ⟨i,rfl⟩

private theorem homogeneous_mem (P : A k) (n : ℕ) :
    homogeneousComponent n P ∈ I k ^ n := by
  apply (mem_pow_idealOfVars_iff' ..).mpr
  intro e he
  simp [coeff_homogeneousComponent,he.ne]

private theorem unique_mod (S : Fin 2 → A k) (hs : ∀ i,S i ∈ I k^2)
    (A B : Fin 2 → MvPolynomial (Fin 2) k) (ha : ∀ i,A i ∈ I k) (hb : ∀ i,B i ∈ I k)
    (N : ℕ) (he : ∀ i, (A i+bind₁ A (S i))-(B i+bind₁ B (S i)) ∈ I k^N) :
    ∀ i, A i-B i ∈ I k^N := by
  have lower (n : ℕ) (hn : n ≤ N) : ∀ i,A i-B i ∈ I k^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro i
      have diff := quadratic_diff ha hb (ih (by omega)) (hs i)
      have res := Ideal.pow_le_pow_right hn (he i)
      convert (I k^(n+1)).sub_mem res diff using 1 <;> ring
  exact lower N le_rfl

private def approximation (S : Fin 2 → A k) : ℕ → Fin 2 → A k
  | 0 => X
  | r+1 => fun i => approximation S r i - homogeneousComponent (r+2) (bind₁ (approximation S r) (S i))

private theorem approx_spec (S : Fin 2 → A k) (hs : ∀ i,S i ∈ I k^2) (r : ℕ) :
    ∀ i, (approximation S r i).totalDegree ≤ r+1 ∧ approximation S r i ∈ I k ∧
      approximation S r i + bind₁ (approximation S r) (S i) - X i ∈ I k^(r+2) := by
  induction r with
  | zero =>
    intro i
    simp only [approximation,bind₁_X_left,zero_add,totalDegree_X,le_refl,true_and]
    refine ⟨xmem i,?_⟩
    simpa [add_sub_cancel_left] using hs i
  | succ r ih =>
    let B := approximation S r
    let T := fun i => homogeneousComponent (r+2) (bind₁ B (S i))
    let B' := approximation S (r+1)
    have defB (i) : B' i=B i-T i := rfl
    have tmem (i) : T i ∈ I k^(r+2) := homogeneous_mem .. 
    have bmem (i) : B' i ∈ I k := by
      rw [defB]
      exact (I k).sub_mem (ih i).2.1 (Ideal.pow_le_self (by omega : r+2≠0) (tmem i))
    have changeB (i) : B' i-B i ∈ I k^(r+2) := by
      rw [defB,sub_right_comm,sub_self,zero_sub]
      exact (I k^(r+2)).neg_mem (tmem i)
    intro i
    change (B' i).totalDegree ≤ _ ∧ B' i ∈ _ ∧ B' i + bind₁ B' (S i)-X i ∈ _
    refine ⟨?_,bmem i,?_⟩
    · rw [defB]
      exact (totalDegree_sub ..).trans (max_le (by have hh := (ih i).1; dsimp [B]; omega)
        (homogeneousComponent_isHomogeneous ..).totalDegree_le)
    · let R := B i + bind₁ B (S i) - X i
      have low : homogeneousComponent (r+2) (B i) = 0 :=
        homogeneousComponent_eq_zero _ _ (Nat.lt_succ_of_le (ih i).1)
      have lowX : homogeneousComponent (r+2) (X i : MvPolynomial (Fin 2) k) = 0 :=
        homogeneousComponent_eq_zero _ _ (by rw [totalDegree_X]; omega)
      have compR : homogeneousComponent (r+2) R = T i := by simp [R,map_sub,map_add,low,lowX,T]
      have hr := deepen (P := R) (n := r+2) (ih i).2.2
      rw [compR] at hr
      have diff := quadratic_diff bmem (fun j => (ih j).2.1) changeB (hs i)
      have hfin := (I k^(r+2+1)).add_mem hr diff
      rw [defB]
      convert hfin using 1 <;> dsimp [R] <;> ring

private theorem negligible {P : A k} {n : ℕ} (hp : P ∈ I k^n) (hd : P.totalDegree < n) : P=0 := by
  ext e
  change P.coeff e = 0
  by_contra hz
  have ge := (mem_pow_idealOfVars_iff ..).mp hp e (MvPolynomial.mem_support_iff.mpr hz)
  have le : e.degree ≤ P.totalDegree := le_totalDegree (MvPolynomial.mem_support_iff.mpr hz)
  omega

private theorem bound_window (P : A k) (d n : ℕ) (hb : P.totalDegree ≤ n)
    (h : ∀ j, d < j → j ≤ n → homogeneousComponent j P=0) : P.totalDegree ≤ d := by
  classical
  by_contra! ht
  have nz : P ≠ 0 := by rintro rfl; simp at ht
  obtain ⟨e,he,hm⟩ := P.support.exists_mem_eq_sup (by simpa) (fun e => e.degree)
  change P.totalDegree=e.degree at hm
  have hz := congrArg (fun Q : A k => Q.coeff e) (h _ ht hb)
  exact MvPolynomial.mem_support_iff.mp he (by simpa [coeff_homogeneousComponent,hm] using hz)

private theorem reverse_comp (F S B : Fin 2 → A k)
    (hs : ∀ i,S i ∈ I k^2) (hf : ∀ i,F i=X i+S i) (hmF : ∀ i,F i ∈ I k)
    (hmB : ∀ i,B i ∈ I k) (hB : ∀ i,bind₁ B (F i)=X i) :
    ∀ i,bind₁ F (B i)=X i := by
  let A' := fun i => bind₁ F (B i)
  have eq (i) : bind₁ A' (F i) = F i := by
    rw [← bind₁_bind₁,hB,bind₁_X_right]
  intro i
  apply sub_eq_zero.mp
  let n := (A' i-X i).totalDegree+1
  apply negligible (n := n) _ (Nat.lt_succ_self _)
  apply unique_mod S hs A' X (fun j => maps_I F hmF (hmB j)) xmem n _ i
  intro j
  have hh := eq j
  conv_lhs at hh => rw [hf j,map_add,bind₁_X_right]
  rw [hf j] at hh
  simp [bind₁_X_left,hh]

end
end PlanarFiniteInverse

open MvPolynomial PlanarFiniteInverse in
theorem Conjectures.PlanarJacobian.FiniteInverseTest : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    let Normal : (Fin 2 → A) → Prop := fun F =>
      (∀ i, MvPolynomial.constantCoeff (F i) = 0) ∧
      (∀ i j, MvPolynomial.constantCoeff (MvPolynomial.pderiv j (F i)) =
        if i = j then 1 else 0)
    ∀ (D : ℕ) (F : Fin 2 → A), 1 ≤ D → Normal F →
    (∀ i, (F i).totalDegree ≤ D) →
    let B : ℕ → (Fin 2 → A) := Nat.rec
      (motive := fun _ => Fin 2 → A) X (fun n G i =>
        G i - MvPolynomial.homogeneousComponent (n + 2)
          (MvPolynomial.bind₁ G (F i - X i)))
    (Inv F ↔ ∀ j : ℕ, D < j → j ≤ D ^ 2 → ∀ i,
        MvPolynomial.homogeneousComponent j (B (D ^ 2 - 1) i) = 0)) := by
  classical
  intro k _ _ A X Inv Normal D F hd normal deg B
  let S := fun i => F i-X i
  have hs (i) : S i ∈ I k^2 := by
    apply normal_mem
    · simp [S,X,normal.1]
    · intro j
      simp only [S,X,map_sub,pderiv_X,normal.2]
      by_cases h : i=j
      · subst j; simp
      · simp [Pi.single_apply,h,Ne.symm h]
  have hf (i) : F i=X i+S i := by dsimp [S]; ring
  have mf (i) : F i ∈ I k := by
    rw [hf]
    exact (I k).add_mem (xmem _) (Ideal.pow_le_self (by decide : 2 ≠ 0) (hs i))
  let r := D^2-1
  have hD : D ≤ D^2 := by nlinarith [Nat.zero_le ((D-1)^2)]
  have r1 : r+1=D^2 := by dsimp [r]; omega
  have r2 : r+2=D^2+1 := by omega
  have Brec (s : ℕ) : B s=approximation S s := by
    induction s with
    | zero => rfl
    | succ s ih =>
      funext i
      change B s i - homogeneousComponent (s+2) (bind₁ (B s) (S i)) = _
      rw [ih]
      rfl
  let T := B r
  have spec (i) : (T i).totalDegree ≤ D^2 ∧ T i ∈ I k ∧
      T i+bind₁ T (S i)-X i ∈ I k^(D^2+1) := by
    dsimp only [T]
    rw [Brec,← r1,← show r+1+1=r+2 from rfl]
    exact approx_spec S hs r i
  constructor
  · rintro ⟨G,fg,gf⟩
    have defg (i) : bind₁ G (F i)= X i := congrFun gf i
    have degreeG := inverse_bound F G D deg normal.2 defg
    have mg (i) : G i ∈ I k := by
      have diff := bind_diff (A := F) (B := X) (n := 1)
        (fun j => by rw [pow_one]; exact (I k).sub_mem (mf j) (xmem j)) (G i)
      rw [bind₁_X_left,pow_one,show bind₁ F (G i)=X i from congrFun fg i] at diff
      change MvPolynomial.X i - G i ∈ I k at diff
      simpa using (I k).sub_mem (xmem i) diff
    have congruence := unique_mod S hs G T mg (fun i => (spec i).2.1) (D^2+1) (fun i => by
      have he := defg i
      rw [hf,map_add,bind₁_X_right] at he
      rw [he]
      simpa only [neg_sub] using (I k^(D^2+1)).neg_mem (spec i).2.2)
    intro j hj _ i
    have heq : G i = T i := sub_eq_zero.mp (negligible (congruence i) (Nat.lt_succ_of_le
      ((totalDegree_sub ..).trans (max_le ((degreeG i).trans hD) (spec i).1))))
    change homogeneousComponent j (T i)=0
    rw [← heq]
    exact homogeneousComponent_eq_zero _ _ (lt_of_le_of_lt (degreeG i) hj)
  · intro hw
    have bound (i) : (T i).totalDegree ≤ D :=
      bound_window (T i) D (D^2) (spec i).1 (fun j hj hn => hw j hj hn i)
    have comp (i) : bind₁ T (F i)=X i := by
      apply sub_eq_zero.mp
      apply negligible (n := D^2+1)
      · rw [hf,map_add,bind₁_X_right]
        exact (spec i).2.2
      · apply Nat.lt_succ_of_le
        apply (totalDegree_sub ..).trans
        apply max_le
        · exact (bind_degree T bound (F i)).trans (by rw [sq]; exact Nat.mul_le_mul_right _ (deg i))
        · change (MvPolynomial.X i : MvPolynomial (Fin 2) k).totalDegree ≤ D^2
          rw [totalDegree_X]
          omega
    exact ⟨T,funext (reverse_comp F S T hs hf mf (fun i => (spec i).2.1) comp),funext comp⟩

