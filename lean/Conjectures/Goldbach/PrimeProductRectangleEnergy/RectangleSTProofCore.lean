import Mathlib

namespace RectangleSTKernel
open Finset Polynomial
open scoped Polynomial Classical

variable {F : Type*} [Field F]

def triangle (d : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range (d+1)).sigma (fun i => Finset.range (d+1-i))

theorem mem_triangle {d : ℕ} {v : Σ _ : ℕ,ℕ} :
    v∈triangle d ↔ v.1+v.2 ≤ d := by
  simp only [triangle,Finset.mem_sigma,Finset.mem_range]
  omega

theorem triangle_card (d : ℕ) : 2*(triangle d).card=(d+1)*(d+2) := by
  have h (n : ℕ) : 2*(∑ i∈Finset.range n,(n-i))=n*(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ']
      have e : (∑ i∈Finset.range n,(n+1-(i+1)))=∑ i∈Finset.range n,(n-i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        omega
      simp only [Nat.succ_eq_add_one,Nat.sub_zero]
      rw [e]
      nlinarith only [ih]
  simpa only [triangle,Finset.card_sigma,Finset.card_range] using h (d+1)

abbrev Idx (d e : ℕ) := (↑(triangle d) : Type) × Fin (e+1)

noncomputable def term {d e : ℕ} (l : F×F) (t : Idx d e) : F[X] :=
  C (l.1^(t.2:ℕ))*X^(t.1.val.1)*(C l.1*X+C l.2)^(t.1.val.2)

theorem term_degree {d e : ℕ} (l : F×F) (t : Idx d e) :
    (term l t).natDegree ≤ d := by
  have ht := mem_triangle.mp t.1.property
  have h1 : (C l.1*X+C l.2 : F[X]).natDegree ≤ 1 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · exact Polynomial.natDegree_mul_le_of_le (show (C l.1).natDegree ≤ 0 by simp) Polynomial.natDegree_X_le
    · simp
  unfold term
  have hp : (X^(t.1.val.1):F[X]).natDegree ≤ t.1.val.1 := by simp
  have hC : (C (l.1^(t.2:ℕ))).natDegree ≤ 0 := by simp
  have h2 : ((C l.1*X+C l.2)^(t.1.val.2):F[X]).natDegree ≤ t.1.val.2 := by
    simpa only [mul_one] using Polynomial.natDegree_pow_le_of_le t.1.val.2 h1
  exact (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le hC hp) h2).trans
    (by simpa using ht)

noncomputable def evaluation {d e : ℕ} (c : Idx d e → F) (l : F×F) : F[X] :=
  ∑ t : Idx d e,C (c t)*term l t

noncomputable def equations (L : Finset (F×F)) (d e : ℕ) :
    Matrix ((↑L : Type _) × Fin (d+1)) (Idx d e) F :=
  fun u t => (term (u.1:F×F) t).coeff (u.2:ℕ)

theorem evaluation_degree {d e : ℕ} (c : Idx d e → F) (l : F×F) :
    (evaluation c l).natDegree ≤ d := by
  unfold evaluation
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro t _
  simpa only [zero_add] using Polynomial.natDegree_mul_le_of_le (by simp : (C (c t)).natDegree ≤ 0)
    (term_degree l t)


theorem family (L : Finset (F×F)) (d e : ℕ)
    (h : L.card*(d+1) < (triangle d).card*(e+1)) :
    ∃ c : Idx d e → F, c≠0 ∧ ∀ l∈L,evaluation c l=0 := by
  let A := equations L d e
  let f := A.mulVecLin
  have hdim : Module.finrank F (((↑L : Type _) × Fin (d+1)) → F) < 
      Module.finrank F (Idx d e → F) := by
    simpa [Module.finrank_pi,Idx,Fintype.card_prod] using h
  obtain ⟨c,hk,hc⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=f) hdim)
  have hf := LinearMap.mem_ker.mp hk
  refine ⟨c,hc,?_⟩
  intro l hl
  ext i
  by_cases hi : i ≤ d
  · have hh := congrFun hf (⟨l,hl⟩,⟨i,Nat.lt_succ_of_le hi⟩)
    change (∑ t : Idx d e,(term l t).coeff i*c t)=0 at hh
    change Polynomial.lcoeff F i (evaluation c l)=0
    rw [evaluation,map_sum]
    simp only [Polynomial.lcoeff_apply,Polynomial.coeff_C_mul]
    rw [← hh]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt ((evaluation_degree c l).trans_lt
      (Nat.lt_of_not_ge hi))).trans (Polynomial.coeff_zero _).symm

end RectangleSTKernel


namespace RectangleSTPolynomial
open Finset Polynomial RectangleSTKernel
open scoped Polynomial Classical

variable {F : Type*} [Field F]

noncomputable def exp {d e : ℕ} (i : Idx d e) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (![i.1.val.1,i.1.val.2,(i.2:ℕ)] : Fin 3 → ℕ)

theorem exp_zero {d e : ℕ} (i : Idx d e) : exp i 0=i.1.val.1 := by
  simp [exp]

theorem exp_one {d e : ℕ} (i : Idx d e) : exp i 1=i.1.val.2 := by
  simp [exp]

theorem exp_two {d e : ℕ} (i : Idx d e) : exp i 2=(i.2:ℕ) := by
  simp [exp]

theorem exp_inj {d e : ℕ} : Function.Injective (exp : Idx d e → (Fin 3 →₀ ℕ)) := by
  intro i j h
  have h0 := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h
  have h1 := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h
  have h2 := congrArg (fun f : Fin 3 →₀ ℕ => f 2) h
  simp only [exp_zero] at h0
  simp only [exp_one] at h1
  simp only [exp_two] at h2
  exact Prod.ext (Subtype.ext (Sigma.ext h0 (heq_of_eq h1))) (Fin.ext h2)

noncomputable def familyPoly {d e : ℕ} (c : Idx d e → F) : MvPolynomial (Fin 3) F :=
  ∑ i : Idx d e,MvPolynomial.monomial (exp i) (c i)

theorem coefficient {d e : ℕ} (c : Idx d e→F) (i : Idx d e) :
    (familyPoly c).coeff (exp i)=c i := by
  rw [familyPoly,MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    have he : exp j≠exp i := fun hh => h (exp_inj hh)
    simp [MvPolynomial.coeff_monomial,he,Ne.symm he]
  · simp

theorem familyPoly_ne_zero {d e : ℕ} (c : Idx d e→F) (hc : c≠0) : familyPoly c≠0 := by
  intro h
  apply hc
  funext i
  have he := coefficient c i
  simpa [h] using he.symm

noncomputable def graphSub (l : F×F) : MvPolynomial (Fin 3) F →+* F[X] :=
  MvPolynomial.eval₂Hom C ![X, C l.1*X+C l.2, C l.1]

theorem graphSub_family {d e : ℕ} (c : Idx d e→F) (l : F×F) :
    graphSub l (familyPoly c)=evaluation c l := by
  rw [familyPoly,map_sum,evaluation]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold graphSub term
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [Fin.prod_univ_three]
  simp only [exp_zero,exp_one,exp_two]
  change C (c i)*(X^i.1.val.1*(C l.1*X+C l.2)^i.1.val.2*(C l.1)^(i.2:ℕ)) = _
  rw [map_pow]
  ring

theorem support_budget {d e : ℕ} (c : Idx d e→F) {t : Fin 3→₀ ℕ}
    (h : t∈(familyPoly c).support) : t 0 + t 1 ≤ d ∧ t 2 ≤ e := by
  have hx : ∃ i : Idx d e,exp i=t := by
    by_contra! hh
    have hz : (familyPoly c).coeff t=0 := by
      rw [familyPoly,MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [MvPolynomial.coeff_monomial,hh i,Ne.symm (hh i)]
    exact (MvPolynomial.mem_support_iff.mp h) hz
  obtain ⟨i,rfl⟩ := hx
  simp only [exp_zero,exp_one,exp_two]
  exact ⟨mem_triangle.mp i.1.property,Nat.le_of_lt_succ i.2.isLt⟩

theorem nonzero_family (L : Finset (F×F)) (d e : ℕ)
    (h : L.card*(d+1) < (triangle d).card*(e+1)) :
    ∃ P : MvPolynomial (Fin 3) F, P≠0 ∧
      (∀ t∈P.support,t 0+t 1 ≤ d ∧ t 2 ≤ e) ∧
      ∀ l∈L,graphSub l P=0 := by
  obtain ⟨c,hc,hl⟩ := family L d e h
  exact ⟨familyPoly c,familyPoly_ne_zero c hc,(fun _ ht => support_budget c ht),
    (fun l hl' => (graphSub_family c l).trans (hl l hl'))⟩

end RectangleSTPolynomial


namespace RectangleSTJets
open Finset Polynomial
open scoped Polynomial Classical

variable {F : Type*} [Field F]

noncomputable def expand (q : F×F) : MvPolynomial (Fin 3) F →+* Polynomial (Polynomial F) :=
  MvPolynomial.eval₂Hom (C.comp C)
    ![C (C q.1)+X, C (C q.2)+C (X:F[X])*X, C (X:F[X])]

noncomputable def shift (x : F) : F[X] →+* F[X] :=
  Polynomial.eval₂RingHom C (X+C x)

theorem specialize {q l : F×F} (h : q.2=l.1*q.1+l.2) :
    (Polynomial.mapRingHom (Polynomial.evalRingHom l.1)).comp (expand q) =
      (shift q.1).comp (RectangleSTPolynomial.graphSub l) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [expand,RectangleSTPolynomial.graphSub,shift,Polynomial.coe_eval₂RingHom]
  · intro i
    simp only [RingHom.comp_apply,expand,RectangleSTPolynomial.graphSub,MvPolynomial.eval₂Hom_X']
    fin_cases i
    · change Polynomial.map (Polynomial.evalRingHom l.1) (C (C q.1)+X) = shift q.1 X
      simp [shift,Polynomial.coe_eval₂RingHom,add_comm]
    · change Polynomial.map (Polynomial.evalRingHom l.1)
        (C (C q.2)+C (X:F[X])*X) = shift q.1 (C l.1*X+C l.2)
      simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
        Polynomial.coe_evalRingHom,Polynomial.eval_C,Polynomial.eval_X,
        map_add,map_mul,shift,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X]
      rw [h,map_add,map_mul]
      ring
    · change Polynomial.map (Polynomial.evalRingHom l.1) (C (X:F[X])) = shift q.1 (C l.1)
      simp [shift,Polynomial.coe_eval₂RingHom]

theorem zero_of_many_roots (p : F[X]) (S : Finset F)
    (h : ∀ a∈S,p.eval a=0) (hn : p.natDegree < S.card) : p=0 := by
  by_contra hp
  have hs : S⊆p.roots.toFinset := by
    intro a ha
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (h a ha))
  exact (not_le_of_gt hn)
    ((Finset.card_le_card hs).trans ((Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p)))

noncomputable def through (q : F×F) (L : Finset (F×F)) :=
  L.filter (fun l => q.2=l.1*q.1+l.2)

theorem distinct_slopes (q : F×F) (L : Finset (F×F)) :
    ((through q L).image Prod.fst).card=(through q L).card := by
  apply Finset.card_image_of_injOn
  intro l hl w hw he
  have hl' : q.2=l.1*q.1+l.2 := (Finset.mem_filter.mp hl).2
  have hw' : q.2=w.1*q.1+w.2 := (Finset.mem_filter.mp hw).2
  change l.1=w.1 at he
  rw [he] at hl'
  exact Prod.ext he (add_left_cancel (hl'.symm.trans hw'))


theorem vanishing_from_degree (q : F×F) (L : Finset (F×F)) (P : MvPolynomial (Fin 3) F) (e : ℕ)
    (hV : ∀ l∈L,RectangleSTPolynomial.graphSub l P=0)
    (hDeg : ∀ i, ((expand q P).coeff i).natDegree ≤ e+i) :
    (X:Polynomial (Polynomial F))^((through q L).card-e) ∣ expand q P := by
  rw [Polynomial.X_pow_dvd_iff]
  intro i hi
  let T := (through q L).image Prod.fst
  apply zero_of_many_roots _ T
  · intro a ha
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hlL,hlq⟩ := Finset.mem_filter.mp hl
    have hh := congrArg (fun f : MvPolynomial (Fin 3) F →+* F[X] => f P) (specialize hlq)
    change Polynomial.map (Polynomial.evalRingHom l.1) (expand q P) =
      shift q.1 (RectangleSTPolynomial.graphSub l P) at hh
    rw [hV l hlL,map_zero] at hh
    have hci := congrArg (fun f : F[X] => f.coeff i) hh
    simpa only [Polynomial.coeff_map,Polynomial.coeff_zero,Polynomial.coe_evalRingHom] using hci
  · have hc := distinct_slopes q L
    change T.card=(through q L).card at hc
    rw [hc]
    exact (hDeg i).trans_lt (by omega)

end RectangleSTJets


namespace RectangleSTJetDegrees
open Finset Polynomial
open scoped Polynomial Classical

variable {F : Type*} [Field F]


def HasBudget (p : Polynomial (Polynomial F)) (e : ℕ) : Prop :=
  ∀ i : ℕ, (p.coeff i).natDegree ≤ e+i

theorem budget_mono {p : Polynomial (Polynomial F)} {e f : ℕ}
    (h : HasBudget p e) (hef : e≤f) : HasBudget p f :=
  fun i => (h i).trans (Nat.add_le_add_right hef i)

theorem budget_C (p : F[X]) {e : ℕ} (h : p.natDegree≤e) :
    HasBudget (C p) e := by
  intro i
  rcases i with _ | i
  · simpa using h
  · rw [Polynomial.coeff_C,if_neg (Nat.succ_ne_zero _)]
    exact Nat.zero_le _

theorem budget_monomial_one (p : F[X]) (h : p.natDegree≤1) :
    HasBudget (C p * X) 0 := by
  intro i
  rw [Polynomial.coeff_C_mul_X]
  split
  · rename_i hi
    simpa [hi] using h
  · simp

theorem budget_add {p q : Polynomial (Polynomial F)} {e : ℕ}
    (hp : HasBudget p e) (hq : HasBudget q e) : HasBudget (p+q) e := by
  intro i
  rw [Polynomial.coeff_add]
  exact Polynomial.natDegree_add_le_of_degree_le (hp i) (hq i)

theorem budget_mul {p q : Polynomial (Polynomial F)} {e f : ℕ}
    (hp : HasBudget p e) (hq : HasBudget q f) : HasBudget (p*q) (e+f) := by
  intro i
  rw [Polynomial.coeff_mul]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro z hz
  obtain hz := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
  refine (Polynomial.natDegree_mul_le_of_le (hp z.1) (hq z.2)).trans ?_
  omega

theorem budget_pow {p : Polynomial (Polynomial F)} {e : ℕ}
    (hp : HasBudget p e) (n : ℕ) : HasBudget (p^n) (e*n) := by
  induction n with
  | zero => simpa using (budget_C (1:F[X]) (e:=0) (by simp))
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ]
    exact budget_mul ih hp

theorem budget_sum {ι : Type*} (s : Finset ι) (p : ι → Polynomial (Polynomial F))
    (e : ℕ) (h : ∀ i∈s,HasBudget (p i) e) : HasBudget (∑ i∈s,p i) e := by
  intro i
  change (Polynomial.lcoeff (Polynomial F) i (∑ x∈s,p x)).natDegree ≤ e+i
  rw [map_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le s _ (fun j hj => h j hj i)


theorem expand_const (q : F×F) (c : F) :
    HasBudget (RectangleSTJets.expand q (MvPolynomial.C c)) 0 := by
  simp only [RectangleSTJets.expand,MvPolynomial.eval₂Hom_C,RingHom.comp_apply]
  exact budget_C (C c) (by simp)

theorem budget_x (q : F) : HasBudget (C (C q)+X) 0 :=
  budget_add (budget_C (C q) (by simp))
    (by simpa using (budget_monomial_one (1:F[X]) (by simp)))

theorem budget_y (q : F) : HasBudget (C (C q)+C (X:F[X])*X) 0 :=
  budget_add (budget_C (C q) (by simp))
    (budget_monomial_one (X:F[X]) (by simp))

theorem budget_z : HasBudget (C (X:F[X])) 1 := budget_C (X:F[X]) (by simp)
theorem expand_atom (q : F×F) (m : Fin 3 →₀ ℕ) (c : F) :
    HasBudget (RectangleSTJets.expand q (MvPolynomial.monomial m c)) (m 2) := by
  unfold RectangleSTJets.expand
  rw [MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three]
  change HasBudget (C (C c)*((C (C q.1)+X)^(m 0)*
    (C (C q.2)+C (X:F[X])*X)^(m 1)*(C (X:F[X]))^(m 2))) (m 2)
  have h0 : HasBudget (C (C q.1)+X) 0 := budget_x q.1
  have h1 : HasBudget (C (C q.2)+C (X:F[X])*X) 0 := budget_y q.2
  have h2 : HasBudget (C (X:F[X])) 1 := budget_z
  simpa only [Nat.zero_mul,Nat.zero_add,Nat.one_mul] using
    budget_mul (budget_C (C c) (e:=0) (by simp))
      (budget_mul (budget_mul (budget_pow h0 (m 0)) (budget_pow h1 (m 1))) (budget_pow h2 (m 2)))

theorem expand_degree (q : F×F) (P : MvPolynomial (Fin 3) F) {e : ℕ}
    (h : ∀ m∈P.support,m 2≤e) : HasBudget (RectangleSTJets.expand q P) e := by
  have hsum := congrArg (RectangleSTJets.expand q) (MvPolynomial.as_sum P)
  rw [map_sum] at hsum
  rw [hsum]
  exact budget_sum _ _ _ (fun m hm => budget_mono (expand_atom q m _) (h m hm))

theorem force_generic (q : F×F) (L : Finset (F×F)) (P : MvPolynomial (Fin 3) F) {e : ℕ}
    (hV : ∀ l∈L,RectangleSTPolynomial.graphSub l P=0)
    (h : ∀ m∈P.support,m 2≤e) :
    (X:Polynomial (Polynomial F))^((RectangleSTJets.through q L).card-e) ∣ RectangleSTJets.expand q P :=
  RectangleSTJets.vanishing_from_degree q L P e hV (expand_degree q P h)
end RectangleSTJetDegrees


namespace RectangleSTLocalization
open Finset Polynomial
open scoped Polynomial Classical

theorem squarefree_equiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    {a : A} (ha : Squarefree a) : Squarefree (e a) := by
  intro x hx
  rcases hx with ⟨z,hz⟩
  have hd : e.symm x * e.symm x ∣ a :=
    ⟨e.symm z,by simpa only [map_mul,RingEquiv.symm_apply_apply] using congrArg e.symm hz⟩
  have hi := (ha _ hd).map e.toMonoidHom
  change IsUnit (e (e.symm x)) at hi
  rwa [e.apply_symm_apply] at hi

theorem squarefree_loc {A B : Type*} [CommRing A] [CommRing B] [IsDomain B]
    [Algebra A B] [DecompositionMonoid A] (M : Submonoid A) [IsLocalization M B]
    {a : A} (ha : Squarefree a) (hn : algebraMap A B a≠0) :
    Squarefree (algebraMap A B a) := by
  have hI := isRadical_iff_span_singleton.mp ha.isRadical
  have h := IsLocalization.map_radical M B (Ideal.span {a})
  rw [hI.radical,Ideal.map_span,Set.image_singleton] at h
  exact (isRadical_iff_span_singleton.mpr (Ideal.radical_eq_iff.mp h.symm)).squarefree hn

variable {F : Type*} [Field F]

abbrev Bi (E : Type*) [CommRing E] := MvPolynomial (Fin 2) E

abbrev Slope (F : Type*) [Field F] := FractionRing (Polynomial F)

noncomputable def arrange : MvPolynomial (Fin 3) F ≃ₐ[F] Bi (F[X]) :=
  (MvPolynomial.renameEquiv F (finSumFinEquiv (m:=2) (n:=1)).symm).trans
    ((MvPolynomial.sumAlgEquiv F (Fin 2) (Fin 1)).trans
      (MvPolynomial.mapAlgEquiv (Fin 2) (MvPolynomial.uniqueAlgEquiv F (Fin 1))))

theorem arrange_C (c : F) :
    arrange (MvPolynomial.C c) = MvPolynomial.C (Polynomial.C c) := by
  simp [arrange,MvPolynomial.sumAlgEquiv_C_inl,MvPolynomial.mapAlgEquiv_apply]

theorem arrange_X0 : arrange (MvPolynomial.X 0 : MvPolynomial (Fin 3) F) = MvPolynomial.X 0 := by
  have h : (finSumFinEquiv (m:=2) (n:=1)).symm 0=Sum.inl 0 := by decide
  simp [arrange,h,MvPolynomial.sumAlgEquiv_X_inl,MvPolynomial.mapAlgEquiv_apply]

theorem arrange_X1 : arrange (MvPolynomial.X 1 : MvPolynomial (Fin 3) F) = MvPolynomial.X 1 := by
  have h : (finSumFinEquiv (m:=2) (n:=1)).symm 1=Sum.inl 1 := by decide
  simp [arrange,h,MvPolynomial.sumAlgEquiv_X_inl,MvPolynomial.mapAlgEquiv_apply]

theorem arrange_X2 : arrange (MvPolynomial.X 2 : MvPolynomial (Fin 3) F) =
    MvPolynomial.C (Polynomial.X : F[X]) := by
  have h : (finSumFinEquiv (m:=2) (n:=1)).symm 2=Sum.inr 0 := by decide
  simp [arrange,h,MvPolynomial.sumAlgEquiv_X_inr,MvPolynomial.mapAlgEquiv_apply,
    MvPolynomial.uniqueAlgEquiv]

noncomputable def extendSlope : MvPolynomial (Fin 3) F →+* Bi (Slope F) :=
  (MvPolynomial.map (algebraMap (F[X]) (Slope F))).comp arrange.toRingHom

theorem extendSlope_inj : Function.Injective (extendSlope (F:=F)) := by
  intro p q he
  apply arrange.injective
  apply MvPolynomial.map_injective (algebraMap (F[X]) (Slope F))
    (IsFractionRing.injective (F[X]) (Slope F))
  exact he

theorem extendSlope_squarefree {p : MvPolynomial (Fin 3) F} (hp : Squarefree p)
    (hn : p≠0) : Squarefree (extendSlope p) := by
  let R := F[X]
  let E := Slope F
  letI : Algebra (Bi R) (Bi E) := MvPolynomial.algebraMvPolynomial
  let M := (nonZeroDivisors R).map (MvPolynomial.C (σ:=Fin 2))
  have hne : extendSlope p≠0 := map_ne_zero_iff _ extendSlope_inj |>.mpr hn
  exact squarefree_loc M (squarefree_equiv arrange.toRingEquiv hp) hne

end RectangleSTLocalization


namespace RectangleSTHorizontal
open Finset Polynomial
open scoped Polynomial Classical
variable {F : Type*} [Field F]

abbrev P (F : Type*) [Field F] := MvPolynomial (Fin 2) F

noncomputable def restrict (q : F×F) : P F →+* F[X] :=
  MvPolynomial.eval₂Hom C ![X+C q.1,C q.2]

@[simp] theorem restrict_C (q : F×F) (c : F) :
    restrict q (MvPolynomial.C c) = C c := MvPolynomial.eval₂Hom_C _ _ _

@[simp] theorem restrict_X0 (q : F×F) : restrict q (MvPolynomial.X 0) = X+C q.1 := by
  rw [restrict,MvPolynomial.eval₂Hom_X']
  rfl

@[simp] theorem restrict_X1 (q : F×F) : restrict q (MvPolynomial.X 1) = C q.2 := by
  rw [restrict,MvPolynomial.eval₂Hom_X']
  rfl

noncomputable def restrictLinear (q : F×F) : P F →ₗ[F] F[X] where
  toFun := restrict q
  map_add' := map_add _
  map_smul' a p := by
    simp only [RingHom.id_apply,MvPolynomial.smul_eq_C_mul,map_mul,restrict_C,Polynomial.smul_eq_C_mul]

theorem derivative_restrict (q : F×F) (p : P F) :
    derivative (restrict q p) = restrict q (MvPolynomial.pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p r hp hr => simp [hp,hr]
  | mul_X p i hp =>
    fin_cases i <;> simp [Polynomial.derivative_mul, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X, hp, add_comm, mul_comm]

theorem derivative_vanishes {p : F[X]} {k : ℕ} (h : X^(k+1)∣p) : X^k∣p.derivative := by
  rw [Polynomial.X_pow_dvd_iff] at h ⊢
  intro j hj
  rw [Polynomial.coeff_derivative,h (j+1) (by omega),zero_mul]


theorem drop_nonzero_scalar {p : F[X]} {c : F} (hc : c≠0) {k : ℕ}
    (h : X^k∣C c*p) : X^k∣p := by
  rw [Polynomial.X_pow_dvd_iff] at h ⊢
  intro i hi
  have h0 := h i hi
  rw [Polynomial.coeff_C_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left hc

end RectangleSTHorizontal


namespace RectangleSTGeneric
open Finset Polynomial
open scoped Polynomial Classical
open RectangleSTLocalization (Bi Slope arrange extendSlope)

variable {F E : Type*} [Field F] [Field E]

noncomputable def shearHom (t : E) : Bi E →+* Bi E :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.X 0,MvPolynomial.X 1+MvPolynomial.C t*MvPolynomial.X 0]

theorem shear_C (t c : E) : shearHom t (MvPolynomial.C c) = MvPolynomial.C c :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem shear_X0 (t : E) : shearHom t (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  rw [shearHom,MvPolynomial.eval₂Hom_X']
  rfl

theorem shear_X1 (t : E) :
    shearHom t (MvPolynomial.X 1) = MvPolynomial.X 1+MvPolynomial.C t*MvPolynomial.X 0 := by
  rw [shearHom,MvPolynomial.eval₂Hom_X']
  rfl

theorem shear_comp_neg (t : E) : (shearHom t).comp (shearHom (-t))=RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [shear_C]
  · intro i
    fin_cases i
    · simp [shear_X0]
    · change shearHom t (shearHom (-t) (MvPolynomial.X (1:Fin 2))) = MvPolynomial.X 1
      rw [shear_X1,map_add,map_mul,shear_X1,shear_C,shear_X0,map_neg]
      ring

noncomputable def shear (t : E) : Bi E ≃+* Bi E :=
  { shearHom t with
    invFun := shearHom (-t)
    left_inv := by
      intro p
      have h := congrArg (fun f : Bi E →+* Bi E => f p) (shear_comp_neg (-t))
      change shearHom (-t) (shearHom t p)=p
      simpa only [neg_neg,RingHom.comp_apply,RingHom.id_apply] using h
    right_inv := by
      intro p
      change shearHom t (shearHom (-t) p)=p
      exact congrArg (fun f : Bi E →+* Bi E => f p) (shear_comp_neg t) }

noncomputable def embed (c : F) : Slope F := algebraMap (F[X]) (Slope F) (C c)
noncomputable def tvar (F : Type*) [Field F] : Slope F :=
  algebraMap (F[X]) (Slope F) (X:F[X])

noncomputable def position (q : F×F) : Slope F × Slope F :=
  (embed q.1,embed q.2-tvar F*embed q.1)

theorem intercept_injective : Function.Injective (fun q : F×F => (position q).2) := by
  intro a b he
  have h : (C a.2-X*C a.1:F[X]) = C b.2-X*C b.1 := by
    apply IsFractionRing.injective (F[X]) (Slope F)
    simpa only [map_sub,map_mul,position,embed,tvar] using he
  have hh₁ := congrArg (fun f : F[X] => f.coeff 1) h
  have hh₀ := congrArg (fun f : F[X] => f.coeff 0) h
  simp [Polynomial.coeff_X_mul,Polynomial.coeff_sub] at hh₁ hh₀
  exact Prod.ext hh₁ hh₀

theorem extend_C (c : F) : extendSlope (MvPolynomial.C c)=MvPolynomial.C (embed c) := by
  simp [extendSlope,RectangleSTLocalization.arrange_C,embed]

theorem extend_X0 : extendSlope (MvPolynomial.X 0 : MvPolynomial (Fin 3) F)=MvPolynomial.X 0 := by
  simp [extendSlope,RectangleSTLocalization.arrange_X0]

theorem extend_X1 : extendSlope (MvPolynomial.X 1 : MvPolynomial (Fin 3) F)=MvPolynomial.X 1 := by
  simp [extendSlope,RectangleSTLocalization.arrange_X1]

theorem extend_X2 : extendSlope (MvPolynomial.X 2 : MvPolynomial (Fin 3) F)=
    MvPolynomial.C (tvar F) := by
  simp [extendSlope,RectangleSTLocalization.arrange_X2,tvar]

noncomputable def horizontalize (F : Type*) [Field F] : MvPolynomial (Fin 3) F →+* Bi (Slope F) :=
  (shearHom (tvar F)).comp extendSlope

theorem horizontalize_squarefree {p : MvPolynomial (Fin 3) F} (hf : Squarefree p)
    (hp : p≠0) : Squarefree (horizontalize F p) :=
  RectangleSTLocalization.squarefree_equiv (shear (tvar F))
    (RectangleSTLocalization.extendSlope_squarefree hf hp)

theorem horizontalize_ne_zero {p : MvPolynomial (Fin 3) F} (hp : p≠0) :
    horizontalize F p ≠ 0 := by
  have hh : Function.Injective (horizontalize F) :=
    (shear (tvar F)).injective.comp RectangleSTLocalization.extendSlope_inj
  exact (map_ne_zero_iff _ hh).mpr hp

theorem exp0 (q : F×F) : RectangleSTJets.expand q (MvPolynomial.X 0) =
    C (C q.1)+X := by rw [RectangleSTJets.expand,MvPolynomial.eval₂Hom_X']; rfl

theorem exp1 (q : F×F) : RectangleSTJets.expand q (MvPolynomial.X 1) =
    C (C q.2)+C (X:F[X])*X := by rw [RectangleSTJets.expand,MvPolynomial.eval₂Hom_X']; rfl

theorem exp2 (q : F×F) : RectangleSTJets.expand q (MvPolynomial.X 2) =
    C (X:F[X]) := by rw [RectangleSTJets.expand,MvPolynomial.eval₂Hom_X']; rfl

theorem hor0 : horizontalize F (MvPolynomial.X 0)=MvPolynomial.X 0 := by
  simp only [horizontalize,RingHom.comp_apply,extend_X0,shear_X0]

theorem hor1 : horizontalize F (MvPolynomial.X 1)=
    MvPolynomial.X 1+MvPolynomial.C (tvar F)*MvPolynomial.X 0 := by
  simp only [horizontalize,RingHom.comp_apply,extend_X1,shear_X1]

theorem hor2 : horizontalize F (MvPolynomial.X 2)=MvPolynomial.C (tvar F) := by
  simp only [horizontalize,RingHom.comp_apply,extend_X2,shear_C]

theorem horizontalize_compat (q : F×F) :
    (RectangleSTHorizontal.restrict (position q)).comp (horizontalize F) =
      (Polynomial.mapRingHom (algebraMap (F[X]) (Slope F))).comp (RectangleSTJets.expand q) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [horizontalize,extend_C,shear_C,RectangleSTJets.expand,embed]
  · intro i
    have hi : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
    simp only [RingHom.comp_apply,Polynomial.coe_mapRingHom]
    rcases hi with hi|hi|hi
    · rw [hi,hor0,exp0,RectangleSTHorizontal.restrict_X0,Polynomial.map_add,Polynomial.map_C,
        Polynomial.map_X]
      exact add_comm _ _
    · rw [hi,hor1,exp1]
      simp only [map_add,map_mul,RectangleSTHorizontal.restrict_X1,RectangleSTHorizontal.restrict_C,
        RectangleSTHorizontal.restrict_X0,position,Polynomial.map_add,Polynomial.map_mul,
        Polynomial.map_C,Polynomial.map_X,embed,tvar,map_sub,map_mul]
      ring
    · rw [hi,hor2,exp2,RectangleSTHorizontal.restrict_C,Polynomial.map_C]
      rfl

theorem horizontalize_jet (q : F×F) (p : MvPolynomial (Fin 3) F) (n : ℕ)
    (h : (X:Polynomial (F[X]))^n∣RectangleSTJets.expand q p) :
    (X:Polynomial (Slope F))^n∣RectangleSTHorizontal.restrict (position q) (horizontalize F p) := by
  have hh := congrArg (fun f : MvPolynomial (Fin 3) F →+* Polynomial (Slope F) => f p)
    (horizontalize_compat q)
  change RectangleSTHorizontal.restrict (position q) (horizontalize F p) =
    Polynomial.map (algebraMap (F[X]) (Slope F)) (RectangleSTJets.expand q p) at hh
  obtain ⟨r,hr⟩ := h
  rw [hh,hr,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
  exact dvd_mul_right _ _

theorem horizontalize_degree (p : MvPolynomial (Fin 3) F) {d : ℕ}
    (hp : ∀ m∈p.support,m 0+m 1 ≤ d) : (horizontalize F p).totalDegree ≤ d := by
  have h := congrArg (horizontalize F) (MvPolynomial.as_sum p)
  rw [map_sum] at h
  rw [h]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  rw [MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three]
  simp only [map_mul,map_pow,horizontalize,RingHom.comp_apply,extend_C,extend_X0,extend_X1,
    extend_X2,shear_C,shear_X0,shear_X1]
  have hlin : (MvPolynomial.X (1:Fin 2)+MvPolynomial.C (tvar F)*MvPolynomial.X 0).totalDegree ≤ 1 := by
    have h1 : (MvPolynomial.C (tvar F)*MvPolynomial.X (0:Fin 2)).totalDegree ≤ 1 := by
      simpa [MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X] using
        MvPolynomial.totalDegree_mul (MvPolynomial.C (tvar F)) (MvPolynomial.X (0:Fin 2))
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp [MvPolynomial.totalDegree_X]) h1)
  have hp1 : ((MvPolynomial.X (1:Fin 2)+MvPolynomial.C (tvar F)*MvPolynomial.X 0)^(m 1)).totalDegree ≤ m 1 := by
    exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left _ hlin)
  have hp2 : ((MvPolynomial.C (tvar F) : Bi (Slope F))^(m 2)).totalDegree ≤ 0 := by
    rw [← map_pow,MvPolynomial.totalDegree_C]
  have e : ((MvPolynomial.X (0:Fin 2):Bi (Slope F))^(m 0)).totalDegree ≤ m 0 :=
    (MvPolynomial.totalDegree_X_pow _ _).le
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C,zero_add]
  exact ((MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add e hp1)) hp2)).trans
    (by simpa using hp m hm)

end RectangleSTGeneric


namespace RectangleSTSquarefree
open Finset
open scoped Polynomial Classical

variable {F σ : Type*} [Field F] [Fintype σ]


def grade (w : σ → ℕ) (m : σ →₀ ℕ) := ∑ i, w i * m i

noncomputable def gradeMap (w : σ → ℕ) :
    MvPolynomial σ F →+* Polynomial (MvPolynomial σ F) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i)*Polynomial.X^(w i))

theorem gradeMap_atom (w : σ → ℕ) (m : σ →₀ ℕ) (a : F) :
    gradeMap w (MvPolynomial.monomial m a) =
      Polynomial.C (MvPolynomial.monomial m a)*Polynomial.X^(grade w m) := by
  rw [gradeMap,MvPolynomial.eval₂Hom_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [RingHom.comp_apply,mul_pow,Finset.prod_mul_distrib]
  have hs : (∏ i, ((Polynomial.X : Polynomial (MvPolynomial σ F))^w i)^m i)
      = Polynomial.X^(grade w m) := by
    simp only [← pow_mul,Finset.prod_pow_eq_pow_sum,grade]
  have hc : (∏ i, (Polynomial.C (MvPolynomial.X i : MvPolynomial σ F))^m i) =
      Polynomial.C (∏ i, (MvPolynomial.X i : MvPolynomial σ F)^m i) := by
    simp only [map_prod,map_pow]
  rw [hs,hc,MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Polynomial.C_mul,mul_assoc]

theorem gradeMap_coeff (w : σ → ℕ) (p : MvPolynomial σ F) (i : ℕ) :
    (gradeMap w p).coeff i =
      ∑ m∈p.support, if grade w m=i then MvPolynomial.monomial m (p.coeff m) else 0 := by
  have he := congrArg (gradeMap w) (MvPolynomial.as_sum p)
  rw [map_sum] at he
  calc
    _ = (∑ m∈p.support, gradeMap w (MvPolynomial.monomial m (p.coeff m))).coeff i :=
      congrArg (fun x : Polynomial (MvPolynomial σ F) => x.coeff i) he
    _ = _ := by
      change Polynomial.lcoeff _ i (∑ m∈p.support,gradeMap w (MvPolynomial.monomial m (p.coeff m))) = _
      rw [map_sum]
      exact Finset.sum_congr rfl (fun m _ => by
        rw [Polynomial.lcoeff_apply,gradeMap_atom,Polynomial.coeff_C_mul_X_pow]
        exact if_congr (eq_comm) rfl rfl)

theorem gradeMap_coeff_coeff (w : σ → ℕ) (p : MvPolynomial σ F)
    {m : σ →₀ ℕ} (hm : m∈p.support) :
    ((gradeMap w p).coeff (grade w m)).coeff m=p.coeff m := by
  rw [gradeMap_coeff,MvPolynomial.coeff_sum]
  classical
  rw [Finset.sum_eq_single_of_mem m hm]
  · rw [if_pos rfl,MvPolynomial.coeff_monomial,if_pos rfl]
  · intro b _ hb
    split <;> simp [MvPolynomial.coeff_monomial,hb]

theorem gradeMap_ne_zero (w : σ → ℕ) {p : MvPolynomial σ F} (hn : p≠0) :
    gradeMap w p ≠ 0 := by
  obtain ⟨m,hm⟩ := Finset.nonempty_iff_ne_empty.mpr
    (fun h => hn (MvPolynomial.support_eq_empty.mp h))
  intro h
  have h0 := gradeMap_coeff_coeff w p hm
  simp only [h,Polynomial.coeff_zero,AddMonoidAlgebra.coeff_zero] at h0
  exact (MvPolynomial.mem_support_iff.mp hm) h0.symm

theorem grade_iff (w : σ → ℕ) (p : MvPolynomial σ F) (d : ℕ) :
    (gradeMap w p).natDegree ≤ d ↔ ∀ m∈p.support,grade w m ≤ d := by
  constructor
  · intro h m hm
    have hc := gradeMap_coeff_coeff w p hm
    have hn : (gradeMap w p).coeff (grade w m) ≠ 0 := by
      intro hh
      rw [hh,AddMonoidAlgebra.coeff_zero] at hc
      exact (MvPolynomial.mem_support_iff.mp hm) hc.symm
    exact (Polynomial.le_natDegree_of_ne_zero hn).trans h
  · intro h
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [gradeMap_coeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    exact if_neg (ne_of_lt ((h m hm).trans_lt hi))

theorem grade_of_dvd (w : σ → ℕ) {p q : MvPolynomial σ F} (hn : p≠0) (hqp : q∣p)
    {d : ℕ} (hd : ∀ m∈p.support,grade w m ≤ d) :
    ∀ m∈q.support,grade w m ≤ d := by
  obtain ⟨r,hr⟩ := hqp
  have hq : q≠0 := by intro h; exact hn (by simp [hr,h])
  have hr0 : r≠0 := by intro h; exact hn (by simp [hr,h])
  apply (grade_iff w q d).mp
  have hh := (grade_iff w p d).mpr hd
  rw [hr,map_mul,Polynomial.natDegree_mul (gradeMap_ne_zero w hq) (gradeMap_ne_zero w hr0)] at hh
  omega

theorem radical_support [NormalizationMonoid (MvPolynomial (Fin 3) F)] (p : MvPolynomial (Fin 3) F) (hn : p≠0) {d e : ℕ}
    (h : ∀ m∈p.support,m 0+m 1 ≤ d ∧ m 2 ≤ e) :
    ∀ m∈(UniqueFactorizationMonoid.radical p).support,m 0+m 1 ≤ d ∧ m 2 ≤ e := by
  let w₁ : Fin 3 → ℕ := ![1,1,0]
  let w₂ : Fin 3 → ℕ := ![0,0,1]
  have e1 (m : Fin 3 →₀ ℕ) : grade w₁ m=m 0+m 1 := by
    change (∑ i, w₁ i * m i) = _
    rw [Fin.sum_univ_three]
    change 1*m 0+1*m 1+0*m 2=_
    simp
  have e2 (m : Fin 3 →₀ ℕ) : grade w₂ m=m 2 := by
    change (∑ i,w₂ i * m i)=_
    rw [Fin.sum_univ_three]
    change 0*m 0+0*m 1+1*m 2=_
    simp
  have ha := grade_of_dvd w₁ hn UniqueFactorizationMonoid.radical_dvd_self
    (fun m hm => (e1 m).trans_le (h m hm).1)
  have hb := grade_of_dvd w₂ hn UniqueFactorizationMonoid.radical_dvd_self
    (fun m hm => (e2 m).trans_le (h m hm).2)
  intro m hm
  exact ⟨(e1 m).symm.trans_le (ha m hm),(e2 m).symm.trans_le (hb m hm)⟩

theorem map_radical_zero {R S : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [NormalizationMonoid R]
    [CommRing S] [IsDomain S] (f : R →+* S) {p : R} (hn : p≠0) (h : f p=0) :
    f (UniqueFactorizationMonoid.radical p)=0 := by
  obtain ⟨n,g,hg⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hn
  apply eq_zero_of_pow_eq_zero (n:=n)
  simp only [←map_pow,hg,map_mul,h,zero_mul]

end RectangleSTSquarefree


namespace RectangleSTExceptional
open Finset Polynomial
open scoped Polynomial Classical
open RectangleSTLocalization (Bi)
open RectangleSTSquarefree (gradeMap grade)

variable {F : Type*} [Field F]

abbrev Raw (F : Type*) [Field F] := MvPolynomial (Fin 3) F

noncomputable def arrangeY : Raw F ≃ₐ[F] (Bi F)[X] :=
  (MvPolynomial.renameEquiv F (Equiv.swap (0:Fin 3) 1)).trans (MvPolynomial.finSuccEquiv F 2)

theorem ay_C (c : F) : arrangeY (MvPolynomial.C c)=C (MvPolynomial.C c) := by
  have h := congrFun (congrArg DFunLike.coe (MvPolynomial.finSuccEquiv_comp_C_eq_C (R:=F) 2)) c
  have hh := congrArg (MvPolynomial.finSuccEquiv F 2) h
  simpa [arrangeY] using hh.symm

theorem ay_X0 : arrangeY (MvPolynomial.X 0 : Raw F)=C (MvPolynomial.X 0) := by
  simp only [arrangeY,AlgEquiv.trans_apply,MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X,
    Equiv.swap_apply_left]
  exact MvPolynomial.finSuccEquiv_X_succ (j:=0)

theorem ay_X1 : arrangeY (MvPolynomial.X 1 : Raw F)=X := by
  simp [arrangeY,Equiv.swap_apply_right,MvPolynomial.finSuccEquiv_X_zero]

theorem ay_X2 : arrangeY (MvPolynomial.X 2 : Raw F)=C (MvPolynomial.X 1) := by
  have h : Equiv.swap (0:Fin 3) 1 2=2 := by decide
  simp only [arrangeY,AlgEquiv.trans_apply,MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X,h]
  exact MvPolynomial.finSuccEquiv_X_succ (j:=1)

noncomputable def root (q : F×F) : Bi F :=
  MvPolynomial.C q.2+MvPolynomial.X 1*(MvPolynomial.X 0-MvPolynomial.C q.1)

noncomputable def linFactor (q : F×F) : Raw F :=
  MvPolynomial.X 1-(MvPolynomial.C q.2+MvPolynomial.X 2*(MvPolynomial.X 0-MvPolynomial.C q.1))

theorem ay_linFactor (q : F×F) : arrangeY (linFactor q)=X-C (root q) := by
  simp only [linFactor,map_sub,map_add,map_mul,ay_X0,ay_X1,ay_X2,ay_C,root]

noncomputable def inner : F[X] →+* Bi F :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)

noncomputable def back (q : F×F) : Polynomial (F[X]) →+* Bi F :=
  Polynomial.eval₂RingHom inner (MvPolynomial.X 0 - MvPolynomial.C q.1)

theorem back_C (q : F×F) (c : F[X]) : back q (C c)=inner c :=
  Polynomial.eval₂_C _ _

theorem back_X (q : F×F) : back q X=MvPolynomial.X 0-MvPolynomial.C q.1 :=
  Polynomial.eval₂_X _ _

theorem inner_C (c : F) : inner (C c)=MvPolynomial.C c :=
  Polynomial.eval₂_C _ _

theorem inner_X : inner (X:F[X])=MvPolynomial.X 1 :=
  Polynomial.eval₂_X _ _

theorem eval_root_compat (q : F×F) :
    (back q).comp (RectangleSTJets.expand q) =
      (Polynomial.evalRingHom (root q)).comp arrangeY.toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change back q (RectangleSTJets.expand q (MvPolynomial.C c)) = Polynomial.eval (root q) (arrangeY (MvPolynomial.C c))
    simp only [RectangleSTJets.expand,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,back_C,inner_C,ay_C,Polynomial.eval_C]
  · intro i
    have hi : i=0∨i=1∨i=2 := by fin_cases i <;> decide
    change back q (RectangleSTJets.expand q (MvPolynomial.X i)) = Polynomial.eval (root q) (arrangeY (MvPolynomial.X i))
    rcases hi with hi|hi|hi
    · rw [hi,RectangleSTGeneric.exp0,map_add,back_C,back_X,inner_C,ay_X0,Polynomial.eval_C]
      ring
    · rw [hi,RectangleSTGeneric.exp1,map_add,map_mul,back_C,back_C,back_X,inner_C,inner_X,ay_X1,Polynomial.eval_X]
      rfl
    · rw [hi,RectangleSTGeneric.exp2,back_C,inner_X,ay_X2,Polynomial.eval_C]

theorem exceptional_dvd (q : F×F) {p : Raw F} (h : RectangleSTJets.expand q p=0) :
    linFactor q∣p := by
  have h1 := congrArg (fun f : Raw F →+* Bi F => f p) (eval_root_compat q)
  change back q (RectangleSTJets.expand q p)=Polynomial.eval (root q) (arrangeY p) at h1
  rw [h,map_zero] at h1
  have hd : X-C (root q) ∣ arrangeY p := Polynomial.dvd_iff_isRoot.mpr h1.symm
  obtain ⟨r,hr⟩ := hd
  refine ⟨arrangeY.symm r,arrangeY.injective ?_⟩
  rwa [map_mul,ay_linFactor,AlgEquiv.apply_symm_apply]

theorem roots_distinct : Function.Injective (root (F:=F)) := by
  let f : Bi F →+* F[X] := MvPolynomial.eval₂Hom C ![0,X]
  have f0 : f (MvPolynomial.X 0)=0 := by unfold f; rw [MvPolynomial.eval₂Hom_X'];rfl
  have f1 : f (MvPolynomial.X 1)=X := by unfold f; rw [MvPolynomial.eval₂Hom_X'];rfl
  have fc (a : F) : f (MvPolynomial.C a)=C a := MvPolynomial.eval₂Hom_C _ _ _
  intro q r he
  have h := congrArg f he
  simp only [root,map_add,map_mul,map_sub,f0,f1,fc,zero_sub,mul_neg,← sub_eq_add_neg] at h
  have h0 := congrArg (fun p : F[X] => p.coeff 0) h
  have h1 := congrArg (fun p : F[X] => p.coeff 1) h
  simp at h0 h1
  exact Prod.ext h1 h0

theorem factor_relPrime {a b : F×F} (hne : a≠b) : IsRelPrime (linFactor a) (linFactor b) := by
  have hr : IsRelPrime (X-C (root a)) (X-C (root b)) :=
    (Polynomial.irreducible_X_sub_C _).isRelPrime_iff_not_dvd.mpr (by
      intro hh
      have h := Polynomial.dvd_iff_isRoot.mp hh
      have he : root a-root b=0 := by simpa [Polynomial.IsRoot] using h
      exact hne (roots_distinct (sub_eq_zero.mp he)))
  intro r ha hb
  have he := hr (map_dvd arrangeY.toRingHom ha |>.trans (ay_linFactor a ▸ dvd_rfl))
    (map_dvd arrangeY.toRingHom hb |>.trans (ay_linFactor b ▸ dvd_rfl))
  simpa using he.map arrangeY.symm.toMonoidHom

def zGrade : Fin 3 → ℕ := ![0,0,1]

theorem zGrade_eq (m : Fin 3→₀ ℕ) : RectangleSTSquarefree.grade zGrade m=m 2 := by
  unfold RectangleSTSquarefree.grade
  rw [Fin.sum_univ_three]
  change 0*m 0+0*m 1+1*m 2=m 2
  simp

theorem factor_z_degree (q : F×F) : 1 ≤ (gradeMap zGrade (linFactor q)).natDegree := by
  let Y : Raw F := MvPolynomial.X 1
  let U : Raw F := MvPolynomial.X 0
  let Z : Raw F := MvPolynomial.X 2
  have hY : gradeMap zGrade Y=C Y*X^0 := by rw [RectangleSTSquarefree.gradeMap,MvPolynomial.eval₂Hom_X']; rfl
  have hU : gradeMap zGrade U=C U*X^0 := by rw [RectangleSTSquarefree.gradeMap,MvPolynomial.eval₂Hom_X']; rfl
  have hZ : gradeMap zGrade Z=C Z*X^1 := by rw [RectangleSTSquarefree.gradeMap,MvPolynomial.eval₂Hom_X']; rfl
  have hc (x : F) : gradeMap zGrade (MvPolynomial.C x)=C (MvPolynomial.C x) :=
    MvPolynomial.eval₂Hom_C _ _ _
  apply Polynomial.le_natDegree_of_ne_zero
  change (gradeMap zGrade (Y-(MvPolynomial.C q.2+Z*(U-MvPolynomial.C q.1)))).coeff 1 ≠ 0
  simp only [map_sub,map_add,map_mul,hc,hY,hZ,hU,pow_zero,mul_one,pow_one]
  rw [← Polynomial.C_sub,mul_right_comm (C Z) X (C (U-MvPolynomial.C q.1)),← Polynomial.C_mul]
  simp only [Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C,show (1:ℕ)≠0 by decide,
    ite_false,zero_add,zero_sub]
  rw [← pow_one (X:Polynomial (Raw F)),Polynomial.coeff_C_mul_X_pow,if_pos rfl,neg_ne_zero]
  refine mul_ne_zero (MvPolynomial.X_ne_zero _) ?_
  apply sub_ne_zero.mpr
  intro h
  have hh := congrArg (fun p : Raw F => p.totalDegree) h
  change (MvPolynomial.X (0:Fin 3) : Raw F).totalDegree=(MvPolynomial.C q.1 : Raw F).totalDegree at hh
  simp [MvPolynomial.totalDegree_X,MvPolynomial.totalDegree_C] at hh

theorem exceptional_count (A : Finset (F×F)) {p : Raw F} (hp : p≠0) (e : ℕ)
    (h : ∀ m∈p.support,m 2 ≤ e) (hA : ∀ q∈A,RectangleSTJets.expand q p=0) :
    A.card ≤ e := by
  have hd : (∏ q∈A,linFactor q) ∣ p :=
    Finset.prod_dvd_of_isRelPrime (fun a _ b _ h => factor_relPrime h)
      (fun a ha => exceptional_dvd a (hA a ha))
  let G := gradeMap (F:=F) zGrade
  have hne : G p≠0 := RectangleSTSquarefree.gradeMap_ne_zero _ hp
  have hcap : (G p).natDegree ≤ e := (RectangleSTSquarefree.grade_iff _ _ _).mpr
    (fun m hm => (zGrade_eq m).trans_le (h m hm))
  have hh := Polynomial.natDegree_le_of_dvd (map_dvd G hd) hne
  rw [map_prod] at hh
  have hf (q : F×F) : G (linFactor q)≠0 := by
    intro h0
    have h1 := factor_z_degree q
    change 1 ≤ (G (linFactor q)).natDegree at h1
    simp [h0] at h1
  have hprod : (∏ q∈A,G (linFactor q)).natDegree=∑ q∈A,(G (linFactor q)).natDegree := by
    exact Polynomial.natDegree_prod A (fun q => G (linFactor q)) (fun q _ => hf q)
  rw [hprod] at hh
  have hsum : A.card ≤ ∑ q∈A,(G (linFactor q)).natDegree := by
    simpa using (Finset.sum_le_sum (s:=A) (fun q _ => factor_z_degree q))
  exact hsum.trans (hh.trans hcap)

end RectangleSTExceptional


namespace RectangleSTDerivatives
open Finset Polynomial
open scoped Polynomial Classical
open RectangleSTHorizontal (P restrict)

variable {F : Type*} [Field F]

theorem lift_index {p : P F} {m : Fin 2→₀ ℕ}
    (hm : m∈(MvPolynomial.pderiv 0 p).support) : (m+Finsupp.single 0 1)∈p.support := by
  apply MvPolynomial.mem_support_iff.mpr
  intro hc
  exact (MvPolynomial.mem_support_iff.mp hm) (by rw [MvPolynomial.coeff_pderiv,hc,zero_mul])

theorem x_degree_bound (p : P F) :
    (MvPolynomial.pderiv 0 p).degreeOf 0 ≤ p.degreeOf 0-1 := by
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro m hm
  have h := MvPolynomial.degreeOf_le_iff.mp (show p.degreeOf 0 ≤ p.degreeOf 0 from le_rfl)
    _ (lift_index hm)
  simp only [Finsupp.add_apply,Finsupp.single_eq_same] at h
  omega

theorem total_degree_bound (p : P F) :
    (MvPolynomial.pderiv 0 p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree,Finset.sup_le_iff]
  intro m hm
  have h := MvPolynomial.le_totalDegree (lift_index hm)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two] at h ⊢
  simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne (by decide : (1:Fin 2)≠0)] at h
  omega

theorem pderiv_nonzero {s : ℕ} [CharP F s] (p : P F)
    (hn : 0<p.degreeOf 0) (hc : p.degreeOf 0<s) : MvPolynomial.pderiv 0 p≠0 := by
  have hne : p≠0 := by intro h; simp [h] at hn
  have hnS := Finset.nonempty_iff_ne_empty.mpr (fun h => hne (MvPolynomial.support_eq_empty.mp h))
  obtain ⟨m,hm,he⟩ := Finset.exists_mem_eq_sup p.support hnS (fun m => m 0)
  rw [← MvPolynomial.degreeOf_eq_sup] at he
  have h1 : Finsupp.single (0:Fin 2) (1:ℕ) ≤ m :=
    Finsupp.single_le_iff.mpr (by rwa [← he])
  let v := m-Finsupp.single 0 1
  have hv : v+Finsupp.single 0 1=m := tsub_add_cancel_of_le h1
  have hvs : v 0+1=m 0 := by
    simpa only [Finsupp.add_apply,Finsupp.single_eq_same] using
      (congrArg (fun x : Fin 2→₀ ℕ => x 0) hv)
  have hcast : ((m 0:ℕ):F)≠0 := by
    intro h
    have hdiv := (CharP.cast_eq_zero_iff F s _).mp h
    rw [he] at hn hc
    exact (not_le_of_gt hc) (Nat.le_of_dvd hn hdiv)
  have hval : (MvPolynomial.pderiv 0 p).coeff v ≠ 0 := by
    have heC : (v 0:F)+1=(m 0:F) := by simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun x : ℕ => (x:F)) hvs
    rw [MvPolynomial.coeff_pderiv,hv,heC]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hcast
  intro h
  exact hval (by simp [h])

theorem no_dvd_own_derivative {s : ℕ} [CharP F s] {p : P F}
    (hn : 0<p.degreeOf 0) (hc : p.degreeOf 0<s) :
    ¬p∣MvPolynomial.pderiv 0 p := by
  intro h
  obtain ⟨r,hr⟩ := h
  have hd := pderiv_nonzero p hn hc
  have hp : p≠0 := by intro h; simp [h] at hn
  have h0 : r≠0 := by intro hh; exact hd (by simp [hr,hh])
  have hbound := x_degree_bound p
  rw [hr,MvPolynomial.degreeOf_mul_eq hp h0] at hbound
  omega

theorem relprime_derivative {s : ℕ} [CharP F s] {p : P F}
    (hp : p≠0) (hs : Squarefree p) (hc : p.totalDegree<s)
    (hpos : ∀ g,Prime g → g∣p → 0<g.degreeOf 0) :
    IsRelPrime p (MvPolynomial.pderiv 0 p) := by
  refine (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hp).mpr ?_
  intro g hgp hgD hg
  have hpos' := hpos g hg hgp
  obtain ⟨u,hu⟩ := hgp
  have hu0 : u≠0 := by intro h; exact hp (by simp [hu,h])
  have hgd := (MvPolynomial.degreeOf_le_totalDegree g 0).trans_lt (show g.totalDegree<s from by
    rw [hu,MvPolynomial.totalDegree_mul_of_isDomain hg.ne_zero hu0] at hc
    omega)
  have hng : ¬ g∣u := by
    intro h
    obtain ⟨v,hv⟩ := h
    exact hg.not_unit (hs g ⟨v,by rw [hu,hv,mul_assoc]⟩)
  have h' : g∣(MvPolynomial.pderiv 0 g)*u := by
    rw [hu,MvPolynomial.pderiv_mul] at hgD
    have hL : g∣g*MvPolynomial.pderiv 0 u := dvd_mul_right _ _
    rcases hgD with ⟨c,hc⟩
    rcases hL with ⟨b,hb⟩
    refine ⟨c-b,?_⟩
    rw [mul_sub,← hc,← hb]
    ring
  exact (no_dvd_own_derivative hpos' hgd) ((hg.dvd_mul.mp h').resolve_right hng)

theorem x_constant_value (q : F×F) (p : P F) (h : p.degreeOf 0=0) :
    ∃ c : F, restrict q p=C c := by
  classical
  refine ⟨∑ m∈p.support,p.coeff m*q.2^(m 1),?_⟩
  have he := congrArg (restrict q) (MvPolynomial.as_sum p)
  rw [map_sum] at he
  rw [he,map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have h0 := MvPolynomial.degreeOf_le_iff.mp (show p.degreeOf 0 ≤ 0 from h.le) _ hm
  have hm0 := Nat.eq_zero_of_le_zero h0
  unfold RectangleSTHorizontal.restrict
  rw [MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_two]
  change C (p.coeff m)*((X+C q.1)^(m 0)*(C q.2)^(m 1))=_
  rw [hm0,pow_zero,one_mul,map_mul,map_pow]

end RectangleSTDerivatives


namespace RectangleSTPlane
open Finset
open scoped Classical

variable {F : Type*} [Field F]

abbrev P (F : Type*) [Field F] := MvPolynomial (Fin 2) F
noncomputable abbrev Space (F : Type*) [Field F] (n : ℕ) := MvPolynomial.restrictTotalDegree (Fin 2) F n

theorem exp_sum (m : Fin 2 →₀ ℕ) : m.sum (fun _ e => e)=m 0+m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two]

noncomputable def triangleEquiv (n : ℕ) :
    {m : Fin 2 →₀ ℕ // m.sum (fun _ j => j) ≤ n} ≃ ↑(RectangleSTKernel.triangle n) where
  toFun m := ⟨⟨m.1 0,m.1 1⟩,RectangleSTKernel.mem_triangle.mpr ((exp_sum _).symm ▸ m.2)⟩
  invFun s := by
    let m : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (![s.1.1,s.1.2] : Fin 2 → ℕ)
    refine ⟨m,?_⟩
    rw [exp_sum]
    have h := RectangleSTKernel.mem_triangle.mp s.2
    simpa [m] using h
  left_inv m := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
  right_inv s := by
    apply Subtype.ext
    apply Sigma.ext
    · simp
    · apply heq_of_eq
      simp

theorem dim (n : ℕ) : Module.finrank F (Space F n)=(RectangleSTKernel.triangle n).card := by
  let e := triangleEquiv n
  letI : Fintype {m : Fin 2 →₀ ℕ // m.sum (fun _ j => j) ≤ n} :=
    Fintype.ofEquiv _ e.symm
  have h := Module.finrank_eq_card_basis
    (MvPolynomial.basisRestrictSupport F {m : Fin 2 →₀ ℕ | m.sum (fun _ j => j) ≤ n})
  have hcard : Fintype.card (↑{m : Fin 2 →₀ ℕ | m.sum (fun _ j => j) ≤ n} : Type) =
      Fintype.card (↑(RectangleSTKernel.triangle n) : Type) := Fintype.card_congr e
  exact h.trans (hcard.trans (Fintype.card_coe _))

theorem twice_dim (n : ℕ) : 2*Module.finrank F (Space F n)=(n+1)*(n+2) := by
  rw [dim,RectangleSTKernel.triangle_card]

theorem in_space {n : ℕ} {p : P F} : p∈Space F n ↔ p.totalDegree ≤ n :=
  MvPolynomial.mem_restrictTotalDegree _ _ _

noncomputable def mulTo (n : ℕ) (p : P F) (hp : p.totalDegree ≤ n) :
    Space F (n-p.totalDegree) →ₗ[F] Space F n where
  toFun q := ⟨p*q.1, in_space.mpr (calc
    _ ≤ p.totalDegree+q.val.totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ p.totalDegree+(n-p.totalDegree) := Nat.add_le_add_left (in_space.mp q.2) _
    _ = n := by omega)⟩
  map_add' x y := Subtype.ext (mul_add _ _ _)
  map_smul' c q := Subtype.ext (mul_smul_comm _ _ _)

theorem mulTo_inj {n : ℕ} {p : P F} (h : p.totalDegree ≤ n) (hp : p≠0) :
    Function.Injective (mulTo n p h) := by
  intro x y he
  exact Subtype.ext (mul_left_cancel₀ hp (congrArg Subtype.val he))

theorem mulTo_range {n : ℕ} {p : P F} (h : p.totalDegree ≤ n) (hp : p≠0)
    (z : Space F n) : z∈LinearMap.range (mulTo n p h) ↔ p∣z.val := by
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.val,rfl⟩
  · rintro ⟨q,hq⟩
    have hqd : q.totalDegree ≤ n-p.totalDegree := by
      by_cases h0 : q=0
      · simp [h0]
      have hz := in_space.mp z.2
      rw [hq,MvPolynomial.totalDegree_mul_of_isDomain hp h0] at hz
      omega
    exact ⟨⟨q,in_space.mpr hqd⟩,Subtype.ext hq.symm⟩

theorem mulTo_dim {n : ℕ} {p : P F} (h : p.totalDegree ≤ n) (hp : p≠0) :
    Module.finrank F (LinearMap.range (mulTo n p h)) =
      Module.finrank F (Space F (n-p.totalDegree)) :=
  (LinearEquiv.ofInjective _ (mulTo_inj h hp)).finrank_eq.symm


theorem codimension {n : ℕ} {p q : P F} (hp : p≠0) (hq : q≠0)
    (hr : IsRelPrime p q) (hn : p.totalDegree+q.totalDegree ≤ n)
    (W : Submodule F (Space F n))
    (hWp : LinearMap.range (mulTo n p (Nat.le_trans (Nat.le_add_right _ _) hn)) ≤ W)
    (hWq : LinearMap.range (mulTo n q (Nat.le_trans (Nat.le_add_left _ _) hn)) ≤ W) :
    Module.finrank F (Space F n) ≤ Module.finrank F W + p.totalDegree*q.totalDegree := by
  let a := p.totalDegree
  let b := q.totalDegree
  have hp' : p.totalDegree ≤ n := (Nat.le_add_right a b).trans hn
  have hq' : q.totalDegree ≤ n := (Nat.le_add_left b a).trans hn
  have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hp hq
  have hh : (p*q).totalDegree ≤ n := hdeg.le.trans hn
  let U := LinearMap.range (mulTo n p hp')
  let V := LinearMap.range (mulTo n q hq')
  let Z := LinearMap.range (mulTo n (p*q) hh)
  have he : U⊓V=Z := by
    ext z
    change (z∈U ∧ z∈V)↔z∈Z
    rw [show z∈U ↔ p∣z.val from mulTo_range hp' hp z,
      show z∈V ↔ q∣z.val from mulTo_range hq' hq z,
      show z∈Z ↔ p*q∣z.val from mulTo_range hh (mul_ne_zero hp hq) z]
    exact ⟨fun h => hr.mul_dvd h.1 h.2,fun h =>
      ⟨(dvd_mul_right p q).trans h,(dvd_mul_left q p).trans h⟩⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U V
  have hu : Module.finrank F U=Module.finrank F (Space F (n-a)) := mulTo_dim hp' hp
  have hv : Module.finrank F V=Module.finrank F (Space F (n-b)) := mulTo_dim hq' hq
  have hz : Module.finrank F Z=Module.finrank F (Space F (n-a-b)) := by
    change Module.finrank F (LinearMap.range (mulTo n (p*q) hh)) = Module.finrank F (Space F (n-a-b))
    rw [mulTo_dim hh (mul_ne_zero hp hq),hdeg,Nat.sub_sub]
  rw [he,hu,hv,hz] at hdim
  have hW : Module.finrank F ↥(U⊔V) ≤ Module.finrank F W := Submodule.finrank_mono (sup_le hWp hWq)
  have hnum : (n+1)*(n+2)+(n-a-b+1)*(n-a-b+2) =
      (n-a+1)*(n-a+2)+(n-b+1)*(n-b+2)+2*(a*b) := by
    let t := n-a-b
    have hna : n-a=t+b := by dsimp [t]; change a+b ≤ n at hn; omega
    have hnb : n-b=t+a := by dsimp [t]; change a+b ≤ n at hn; omega
    have hn' : n=t+a+b := by dsimp [t]; change a+b ≤ n at hn; omega
    change (n+1)*(n+2)+(t+1)*(t+2) = _
    rw [hna,hnb]
    rw [hn']
    ring
  have hN := twice_dim (F:=F) n
  have hA := twice_dim (F:=F) (n-a)
  have hB := twice_dim (F:=F) (n-b)
  have hZ := twice_dim (F:=F) (n-a-b)
  change Module.finrank F (Space F n) ≤ Module.finrank F W + a*b
  omega

end RectangleSTPlane


namespace RectangleSTInterpolation
open Finset Polynomial
open scoped Polynomial Classical
open RectangleSTPlane (Space in_space)
open RectangleSTHorizontal (P restrict restrictLinear)

variable {F : Type*} [Field F]

abbrev Slot (A : Finset (F×F)) (n : (F×F) → ℕ) := Σ a : ↥A, Fin (n a.val)

noncomputable def indicator (A : Finset (F×F)) (a : F×F) : P F :=
  ∏ b∈A.erase a, MvPolynomial.C ((a.2-b.2)⁻¹)*(MvPolynomial.X 1-MvPolynomial.C b.2)

theorem indicator_degree (A : Finset (F×F)) (a : F×F) : (indicator A a).totalDegree ≤ A.card := by
  unfold indicator
  calc
    _ ≤ ∑ b∈A.erase a, (MvPolynomial.C ((a.2-b.2)⁻¹)*(MvPolynomial.X 1-MvPolynomial.C b.2) : P F).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _b∈A.erase a,1 := by
      refine Finset.sum_le_sum fun b _ => ?_
      calc
        _ ≤ (MvPolynomial.C ((a.2-b.2)⁻¹) : P F).totalDegree+
            (MvPolynomial.X 1-MvPolynomial.C b.2 : P F).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ 1 := by
          rw [MvPolynomial.totalDegree_C,zero_add]
          have h := MvPolynomial.totalDegree_sub (MvPolynomial.X (1:Fin 2)) (MvPolynomial.C b.2)
          simpa [MvPolynomial.totalDegree_X,MvPolynomial.totalDegree_C] using h
    _ ≤ _ := by simpa using (Finset.card_erase_le (a:=a) (s:=A))

theorem indicator_eval (A : Finset (F×F))
    (hA : Set.InjOn (fun p : F×F => p.2) (↑A : Set (F×F)))
    {a q : F×F} (ha : a∈A) (hq : q∈A) :
    restrict q (indicator A a) = if a=q then 1 else 0 := by
  unfold indicator
  rw [map_prod]
  by_cases e : a=q
  · subst q
    rw [if_pos rfl]
    refine Finset.prod_eq_one fun b hb => ?_
    obtain ⟨hb₀,hbA⟩ := Finset.mem_erase.mp hb
    have hne : a.2-b.2≠0 := sub_ne_zero.mpr (fun h => hb₀ ((hA ha hbA h).symm))
    simp only [map_mul,map_sub,RectangleSTHorizontal.restrict_C,RectangleSTHorizontal.restrict_X1]
    rw [← Polynomial.C_sub,← Polynomial.C_mul,inv_mul_cancel₀ hne,map_one]
  · rw [if_neg e]
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm e,hq⟩)
    simp

noncomputable def jetMon (A : Finset (F×F)) {m : (F×F) → ℕ} (i : Slot A m) : P F :=
  indicator A i.1.val * (MvPolynomial.X 0-MvPolynomial.C i.1.val.1)^(i.2:ℕ)

theorem mon_degree (A : Finset (F×F)) {m : (F×F) → ℕ} (i : Slot A m) :
    (jetMon A i).totalDegree ≤ A.card+(i.2:ℕ) := by
  have h : (MvPolynomial.X 0-MvPolynomial.C i.1.val.1 : P F).totalDegree ≤ 1 := by
    simpa [MvPolynomial.totalDegree_X,MvPolynomial.totalDegree_C] using
      (MvPolynomial.totalDegree_sub (MvPolynomial.X (0:Fin 2)) (MvPolynomial.C i.1.val.1))
  unfold jetMon
  refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (indicator_degree _ _) ?_)
  exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left _ h)

theorem mon_eval (A : Finset (F×F))
    (hA : Set.InjOn (fun p : F×F => p.2) (↑A : Set (F×F)))
    {m : (F×F) → ℕ} (i j : Slot A m) :
    (restrict j.1.val (jetMon A i)).coeff j.2 = if i=j then 1 else 0 := by
  classical
  rw [jetMon,map_mul,indicator_eval A hA i.1.property j.1.property]
  by_cases he : i.1=j.1
  · have hi : i.1.val=j.1.val := congrArg Subtype.val he
    rw [if_pos hi]
    simp only [one_mul,map_pow,map_sub,RectangleSTHorizontal.restrict_X0,RectangleSTHorizontal.restrict_C,
      hi,add_sub_cancel_right,Polynomial.coeff_X_pow]
    apply if_congr ?_ rfl rfl
    rcases i with ⟨a,k⟩
    rcases j with ⟨b,l⟩
    dsimp at he
    subst b
    constructor
    · intro h
      cases Fin.ext h
      rfl
    · intro h
      cases h
      rfl
  · have hi : i.1.val≠j.1.val := fun h => he (Subtype.ext h)
    rw [if_neg hi,zero_mul,Polynomial.coeff_zero,if_neg (fun h => he (congrArg Sigma.fst h))]

noncomputable def jetMap (A : Finset (F×F)) (m : (F×F) → ℕ) (N : ℕ) :
    Space F N →ₗ[F] (Slot A m → F) :=
  LinearMap.pi fun i => ((Polynomial.lcoeff F (i.2:ℕ)).comp (restrictLinear i.1.val)).comp
    (Submodule.subtype _)

theorem jetMap_apply (A : Finset (F×F)) (m : (F×F) → ℕ) (N : ℕ)
    (x : Space F N) (i : Slot A m) :
    jetMap A m N x i=(restrict i.1.val x.val).coeff (i.2:ℕ) := rfl

theorem jetMap_surj (A : Finset (F×F)) (m : (F×F) → ℕ) (N : ℕ)
    (hA : Set.InjOn (fun p : F×F => p.2) (↑A : Set (F×F)))
    (hN : ∀ i : Slot A m,A.card+(i.2:ℕ) ≤ N) :
    Function.Surjective (jetMap A m N) := by
  classical
  intro f
  let v (i : Slot A m) : Space F N := ⟨jetMon A i,in_space.mpr ((mon_degree A i).trans (hN i))⟩
  refine ⟨∑ i : Slot A m, f i • v i,?_⟩
  funext j
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  have he (i : Slot A m) : jetMap A m N (v i) j=if i=j then 1 else 0 := mon_eval A hA i j
  simp only [he,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

end RectangleSTInterpolation


namespace RectangleSTJetBound
open Finset Polynomial
open scoped Polynomial Classical
open RectangleSTPlane (P Space codimension mulTo)
open RectangleSTHorizontal (restrict)
open RectangleSTInterpolation (Slot jetMap)

variable {F : Type*} [Field F]

theorem slot_card (A : Finset (F×F)) (m : (F×F) → ℕ) :
    Fintype.card (Slot A m) = ∑ a∈A,m a := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Finset.sum_coe_sort]


theorem coprime_jet_bound (A : Finset (F×F)) (m : (F×F) → ℕ) (p q : P F)
    (hp : p≠0) (hq : q≠0) (hrel : IsRelPrime p q)
    (hA : Set.InjOn (fun z : F×F => z.2) (↑A : Set (F×F)))
    (hpJ : ∀ z∈A,X^(m z)∣restrict z p)
    (hqJ : ∀ z∈A,X^(m z)∣restrict z q) :
    (∑ z∈A,m z) ≤ p.totalDegree*q.totalDegree := by
  let n := p.totalDegree+q.totalDegree+A.card+∑ z∈A,m z
  let f := jetMap A m n
  have hd : p.totalDegree+q.totalDegree ≤ n := by dsimp [n]; omega
  have hN (i : Slot A m) : A.card+(i.2:ℕ) ≤ n := by
    have hx : m i.1.val ≤ ∑ z∈A,m z :=
      Finset.single_le_sum (f:=m) (fun _ _ => Nat.zero_le _) i.1.property
    have hi := i.2.isLt
    dsimp [n]
    omega
  have hs : Function.Surjective f := RectangleSTInterpolation.jetMap_surj A m n hA hN
  have hr : Module.finrank F f.range = ∑ z∈A,m z := by
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_pi,slot_card]
  have hmul (r : P F) (hrn : r.totalDegree ≤ n) (hR : ∀ z∈A,X^(m z)∣restrict z r) :
      LinearMap.range (mulTo n r hrn) ≤ f.ker := by
    rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    change (restrict i.1.val (r*v.val)).coeff i.2=0
    have hdiv : X^(m i.1.val)∣restrict i.1.val (r*v.val) := by
      rw [map_mul]
      exact (hR _ i.1.property).trans (dvd_mul_right _ _)
    exact (Polynomial.X_pow_dvd_iff.mp hdiv) _ i.2.isLt
  have hup := codimension hp hq hrel hd f.ker (hmul _ _ hpJ) (hmul _ _ hqJ)
  have hn := f.finrank_range_add_finrank_ker
  rw [hr] at hn
  omega

end RectangleSTJetBound


namespace RectangleSTMultiplicity
open Finset Polynomial
open scoped Polynomial Classical
open RectangleSTHorizontal (P restrict)
open RectangleSTDerivatives (x_constant_value relprime_derivative total_degree_bound)

variable {F : Type*} [Field F]

theorem prime_dvd_member {g : P F} (hg : Prime g) (s : Multiset (P F))
    (h : g∣s.prod) : ∃ f∈s,g∣f := by
  induction s using Multiset.induction with
  | empty =>
    exact (hg.not_dvd_one (by simpa using h)).elim
  | cons a s ih =>
    rw [Multiset.prod_cons] at h
    obtain h|h := hg.dvd_mul.mp h
    · exact ⟨a,Multiset.mem_cons_self _ _,h⟩
    · obtain ⟨f,hf,hd⟩ := ih h
      exact ⟨f,Multiset.mem_cons_of_mem hf,hd⟩

theorem prod_x_degree_zero (s : Multiset (P F)) (h : ∀ f∈s,f.degreeOf 0=0) :
    s.prod.degreeOf 0=0 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    apply Nat.eq_zero_of_le_zero
    have h1 := h a (Multiset.mem_cons_self _ _)
    have h2 := ih (fun f hf => h f (Multiset.mem_cons_of_mem hf))
    have h3 := MvPolynomial.degreeOf_mul_le (0:Fin 2) a s.prod
    simpa [h1,h2] using h3

theorem unit_x_degree_zero {p : P F} (hp : IsUnit p) : p.degreeOf 0=0 :=
  Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_le_totalDegree p 0).trans
    (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hp).2.le)

theorem split_horizontal (p : P F) (hp : p≠0) :
    ∃ g b : P F, p=g*b ∧ b.degreeOf 0=0 ∧
      ∀ x,Prime x → x∣g → 0<x.degreeOf 0 := by
  letI : StrongNormalizationMonoid (P F) := UniqueFactorizationMonoid.strongNormalizationMonoid
  let s := UniqueFactorizationMonoid.normalizedFactors p
  let sG := s.filter (fun f=>0<f.degreeOf 0)
  let sB := s.filter (fun f=>¬0<f.degreeOf 0)
  obtain ⟨u,hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hp
  have hu' : s.prod*(u:P F)=p := hu
  have he : sG.prod*sB.prod=s.prod := by
    rw [← Multiset.prod_add,Multiset.filter_add_not]
  refine ⟨sG.prod,sB.prod*(u:P F),?_,?_,?_⟩
  · rw [← mul_assoc,he,hu']
  · have h1 := prod_x_degree_zero sB (fun f hf =>
      Nat.eq_zero_of_not_pos ((Multiset.mem_filter.mp hf).2))
    have h2 := unit_x_degree_zero u.isUnit
    exact Nat.eq_zero_of_le_zero (by
      simpa [h1,h2] using MvPolynomial.degreeOf_mul_le (0:Fin 2) sB.prod (u:P F))
  · intro x hx hxd
    obtain ⟨f,hf,hxf⟩ := prime_dvd_member hx sG hxd
    obtain ⟨hsf,hpos⟩ := Multiset.mem_filter.mp hf
    have hirr : Irreducible f := UniqueFactorizationMonoid.irreducible_of_normalized_factor _ hsf
    obtain ⟨v,hv⟩ := hxf
    have hvU := (hirr.isUnit_or_isUnit hv).resolve_left hx.not_unit
    rw [hv,MvPolynomial.degreeOf_mul_eq hx.ne_zero hvU.ne_zero,unit_x_degree_zero hvU,add_zero] at hpos
    exact hpos


theorem parallel_multiplicity {s d : ℕ} [CharP F s]
    (A : Finset (F×F)) (m : (F×F) → ℕ) (p : P F)
    (hp : p≠0) (hSquare : Squarefree p)
    (hdegree : p.totalDegree ≤ d) (hchar : d<s)
    (hA : Set.InjOn (fun z : F×F => z.2) (↑A : Set (F×F)))
    (hnZ : ∀ z∈A,restrict z p≠0)
    (hJets : ∀ z∈A,X^(m z)∣restrict z p) :
    (∑ z∈A,(m z-1)) ≤ d*d := by
  obtain ⟨g,b,he,hb,hpos⟩ := split_horizontal p hp
  have hg : g≠0 := by intro hh; exact hp (by simp [he,hh])
  have hb0 : b≠0 := by intro hh; exact hp (by simp [he,hh])
  have hgd : g.totalDegree ≤ d := by
    rw [he,MvPolynomial.totalDegree_mul_of_isDomain hg hb0] at hdegree
    omega
  have hgs : Squarefree g := hSquare.squarefree_of_dvd ⟨b,he⟩
  have hr := relprime_derivative hg hgs (hgd.trans_lt hchar) hpos
  have hgJets (z : F×F) (hz : z∈A) : X^(m z)∣restrict z g := by
    obtain ⟨c,hc⟩ := x_constant_value z b hb
    have hZ := hnZ z hz
    have hJ := hJets z hz
    rw [he,map_mul,hc,mul_comm] at hZ hJ
    have hcn : c≠0 := by intro h; simp [h] at hZ
    exact RectangleSTHorizontal.drop_nonzero_scalar hcn hJ
  by_cases hder : MvPolynomial.pderiv 0 g=0
  · have hh : g∣MvPolynomial.pderiv 0 g := by simp [hder]
    have hgU : IsUnit g := hr dvd_rfl hh
    have hsum : (∑ z∈A,(m z-1))=0 := by
      apply Finset.sum_eq_zero
      intro z hz
      by_contra hne
      have h0 : 0 < m z := by omega
      have hgZu := hgU.map (restrict z).toMonoidHom
      change IsUnit (restrict z g) at hgZu
      have hX : (X:F[X])∣restrict z g := (dvd_pow_self _ h0.ne').trans (hgJets z hz)
      exact Polynomial.not_isUnit_X (isUnit_of_dvd_unit hX hgZu)
    simp [hsum]
  · have hi (z : F×F) (hz : z∈A) : X^(m z-1)∣restrict z g :=
      (pow_dvd_pow _ (Nat.sub_le _ _)).trans (hgJets z hz)
    have hj (z : F×F) (hz : z∈A) : X^(m z-1)∣restrict z (MvPolynomial.pderiv 0 g) := by
      rw [← RectangleSTHorizontal.derivative_restrict]
      by_cases hh : m z=0
      · simp [hh]
      · apply RectangleSTHorizontal.derivative_vanishes
        simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hh)] using hgJets z hz
    exact (RectangleSTJetBound.coprime_jet_bound A (fun z=>m z-1) g (MvPolynomial.pderiv 0 g)
      hg hder hr hA hi hj).trans (Nat.mul_le_mul hgd ((total_degree_bound g).trans hgd))

end RectangleSTMultiplicity


namespace RectangleSTCount
open Finset
open scoped Classical

variable {F : Type*} [Field F]

noncomputable def meet (A : Finset (F×F)) (l : F×F) :=
  A.filter (fun a => a.2=l.1*a.1+l.2)

noncomputable def I (A L : Finset (F×F)) : ℕ :=
  (∑ a∈A,(RectangleSTJets.through a L).card)

theorem I_dual (A L : Finset (F×F)) :
    I A L = ∑ l∈L,(meet A l).card := by
  simp only [I,meet,RectangleSTJets.through,Finset.card_filter]
  exact Finset.sum_comm

theorem I_pairs (A L : Finset (F×F)) :
    I A L = ((A×ˢL).filter (fun u => u.1.2=u.2.1*u.1.1+u.2.2)).card := by
  unfold I RectangleSTJets.through
  simp only [Finset.card_filter]
  exact (Finset.sum_product A L (fun u => if u.1.2=u.2.1*u.1.1+u.2.2 then (1:ℕ) else 0)).symm

theorem common_line_unique {a b l k : F×F} (hn : a≠b)
    (h₁ : a.2=l.1*a.1+l.2) (h₂ : b.2=l.1*b.1+l.2)
    (h₃ : a.2=k.1*a.1+k.2) (h₄ : b.2=k.1*b.1+k.2) : l=k := by
  have h : (l.1-k.1)*(a.1-b.1)=0 := by linear_combination -h₁+h₂+h₃-h₄
  have he : l.1=k.1 := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by
    intro hh
    have hab := sub_eq_zero.mp hh
    exact hn (Prod.ext hab (by rw [h₁,h₂,hab]))))
  apply Prod.ext he
  rw [he] at h₁
  exact add_left_cancel (h₁.symm.trans h₃)

theorem exceptional_budget (E L : Finset (F×F)) : I E L ≤ L.card+E.card^2 := by
  classical
  let Pair (l : F×F) := (meet E l).offDiag
  let Q := L.sigma Pair
  have hQ : Q.card ≤ (E×ˢE).card := by
    apply Finset.card_le_card_of_injOn (fun z : Sigma (fun _ : F×F => (F×F)×(F×F)) => z.2)
    · intro z hz
      obtain ⟨hl,hz⟩ := Finset.mem_sigma.mp hz
      obtain ⟨h1,h2,_⟩ := Finset.mem_offDiag.mp hz
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp h1).1,(Finset.mem_filter.mp h2).1⟩
    · rintro ⟨l,⟨a,b⟩⟩ hl ⟨k,⟨c,d⟩⟩ hk he
      have he' : (a,b)=(c,d) := he
      cases he'
      obtain ⟨la,lb,hn⟩ := Finset.mem_offDiag.mp (Finset.mem_sigma.mp hl).2
      obtain ⟨ka,kb,_⟩ := Finset.mem_offDiag.mp (Finset.mem_sigma.mp hk).2
      have hh := common_line_unique hn (Finset.mem_filter.mp la).2
        (Finset.mem_filter.mp lb).2 (Finset.mem_filter.mp ka).2 (Finset.mem_filter.mp kb).2
      cases hh
      rfl
  rw [I_dual]
  calc
    _ ≤ ∑ l∈L,(1+(Pair l).card) := by
      refine Finset.sum_le_sum fun l _ => ?_
      change (meet E l).card ≤ 1+(meet E l).offDiag.card
      rw [Finset.offDiag_card]
      let s := (meet E l).card
      change s ≤ 1 + (s*s-s)
      have he : s*s-s=s*(s-1) := by rw [Nat.mul_sub_left_distrib,Nat.mul_one]
      rw [he]
      by_cases h : s ≤ 1
      · exact h.trans (Nat.le_add_right _ _)
      · have hh := Nat.mul_le_mul_left s (show 1 ≤ s-1 by omega)
        omega
    _ = L.card+Q.card := by rw [Finset.sum_add_distrib,Finset.card_sigma]; simp
    _ ≤ _ := Nat.add_le_add_left (by simpa [Finset.card_product,pow_two] using hQ) _

end RectangleSTCount


namespace RectangleSTIndependent
open Finset
open scoped Polynomial Classical
open RectangleSTCount (I)
open RectangleSTJets (expand through)
open RectangleSTLocalization (Slope)
open RectangleSTGeneric (position horizontalize)

variable {F : Type*} [Field F]

theorem height_room (L : Finset (F×F)) (d : ℕ) :
    L.card*(d+1)<(RectangleSTKernel.triangle d).card*(2*L.card/(d+2)+1) := by
  let n := L.card
  let e := 2*n/(d+2)
  have hd : 0<d+2 := by omega
  have h0 : 2*n < (d+2)*(e+1) := by
    have h1 := Nat.mod_add_div (2*n) (d+2)
    have h2 := Nat.mod_lt (2*n) hd
    dsimp [e]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hcard := RectangleSTKernel.triangle_card d
  have hx : 2*(n*(d+1)) < 2*((RectangleSTKernel.triangle d).card*(e+1)) := by
    calc
      _ = (d+1)*(2*n) := by ring
      _ < (d+1)*((d+2)*(e+1)) := Nat.mul_lt_mul_of_pos_left h0 (by omega)
      _ = _ := by rw [← mul_assoc,← hcard]; ring
  exact Nat.lt_of_mul_lt_mul_left hx

theorem discrete (A L : Finset (F×F)) (d s : ℕ) [CharP F s] (hds : d<s) :
    I A L ≤ A.card*(2*L.card/(d+2)+1)+L.card+d^2 := by
  classical
  let e := 2*L.card/(d+2)
  obtain ⟨P,hP,hdeg,hline⟩ := RectangleSTPolynomial.nonzero_family L d e (height_room L d)
  letI : StrongNormalizationMonoid (MvPolynomial (Fin 3) F) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let R := UniqueFactorizationMonoid.radical P
  have hR : R≠0 := UniqueFactorizationMonoid.radical_ne_zero
  have hsq : Squarefree R := UniqueFactorizationMonoid.squarefree_radical
  have hrd := RectangleSTSquarefree.radical_support P hP hdeg
  have hrl (l : F×F) (hl : l∈L) : RectangleSTPolynomial.graphSub l R=0 :=
    RectangleSTSquarefree.map_radical_zero _ hP (hline l hl)
  let G := A.filter (fun q => expand q R≠0)
  let E := A.filter (fun q => ¬ expand q R≠0)
  let G' := G.image position
  let p := horizontalize F R
  let δ := Slope F
  let m (z : δ×δ) := (through (Function.invFun position z) L).card-e
  have hpos : Function.Injective (position (F:=F)) :=
    fun _ _ h => RectangleSTGeneric.intercept_injective (congrArg Prod.snd h)
  have hcard : E.card ≤ e := RectangleSTExceptional.exceptional_count E hR e
    (fun a ha => (hrd a ha).2) (fun q hq => not_ne_iff.mp (Finset.mem_filter.mp hq).2)
  letI : CharP δ s := charP_of_injective_ringHom
    (f:=((algebraMap (Polynomial F) δ).comp Polynomial.C))
    ((IsFractionRing.injective (Polynomial F) δ).comp Polynomial.C_injective) s
  have hM : (∑ z∈G',(m z-1)) ≤ d*d := by
    apply RectangleSTMultiplicity.parallel_multiplicity (s:=s) G' m p
      (RectangleSTGeneric.horizontalize_ne_zero hR)
      (RectangleSTGeneric.horizontalize_squarefree hsq hR)
      (RectangleSTGeneric.horizontalize_degree R (fun a ha => (hrd a ha).1)) hds
    · intro z hz w hw he
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (show z∈G' from hz)
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (show w∈G' from hw)
      exact congrArg position (RectangleSTGeneric.intercept_injective he)
    · intro z hz
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
      have ha : expand q R≠0 := (Finset.mem_filter.mp hq).2
      have hh := congrArg (fun f : MvPolynomial (Fin 3) F →+* Polynomial δ => f R)
        (RectangleSTGeneric.horizontalize_compat q)
      change RectangleSTHorizontal.restrict (position q) p =
        (expand q R).map (algebraMap (Polynomial F) δ) at hh
      rw [hh]
      exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective (Polynomial F) δ)).mpr ha
    · intro z hz
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
      have hJ := RectangleSTJetDegrees.force_generic q L R hrl (fun a ha => (hrd a ha).2)
      have hm : m (position q)=(through q L).card-e := by
        dsimp only [m]
        rw [Function.leftInverse_invFun hpos]
      rw [hm]
      exact RectangleSTGeneric.horizontalize_jet q R _ hJ
  have hG : I G L ≤ G.card*(e+1)+d*d := by
    unfold I
    calc
      _ ≤ ∑ z∈G,((e+1)+(m (position z)-1)) := by
        refine Finset.sum_le_sum fun z hz => ?_
        have hh : m (position z)=(through z L).card-e := by
          dsimp only [m]
          rw [Function.leftInverse_invFun hpos]
        rw [hh]
        omega
      _ = G.card*(e+1)+∑ z∈G',(m z-1) := by
        rw [Finset.sum_add_distrib,Finset.sum_image (fun x _ y _ h => hpos h)]
        simp
      _ ≤ _ := Nat.add_le_add_left hM _
  have hE : I E L ≤ L.card+E.card*(e+1) := by
    refine (RectangleSTCount.exceptional_budget E L).trans (Nat.add_le_add_left ?_ _)
    simpa [pow_two] using Nat.mul_le_mul_left E.card (hcard.trans (Nat.le_succ _))
  have he : G.card+E.card=A.card := Finset.card_filter_add_card_filter_not (s:=A) _
  have he' : I G L+I E L=I A L := Finset.sum_filter_add_sum_filter_not _ _ _
  calc
    _ = I G L+I E L := he'.symm
    _ ≤ (G.card*(e+1)+d*d)+(L.card+E.card*(e+1)) := Nat.add_le_add hG hE
    _ = (G.card+E.card)*(e+1)+L.card+d^2 := by ring
    _ = _ := by rw [he]

theorem graphST {s : ℕ} [CharP F s] (hs : s≠0) (A L : Finset (F×F))
    (hcap : A.card*L.card ≤ s^3) :
    (I A L:ℝ) ≤ 3*((A.card:ℝ)*L.card)^((2:ℝ)/3)+(A.card:ℝ)+(L.card:ℝ) := by
  by_cases hA : A.card=0
  · rw [Finset.card_eq_zero.mp hA]
    norm_num [I]
  by_cases hL : L.card=0
  · rw [Finset.card_eq_zero.mp hL,RectangleSTCount.I_dual]
    norm_num
  let m : ℝ := A.card
  let n : ℝ := L.card
  let X := m*n
  have hX : 1 ≤ X := by
    dsimp [X,m,n]
    exact_mod_cast (Nat.succ_le_of_lt (Nat.mul_pos (Nat.pos_of_ne_zero hA) (Nat.pos_of_ne_zero hL)))
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  let w := X^((1:ℝ)/3)
  have hw : 1 ≤ w := Real.one_le_rpow hX (by norm_num)
  have hw3 : w^3=X := by
    dsimp [w]
    rw [←Real.rpow_mul_natCast hX0]
    norm_num
  have hw2 : w^2=X^((2:ℝ)/3) := by
    dsimp only [w]
    rw [←Real.rpow_mul_natCast hX0]
    congr 1
    norm_num
  have hwS : w ≤ (s:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
    rw [hw3]
    dsimp only [X,m,n]
    exact_mod_cast hcap
  have hs2 : 2 ≤ s := ((CharP.char_is_prime_or_zero F s).resolve_right hs).two_le
  let d := min (Nat.floor w) (s-1)
  have hds : d<s := (min_le_right _ _).trans_lt (by omega)
  have hdR : (d:ℝ) ≤ (Nat.floor w:ℝ) := by dsimp only [d]; exact_mod_cast (min_le_left (Nat.floor w) (s-1))
  have hdw : (d:ℝ)≤w := hdR.trans (Nat.floor_le (zero_le_one.trans hw))
  have hwd : w ≤ (d:ℝ)+2 := by
    rcases le_total (Nat.floor w) (s-1) with hf|hf
    · dsimp [d]
      rw [min_eq_left hf]
      have hh := Nat.lt_floor_add_one w
      linarith
    · dsimp [d]
      rw [min_eq_right hf,Nat.cast_sub (by omega),Nat.cast_one]
      linarith
  let e := 2*L.card/(d+2)
  have hr : (I A L:ℝ) ≤ m*((e:ℝ)+1)+n+(d:ℝ)^2 := by
    dsimp only [m,n,e]
    exact_mod_cast discrete A L d s hds
  have he : (e:ℝ)*((d:ℝ)+2) ≤ 2*n := by
    dsimp only [e,n]
    exact_mod_cast Nat.div_mul_le_self (2*L.card) (d+2)
  have hratio : X/((d:ℝ)+2) ≤ w^2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [←hw3,pow_succ w 2]
    exact mul_le_mul_of_nonneg_left hwd (sq_nonneg _)
  have hM : m*(e:ℝ) ≤ 2*(X/((d:ℝ)+2)) := by
    rw [←mul_div_assoc]
    apply (le_div_iff₀' (show 0<(d:ℝ)+2 by positivity)).mpr
    calc
      ((d:ℝ)+2)*(m*(e:ℝ))=m*((e:ℝ)*((d:ℝ)+2)) := by ring
      _ ≤ m*(2*n) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = 2*X := by dsimp [X]; ring
  have hh : (d:ℝ)^2 ≤ w^2 := pow_le_pow_left₀ (by positivity) hdw 2
  change (I A L:ℝ) ≤ 3*X^((2:ℝ)/3)+m+n
  rw [←hw2]
  nlinarith only [hr,hratio,hM,hh]

end RectangleSTIndependent
