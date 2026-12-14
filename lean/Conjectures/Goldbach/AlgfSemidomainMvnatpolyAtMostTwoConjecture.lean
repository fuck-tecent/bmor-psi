import Mathlib
import Conjectures.Goldbach.R20SemidomainNatpolySumTwoIrreduciblesConstGeTwo

-- Setting every variable equal to X reflects units. Because the coefficients
-- are natural numbers, even a splitting of the image lifts, one atom at a time.
open MvPolynomial
namespace NatLiftGoldbach
variable {σ : Type}

noncomputable def diag : MvPolynomial σ ℕ →+* Polynomial ℕ :=
  eval₂Hom Polynomial.C (fun _ => Polynomial.X)

lemma diag_m (d : σ →₀ ℕ) (a : ℕ) :
    diag (monomial d a) = Polynomial.monomial (Finsupp.degree d) a := by
  rw [diag, eval₂Hom_monomial, Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  exact Polynomial.C_mul_X_pow_eq_monomial

lemma diag_c (f : MvPolynomial σ ℕ) :
    (diag f).coeff 0 = constantCoeff f := by
  have hh : Polynomial.constantCoeff.comp (diag (σ:=σ)) = constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply,diag,eval₂Hom_C]
      simp
    · intro i
      rw [RingHom.comp_apply,diag,eval₂Hom_X']
      simp
  exact DFunLike.congr_fun hh f

section
variable [DecidableEq σ]

lemma diag_ge (f : MvPolynomial σ ℕ) (d : σ →₀ ℕ) :
    f.coeff d ≤ (diag f).coeff (Finsupp.degree d) := by
  induction f using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [coeff_monomial,diag_m,Polynomial.coeff_monomial]
    split
    · subst m; simp
    · exact Nat.zero_le _
  | add p q hp hq =>
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,map_add,Polynomial.coeff_add]
    exact Nat.add_le_add hp hq

lemma diag_reflect (f : MvPolynomial σ ℕ) (h : IsUnit (diag f)) : IsUnit f := by
  obtain ⟨r,hr,e⟩ := Polynomial.isUnit_iff.mp h
  have he : f = C r := by
    ext d
    rw [coeff_C]
    split
    · subst d; rw [← constantCoeff_eq, ← diag_c,← e,Polynomial.coeff_C];simp
    · rename_i hn
      have h1 := diag_ge f d
      rw [←e,Polynomial.coeff_C,ite_eq_right (mt (Finsupp.degree_eq_zero_iff d).mp (Ne.symm hn))] at h1
      exact Nat.eq_zero_of_le_zero h1
  rw [he]
  exact hr.map C

lemma diag_irr (f : MvPolynomial σ ℕ) (h : Irreducible (diag f)) : Irreducible f := by
  refine ⟨fun he => h.not_isUnit (he.map diag), ?_⟩
  intro a b e
  rw [e,map_mul] at h
  exact (h.isUnit_or_isUnit rfl).imp (diag_reflect a) (diag_reflect b)

end

lemma peel (u : Polynomial ℕ) (k : ℕ) (h : 0 < u.coeff k) :
    ∃ v : Polynomial ℕ, u = v + Polynomial.monomial k 1 := by
  refine ⟨(AddMonoidAlgebra.erase k u : Polynomial ℕ) +
    Polynomial.monomial k (u.coeff k - 1), ?_⟩
  ext i
  simp only [Polynomial.coeff_add,Polynomial.coeff_erase,Polynomial.coeff_monomial,Finsupp.single_apply]
  by_cases e : i = k
  · subst i; simp;omega
  · simp [e,Ne.symm e]

def Splits (f : MvPolynomial σ ℕ) : Prop :=
  ∀ u v : Polynomial ℕ, diag f = u+v →
    ∃ a b : MvPolynomial σ ℕ, diag a = u ∧ diag b = v ∧ a+b=f

lemma split_atom {f : MvPolynomial σ ℕ} (d : σ →₀ ℕ) (h : Splits f) :
    Splits (f + monomial d 1) := by
  intro u v e
  rw [map_add,diag_m] at e
  let k := Finsupp.degree d
  have E := congrArg (fun p : Polynomial ℕ => p.coeff k) e
  simp only [Polynomial.coeff_add,Polynomial.coeff_monomial,Finsupp.single_apply,
    show Finsupp.degree d = k from rfl,ite_true] at E
  by_cases hu : 0 < u.coeff k
  · obtain ⟨w,hw⟩ := peel u k hu
    rw [hw,add_right_comm w _ v] at e
    obtain ⟨a,b,ha,hb,hab⟩ := h w v (add_right_cancel e)
    exact ⟨a + monomial d 1,b,by rw [map_add,diag_m,ha,hw],hb,
      by rw [add_right_comm a _ b,hab]⟩
  · obtain ⟨w,hw⟩ := peel v k (by omega)
    rw [hw,←add_assoc] at e
    obtain ⟨a,b,ha,hb,hab⟩ := h u w (add_right_cancel e)
    exact ⟨a,b + monomial d 1,ha,by rw [map_add,diag_m,hb,hw],
      by rw [←add_assoc,hab]⟩

lemma split_aux (q : MvPolynomial σ ℕ) : ∀ p, Splits p → Splits (p+q) := by
  induction q using MvPolynomial.induction_on' with
  | monomial d r =>
    intro p h
    induction r with
    | zero => simpa
    | succ r hr =>
      rw [map_add,←add_assoc]
      exact split_atom d hr
  | add a b ha hb =>
    intro p h
    rw [←add_assoc]; exact hb _ (ha _ h)

lemma split_all (f : MvPolynomial σ ℕ) : Splits f := by
  have h : Splits (0 : MvPolynomial σ ℕ) := by
    intro u v e
    rw [map_zero] at e
    have he (k : ℕ) : u.coeff k = 0 ∧ v.coeff k = 0 := by
      have H := congrArg (fun p : Polynomial ℕ => p.coeff k) e
      simp only [Polynomial.coeff_zero,Polynomial.coeff_add] at H
      omega
    refine ⟨0,0,?_,?_,add_zero _⟩
    · rw [map_zero]; ext k; simp [(he k).1]
    · rw [map_zero]; ext k; simp [(he k).2]
  simpa only [zero_add] using split_aux f 0 h

end NatLiftGoldbach
open NatLiftGoldbach

theorem Conjectures.Goldbach.AlgfSemidomainMvnatpolyAtMostTwoConjecture : (by
  classical
  exact ∀ (k : ℕ), 2 ≤ k → ∀ f : MvPolynomial (Fin k) ℕ,
    2 ≤ MvPolynomial.constantCoeff f → 2 ≤ f.support.card →
    Irreducible f ∨
      ∃ u v : MvPolynomial (Fin k) ℕ, Irreducible u ∧ Irreducible v ∧ u + v = f) := by
  classical
  intro k _ f hc hs
  have hc' : 2 ≤ (diag f).coeff 0 := by rwa [diag_c]
  have hs' : 1 < (diag f).support.card := by
    by_contra! h
    have hz : 0 ∈ (diag f).support := Polynomial.mem_support_iff.mpr (by omega)
    have kn (d) (hd : d ∈ f.support) : d = 0 := by
      have hh := MvPolynomial.mem_support_iff.mp hd
      have hh' := diag_ge f d
      exact (Finsupp.degree_eq_zero_iff d).mp (Finset.card_le_one.mp h _
        (Polynomial.mem_support_iff.mpr (by omega)) _ hz)
    have ht : f.support.card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb => (kn a ha).trans (kn b hb).symm
    omega
  rcases Conjectures.Goldbach.R20SemidomainNatpolySumTwoIrreduciblesConstGeTwo
    (diag f) hc' hs' with h | ⟨u,v,hu,hv,hsum⟩
  · exact Or.inl (diag_irr f h)
  · obtain ⟨a,b,ha,hb,hab⟩ := split_all f u v hsum
    exact Or.inr ⟨a,b,diag_irr a (ha.symm ▸ hu),diag_irr b (hb.symm ▸ hv),hab⟩
