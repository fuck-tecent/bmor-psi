import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Convex.Hull
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

universe u

noncomputable section
open MvPolynomial
namespace W2BranchRows

def ps : Finset (ℕ × ℕ) :=
  ((Finset.range 3) ×ˢ (Finset.range 9)).filter fun e => e.1 ≤ 2*e.2
def qs : Finset (ℕ × ℕ) :=
  ((Finset.range 4) ×ˢ (Finset.range 13)).filter fun e => 2*e.1 ≤ 3*e.2

def row {K : Type*} [Field K] (p q : ℕ → ℕ → K) (k m : ℕ) : K :=
  ∑ e ∈ ps, ∑ f ∈ qs, if e.2+f.2=m+1 ∧ e.1+f.1=k+1 then
    (((e.1:K)*f.2 - (e.2:K)*f.1) * p e.1 e.2 * q f.1 f.2) else 0

def rows {K : Type*} [Field K] (p q : ℕ → ℕ → K) : Prop :=
  ∀ k m, row p q k m = if k=4 ∧ m=2 then 1 else 0

def scale {K : Type*} [Field K] (v α β : K) (p : ℕ → ℕ → K) (b i : ℕ) : K :=
  v*α^i*β^b*p b i

theorem row_scale {K : Type*} [Field K] (p q : ℕ → ℕ → K) (ell μ α β : K) (k m : ℕ) :
    row (scale ell α β p) (scale μ α β q) k m =
      (ell*μ*α^(m+1)*β^(k+1))* row p q k m := by
  classical
  unfold row
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  split_ifs with h
  · rw [← h.1, ← h.2, pow_add, pow_add]
    unfold scale
    ring
  · simp

theorem normalize {K : Type*} [Field K] [IsAlgClosed K] (p q : ℕ → ℕ → K)
    (h : rows p q) (h1 : p 2 1 ≠ 0) (h8 : p 2 8 ≠ 0) (hc : p 0 8 ≠ 0)
    (hd : q 3 12 ≠ 0) :
    ∃ p' q' : ℕ → ℕ → K, rows p' q' ∧ p' 2 1 = 1 ∧ p' 2 8 = 1 ∧ p' 0 8 = 1 ∧
      q' 3 12 ≠ 0 ∧ (∀ b i, p b i = 0 → p' b i = 0) ∧
      (∀ b i, q b i = 0 → q' b i = 0) := by
  obtain ⟨α,ha⟩ := IsAlgClosed.exists_pow_nat_eq (p 2 1 / p 2 8) (n:=7) (by decide)
  obtain ⟨β,hb⟩ := IsAlgClosed.exists_pow_nat_eq (p 0 8 / p 2 8) (n:=2) (by decide)
  have hα : α ≠ 0 := fun e => (div_ne_zero h1 h8) (by simpa [e] using ha.symm)
  have hβ : β ≠ 0 := fun e => (div_ne_zero hc h8) (by simpa [e] using hb.symm)
  let l := (α^8*p 0 8)⁻¹
  let n := (l*α^3*β^5)⁻¹
  have hl : l ≠ 0 := by dsimp [l]; positivity
  have hn : n ≠ 0 := by dsimp [n]; positivity
  refine ⟨scale l α β p,scale n α β q,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k m
    rw [row_scale,h]
    split_ifs with e
    · obtain ⟨rfl,rfl⟩ := e
      dsimp [n]
      field_simp
    · simp
  · simp only [scale, pow_one, l]
    rw [show α^8=α^7*α by ring, ha, hb]
    field_simp
  · simp only [scale,l,hb]
    field_simp
  · simp only [scale, l, pow_zero, mul_one]
    field_simp
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hn (pow_ne_zero _ hα)) (pow_ne_zero _ hβ)) hd
  · intro b i hi; simp [scale,hi]
  · intro b i hi; simp [scale,hi]

theorem unitByClosedFields {R : Type u} [CommRing R] [Algebra ℚ R] (G : Set R)
    (bad : ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (φ : R →+* K),
      (∀ g ∈ G, φ g = 0) → False) : (1 : R) ∈ Ideal.span G := by
  classical
  by_contra hn
  have proper : Ideal.span G ≠ ⊤ := fun eq => hn (eq ▸ Submodule.mem_top)
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ proper
  letI := Ideal.Quotient.field m
  let F := R ⧸ m
  let K := AlgebraicClosure F
  letI : CharZero K := algebraRat.charZero K
  let φ : R →+* K := (algebraMap F K).comp (Ideal.Quotient.mk m)
  apply bad K φ
  intro g hg
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span hg))
  change algebraMap F K (Ideal.Quotient.mk m g) = 0
  rw [hz,map_zero]

end W2BranchRows

namespace W2BranchRows
open MvPolynomial

def expn (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
@[simp] theorem expn0 (i j : ℕ) : expn i j 0 = i := by simp [expn]
@[simp] theorem expn1 (i j : ℕ) : expn i j 1 = j := by simp [expn]
theorem expn_ext (d : Fin 2 →₀ ℕ) : expn (d 0) (d 1) = d := by
  ext i; fin_cases i <;> simp

def idx (e : ℕ × ℕ) := expn e.2 (2*e.2-e.1)
def pack {K : Type*} [Field K] (s : Finset (ℕ×ℕ)) (p : ℕ → ℕ → K) :
    MvPolynomial (Fin 2) K := ∑ e ∈ s, monomial (idx e) (p e.1 e.2)

theorem eps (e) (he : e ∈ ps) : e.1 ≤ 2*e.2 := (Finset.mem_filter.mp he).2
theorem eqs (e) (he : e ∈ qs) : e.1 ≤ 2*e.2 := by
  have h := (Finset.mem_filter.mp he).2
  omega

theorem euler {K : Type*} [Field K] (s : Finset (ℕ×ℕ)) (p : ℕ → ℕ → K) (i : Fin 2) :
    X i * pderiv i (pack s p) =
      ∑ e ∈ s, monomial (idx e) (((idx e i : ℕ) : K) * p e.1 e.2) := by
  simp only [pack,map_sum,Finset.mul_sum,X_mul_pderiv_monomial,smul_monomial,nsmul_eq_mul]

theorem fromJac {K : Type*} [Field K] (p q : ℕ → ℕ → K)
    (h : pderiv 0 (pack ps p) * pderiv 1 (pack qs q) -
         pderiv 1 (pack ps p) * pderiv 0 (pack qs q) = X 0^2) : rows p q := by
  classical
  intro k m
  have hE :
      (X 0*pderiv 0 (pack ps p))*(X 1*pderiv 1 (pack qs q)) -
        (X 1*pderiv 1 (pack ps p))*(X 0*pderiv 0 (pack qs q)) =
      monomial (expn 3 1) 1 := by
    calc
      _ = (X 0 * X 1) * (pderiv 0 (pack ps p)*pderiv 1 (pack qs q) -
              pderiv 1 (pack ps p)*pderiv 0 (pack qs q)) := by ring
      _ = _ := by
        rw [h,show (X 0 * X 1 * X 0 ^ 2 : MvPolynomial (Fin 2) K) = X 0^3 * X 1^1 by ring]
        simp only [X_pow_eq_monomial,expn,monomial_mul_monomial,one_mul]
  by_cases valid : k+1 ≤ 2*(m+1)
  · let d := expn (m+1) (2*(m+1)-(k+1))
    have select (e f) (he : e ∈ ps) (hf : f ∈ qs) :
        idx e+idx f=d ↔ e.2+f.2=m+1 ∧ e.1+f.1=k+1 := by
      have a := eps e he
      have b := eqs f hf
      constructor
      · intro eq
        have h0 := congrArg (fun s : Fin 2 →₀ ℕ => s 0) eq
        have h1 := congrArg (fun s : Fin 2 →₀ ℕ => s 1) eq
        simp only [idx,d,Finsupp.add_apply,expn0,expn1] at h0 h1
        omega
      · intro eq
        ext i
        fin_cases i <;> simp [idx,d] <;> omega
    have target : expn 3 1 = d ↔ k=4 ∧ m=2 := by
      constructor
      · intro heq
        have h0 := congrArg (fun s : Fin 2 →₀ ℕ => s 0) heq
        have h1 := congrArg (fun s : Fin 2 →₀ ℕ => s 1) heq
        simp only [expn0,expn1,d] at h0 h1
        omega
      · rintro ⟨rfl,rfl⟩; rfl
    have hc := congrArg (fun r : MvPolynomial (Fin 2) K => r.coeff d) hE
    simp only [euler,Finset.sum_mul,Finset.mul_sum,monomial_mul_monomial,coeff_sub,coeff_sum,
      coeff_monomial,← Finset.sum_sub_distrib,target] at hc
    rw [Finset.sum_comm] at hc
    refine Eq.trans ?_ hc
    unfold row
    apply Finset.sum_congr rfl
    intro e he
    apply Finset.sum_congr rfl
    intro f hf
    simp only [select e f he hf]
    split_ifs
    · simp only [idx,expn0,expn1,Nat.cast_sub (eps e he),Nat.cast_sub (eqs f hf),
        Nat.cast_mul,Nat.cast_ofNat]
      ring
    · simp
  · have neq : ¬(k=4 ∧ m=2) := by omega
    rw [if_neg neq]
    unfold row
    apply Finset.sum_eq_zero
    intro e he
    apply Finset.sum_eq_zero
    intro f hf
    have a := eps e he
    have b := eqs f hf
    rw [if_neg (by omega)]

end W2BranchRows


namespace W2BranchRows
open MvPolynomial
def pt (e : ℕ × ℕ) : ℚ × ℚ := (e.1,e.2)
def hull (vs : List (ℕ × ℕ)) := convexHull ℚ (pt '' {e | e ∈ vs})
def Vp : List (ℕ × ℕ) := [(0,0),(1,0),(8,14),(8,16)]
def Vq : List (ℕ × ℕ) := [(0,0),(2,1),(12,21),(12,24)]
def wt (a b : ℚ) : (ℚ × ℚ) →ₗ[ℚ] ℚ :=
  a • LinearMap.fst ℚ ℚ ℚ + b • LinearMap.snd ℚ ℚ ℚ

theorem wall (vs : List (ℕ × ℕ)) (a b r : ℚ) (i j : ℕ)
    (hw : ∀ w ∈ vs, a*w.1+b*w.2 ≤ r) (hp : pt (i,j) ∈ hull vs) :
    a*i+b*j ≤ r := by
  let l := wt a b
  have bound : hull vs ⊆ {p | l p ≤ r} := by
    apply convexHull_min _ (convex_halfSpace_le l.isLinear _)
    rintro _ ⟨e,he,rfl⟩
    exact hw e he
  exact bound hp

theorem fitsP (i j : ℕ) (hi : i < 9) (hp : pt (i,j) ∈ hull Vp) :
    ∃ e ∈ ps, idx e = expn i j := by
  have u := wall Vp (-2) 1 0 i j (by norm_num [Vp,List.forall_mem_cons]) hp
  have l := wall Vp 2 (-1) 2 i j (by norm_num [Vp,List.forall_mem_cons]) hp
  have u' : j ≤ 2*i := by exact_mod_cast (show (j:ℚ) ≤ 2*i by linarith)
  have l' : 2*i ≤ 2+j := by exact_mod_cast (show 2*(i:ℚ) ≤ 2+j by linarith)
  refine ⟨(2*i-j,i),?_,?_⟩
  · simp [ps,hi]; omega
  · dsimp [idx]; congr 1; omega

theorem fitsQ (i j : ℕ) (hi : i < 13) (hp : pt (i,j) ∈ hull Vq) :
    ∃ e ∈ qs, idx e = expn i j := by
  have u := wall Vq (-2) 1 0 i j (by norm_num [Vq,List.forall_mem_cons]) hp
  have l := wall Vq 2 (-1) 3 i j (by norm_num [Vq,List.forall_mem_cons]) hp
  have w := wall Vq 1 (-2) 0 i j (by norm_num [Vq,List.forall_mem_cons]) hp
  have u' : j ≤ 2*i := by exact_mod_cast (show (j:ℚ) ≤ 2*i by linarith)
  have l' : 2*i ≤ 3+j := by exact_mod_cast (show 2*(i:ℚ) ≤ 3+j by linarith)
  have w' : i ≤ 2*j := by exact_mod_cast (show (i:ℚ) ≤ 2*j by linarith)
  refine ⟨(2*i-j,i),?_,?_⟩
  · simp [qs,hi]; omega
  · dsimp [idx]; congr 1; omega

def bands {K : Type*} [Field K] (s : Finset (ℕ × ℕ)) (F : MvPolynomial (Fin 2) K)
    (b i : ℕ) : K := if (b,i) ∈ s then F.coeff (idx (b,i)) else 0

theorem pack_band {K T : Type*} [Field K] [Fintype T] (s : Finset (ℕ × ℕ))
    (hs : ∀ e ∈ s, e.1 ≤ 2*e.2) (u : T → (Fin 2 →₀ ℕ)) (c : T → K)
    (hu : ∀ t, ∃ e ∈ s, idx e = u t) :
    let F := ∑ t, monomial (u t) (c t)
    pack s (bands s F) = F := by
  classical
  intro F
  ext d
  rw [pack,coeff_sum]
  by_cases h : ∃ e ∈ s, idx e=d
  · obtain ⟨e,he,rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem e he]
    · simp [bands,he]
    · intro f hf hne
      rw [coeff_monomial,if_neg]
      intro h
      apply hne
      have h0 := congrArg (fun s : Fin 2 →₀ ℕ => s 0) h
      have h1 := congrArg (fun s : Fin 2 →₀ ℕ => s 1) h
      simp only [idx,expn0,expn1] at h0 h1
      have a := hs f hf
      have b := hs e he
      apply Prod.ext _ h0
      omega
  · have z (f) (hf : f ∈ s) : idx f ≠ d := fun eh => h ⟨f,hf,eh⟩
    rw [Finset.sum_eq_zero (fun f hf => by simp [coeff_monomial,z f hf])]
    dsimp only [F]
    rw [coeff_sum]
    symm
    apply Finset.sum_eq_zero
    intro t _
    obtain ⟨e,he,hue⟩ := hu t
    simp [coeff_monomial,← hue,z e he]

end W2BranchRows


open W2BranchRows in
theorem w2_window_frontend (bad : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (p q : ℕ → ℕ → K), rows p q → p 2 1=1 → p 2 8=1 → p 0 8=1 → q 3 12 ≠ 0 →
    (∀ b i, (b,i) ∉ ps → p b i=0) → (∀ b i, (b,i) ∉ qs → q b i=0) → False) :
    (
by
  classical
  exact
    let eOf : ℕ × ℕ → Fin 2 →₀ ℕ := fun e =>
      Finsupp.single 0 e.1 + Finsupp.single 1 e.2
    let Vp : List (ℕ × ℕ) := [(0, 0), (1, 0), (8, 14), (8, 16)]
    let Vq : List (ℕ × ℕ) := [(0, 0), (2, 1), (12, 21), (12, 24)]
    let point : ℕ × ℕ → ℚ × ℚ := fun e => ((e.1 : ℚ), (e.2 : ℚ))
    let poly : List (ℕ × ℕ) → Set (ℚ × ℚ) := fun vertices =>
      convexHull ℚ (point '' {e | e ∈ vertices})
    let Ep := {e : Fin 9 × Fin 17 // point (e.1.val, e.2.val) ∈ poly Vp}
    let Eq := {e : Fin 13 × Fin 25 // point (e.1.val, e.2.val) ∈ poly Vq}
    let R := MvPolynomial ((Ep ⊕ Eq) ⊕ Unit) ℚ
    let A := MvPolynomial (Fin 2) R
    let P : A := Finset.univ.sum (fun e : Ep =>
      MvPolynomial.monomial (eOf (e.val.1.val, e.val.2.val))
        (MvPolynomial.X (Sum.inl (Sum.inl e)) : R))
    let Q : A := Finset.univ.sum (fun e : Eq =>
      MvPolynomial.monomial (eOf (e.val.1.val, e.val.2.val))
        (MvPolynomial.X (Sum.inl (Sum.inr e)) : R))
    let vprod := (Vp.map (fun e => P.coeff (eOf e))).prod *
      (Vq.map (fun e => Q.coeff (eOf e))).prod
    let z : R := MvPolynomial.X (Sum.inr ())
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let difference := J P Q - (MvPolynomial.X (0 : Fin 2) : A) ^ 2
    let I : Ideal R := Ideal.span
      (({z * vprod - 1} : Set R) ∪
        Set.range (fun e : Fin 2 →₀ ℕ => difference.coeff e))
    (1 : R) ∈ I
) := by
  classical
  intro eOf vp vq point poly Ep Eq R A P Q vprod z J difference I
  apply unitByClosedFields
  intro K _ _ _ φ hG
  have hz := hG (z*vprod-1) (Or.inl (by simp))
  have hv : φ vprod ≠ 0 := by
    intro e
    simp [map_sub,map_mul,e] at hz
  let P' := MvPolynomial.map φ P
  let Q' := MvPolynomial.map φ Q
  let p := bands ps P'
  let q := bands qs Q'
  have hP : pack ps p = P' := by
    change pack ps (bands ps (map φ P)) = map φ P
    simp only [P,map_sum,map_monomial]
    apply pack_band ps eps
    intro e
    exact fitsP _ _ e.val.1.isLt e.property
  have hQ : pack qs q = Q' := by
    change pack qs (bands qs (map φ Q)) = map φ Q
    simp only [Q,map_sum,map_monomial]
    apply pack_band qs eqs
    intro e
    exact fitsQ _ _ e.val.1.isLt e.property
  have hj0 : MvPolynomial.map φ difference = 0 := by
    ext e
    rw [coeff_map]
    exact hG _ (Or.inr ⟨e,rfl⟩)
  have hrow : rows p q := by
    apply fromJac
    rw [hP,hQ]
    apply sub_eq_zero.mp
    simpa [P',Q',difference,J,pderiv_map] using hj0
  have hp1 : p 2 1 ≠ 0 := by
    have hv1 : φ (P.coeff (eOf (1,0))) ≠ 0 := by
      intro e; apply hv; simp [vprod,vp,vq,e]
    simpa [p,bands,ps,P',coeff_map,idx,eOf,expn] using hv1
  have hp8 : p 2 8 ≠ 0 := by
    have hv1 : φ (P.coeff (eOf (8,14))) ≠ 0 := by
      intro e; apply hv; simp [vprod,vp,vq,e]
    simpa [p,bands,ps,P',coeff_map,idx,eOf,expn] using hv1
  have hpc : p 0 8 ≠ 0 := by
    have hv1 : φ (P.coeff (eOf (8,16))) ≠ 0 := by
      intro e; apply hv; simp [vprod,vp,vq,e]
    simpa [p,bands,ps,P',coeff_map,idx,eOf,expn] using hv1
  have hd : q 3 12 ≠ 0 := by
    have hv1 : φ (Q.coeff (eOf (12,21))) ≠ 0 := by
      intro e; apply hv; simp [vprod,vp,vq,e]
    simpa [q,bands,qs,Q',coeff_map,idx,eOf,expn] using hv1
  obtain ⟨p',q',hr,h1,h8,hc,h12,zp,zq⟩ := normalize p q hrow hp1 hp8 hpc hd
  refine bad K p' q' hr h1 h8 hc h12 ?_ ?_
  · intro b i hb
    apply zp
    simp [p,bands,hb]
  · intro b i hb
    apply zq
    simp [q,bands,hb]


namespace W2BranchRows

def terms (k m : ℕ) : Finset ((ℕ×ℕ)×(ℕ×ℕ)) :=
  (ps ×ˢ qs).filter fun ⟨e,f⟩ =>
    e.2+f.2=m+1 ∧ e.1+f.1=k+1 ∧ e.1*f.2 ≠ e.2*f.1

def val {K : Type*} [Field K] (p q : ℕ → ℕ → K) (ef : (ℕ×ℕ)×(ℕ×ℕ)) : K :=
    ((ef.1.1:K)*ef.2.2-(ef.1.2:K)*ef.2.1)*p ef.1.1 ef.1.2*q ef.2.1 ef.2.2

theorem row_eq_sparse {K : Type*} [Field K] (p q : ℕ → ℕ → K) (k m : ℕ) :
    row p q k m = ∑ ef ∈ terms k m, val p q ef := by
  classical
  unfold row terms
  rw [Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : e.1*f.2=e.2*f.1
  · have h' : (e.1:K)*f.2=(e.2:K)*f.1 := by simpa only [Nat.cast_mul] using congrArg (fun n : ℕ => (n : K)) h
    simp [h,h']
  · simp [h, val]

end W2BranchRows


namespace W2BranchRows

def mate (k m : ℕ) (e : ℕ × ℕ) : ℕ × ℕ := (k+1-e.1,m+1-e.2)
def quick (k m : ℕ) : Finset ((ℕ×ℕ)×(ℕ×ℕ)) :=
  (ps.filter fun e => e.1 ≤ k+1 ∧ e.2 ≤ m+1 ∧ mate k m e ∈ qs ∧
    e.1*(mate k m e).2 ≠ e.2*(mate k m e).1).image (fun e => (e,mate k m e))

theorem terms_eq_quick (k m : ℕ) : terms k m = quick k m := by
  ext ⟨e,f⟩
  simp only [terms,quick,Finset.mem_filter,Finset.mem_product,Finset.mem_image]
  constructor
  · rintro ⟨⟨he,hf⟩,hi,hb,hn⟩
    have hm : mate k m e = f := by
      apply Prod.ext <;> dsimp [mate] <;> omega
    exact ⟨e,⟨he,by omega,by omega,hm ▸ hf,hm ▸ hn⟩,by rw [hm]⟩
  · rintro ⟨g,⟨hg,hb,hi,hf,hn⟩,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨⟨hg,hf⟩,by dsimp [mate]; omega,by dsimp [mate]; omega,hn⟩

end W2BranchRows
