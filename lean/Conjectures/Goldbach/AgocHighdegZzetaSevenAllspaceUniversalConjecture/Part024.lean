import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part017
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part023
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part022
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part018
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part001
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part010
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part008
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part019

-- SelbergLift
section
/-! Restrict the cube measure to the actual diagonal lattice. -/

open Finset NumberField CMGold
open scoped Classical BigOperators
namespace Seven
noncomputable section

namespace ConeSelection
variable {m T h l r : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)

def selCenters (d n : ℕ) : Finset (Γ n) :=
  ((slideCell h d q.n).filter (· ∈ q.lattice)).image (gridMap n)

def selSamples (d l r : ℕ) : Finset (O × CubeDraw l r) :=
  q.slideCenters d l r ×ˢ univ

def selPay (d : ℕ) (b : O × CubeDraw l r) :=
  cubeWeight (slidePay h d l r) b * if b.1 + cubeSum b.2 ∈ q.lattice then
    (q.lattice.index:ℝ) else 0

def selPrice (d l r : ℕ) := slidePrice h d l r / (q.lattice.index:ℝ)

def selCenter (n : ℕ) (b : O × CubeDraw l r) : Γ n :=
  gridMap n (b.1 + cubeSum b.2)

lemma selPay_nonneg (d : ℕ) (b : O × CubeDraw l r) : 0 ≤ q.selPay d b := by
  unfold selPay cubeWeight
  apply mul_nonneg (div_nonneg (slidePay_nonneg _ _ _ _ _) (Nat.cast_nonneg _))
  split <;> positivity

end ConeSelection

def selIdeal (P : Ideal O) := if Prime P then P else 1

lemma selIdeal_ne (P : Ideal O) : selIdeal P ≠ 0 := by
  unfold selIdeal
  split
  · exact (show Prime P from ‹_›).ne_zero
  · exact one_ne_zero

abbrev SelField (P : Ideal O) := O ⧸ selIdeal P

noncomputable local instance (P : Ideal O) : Fintype (SelField P) := by
  let _ : Finite (O ⧸ selIdeal P) := (Ideal.absNorm_ne_zero_iff _).mp
    (absNorm_pos (selIdeal_ne P)).ne'
  exact Fintype.ofFinite _

def selRes (P : Ideal O) := Ideal.Quotient.mk (selIdeal P)

lemma selField_card {P : Ideal O} (hp : Prime P) :
    Fintype.card (SelField P) = Ideal.absNorm P := by
  rw [← Nat.card_eq_fintype_card]
  unfold SelField
  rw [show selIdeal P = P from ite_eq_left hp,Ideal.absNorm_apply,Submodule.cardQuot_apply]

lemma selRes_eq {P : Ideal O} (hp : Prime P) (x y : O) :
    selRes P x = selRes P y ↔ x-y ∈ P := by
  rw [selRes,Ideal.Quotient.eq,show selIdeal P = P from ite_eq_left hp]

lemma selRes_zero {P : Ideal O} (hp : Prime P) (x : O) :
    selRes P x = 0 ↔ x ∈ P := by
  rw [selRes,Ideal.Quotient.eq_zero_iff_mem,show selIdeal P = P from ite_eq_left hp]

lemma selIdeal_coprime {I : Finset (Ideal O)} (hp : ∀ P ∈ I, Prime P) :
    Pairwise (Function.onFun IsCoprime (fun p : I => selIdeal p.val)) := by
  intro P Q hne
  change IsCoprime (selIdeal P.val) (selIdeal Q.val)
  have h₁ := hp P.val P.property
  have h₂ := hp Q.val Q.property
  let _ := (Ideal.isPrime_of_prime h₁).isMaximal h₁.ne_zero
  let _ := (Ideal.isPrime_of_prime h₂).isMaximal h₂.ne_zero
  rw [selIdeal,selIdeal,ite_eq_left h₁,ite_eq_left h₂]
  exact Ideal.isCoprime_of_isMaximal (Subtype.val_injective.ne hne)

namespace ConeSelection
variable {m T h l r : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)

def selHalf (b : Bool) :=
  univ.image (fun i : q.D × Fin 3 => pairIdeal q.φ (i.1,b,i.2))

def selFixed := frozenFactors m ∪ q.selHalf true

lemma selHalf_prime (b : Bool) (P) (hP : P ∈ q.selHalf b) : Prime P := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hP
  apply prime_of_prime_norm K
  rw [pairIdeal_absNorm _ (fun p : q.D => q.D_prime _ p.property)]
  exact q.D_prime _ i.1.property

lemma selFixed_prime (P) (hP : P ∈ q.selFixed) : Prime P :=
  (mem_union.mp hP).elim frozenFactor_prime (q.selHalf_prime _ _)

lemma selHalf_frozen (b : Bool) : Disjoint (frozenFactors m) (q.selHalf b) := by
  apply disjoint_left.mpr
  intro P hP h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  apply (q.hS _ (q.hD i.1.property)).2.2.2.1
  rw [frozenLevel_norm,← pairIdeal_absNorm q.φ (fun p => q.D_prime _ p.property)
    (i.1,b,i.2)]
  exact dvd_prod_of_mem _ hP

lemma selHalf_disjoint : Disjoint (q.selHalf false) q.selFixed := by
  rw [selFixed,disjoint_union_right]
  refine ⟨(q.selHalf_frozen false).symm,disjoint_left.mpr ?_⟩
  intro P hP hP'
  obtain ⟨i,_,rfl⟩ := mem_image.mp hP
  obtain ⟨j,_,he⟩ := mem_image.mp hP'
  have hh := pairIdeal_injective q.φ (fun p => q.D_prime _ p.property)
    (fun p => (q.hS _ (q.hD p.property)).2.1) he
  simp at hh

lemma selHalf_norm (b : Bool) : (∏ P ∈ q.selHalf b, Ideal.absNorm P) = splitB q.D := by
  have hi : Function.Injective (fun i : q.D × Fin 3 => pairIdeal q.φ (i.1,b,i.2)) := by
    intro i j h
    have he := pairIdeal_injective q.φ (fun p => q.D_prime _ p.property)
      (fun p => (q.hS _ (q.hD p.property)).2.1) h
    exact congrArg (fun k : q.D × Bool × Fin 3 => (k.1,k.2.2)) he
  rw [selHalf,prod_image hi.injOn,Fintype.prod_prod_type]
  simp only [pairIdeal_absNorm _ (fun p : q.D => q.D_prime _ p.property),
    prod_const,card_univ,Fintype.card_fin,prod_pow,splitB]
  exact congrArg (fun x : ℕ => x^3) (prod_attach q.D (fun p => p))

lemma selFixed_norm : (∏ P ∈ q.selFixed,Ideal.absNorm P) = q.lattice.index := by
  rw [selFixed,prod_union (q.selHalf_frozen true),q.selHalf_norm,
    ← frozenLevel_norm,q.lattice_index]

lemma selIndex_pos : 0 < q.lattice.index := by
  rw [← q.selFixed_norm]
  exact prod_pos fun P hP => absNorm_pos (q.selFixed_prime _ hP).ne_zero

private lemma selTuple_mem (x : O) :
    (∀ P ∈ q.selHalf false, x ∈ P) ↔ splitTuple q.φ x = 0 := by
  simp only [selHalf,forall_mem_image,mem_univ,forall_true_left]
  change (∀ i : q.D × Fin 3, x ∈ RingHom.ker (splitHalf (q.φ i.1) i.2)) ↔ _
  simp only [RingHom.mem_ker,funext_iff]
  rfl

private lemma selTuple_star_mem (x : O) :
    (∀ P ∈ q.selHalf true, x ∈ P) ↔ splitTuple q.φ (starO x) = 0 := by
  simp only [selHalf,forall_mem_image,mem_univ,forall_true_left]
  change (∀ i : q.D × Fin 3, starO x ∈ RingHom.ker (splitHalf (q.φ i.1) i.2)) ↔ _
  simp only [RingHom.mem_ker,funext_iff]
  rfl

private lemma selFrozen_mem (x : O) :
    (∀ P ∈ frozenFactors m, x ∈ P) ↔ Ideal.Quotient.mk (frozenLevel m) x = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem,frozenLevel_iInf,Submodule.mem_iInf]
  exact ⟨fun h P => h P P.property,fun h P hP => h ⟨P,hP⟩⟩

lemma selFixed_mem {x : O} (hx : ∀ P ∈ q.selHalf false, x ∈ P) :
    x ∈ q.lattice ↔ ∀ P ∈ q.selFixed,x ∈ P := by
  have hu := (splitTuple_unit q.φ (fun p => q.D_prime _ p.property)
    (z := z) (fun p => (q.hS p (q.hD p.property)).2.2.2.2)).1
  have he : (∀ P ∈ q.selFixed,x ∈ P) ↔
      (∀ P ∈ frozenFactors m,x ∈ P) ∧ (∀ P ∈ q.selHalf true,x ∈ P) := by
    simp only [selFixed,mem_union]
    grind
  rw [lattice,coneLattice_mem,(q.selTuple_mem x).mp hx,zero_mul,he,selFrozen_mem,
    q.selTuple_star_mem]
  exact and_congr_right fun _ => ⟨fun h => hu.mul_right_cancel (h.symm.trans (zero_mul _).symm),
    fun h => by rw [h,zero_mul]⟩

theorem selHalf_lift (x : O) :
    ∃ t ∈ q.lattice, ∀ P ∈ q.selHalf false,x-t ∈ P := by
  have hu := (splitTuple_unit q.φ (fun p => q.D_prime _ p.property)
    (z := z) (fun p => (q.hS p (q.hD p.property)).2.2.2.2)).1
  let y := splitTuple q.φ x
  obtain ⟨t,ht⟩ := (q.A.surjective.comp (qModMk_surjective _))
    (0,y,y*splitTuple q.φ (starO z)*(↑hu.unit⁻¹:HalfRing q.D))
  rw [Function.comp_apply,q.hA,Prod.mk.injEq,Prod.mk.injEq] at ht
  refine ⟨t,?_,(q.selTuple_mem _).mpr ?_⟩
  · rw [lattice,coneLattice_mem,ht.2.1,ht.2.2,mul_assoc _ (↑hu.unit⁻¹:HalfRing q.D)]
    change _ ∧ _ = _ * ((↑hu.unit⁻¹:HalfRing q.D) * ↑hu.unit)
    rw [Units.inv_mul,mul_one]
    exact ⟨ht.1,rfl⟩
  · rw [map_sub,ht.2.1,sub_eq_zero]

lemma selComplete (a : ∀ P, SelField P) :
    ∃ t ∈ q.lattice, ∀ P ∈ q.selHalf false, selRes P t = a P := by
  obtain ⟨x,hx⟩ := Ideal.pi_quotient_surjective
    (selIdeal_coprime (q.selHalf_prime false)) (fun P => a P)
  obtain ⟨t,ht,he⟩ := q.selHalf_lift x
  refine ⟨t,ht,fun P hP => ?_⟩
  exact ((selRes_eq (q.selHalf_prime false P hP) _ _).mpr (he P hP)).symm.trans
    (hx ⟨P,hP⟩)

lemma selCondition {I : Finset (Ideal O)} (hi : q.selHalf false ⊆ I)
    (hd : Disjoint I q.selFixed) (a : ∀ P,SelField P) :
    ∃ b : ∀ P,SelField P, ∀ x : O, (x ∈ q.lattice ∧ ∀ P ∈ I,selRes P x = a P) ↔
      ∀ P ∈ I ∪ q.selFixed,selRes P x = b P := by
  obtain ⟨t,ht,h⟩ := q.selComplete a
  let b (P) := if P ∈ I then a P else selRes P t
  have h₀ {x : O} (hx : ∀ P ∈ I,selRes P x = a P) :
      x ∈ q.lattice ↔ ∀ P ∈ q.selFixed, selRes P x = selRes P t := by
    have hs : ∀ P ∈ q.selHalf false,x-t ∈ P := fun P hP =>
      (selRes_eq (q.selHalf_prime false _ hP) _ _).mp ((hx _ (hi hP)).trans (h P hP).symm)
    have he : x ∈ q.lattice ↔ x-t ∈ q.lattice :=
      ⟨fun h => q.lattice.sub_mem h ht,
        fun h => by simpa using q.lattice.add_mem h ht⟩
    rw [he,q.selFixed_mem hs]
    exact forall_congr' fun P => forall_congr' fun hP =>
      (selRes_eq (q.selFixed_prime _ hP) x t).symm
  refine ⟨b,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨hx,hy⟩ P hP
    rcases mem_union.mp hP with hP|hP
    · exact (hy P hP).trans (ite_eq_left hP).symm
    · exact ((h₀ hy).mp hx P hP).trans (ite_eq_right (disjoint_right.mp hd hP)).symm
  · intro hx
    have hy (P) (hP : P ∈ I) := (hx P (mem_union_left _ hP)).trans
      (show b P = a P from ite_eq_left hP)
    exact ⟨(h₀ hy).mpr fun P hP =>
      (hx P (mem_union_right _ hP)).trans (ite_eq_right (disjoint_right.mp hd hP)),hy⟩

end ConeSelection

lemma CRTApprox.down {Ω I : Type*} {F : I → Type*} [∀ p,Fintype (F p)]
    [∀ p,Nonempty (F p)] {S : Finset Ω} {w : Ω → ℝ} {a : Ω → ∀ p,F p}
    {ε : ℝ} {R T : Finset I} (h : CRTApprox S w F a T ε) (hr : R ⊆ T) :
    CRTApprox S w F a R ε := by
  intro y
  let Q (p : I) := if p ∈ R then ({y p} : Finset (F p)) else univ
  have h₁ (x : Ω) : (∏ p ∈ T, if a x p ∈ Q p then (1:ℝ) else 0) =
      if ∀ p ∈ R, a x p = y p then (1:ℝ) else 0 := by
    split
    · rename_i hx
      refine prod_eq_one fun p _ => ?_
      by_cases hp : p ∈ R
      · simp [Q,hp,hx p hp]
      · simp [Q,hp]
    · rename_i hx
      push Not at hx
      obtain ⟨p,hp,h⟩ := hx
      exact prod_eq_zero (hr hp) (by simp [Q,hp,h])
  have h₂ : (∏ p ∈ T, ((Q p).card:ℝ)/Fintype.card (F p)) =
      ∏ p ∈ R, 1/(Fintype.card (F p):ℝ) := by
    rw [← inter_eq_right.mpr hr,← prod_ite_mem]
    refine prod_congr rfl fun p _ => ?_
    by_cases hp : p ∈ R
    · simp [Q,hp]
    · have hn : (Fintype.card (F p):ℝ) ≠ 0 := by positivity
      simp [Q,hp,hn]
  simpa only [h₁,h₂] using h.subsets Q

namespace ConeSelection
variable {m T h d l r B H : ℕ} {z : O} {ε δ c C η : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)

def selPoint (x : O × CubeDraw l r) : O := x.1 + cubeSum x.2

def selBase (x : O × CubeDraw l r) (P : Ideal O) : SelField P := selRes P (selPoint x)

private lemma selFullCRT {I : Finset (Ideal O)} (hp : ∀ P ∈ I, Prime P)
    (hd : 0 < d) (hl : 0 < l) (hb : geoConst K * H ≤ B)
    (hq : (∏ P ∈ I,Ideal.absNorm P) < H^6)
    (hη : (24*B / (l:ℝ))^r * (H:ℝ)^6 ≤ η) :
    CRTApprox (q.selSamples d l r) (cubeWeight (slidePay h d l r)) SelField selBase I η := by
  have hq' : (∏ P ∈ I,Fintype.card (SelField P)) < H^6 :=
    lt_of_eq_of_lt (prod_congr rfl fun P hP => selField_card (hp _ hP)) hq
  refine cube_CRTApprox SelField I (fun p => selIdeal p.val) (selIdeal_coprime hp) hl hb hq'
    hη _ _ (fun x _ => slidePay_nonneg _ _ _ _ x) (q.slidePay_sum l r hd)
    _ (fun x p => Equiv.addLeft (selRes p x)) ?_
  intro x _ b p
  exact map_add (selRes p) _ _

private lemma selRestrictedCRT {I : Finset (Ideal O)} (hi : q.selHalf false ⊆ I)
    (hdis : Disjoint I q.selFixed) (hcrt : CRTApprox (q.selSamples d l r)
      (cubeWeight (slidePay h d l r)) SelField selBase (I ∪ q.selFixed) η) :
    CRTApprox (q.selSamples d l r) (q.selPay d) SelField selBase I η := by
  intro y
  obtain ⟨a,ha⟩ := q.selCondition hi hdis y
  let M := (q.lattice.index:ℝ)
  have hm : 0 < M := Nat.cast_pos.mpr q.selIndex_pos
  let g (x : O × CubeDraw l r) := if ∀ P ∈ I ∪ q.selFixed, selBase x P = a P
    then (1:ℝ) else 0
  have h₀ (x : O × CubeDraw l r) :
      q.selPay d x * (if ∀ P ∈ I, selBase x P = y P then 1 else 0) =
      M * (cubeWeight (slidePay h d l r) x * g x) := by
    have he : g x = if selPoint x ∈ q.lattice ∧ ∀ P ∈ I, selBase x P = y P then 1 else 0 := by
      unfold g selBase
      simp only [ha]
    rw [he, selPay]
    unfold M selPoint
    by_cases h₁ : x.1 + cubeSum x.2 ∈ q.lattice
    · by_cases h₂ : ∀ P ∈ I,selBase x P = y P <;> simp [h₁,h₂,mul_comm]
    · simp [h₁]
  have h₁ : M * (∏ P ∈ I ∪ q.selFixed, 1/(Fintype.card (SelField P):ℝ)) =
      ∏ P ∈ I, 1/(Fintype.card (SelField P):ℝ) := by
    have he : (∏ P ∈ q.selFixed, 1/(Fintype.card (SelField P):ℝ)) = 1/M := by
      rw [prod_div_distrib,prod_const_one]
      unfold M
      rw [← q.selFixed_norm,Nat.cast_prod]
      exact congrArg (fun x : ℝ => 1/x)
        (prod_congr rfl fun P hP => by rw [selField_card (q.selFixed_prime _ hP)])
    rw [prod_union hdis,he]
    field_simp
  simp only [h₀, ← mul_sum]
  rw [← h₁,← mul_sub,abs_mul,abs_of_pos hm,mul_left_comm η]
  exact mul_le_mul_of_nonneg_left (hcrt a) hm.le

theorem selCRT {I : Finset (Ideal O)} (hp : ∀ P ∈ I, Prime P)
    (hdis : Disjoint I q.selFixed) (hd : 0 < d) (hl : 0 < l) (hb : geoConst K * H ≤ B)
    (hq : (∏ P ∈ I,Ideal.absNorm P) * splitB q.D * q.lattice.index < H^6)
    (hη : (24*B / (l:ℝ))^r * (H:ℝ)^6 ≤ η) :
    CRTApprox (q.selSamples d l r) (q.selPay d) SelField selBase I η := by
  have hp' (P) (hP : P ∈ I ∪ q.selHalf false) : Prime P :=
    (mem_union.mp hP).elim (hp P) (q.selHalf_prime _ _)
  have hdis' := disjoint_union_left.mpr ⟨hdis,q.selHalf_disjoint⟩
  refine (q.selRestrictedCRT subset_union_right hdis' (q.selFullCRT
    (fun P hP => (mem_union.mp hP).elim (hp' P) (q.selFixed_prime P))
    hd hl hb ?_ hη)).down subset_union_left
  rw [prod_union hdis',q.selFixed_norm]
  apply lt_of_le_of_lt _ hq
  apply Nat.mul_le_mul_right
  rw [← q.selHalf_norm false]
  apply le_trans _ prod_union_inter.le
  exact le_mul_of_one_le_right (Nat.zero_le _) (one_le_prod₀ fun P hP =>
    absNorm_pos (hp P (mem_inter.mp hP).1).ne_zero)

section Lift

variable {n k N : ℕ} [NeZero k] {γ R : ℝ} {V : Type*} {A J : Finset (Ideal O)}

def selMask (n d : ℕ) (J : Finset (Ideal O)) (j : Fin 6) : Γ n → ℝ :=
  liftWeights (gridMap n) (slideCell h (d+d) q.n)
    (fun x => if ∀ P ∈ J,x+shiftedPosition z q.b₀ j ∉ P then 1 else 0)

def selLarge (n d : ℕ) (A : Finset (Ideal O)) (j : Fin 6) (x : Γ n) :=
  A.filter fun P => ∃ t ∈ slideCell h (d+d) q.n, gridMap n t = x ∧
    t + shiftedPosition z q.b₀ j ∈ P

def selU (n d : ℕ) (A : Finset (Ideal O)) (j : Fin 6) (D : V → ℕ)
    (G : WedgeGrid m k N γ R) (g : ℤ × ℤ) (x : Γ n) (v : G.V) (i : V) :=
  selWeight A (D i) (q.selLarge n d A j (x + G.axis (gridMap n) z g v))

def selTarget (j : Fin 6) (G : WedgeGrid m k N γ R) (g : ℤ × ℤ)
    (v : G.V) (P : Ideal O) : SelField P :=
  -selRes P (z * (unitScale m g : O) * (v:O) + shiftedPosition z q.b₀ j)

def selX (J A : Finset (Ideal O)) (D E : ℕ) (j : Fin 6)
    (G : WedgeGrid m k N γ R) (g : ℤ × ℤ) (x : O × CubeDraw l r) (v : G.V) :=
  selPlaceX J A D E selBase (q.selTarget j G g) x v

def selY (J A : Finset (Ideal O)) (D E : ℕ) (j : Fin 6)
    (G : WedgeGrid m k N γ R) (g : ℤ × ℤ) (x : O × CubeDraw l r) (v : G.V) :=
  selPlaceY J A D E selBase (q.selTarget j G g) x v

lemma selMask_nonneg (n d : ℕ) (J : Finset (Ideal O)) (j : Fin 6) (x : Γ n) :
    0 ≤ q.selMask n d J j x := by
  unfold selMask liftWeights
  exact sum_nonneg fun _ _ => by dsimp only; split_ifs <;> norm_num

theorem selMask_val (hn : h + 4*d < n) (J : Finset (Ideal O)) (j : Fin 6)
    {t : O} (ht : t ∈ slideCell h (d+d) q.n) :
    q.selMask n d J j (gridMap n t) =
      if ∀ P ∈ J,t+shiftedPosition z q.b₀ j ∉ P then 1 else 0 := by
  unfold selMask liftWeights
  rw [sum_eq_single_of_mem t ht]
  · simp
  intro x hx hne
  exact ite_eq_right fun he =>
    hne (slideCell_inj q.n (by omega : h+2*(d+d)<n) hx ht he)

theorem selLarge_val (hn : h + 4*d < n) (A : Finset (Ideal O)) (j : Fin 6)
    {t : O} (ht : t ∈ slideCell h (d+d) q.n) :
    q.selLarge n d A j (gridMap n t) =
      A.filter (fun P => t+shiftedPosition z q.b₀ j ∈ P) := by
  refine filter_congr fun P _ => ⟨?_,fun he => ⟨t,ht,rfl,he⟩⟩
  rintro ⟨x,hx,he,h⟩
  rw [← slideCell_inj q.n (by omega : _ + 2*(d+d)<n) hx ht he]
  exact h

theorem selPrime_avoids (hc : 0 ≤ c) {P : Ideal O} (hp : Prime P)
    (hP : (P.absNorm:ℝ) < (c*(8*T))^6) (j : Fin 6) {x : O} (hx : x ∈ q.hits j) :
    x + shiftedPosition z q.b₀ j ∉ P := by
  intro hxP
  have hp' := q.hits_prime _ _ hx
  have hh := nrm_lower_of_le_emb (by positivity : 0 ≤ c * (8 * (T:ℝ)))
    (fun w => ((q.hits_balanced _ _ hx).2 w).1)
  rw [deg_eq,cone_degree] at hh
  have hlt := hP.trans_le hh
  have hm : (spanI (x+shiftedPosition z q.b₀ j)).IsMaximal :=
    ((Ideal.span_singleton_prime hp'.ne_zero).mpr hp').isMaximal
    (Ideal.span_singleton_eq_bot.not.mpr hp'.ne_zero)
  have hle : spanI (x+shiftedPosition z q.b₀ j) ≤ P := by
    rw [spanI,Ideal.span_singleton_le_iff_mem]
    exact hxP
  rw [← hm.eq_of_le (Ideal.isPrime_of_prime hp).ne_top hle,absNorm_spanI] at hlt
  exact (lt_irrefl _ hlt)

private lemma cell_in_selWindow {x : O} (hx : x ∈ q.cell) :
    x ∈ slideCell h (d+d) q.n := by
  rw [slideCell_mem]
  intro i
  have := coneCell_mem.mp hx i
  omega

theorem selPrime_one (hn : h + 4*d < n) (hc : 0 ≤ c)
    (hp : ∀ P ∈ A ∪ J, Prime P ∧ (P.absNorm:ℝ) < (c*(8*T))^6)
    (j : Fin 6) (G : WedgeGrid m k N γ R) (g : ℤ × ℤ) {D : V → ℕ}
    (hD : ∀ i, 1 ≤ D i) (x : Γ n) (v : G.V)
    (hx : q.F n j (x + G.axis (gridMap n) z g v) ≠ 0) :
    q.selMask n d J j (x + G.axis (gridMap n) z g v) = 1 ∧
      ∀ i,q.selU n d A j D G g x v i = 1 := by
  obtain ⟨t,ht,he⟩ := exists_ne_zero_of_sum_ne_zero hx
  change (if gridMap n t = _ then q.P j t else 0) ≠ 0 at he
  split at he
  · rename_i heq
    have hh : t ∈ q.hits j := mem_filter.mpr ⟨ht,he⟩
    have ha (P) (hP : P ∈ A ∪ J) := q.selPrime_avoids hc (hp P hP).1 (hp P hP).2 j hh
    have hs := q.cell_in_selWindow (d := d) ht
    refine ⟨?_,fun i => ?_⟩
    · rw [← heq, q.selMask_val hn J j hs]
      exact ite_eq_left fun P hP => ha P (mem_union_right _ hP)
    · rw [selU,← heq,q.selLarge_val hn A j hs]
      refine selWeight_prime (fun P hP => (hp P (mem_union_left _ hP)).1) (hD i) ?_
      exact disjoint_left.mpr fun P hP h => ha P (mem_union_left _ hP) (mem_filter.mp h).2
  · contradiction

theorem selDiff_eq (hn : h + 4*d < n) (hp : ∀ P ∈ A ∪ J, Prime P)
    (j : Fin 6) (G : WedgeGrid m k N γ R) (g : ℤ × ℤ) (D : V → ℕ) (i i' : V)
    (haxis : ∀ v : G.V, ht (z * (unitScale m g : O) * (v:O)) ≤ d)
    {x : O × CubeDraw l r} (hx : selPoint x ∈ slideCell h d q.n) :
    G.diffWeight (gridMap n) z g (q.selMask n d J j) (q.selU n d A j D G g)
      (fun i i' => selCov A (D i) (D i')) i i' (selCenter n x) =
      q.selX J A (D i) (D i') j G g x := by
  funext v
  let w := z * (unitScale m g : O) * (v:O)
  let t := selPoint x + w
  have h₁ : ht (-w) ≤ d := by rw [ht_neg]; exact haxis v
  have h₂ : t ∈ slideCell h (d+d) q.n := by
    simpa only [sub_neg_eq_add] using slideCell_sub hx h₁
  have h₃ : selCenter n x + G.axis (gridMap n) z g v = gridMap n t :=
    (map_add (gridMap n) (selPoint x) w).symm
  have he (P) (hP : P ∈ A ∪ J) :
      selBase x P = q.selTarget j G g v P ↔ t+shiftedPosition z q.b₀ j ∈ P := by
    unfold selBase selTarget
    rw [← add_eq_zero_iff_eq_neg,← map_add,← add_assoc,selRes_zero (hp P hP)]
  have h₄ : largeHits A selBase (q.selTarget j G g) x v =
      A.filter (fun P => t+shiftedPosition z q.b₀ j ∈ P) :=
    filter_congr fun P hP => he P (mem_union_left _ hP)
  have h₅ : unitAvoids J selBase (q.selTarget j G g) x v =
      if ∀ P ∈ J,t+shiftedPosition z q.b₀ j ∉ P then 1 else 0 := by
    split
    · rename_i ha
      refine prod_eq_one fun P hP => ?_
      simp [he P (mem_union_right _ hP),ha P hP]
    · rename_i ha
      push Not at ha
      obtain ⟨P,hP,h⟩ := ha
      exact prod_eq_zero hP (by simp [he P (mem_union_right _ hP),h])
  simp only [WedgeGrid.diffWeight,selU,h₃,q.selMask_val hn J j h₂,
    q.selLarge_val hn A j h₂,selX,selPlaceX,selCentered,h₄,h₅]

end Lift

section Walk
open WedgeWalk
variable {k N n u M D E : ℕ} [NeZero k] {γ R L : ℝ} {A J : Finset (Ideal O)}

lemma selTarget_injective (j : Fin 6) (G : WedgeGrid m k N γ R) (g : ℤ × ℤ)
    (hz : z ≠ 0) {P : Ideal O} (hp : Prime P)
    (hq : (nrm z:ℝ) * (k:ℝ)^(6*(1+γ)*N:ℝ) < (Ideal.absNorm P:ℝ)) :
    Function.Injective (fun v => q.selTarget j G g v P) := by
  intro v w he
  by_contra h
  have hne : (v:O) ≠ (w:O) := fun he => h (Subtype.ext he)
  let a := z * (unitScale m g : O)
  have ha : a ≠ 0 := mul_ne_zero hz (unitScale m g).ne_zero
  have h₁ : a * ((v:O) - (w:O)) ∈ P := by
    rw [mul_sub,← selRes_eq hp]
    unfold selTarget at he
    rw [neg_inj,map_add,map_add] at he
    exact add_right_cancel he
  have hd : P ∣ spanI (a * ((v:O) - (w:O))) := by
    rw [Ideal.dvd_iff_le,spanI,Ideal.span_singleton_le_iff_mem]
    exact h₁
  have h₂ := absNorm_le_of_dvd
    (spanI_eq_zero.not.mpr (mul_ne_zero ha (sub_ne_zero.mpr hne))) hd
  have hu : nrm (unitScale m g : O) = 1 := by
    apply Nat.eq_one_of_dvd_one
    exact ⟨nrm (↑(unitScale m g)⁻¹ : O),by rw [← nrm_mul,Units.mul_inv]; simp [nrm]⟩
  have hh := (G.radius _ ⟨_,_,G.support _ v.property,G.support _ w.property,rfl⟩).2
  unfold a at h₂
  rw [absNorm_spanI,nrm_mul,nrm_mul,hu,mul_one] at h₂
  apply (not_lt_of_ge (Nat.cast_le (α := ℝ) |>.mpr h₂))
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left hh.le (Nat.cast_nonneg _)).trans_lt hq

lemma selY_bound (hs : SelScale L) (hp : ∀ P ∈ A, Prime P)
    (hA : ∀ P ∈ A, (Ideal.absNorm P:ℝ) ≤ Real.exp L) (hD : 1 ≤ D) (hE : 1 ≤ E)
    (J : Finset (Ideal O)) (j : Fin 6) (G : WedgeGrid m k N γ R) (g : ℤ × ℤ)
    (x : O × CubeDraw l r) (v : G.V) :
    |q.selY J A D E j G g x v| ≤ L^67 :=
  hs.placeY hp hA hD hE x v

theorem selModels (hs : SelScale L)
    (hp : ∀ P ∈ A ∪ J, Prime P ∧ (Ideal.absNorm P:ℝ) ≤ Real.exp L)
    (hdis : Disjoint (A ∪ J) q.selFixed)
    (hA : ∀ P ∈ A, M < Ideal.absNorm P)
    (hJ : ∀ P ∈ J, Ideal.absNorm P ≤ M)
    (hd : 0 < d) (hl : 0 < l) (hb : geoConst K * H ≤ B)
    (hη : (24*B / (l:ℝ))^r * (H:ℝ)^6 ≤ η)
    (hD : 1 ≤ D) (hE : 1 ≤ E) (hM : 0 < M)
    (hq : ((D*E)^2)^n * M^u * splitB q.D * q.lattice.index < H^6)
    (j : Fin 6) (G : WedgeGrid m k N γ R) (g : ℤ × ℤ) (hz : z ≠ 0)
    (hsep : (nrm z:ℝ) * (k:ℝ)^(6*(1+γ)*N:ℝ) ≤ (M:ℝ))
    (b : Bool) (f : Slot n → G.V) :
    models b (q.selSamples d l r) (q.selPay d) (q.selX J A D E j G g)
      (q.selY J A D E j G g) f ≤
      L^selWalkPower n * (selWalkGap L n u η (1/M) + if regular b f then 1 else 0) := by
  have h₁ (P) (hP : P ∈ A) := hp P (mem_union_left _ hP)
  have h₂ (P) (hP : P ∈ J) := hp P (mem_union_right _ hP)
  have hd' : Disjoint A J :=
    disjoint_left.mpr fun P ha hj => (not_lt_of_ge (hJ P hj)) (hA P ha)
  have he : 0 ≤ η := le_trans (by positivity) hη
  have hy (P) (hP : P ∈ A) := q.selTarget_injective j G g hz (h₁ P hP).1
    (hsep.trans_lt (Nat.cast_lt.mpr (hA P hP)))
  refine selWalk_models hs (fun P h => (h₁ P h).1) (fun P h => (h₁ P h).2)
    (fun P h => (h₂ P h).1) (fun P h => (h₂ P h).2) hd' hD hE
    (fun P h => selField_card (hp P h).1) hy (fun x _ => q.selPay_nonneg d x) he
    (fun P h => one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (hA P h).le))
    (by positivity) ?_ b f
  intro a ha hA' e he' hcard
  have hs' : a ∪ e ⊆ A ∪ J := union_subset_union ha he'
  apply q.selCRT (fun P h => (hp P (hs' h)).1) (hdis.mono_left hs') hd hl hb _ hη
  rw [prod_union (Disjoint.mono ha he' hd')]
  have hbound : (∏ P ∈ e,Ideal.absNorm P) ≤ M^u := by
    apply le_trans _ (Nat.pow_le_pow_right hM hcard)
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun P hP => hJ _ (he' hP))
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hA' hbound))).trans_lt hq

end Walk
end ConeSelection

theorem selCov_gram {V : Type*} [Fintype V] {A : Finset (Ideal O)}
    (hp : ∀ P ∈ A,Prime P) (D : V → ℕ) :
    WedgeGrid.RealGram (fun i j => selCov A (D i) (D j)) :=
  selCov_positive hp D

theorem selCov_symm (A : Finset (Ideal O)) (D E : ℕ) : selCov A D E = selCov A E D := by
  unfold selCov
  exact congrArg (selMean A) (funext fun B => mul_comm _ _)

open Filter in
theorem selCov_diag_rescale {c₀ : ℝ} (hc : 0 < c₀) (hc' : c₀ < dedekindZeta_residue K) :
    ∀ᶠ D : ℕ in atTop, ∀ A S : Finset (Ideal O), (∀ P ∈ A,Prime P) → (∀ P ∈ S,Prime P) →
      Disjoint S A → (∀ P : Ideal O,Prime P → Ideal.absNorm P ≤ D → P ∈ S ∨ P ∈ A) →
      ∀ a L : ℝ, 0 ≤ a → 0 < L →
      dedekindZeta_residue K * (a * L) ≤ 4.84 * (c₀ * Real.log D) →
      a^2 * selCov A D D ≤ (4.84 / (dedekindZeta_residue K * L * primeDensity S)) * a := by
  filter_upwards [selCov_bound hc hc',eventually_ge_atTop 1] with D hb hD
  intro A S hp hs hd hfull a L ha hL h
  have hv : 0 ≤ selCov A D D := by
    rw [selCov_self hp hD]
    exact div_nonneg zero_le_one (zero_le_one.trans (selG_ge_one hp hD))
  have h₁ := primeDensity_pos hs
  have h₂ := dedekindZeta_residue_pos K
  have h₃ := hb A S hp hs hd hfull
  have h₄ := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ primeDensity S * selCov A D D)
  rw [sq,mul_assoc]
  apply le_trans _ (mul_comm _ _).le
  apply mul_le_mul_of_nonneg_left _ ha
  rw [le_div_iff₀ (by positivity)]
  linarith [h₃,h₄]

def selPrimes (N : ℕ) := (idealBall K N).filter Prime

def selUpper (M R : ℕ) := selPrimes R \ selPrimes M

lemma selPrimes_mem {N : ℕ} {P : Ideal O} :
    P ∈ selPrimes N ↔ Prime P ∧ Ideal.absNorm P ≤ N := by
  rw [selPrimes,mem_filter,mem_idealBall]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.ne_zero,h.2⟩,h.1⟩⟩

lemma selUpper_mem {M R : ℕ} {P : Ideal O} :
    P ∈ selUpper M R ↔ Prime P ∧ M < Ideal.absNorm P ∧ Ideal.absNorm P ≤ R := by
  rw [selUpper,mem_sdiff,selPrimes_mem,selPrimes_mem]
  exact ⟨fun h => ⟨h.1.1,lt_of_not_ge fun h' => h.2 ⟨h.1.1,h'⟩,h.1.2⟩,
    fun h => ⟨⟨h.1,h.2.2⟩,fun h' => not_lt_of_ge h'.2 h.2.1⟩⟩

lemma selUpper_prime (M R : ℕ) (P : Ideal O) (hP : P ∈ selUpper M R) : Prime P :=
  (selUpper_mem.mp hP).1

lemma selPrimes_prime (M : ℕ) (P : Ideal O) (hP : P ∈ selPrimes M) : Prime P :=
  (selPrimes_mem.mp hP).1

lemma selUpper_cover {D R : ℕ} (M : ℕ) (hD : D ≤ R) (P : Ideal O) (hp : Prime P)
    (hP : Ideal.absNorm P ≤ D) : P ∈ selPrimes M ∨ P ∈ selUpper M R := by
  rcases le_or_gt (Ideal.absNorm P) M with h|h
  · exact Or.inl (selPrimes_mem.mpr ⟨hp,h⟩)
  · exact Or.inr (selUpper_mem.mpr ⟨hp,h,hP.trans hD⟩)

lemma selUpper_disjoint (M R : ℕ) : Disjoint (selPrimes M) (selUpper M R) :=
  disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h

namespace ConeSelection
variable {m T h M R : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)

def selSmall (M : ℕ) := selPrimes M \ q.selFixed

lemma selFixed_subset (hW : (frozenLevel m).absNorm ≤ M) (hS : ∀ p ∈ S,p ≤ M) :
    q.selFixed ⊆ selPrimes M := by
  intro P hP
  refine selPrimes_mem.mpr ⟨q.selFixed_prime _ hP,?_⟩
  rcases mem_union.mp hP with hp|hp
  · have hdiv : Ideal.absNorm P ∣ (frozenLevel m).absNorm := by
      rw [frozenLevel_norm]
      exact dvd_prod_of_mem _ hp
    exact (Nat.le_of_dvd (absNorm_pos (frozenLevel_ne m)) hdiv).trans hW
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    rw [pairIdeal_absNorm _ (fun p : q.D => q.D_prime _ p.property)]
    exact hS _ (q.hD i.1.property)

lemma selSmall_density (hW : (frozenLevel m).absNorm ≤ M) (hS : ∀ p ∈ S,p ≤ M) :
    primeDensity (q.selSmall M) * (primeDensity (frozenFactors m) * splitEta q.D) =
      primeDensity (selPrimes M) :=
  primeDensity_actual q.φ (fun p => q.D_prime _ p.property)
    (fun p => (q.hS _ (q.hD p.property)).2.1) (fun p => (q.hS _ (q.hD p.property)).2.2.2.1)
    (q.selFixed_subset hW hS)

lemma selSmall_mem {P : Ideal O} (hP : P ∈ q.selSmall M) :
    Prime P ∧ Ideal.absNorm P ≤ M := selPrimes_mem.mp (mem_sdiff.mp hP).1

lemma sel_sets (hW : (frozenLevel m).absNorm ≤ M) (hS : ∀ p ∈ S,p ≤ M) (hMR : M ≤ R) :
    (∀ P ∈ selUpper M R ∪ q.selSmall M, Prime P ∧ Ideal.absNorm P ≤ R) ∧
    Disjoint (selUpper M R ∪ q.selSmall M) q.selFixed ∧
    (∀ P ∈ selUpper M R,M < Ideal.absNorm P) ∧
    (∀ P ∈ q.selSmall M,Ideal.absNorm P ≤ M) := by
  refine ⟨?_,?_,fun P h => (selUpper_mem.mp h).2.1,
    fun P h => (q.selSmall_mem h).2⟩
  · intro P hP
    rcases mem_union.mp hP with h|h
    · exact ⟨(selUpper_mem.mp h).1,(selUpper_mem.mp h).2.2⟩
    · exact ⟨(q.selSmall_mem h).1,(q.selSmall_mem h).2.trans hMR⟩
  · exact disjoint_union_left.mpr ⟨(selUpper_disjoint M R).symm.mono_right (q.selFixed_subset hW hS),
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'⟩

end ConeSelection

section GoodSmall

open Filter

def goodSelPrime (Y : ℕ) (P : Ideal O) : Prop :=
  (Ideal.absNorm P).Prime ∧ ¬ slowCycles Y P

lemma goodSelPrime_long {Y : ℕ} {P : Ideal O} (hp : goodSelPrime Y P)
    (hn : P ∉ frozenFactors (freezeStep Y)) :
    Real.exp (Real.sqrt (Real.log (Ideal.absNorm P))) <
      (unitCycle P (freezeStep Y) (1,0):ℝ) ∨
    Real.exp (Real.sqrt (Real.log (Ideal.absNorm P))) <
      (unitCycle P (freezeStep Y) (0,1):ℝ) := by
  by_contra! h
  exact hp.2 ⟨hn,h.1,h.2⟩

lemma primeDensity_union_bound {A : Finset (Ideal O)} (hp : ∀ P ∈ A,Prime P) :
    1 - (∑ P ∈ A,1/(Ideal.absNorm P:ℝ)) ≤ primeDensity A := by
  induction A using Finset.induction_on with
  | empty => simp [primeDensity]
  | @insert P A hP ih =>
    have h₂ : (2:ℝ) ≤ Ideal.absNorm P :=
      by exact_mod_cast two_le_absNorm_of_prime (hp P (mem_insert_self _ _))
    have h₁ : 0 ≤ 1-1/(Ideal.absNorm P:ℝ) :=
      sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
    rw [sum_insert hP,primeDensity,prod_insert hP]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih (fun _ h => hp _ (mem_insert_of_mem h))) h₁)
    nlinarith only [mul_nonneg (by positivity : 0 ≤ 1/(Ideal.absNorm P:ℝ))
      (sum_nonneg (s := A) (fun p _ => by positivity : ∀ p ∈ A, 0 ≤ 1/(Ideal.absNorm p:ℝ)))]

theorem goodSelPrime_discard {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℕ in atTop, ∀ A : Finset (Ideal O), (∀ P ∈ A,Prime P) →
      Disjoint A (frozenFactors (freezeStep Y)) →
      (∑ P ∈ A.filter (fun P => ¬goodSelPrime Y P), 1/(Ideal.absNorm P:ℝ)) ≤ η := by
  filter_upwards [higher_degree_tail (half_pos hη),slowCycles_uniform (half_pos hη)]
    with Y hg hs
  intro A hp hd
  let U := A.filter (fun P => ¬goodSelPrime Y P)
  let f (P : Ideal O) := (Ideal.absNorm P).Prime
  rw [← sum_filter_add_sum_filter_not U f,← add_halves η]
  apply add_le_add
  · apply hs
    intro P h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact ⟨h',not_not.mp (fun hc => (mem_filter.mp h).2 ⟨h',hc⟩)⟩
  · apply hg
    intro P h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    have hP := (mem_filter.mp h).1
    exact ⟨hp P hP,h',lt_of_not_ge fun h₁ => disjoint_left.mp hd hP
      (frozenFactor_of_norm (hp P hP) h₁)⟩

theorem goodSelPrime_density :
    ∀ᶠ Y : ℕ in atTop, ∀ A : Finset (Ideal O), (∀ P ∈ A,Prime P) →
      Disjoint A (frozenFactors (freezeStep Y)) →
      primeDensity (A.filter (goodSelPrime Y)) ≤ 1.001 * primeDensity A := by
  filter_upwards [goodSelPrime_discard (by norm_num : (0:ℝ)<1/2000)] with Y h
  intro A hp hd
  let U := A.filter (goodSelPrime Y)
  let W := A.filter fun P => ¬goodSelPrime Y P
  have h₁ : 0.9995 ≤ primeDensity W := by
    apply le_trans _ (primeDensity_union_bound (fun P h => hp P (mem_filter.mp h).1))
    linarith [h A hp hd]
  have h₂ : primeDensity A = primeDensity U * primeDensity W :=
    (prod_filter_mul_prod_filter_not A (goodSelPrime Y) _).symm
  rw [h₂, mul_left_comm]
  exact le_mul_of_one_le_right (primeDensity_pos fun P h => hp P (mem_filter.mp h).1).le
    (by linarith)

namespace ConeSelection

variable {m Y T h M : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}

def selGood (q : ConeSelection (freezeStep Y) z ε δ c C T h S) (M : ℕ) :=
  (q.selSmall M).filter (goodSelPrime Y)

lemma selGood_properties (q : ConeSelection (freezeStep Y) z ε δ c C T h S) {P : Ideal O}
    (hp : P ∈ q.selGood M) :
    Prime P ∧ Y < Ideal.absNorm P ∧ Ideal.absNorm P ≤ M ∧
    P ∉ frozenFactors (freezeStep Y) ∧ goodSelPrime Y P := by
  obtain ⟨h,h'⟩ := mem_filter.mp hp
  have h₁ := q.selSmall_mem h
  have h₂ : P ∉ frozenFactors (freezeStep Y) :=
    fun hP => (mem_sdiff.mp h).2 (mem_union_left _ hP)
  exact ⟨h₁.1, lt_of_not_ge fun hP => h₂ (frozenFactor_of_norm h₁.1 hP),h₁.2,h₂,h'⟩

theorem selGood_density :
    ∀ᶠ Y : ℕ in atTop, ∀ {z : O} {ε δ c C : ℝ} {T h : ℕ} {S : Finset ℕ}
      (q : ConeSelection (freezeStep Y) z ε δ c C T h S) (M : ℕ),
      primeDensity (q.selGood M) ≤ 1.001 * primeDensity (q.selSmall M) := by
  filter_upwards [goodSelPrime_density] with Y hy
  intro z ε δ c C T h S q M
  exact hy _ (fun P hP => (q.selSmall_mem hP).1) (disjoint_left.mpr fun P hP hf =>
    (mem_sdiff.mp hP).2 (mem_union_left _ hf))

theorem selSmall_normalization (q : ConeSelection m z ε δ c C T h S)
    (hW : (frozenLevel m).absNorm ≤ M) (hS : ∀ p ∈ S,p ≤ M) :
    primeDensity (q.selSmall M) / (dedekindZeta_residue K * Real.log (shellX T : ℝ) *
      primeDensity (selPrimes M)) = q.density := by
  let κ := dedekindZeta_residue K
  let ρ := primeDensity (frozenFactors m)
  let η := splitEta q.D
  let d := primeDensity (q.selSmall M)
  have hκ : 0 < κ := dedekindZeta_residue_pos K
  have hρ : 0 < ρ := primeDensity_pos fun _ h => frozenFactor_prime h
  have hη : 0 < η := splitEta_pos q.D_prime
  have hd : 0 < d := primeDensity_pos fun _ h => (q.selSmall_mem h).1
  have he : frozenDensityFactor m = ρ⁻¹ / κ :=
    (eq_div_iff hκ.ne').mpr ((mul_comm _ _).trans (primeDensity_frozen _))
  rw [q.density_eq,he,← q.selSmall_density hW hS]
  change d / (κ * Real.log (shellX T : ℝ) * (d * (ρ*η))) =
    ρ⁻¹ / κ / (η * Real.log (shellX T : ℝ))
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv,mul_inv,mul_inv,mul_inv,mul_inv]
  field_simp

theorem selSmall_main (q : ConeSelection m z ε δ c C T h S)
    (hW : (frozenLevel m).absNorm ≤ M) (hS : ∀ p ∈ S,p ≤ M)
    {Z : ℝ} (hZ : Z ≤ 1.005 * primeDensity (q.selSmall M)) :
    Z * (4.84 / (dedekindZeta_residue K * Real.log (shellX T : ℝ) *
      primeDensity (selPrimes M))) ≤ 4.87 * q.density := by
  have h₁ := dedekindZeta_residue_pos K
  have h₂ := primeDensity_pos (selPrimes_prime M)
  have h₃ := Real.log_natCast_nonneg (shellX T)
  have h₄ := primeDensity_pos (A := q.selSmall M) (fun _ hP => (q.selSmall_mem hP).1)
  rw [← q.selSmall_normalization hW hS]
  apply (mul_le_mul_of_nonneg_right hZ (by positivity : 0 ≤ 4.84 /
      (dedekindZeta_residue K * Real.log (shellX T : ℝ) * primeDensity (selPrimes M)))).trans
  rw [← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem selGood_main :
    ∀ᶠ Y : ℕ in atTop, ∀ {z : O} {ε δ c C : ℝ} {T h : ℕ} {S : Finset ℕ}
      (q : ConeSelection (freezeStep Y) z ε δ c C T h S) {M : ℕ},
      (frozenLevel (freezeStep Y)).absNorm ≤ M → (∀ p ∈ S,p ≤ M) →
      1.001 * primeDensity (q.selGood M) *
        (4.84 / (dedekindZeta_residue K * Real.log (shellX T : ℝ) *
          primeDensity (selPrimes M))) ≤ 4.87*q.density := by
  filter_upwards [selGood_density] with Y hy
  intro z ε δ c C T h S q M hW hS
  have h₁ := primeDensity_pos (A := q.selSmall M) (fun _ hP => (q.selSmall_mem hP).1)
  exact q.selSmall_main hW hS (by linarith [hy q M])

end ConeSelection
end GoodSmall
end
end Seven
end

-- WedgeSamples
section
open Finset NumberField CMGold Filter
open scoped Classical BigOperators
namespace Seven
noncomputable section
namespace ConeSelection
open WedgeGrid

variable {m T h n d l r : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)

lemma selPrice_pos (hd : 0 < d) : 0 < q.selPrice d l r :=
  div_pos (slidePrice_pos _ _ _ _ hd) (Nat.cast_pos.mpr (Nat.cast_pos.mpr q.selIndex_pos))

variable {α : Type*} (f : Γ n → α) (g : O × CubeDraw l r → α)
    (heq : ∀ b ∈ q.selSamples d l r, b.1 + cubeSum b.2 ∈ slideCell h d q.n →
      b.1 + cubeSum b.2 ∈ q.lattice → f (selCenter n b) = g b)

include heq

lemma selCenters_le (hn : h + 2*d < n) (u : CubeDraw l r)
    (F : α → ℝ) (hf : ∀ x, 0 ≤ F x) :
    (∑ x ∈ q.selCenters d n, F (f x)) * q.lattice.index ≤
    ∑ x ∈ q.slideCenters d l r, (if x + cubeSum u ∈ q.lattice then
      (q.lattice.index:ℝ) else 0) * F (g (x,u)) := by
  let R := (slideCell h d q.n).filter (· ∈ q.lattice)
  let U := (q.slideCenters d l r).filter fun x => x + cubeSum u ∈ R
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show U ⊆ q.slideCenters d l r from
    filter_subset _ _) (fun x _ _ => mul_nonneg (by split <;> positivity) (hf _)))
  apply le_of_eq
  symm
  refine sum_bij (fun x _ => gridMap n (x + cubeSum u)) ?_ ?_ ?_ ?_
  · exact fun x hx => mem_image.mpr ⟨_,(mem_filter.mp hx).2,rfl⟩
  · intro x hx y hy he
    exact add_right_cancel (slideCell_inj q.n hn (mem_filter.mp (mem_filter.mp hx).2).1
      (mem_filter.mp (mem_filter.mp hy).2).1 he)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have h₀ : ht (cubeSum u) ≤ ((r*l:ℕ):ℝ) := by rw [Nat.cast_mul]; exact cubeSum_bound u
    refine ⟨x-cubeSum u,mem_filter.mpr ⟨slideCell_sub (mem_filter.mp hx).1 h₀,?_⟩,?_⟩ <;>
      rw [sub_add_cancel]
    exact hx
  · intro x hx
    have hy := mem_filter.mp (mem_filter.mp hx).2
    have hb : (x,u) ∈ q.selSamples d l r :=
      mem_product.mpr ⟨(mem_filter.mp hx).1,mem_univ _⟩
    rw [ite_eq_left hy.2,← heq (x,u) hb hy.1 hy.2,selCenter,mul_comm]

theorem sel_dom (hn : h + 2*d < n) (hl : 0 < l) (hd : 0 < d) :
    CenterDom (q.selCenters d n) (q.selSamples d l r) (q.selPay d) f g
      (q.selPrice d l r) := by
  intro F hf
  have : Nonempty (CubeSample l) := cubeSample_nonempty hl
  have he : (∑ x ∈ q.selCenters d n, F (f x)) * q.lattice.index ≤
      𝔼 u : CubeDraw l r, ∑ x ∈ q.slideCenters d l r, (if x + cubeSum u ∈ q.lattice then
        (q.lattice.index:ℝ) else 0) * F (g (x,u)) := by
    exact (Fintype.expect_const _).symm.le.trans
      (expect_le_expect (fun u _ => q.selCenters_le f g heq hn u F hf))
  simp only [selSamples,selPay,mul_assoc,cubeWeight_sum,slidePay,← mul_sum,
    ← expect_sum_comm,selPrice]
  rw [← mul_assoc,div_mul_eq_mul_div,mul_inv_cancel₀ (slidePrice_pos _ _ _ _ hd).ne',
    one_div,inv_mul_eq_div,le_div_iff₀ (Nat.cast_pos.mpr (Nat.cast_pos.mpr q.selIndex_pos))]
  exact he

omit heq

theorem sel_outside (j : Fin 6) (x : Γ n) (hx : x ∉ q.selCenters d n)
    {v : O} (hv : ht v ≤ d) (hv' : v ∈ q.lattice) :
    q.F n j (x + gridMap n v) = 0 := by
  unfold F liftWeights
  refine sum_eq_zero fun y hy => ?_
  split
  · rename_i hxy
    rw [P,ite_eq_left hy]
    by_contra! h₀
    have h₁ := q.lattice.sub_mem (latticeWeight_ne_zero.mp h₀).1 hv'
    have hh : y ∈ slideCell h 0 q.n := by simpa [slideCell_mem,coneCell_mem,cell] using hy
    have hh' : y-v ∈ slideCell h d q.n := by simpa using slideCell_sub hh hv
    refine hx (mem_image.mpr ⟨y-v,mem_filter.mpr ⟨hh',h₁⟩,?_⟩)
    rw [map_sub,hxy,add_sub_cancel_right]
  · rfl

theorem sel_wedge_outside {k N : ℕ} [NeZero k] {γ C₀ : ℝ} (G : WedgeGrid m k N γ C₀)
    (g : ℤ × ℤ) (j : Fin 6) (x : Γ n) (hx : x ∉ q.selCenters d n)
    (hv : ∀ v : G.V, ht (z * (unitScale m g : O) * (v:O)) ≤ d) :
    ∀ v, q.F n j (x + G.axis (gridMap n) z g v) = 0 :=
  fun v => q.sel_outside j x hx (hv v) (G.lattice (splitTuple q.φ) z g v v.property)

theorem selPrice_card [Fintype (Γ n)]
    (hj : principalGrid n ≤ spanI (coneLevel (frozenLevel m) q.D))
    (hsize : (h:ℝ) + 2*(d+(r:ℝ)*l) ≤ 11/10 * n) :
    q.selPrice d l r ≤ 2 * Fintype.card (q.Δ n) := by
  rw [selPrice,slidePrice,div_le_iff₀ (Nat.cast_pos.mpr (Nat.cast_pos.mpr q.selIndex_pos)),
    q.lattice_index,← Nat.card_eq_fintype_card]
  have hc : (Nat.card (q.Δ n):ℝ) *
      (((frozenLevel m).absNorm * splitB q.D:ℕ):ℝ) = (n:ℝ)^6 := by
    exact_mod_cast q.Δ_card hj
  rw [mul_assoc,hc]
  push_cast
  refine (pow_le_pow_left₀ (by positivity) hsize 6).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem selPrice_mass [Fintype (Γ n)]
    (hT : 0 < T) (he : 0 < ε) (he' : ε ≤ 1/1000)
    (hj : principalGrid n ≤ spanI (coneLevel (frozenLevel m) q.D))
    (hn : (n:ℝ) ≤ 1001/1000 * h)
    (hsize : (h:ℝ) + 2*(d+(r:ℝ)*l) ≤ 11/10 * n) {t : ℝ} (ht : 0 < t) (hp : 1 ≤ q.density*t^101) :
    q.selPrice d l r ≤ totalMass (q.F n) * t^101 := by
  have hc := q.selPrice_card hj hsize
  have hm := mul_le_mul_of_nonneg_right (q.F_mass_lower hT he he' hj hn)
    (by positivity : 0 ≤ t^101)
  have hu := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) (Fintype.card (q.Δ n)))
  linarith only [hc,hm,hu,Nat.cast_nonneg (α := ℝ) (Fintype.card (q.Δ n))]

omit q in
theorem density_floor (m : ℕ) {z : O} (hz : z ≠ 0) :
    ∀ᶠ t : ℝ in atTop, ∀ {h : ℕ} {ε δ c C : ℝ}
        (q : ConeSelection m z ε δ c C (scaleT t) h (shellSplit m z (scaleT t))),
      1 ≤ q.density*t^101 := by
  obtain ⟨a,b,ha,hb,hs⟩ := scaleT_density m hz
  filter_upwards [hs,eventually_ge_atTop (1/a),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with t hh ht hl h ε δ c C q
  have ht' : 1 ≤ a*t := by rw [mul_comm]; exact (div_le_iff₀ ha).mp ht
  have hl' : 1 ≤ Real.sqrt (Real.log t) := by simpa using Real.sqrt_le_sqrt hl
  have h₀ := (div_pos zero_lt_one ha).le.trans ht
  have h₁ := (mul_le_mul_of_nonneg_left hl' ha.le).trans (hh q).1
  rw [mul_one] at h₁
  rw [show 101 = 100 + 1 by decide,pow_succ,← mul_assoc]
  exact ht'.trans (mul_le_mul_of_nonneg_right h₁ h₀)

end ConeSelection
end
end Seven
end

-- WedgeRates
section
open Filter Real Finset NumberField CMGold
open scoped Classical BigOperators
namespace Seven
noncomputable section
namespace WedgeGrid
open WedgeWalk ConeSelection

variable {m k N A D : ℕ} {t γ C θ : ℝ}

def selLog (t : ℝ) := log (shellX (scaleT t):ℝ)
def selDiv (a t : ℝ) := ⌊exp (a * selLog t * (100/482))⌋₊
def inner (t : ℝ) := ⌊exp (0.01 * t^100)⌋₊
def smooth (t : ℝ) := ⌊exp (0.999 * t^100)⌋₊
def baseBox (t : ℝ) := ⌊exp (0.998 * t^100)⌋₊
def geoBox (t : ℝ) := ⌊exp (0.9985 * t^100)⌋₊
def draws := 20000

theorem selLog_bounds :
    ∀ᶠ t : ℝ in atTop, 6 * t^100 ≤ selLog t ∧ selLog t ≤ 6.0001 * t^100 ∧
      selLog t ≤ t^101 := by
  filter_upwards [scaleT_log,eventually_ge_atTop (7:ℝ),
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually
      (eventually_ge_atTop (60000 * log 8))] with t h ht hL
  obtain ⟨hp,_,hu⟩ := h
  have h₁ : (0:ℝ) < scaleT t := by exact_mod_cast hp
  have h₂ : exp (t^100) ≤ 8 * (scaleT t:ℝ) := by
    have h₃ : (1:ℝ) ≤ scaleT t := by exact_mod_cast hp
    have h₄ : exp (t^100) < (scaleT t:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have h₅ := log_le_log (exp_pos _) h₂
  rw [log_exp,log_mul (by norm_num) h₁.ne'] at h₅
  have h₆ : selLog t = 6 * (log 8 + log (scaleT t:ℝ)) := by
    simp only [selLog,shellX,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,log_pow,
      log_mul (by norm_num : (8:ℝ) ≠ 0) h₁.ne']
  rw [show 101 = 100 + 1 by decide, pow_succ t 100]
  exact ⟨by linarith, by linarith, by
    linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ t^100 by positivity)]⟩

theorem selLog_atTop : Tendsto selLog atTop atTop := by
  refine tendsto_atTop_mono' atTop (selLog_bounds.mono fun _ h => h.1) ?_
  exact (tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop (by norm_num)

theorem selDiv_bounds {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t : ℝ in atTop, 1 ≤ selDiv a t ∧
      a * selLog t * (100/483) ≤ log (selDiv a t:ℝ) ∧
      (selDiv a t:ℝ) ≤ exp (a * selLog t * (100/482)) := by
  filter_upwards [(selLog_atTop.const_mul_atTop ha).eventually (eventually_ge_atTop 10000)]
    with t ht
  change 10000 ≤ a * selLog t at ht
  have hl : exp (a * selLog t * (100/483)) ≤ (selDiv a t:ℝ) :=
    slide_floor (by linarith!) (by linarith!)
  have hu := (one_le_exp (by linarith! : 0 ≤ a * selLog t * (100/483))).trans hl
  refine ⟨by exact_mod_cast hu,?_,Nat.floor_le (exp_pos _).le⟩
  exact (le_log_iff_exp_le (by linarith)).mpr hl

theorem gate_div_bounds (D : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ t : ℝ in atTop, ∀ i, 1 ≤ selDiv (gateLevel D i) t ∧
      κ * (gateLevel D i * selLog t) ≤ 4.84 * ((0.999*κ)* log (selDiv (gateLevel D i) t:ℝ)) := by
  refine eventually_all.mpr fun i => ?_
  filter_upwards [selDiv_bounds (gateLevel_pos i),
    selLog_atTop.eventually (eventually_ge_atTop 0)] with t h ht
  refine ⟨h.1,?_⟩
  linarith only [mul_le_mul_of_nonneg_left h.2.1 hκ.le,
    mul_nonneg hκ.le (mul_nonneg (gateLevel_pos i).le ht)]

theorem smooth_crt (t : ℝ) (h : 100000 ≤ t^100)
    (hK : geoConst K ≤ exp (0.0001*t^100)) :
    0 < inner t ∧ 0 < smooth t ∧ geoConst K * (baseBox t:ℝ) ≤ geoBox t ∧
      (24*(geoBox t:ℝ)/(smooth t:ℝ))^draws * (baseBox t:ℝ)^6 ≤ exp (-t^100) := by
  have hi : exp 0 ≤ (inner t:ℝ) := slide_floor (by linarith)
  have hl : exp (0.99895*t^100) ≤ (smooth t:ℝ) := slide_floor (by linarith) (by linarith)
  have hB : (geoBox t:ℝ) ≤ exp (0.9985*t^100) := Nat.floor_le (exp_pos _).le
  have hH : (baseBox t:ℝ) ≤ exp (0.998*t^100) := Nat.floor_le (exp_pos _).le
  have hl' := (exp_pos _).trans_le hl
  refine ⟨Nat.cast_pos.mp ((exp_pos _).trans_le hi),Nat.cast_pos.mp hl',?_,?_⟩
  · refine (mul_le_mul hK hH (by positivity) (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact slide_floor (by linarith) (by linarith)
  have h₂ : 24*(geoBox t:ℝ)/(smooth t:ℝ) ≤ exp (-0.0004*t^100) := by
    rw [div_le_iff₀ hl']
    have h₂₄ : 24 ≤ exp (0.00005*t^100) := by
      have hh : 2^5 ≤ exp 5 := by
        rw [show (5:ℝ) = (5:ℕ)*1 by norm_num,exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
      exact (le_trans (by norm_num : (24:ℝ) ≤ 2^5) hh).trans (exp_le_exp.mpr (by linarith))
    refine (mul_le_mul h₂₄ hB (by positivity) (exp_pos _).le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (exp_pos _).le)
    rw [← exp_add,← exp_add]
    exact exp_le_exp.mpr (by linarith)
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₂ draws)
    (pow_le_pow_left₀ (by positivity) hH 6) (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp,draws]
  push_cast
  linarith

private lemma order_numeric : ((24:ℝ)/5*6.0001*(100/482) + 0.002) < 6*0.9979 := by norm_num

set_option maxRecDepth 4096 in
/-- The dimension test is paid on the actual product of moduli.
The conditional cost includes both halves of the split level. -/
theorem order_crt {a b R : ℝ} {j : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hdim : 2*(j:ℝ)*(a+b) ≤ 24/5)
    (hL : selLog t ≤ 6.0001*t^100) (ht : 100000 ≤ t^100)
    (hR₀ : 0 ≤ R) (hR : R ≤ exp (0.002*t^100)) :
    (((selDiv a t:ℝ)*selDiv b t)^2)^j * R < (baseBox t:ℝ)^6 := by
  have he (x : ℝ) : (selDiv x t:ℝ) ≤ exp (x * selLog t * (100/482)) :=
    Nat.floor_le (exp_pos _).le
  have hf : exp (0.9979*t^100) ≤ (baseBox t:ℝ) := slide_floor (by linarith) (by linarith)
  refine lt_of_le_of_lt (mul_le_mul
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity)
        (mul_le_mul (he a) (he b) (by positivity) (by positivity)) 2) j)
      hR hR₀ (by positivity)) ?_
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (exp_pos _).le hf 6)
  rw [← exp_add,← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_nat_mul,exp_lt_exp]
  push_cast
  have hh : 2*(j:ℝ)*(a+b)*selLog t ≤ (24/5)*(6.0001*t^100) :=
    (mul_le_mul_of_nonneg_left hL (by positivity)).trans
      (mul_le_mul_of_nonneg_right hdim (by positivity))
  calc
    _ = 2*(j:ℝ)*(a+b)*selLog t*(100/482) + 0.002*t^100 := by ring
    _ ≤ 24/5*(6.0001*t^100)*(100/482) + 0.002*t^100 := add_le_add_left (mul_le_mul_of_nonneg_right hh (by norm_num)) _
    _ < _ := by
      rw [show (24:ℝ)/5*(6.0001*t^100)*(100/482) + 0.002*t^100 =
        (24/5*6.0001*(100/482) + 0.002)*t^100 by ring,← mul_assoc (6:ℝ) 0.9979]
      exact mul_lt_mul_of_pos_right order_numeric (lt_of_lt_of_le (by norm_num) ht)

theorem small_power (A : ℕ) :
    ∀ᶠ t : ℝ in atTop, (t^A)^⌊t⌋₊ ≤ exp (0.001*t^100) ∧
      t^A ≤ exp (0.001*t^100) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1000*(A:ℝ))]
    with t ht ha
  have ht₁ : 0 < t := by linarith
  have h₂ : t^3 ≤ t^100 := pow_le_pow_right₀ ht (by decide)
  have h₃ : (A:ℝ)*t^2 ≤ 0.001*t^100 := by
    linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg t)]
  have hl := (log_le_sub_one_of_pos ht₁).trans (by linarith : t-1 ≤ t)
  have hh : (t^A)^⌊t⌋₊ ≤ exp (0.001*t^100) := by
    rw [← log_le_iff_le_exp (by positivity),log_pow,log_pow]
    refine (mul_le_mul (Nat.floor_le ht₁.le)
      (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) A))
      (mul_nonneg (by positivity) (log_nonneg ht)) ht₁.le).trans ?_
    linarith
  exact ⟨hh,(le_self_pow₀ (one_le_pow₀ ht) (Nat.floor_pos.mpr ht).ne').trans hh⟩

lemma fixed_level {h : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C (scaleT t) h S) :
    (splitB q.D:ℝ)*q.lattice.index ≤ shellBudget (scaleT t) := by
  have he : splitB q.D * q.lattice.index = splitCost m q.D := by
    rw [q.lattice_index,splitB,splitCost]
    ring
  rw [← Nat.cast_mul,he]
  exact (Nat.cast_le.mpr (splitCost_mono q.hS q.hD)).trans q.hbudget

theorem actual_crt (A D m : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ {h z ε δ c C S}
      (q : ConeSelection m z ε δ c C (scaleT t) h S) (i j : Fin D) (n : ℕ),
      2*(n:ℝ)*(gateLevel D i + gateLevel D j) ≤ 24/5 →
      (((selDiv (gateLevel D i) t:ℝ)*selDiv (gateLevel D j) t)^2)^n *
        (t^A)^⌊t⌋₊ * splitB q.D * q.lattice.index < (baseBox t:ℝ)^6 := by
  filter_upwards [small_power A,slide_price_budget,selLog_bounds,
    eventually_ge_atTop (0:ℝ),(tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually
      (eventually_ge_atTop (100000:ℝ))] with t h₁ h₂ h₃ h₄ h₅ h z ε δ c C S q i j n hn
  rw [mul_assoc, mul_assoc]
  refine order_crt (gateLevel_pos i).le (gateLevel_pos j).le hn h₃.2.1 h₅
    (by positivity) ?_
  refine (mul_le_mul h₁.1 ((fixed_level q).trans h₂) (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,slideBudget]
  linarith

def power (D A : ℕ) := spare D A + 4*(A+1) + 10
def cutoff (D A : ℕ) (t : ℝ) := ⌊t^power D A⌋₊

theorem cutoff_lb (D A : ℕ) {t : ℝ} (ht : 2 ≤ t) :
    t^(spare D A + 4*(A+1) + 9) ≤ (cutoff D A t:ℝ) := by
  have h₁ : 1 ≤ t := by linarith
  have h₂ : t^power D A < (cutoff D A t:ℝ) + 1 := Nat.lt_floor_add_one _
  rw [power,show 10 = 9 + 1 by decide,← add_assoc, pow_succ t] at h₂
  have h₃ := one_le_pow₀ (n := spare D A + 4*(A+1)+9) h₁
  linarith [mul_le_mul_of_nonneg_left ht (zero_le_one.trans h₃)]

theorem cutoff_atTop (D A : ℕ) : Tendsto (cutoff D A) atTop atTop := by
  exact tendsto_nat_floor_atTop.comp
    (tendsto_pow_atTop (by unfold power; omega : power D A ≠ 0))

theorem crt_bounded (A D m : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ {h z ε δ c C S}
      (q : ConeSelection m z ε δ c C (scaleT t) h S) (i j : Fin D) (n : ℕ),
      2*(n:ℝ)*(gateLevel D i + gateLevel D j) ≤ 24/5 →
      ((selDiv (gateLevel D i) t*selDiv (gateLevel D j) t)^2)^n *
        (cutoff D A t)^⌊t⌋₊ * splitB q.D * q.lattice.index < (baseBox t)^6 := by
  filter_upwards [actual_crt (power D A) D m, eventually_ge_atTop (0:ℝ)]
    with t hc ht h z ε δ c C S q i j n hn
  have hu := hc q i j n hn
  apply Nat.cast_lt (α := ℝ) |>.mp
  push_cast
  refine lt_of_le_of_lt ?_ hu
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)) (by positivity)
  exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _

theorem cutoff_sep (D : ℕ) (z : O) {t : ℝ} (ht : 2 ≤ t) (hz : (nrm z:ℝ) ≤ t)
    [NeZero k] (G : WedgeGrid m k N γ C)
    (hγ : γ ≤ 1) (hn : (G.V.card:ℝ) ≤ t^(A+1)) :
    (nrm z:ℝ) * (k:ℝ)^(6*(1+γ)*N:ℝ) ≤ (cutoff D A t:ℝ) := by
  have ht₁ : 1 ≤ t := by linarith
  have hk : (1:ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have h₁ : (k:ℝ)^(6*(1+γ)*N:ℝ) ≤ ((G.V.card:ℝ))^4 := by
    rw [G.rows,Nat.cast_pow,← pow_mul,← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hk
    push_cast
    linarith [mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg (α := ℝ) N)]
  refine (mul_le_mul hz (h₁.trans (pow_le_pow_left₀ (by positivity) hn 4))
    (by positivity) (by linarith)).trans ?_
  rw [← pow_mul,← pow_succ']
  exact (pow_le_pow_right₀ ht₁ (by rw [Nat.mul_comm (A+1) 4]; omega)).trans (cutoff_lb D A ht)

theorem tails (j : ℕ) :
    ∀ᶠ t : ℝ in atTop, exp (-t^100) + 1/(2:ℝ)^⌊t⌋₊ ≤ 2/t^j := by
  let b := log 2 / 2
  have hb : 0 < b := by unfold b; exact div_pos (log_pos (by norm_num)) (by norm_num)
  have hb' : b ≤ 1 := by unfold b; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  filter_upwards [((tendsto_exp_div_pow_atTop j).comp (tendsto_id.const_mul_atTop hb)).eventually
    (eventually_ge_atTop (1/b^j)),eventually_ge_atTop (2:ℝ)] with t h ht
  have ht' : 0 < t := by linarith
  change 1/b^j ≤ exp (b*t)/(b*t)^j at h
  rw [le_div_iff₀ (by positivity),mul_pow,← mul_assoc,one_div,inv_mul_cancel₀ (by positivity),
    one_mul] at h
  have h₁ : b*t ≤ t^100 := (mul_le_of_le_one_left ht'.le hb').trans
    (le_self_pow₀ (by linarith) (by decide))
  have h₂ : b*t ≤ (⌊t⌋₊:ℝ) * log 2 := by
    rw [show log 2 = 2*b by unfold b; ring]
    linarith [mul_le_mul_of_nonneg_left
      (show t ≤ 2*(⌊t⌋₊:ℝ) by linarith [Nat.lt_floor_add_one t]) hb.le]
  have h₃ : exp ((⌊t⌋₊:ℝ) * log 2) = (2:ℝ)^⌊t⌋₊ := by
    rw [exp_nat_mul,exp_log (by norm_num)]
  rw [exp_neg,← one_div,show (2:ℝ)/t^j = 1/t^j + 1/t^j by ring]
  exact add_le_add (one_div_le_one_div_of_le (by positivity) (h.trans (exp_le_exp.mpr h₁)))
    (one_div_le_one_div_of_le (by positivity) ((h.trans (exp_le_exp.mpr h₂)).trans_eq h₃))

def gap (D A : ℕ) (t : ℝ) (j : ℕ) :=
  selWalkGap (selLog t) j ⌊t⌋₊ (exp (-t^100)) (1/(cutoff D A t:ℝ))

theorem gap_small (D A : ℕ) : ∀ᶠ t : ℝ in atTop,
    ∀ j ≤ 4*D, gap D A t j ≤ (t^spare D A)⁻¹ := by
  let K := 101*(8*(4*D))
  let s := spare D A
  filter_upwards [tails (s+2+K),selLog_bounds,eventually_ge_atTop (2:ℝ)]
    with t ht hlog ht' j hj
  have ht₁ : 1 ≤ t := by linarith
  have ht₀ : 0 < t := by linarith
  have hL : 0 ≤ selLog t := (show 0 ≤ 6*t^100 by positivity).trans hlog.1
  have h₁ : (selLog t)^(8*j) ≤ t^K := by
    refine (pow_le_pow_left₀ hL hlog.2.2 (8*j)).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ ht₁ (by unfold K; omega)
  have h₂ : t^(s+2) ≤ (cutoff D A t:ℝ) :=
    (pow_le_pow_right₀ ht₁ (by unfold s; omega)).trans (cutoff_lb D A ht')
  rw [gap,selWalkGap]
  refine (add_le_add (mul_le_mul ht h₁ (by positivity) (by positivity))
    (one_div_le_one_div_of_le (by positivity) h₂)).trans ?_
  rw [pow_add t (s+2),← div_div,div_mul_cancel₀ _ (by positivity : t^K ≠ 0),
    ← add_div,← one_div, div_le_div_iff₀ (by positivity) (by positivity),
    pow_add t s 2,one_mul]
  rw [mul_comm]
  have hh : 2+1 ≤ t^2 := by nlinarith only [ht']
  exact mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ t^s)

theorem slot_level (A : ℕ) (D : ℕ) (m : ℕ) (z : O) (ha : 102 ≤ A) :
    ∀ᶠ t : ℝ in atTop, (frozenLevel m).absNorm ≤ cutoff D A t ∧
      (∀ p ∈ shellSplit m z (scaleT t), p ≤ cutoff D A t) ∧
      cutoff D A t ≤ selDiv 1 t ∧ (selDiv 1 t:ℝ) ≤ exp (selLog t) := by
  filter_upwards [(cutoff_atTop D A).eventually (eventually_ge_atTop _),
    small_power (power D A),selLog_bounds,scaleT_log,eventually_ge_atTop (2:ℝ)]
    with t hw hp hl ht ht'
  have ht₁ : 1 ≤ t := by linarith
  have h₁ : 1 ≤ selLog t := by
    linarith [one_le_pow₀ (n := 100) ht₁,hl.1]
  refine ⟨hw,?_,?_,?_⟩
  · intro p h
    have h₂ : 0 < shellY (scaleT t) := by have := ht.1; unfold shellY; positivity
    have h₃ : 0 ≤ log (shellY (scaleT t):ℝ) := log_natCast_nonneg _
    have h₄ : log (shellY (scaleT t):ℝ) ≤ selLog t := by
      apply log_le_log (Nat.cast_pos.mpr h₂)
      exact Nat.cast_le.mpr (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide : 7 ≤ 8)) _)
    have h₅ : splitScale (shellY (scaleT t)) ≤ selLog t := by
      rw [splitScale]
      refine (Real.rpow_le_rpow h₃ h₄ (by positivity)).trans ?_
      exact (Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num :
        (1:ℝ)/240 ≤ 1)).trans_eq (Real.rpow_one _)
    have h₆ : p ≤ ⌊splitScale (shellY (scaleT t))⌋₊ :=
      (mem_Ioc.mp (mem_filter.mp (mem_filter.mp h).1).1).2
    apply h₆.trans
    change ⌊_⌋₊ ≤ ⌊t^power D A⌋₊
    exact Nat.floor_mono (h₅.trans (hl.2.2.trans
      (pow_le_pow_right₀ ht₁ (by unfold power; omega))))
  · exact Nat.floor_mono (hp.2.trans (exp_le_exp.mpr (by linarith [hl.1])))
  exact (Nat.floor_le (exp_pos _).le).trans (exp_le_exp.mpr (by linarith))

theorem inner_size {h n : ℕ} (ht : 100000 ≤ t^100)
    (hl : t^100 / 2 ≤ log (scaleT t:ℝ))
    (hn : (h:ℝ) + 2 * unitRoom (scaleT t)^2 < n) : h + 4*inner t < n := by
  have hu : 2*(inner t:ℝ) ≤ unitRoom (scaleT t)^2 := by
    refine (mul_le_mul (show 2 ≤ exp 1 by linarith [add_one_le_exp 1])
      (show (inner t:ℝ) ≤ exp (0.01*t^100) from Nat.floor_le (exp_pos _).le)
      (by positivity) (exp_pos _).le).trans ?_
    rw [unitRoom,← exp_add,← exp_nat_mul,exp_le_exp]
    push_cast
    linarith
  have h₀ : (h:ℝ)+4*(inner t:ℝ) < n := by linarith
  exact_mod_cast h₀

theorem grid_volume {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, ∀ {n : ℕ}, (gridSide δ (scaleT t):ℝ) ≤ n →
      (gridSide δ (scaleT t):ℝ) + 2*((inner t:ℝ)+draws*(smooth t:ℝ)) ≤ 11/10*(n:ℝ) := by
  have h := (tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop
    (by norm_num : (0:ℝ) < 0.0005)
  filter_upwards [scaleT_atTop.eventually (gridSide_bounds hδ),
    (tendsto_exp_atTop.comp h).eventually (eventually_ge_atTop (400020/(4*δ))),
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (100000:ℝ))]
    with t hg hh ht n hn
  have hi : (inner t:ℝ) ≤ exp (0.999*t^100) :=
    (Nat.floor_le (exp_pos _).le).trans (exp_le_exp.mpr (by linarith))
  have hs : (smooth t:ℝ) ≤ exp (0.999*t^100) := Nat.floor_le (exp_pos _).le
  have h₁ : 400020 ≤ 4*δ*exp (0.0005*t^100) := (div_le_iff₀' (by positivity)).mp hh
  have h₂ := mul_le_mul_of_nonneg_right h₁ (exp_pos (0.999*t^100)).le
  rw [mul_assoc (4*δ),← exp_add] at h₂
  have h₃ : exp (0.0005*t^100+0.999*t^100) ≤ (scaleT t:ℝ) :=
    slide_floor (by linarith) (by linarith)
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  rw [draws]
  push_cast
  linarith only [hg.2.1,h₄,hi,hs,hn]

theorem upper_pos {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, (selDiv 1 t:ℝ) < (c*(8*(scaleT t:ℝ)))^6 := by
  filter_upwards [selLog_bounds,scaleT_log,
    (tendsto_exp_atTop.comp (tendsto_pow_atTop (by decide : 100 ≠ 0))).eventually
      (eventually_gt_atTop (1/c^6)),eventually_gt_atTop (0:ℝ)] with t hl hs hh ht
  have hp : 0 < (scaleT t:ℝ) := Nat.cast_pos.mpr hs.1
  have h₁ : 1 < c^6 * exp (t^100) := (div_lt_iff₀' (by positivity)).mp hh
  have h₂ : (selDiv 1 t:ℝ) ≤ exp (2*t^100) :=
    (Nat.floor_le (exp_pos _).le).trans (exp_le_exp.mpr
      (by linarith only [hl.2.1,show 0 ≤ t^100 by positivity]))
  refine h₂.trans_lt ((lt_mul_of_one_lt_left (exp_pos _) h₁).trans_le ?_)
  rw [mul_pow,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (pow_le_pow_left₀ hp.le (by linarith : (scaleT t:ℝ) ≤ 8*scaleT t) 6)
  rw [← le_log_iff_exp_le (by positivity),log_pow]
  push_cast
  linarith [hs.2.1]

theorem axis_small (A : ℕ) (z : O) (hm : 0 < m) :
    ∀ᶠ t : ℝ in atTop, ∀ {k N γ C} [_i : NeZero k] (G : WedgeGrid m k N γ C),
      γ ≤ 1 → (G.V.card:ℝ) ≤ t^(A+1) →
      ∀ g ∈ unitSquare m (scaleT t), ∀ v : G.V,
        ht (z * (unitScale m g:O) * (v:O)) ≤ inner t := by
  have h := (tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop
    (by norm_num : (0:ℝ) < 0.001)
  filter_upwards [scaleT_log,small_power (A+1),
    (tendsto_exp_atTop.comp h).eventually (eventually_ge_atTop (geoConst K * ‖emb z‖)),
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (1000:ℝ))]
    with t hT hp hz ht' k N γ C inst G hγ hn g hg v
  have hk : (1:ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  let R := exp (0.001*t^100)
  have hR : 0 < R := exp_pos _
  have h₀ : WedgeSupport m k N γ 0 :=
    ⟨fun _ => 0,fun i => G.h i 0,fun _ => Or.inl rfl,fun i => G.height i 0,by simp⟩
  have hv : WedgeDifference m k N γ (v:O) :=
    ⟨v,0,G.support _ v.property,h₀,(sub_zero _).symm⟩
  have h₁ : ‖emb (v:O)‖ ≤ R := by
    refine (pi_norm_le_iff_of_nonneg hR.le).mpr fun σ => ?_
    refine ((G.radius _ hv).1 σ).le.trans ?_
    refine le_trans ?_ (hn.trans hp.2)
    rw [G.rows,Nat.cast_pow,← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hk
    push_cast
    linarith [mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg (α := ℝ) N)]
  have h₂ : ‖emb (unitScale m g:O)‖ ≤ R := by
    refine (pi_norm_le_iff_of_nonneg hR.le).mpr fun σ =>
      (unitSquare₂_conjugates_small hm (unitSquare_sub _ _ hg) σ.embedding).trans ?_
    exact exp_le_exp.mpr (by linarith only [hT.2.2,ht'])
  have h₃ : geoConst K * ‖emb z‖ ≤ R := hz
  refine (ht_le_norm_emb _).trans ?_
  rw [emb_mul,emb_mul]
  refine (mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) h₁ (norm_nonneg _)
      (by positivity))) (geoConst_pos K).le).trans ?_
  rw [← mul_assoc,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul h₃ h₂ (norm_nonneg _) hR.le) hR.le).trans ?_
  unfold R
  rw [← exp_add,← exp_add]
  exact slide_floor (by linarith) (by linarith)

theorem selDiv_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (selDiv a) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp
    ((selLog_atTop.const_mul_atTop ha).atTop_mul_const (by norm_num)))

def upper (M : ℕ) (t : ℝ) := selUpper M (selDiv 1 t)
def divs (D : ℕ) (t : ℝ) (i : Fin D) := selDiv (gateLevel D i) t
def cov (M D : ℕ) (t : ℝ) (i j : Fin D) :=
  selCov (upper M t) (divs D t i) (divs D t j)

def price (M : ℕ) (t : ℝ) :=
  4.84 / (dedekindZeta_residue K * selLog t * primeDensity (selPrimes M))

theorem diagonal (D : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ i, 1 ≤ divs D t i ∧ ∀ M : ℕ,
      (gateLevel D i)^2 * cov M D t i i ≤ price M t * gateLevel D i := by
  have hκ := dedekindZeta_residue_pos K
  refine eventually_all.mpr fun i => ?_
  filter_upwards [gate_div_bounds D hκ,
    (selDiv_atTop (gateLevel_pos i)).eventually
      (selCov_diag_rescale (by positivity : 0 < 0.999 * dedekindZeta_residue K)
        (by linarith)), selLog_atTop.eventually (eventually_gt_atTop 0)] with t h hc ht
  have hi : divs D t i ≤ selDiv 1 t := by
    refine Nat.floor_mono (exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (gateLevel_le i) ht.le) (by norm_num)
  refine ⟨(h i).1,fun M => ?_⟩
  exact hc _ _ (selUpper_prime M (selDiv 1 t)) (selPrimes_prime M)
    (selUpper_disjoint _ _) (selUpper_cover M hi)
    _ _ (gateLevel_pos i).le ht (h i).2

end WedgeGrid
end
end Seven
end

-- WedgeActual
section
open Filter Real Finset NumberField CMGold
open scoped Classical BigOperators
namespace Seven
noncomputable section
namespace WedgeGrid
open WedgeWalk ConeSelection

variable {m k N n A D M h : ℕ} {t γ C₀ θ : ℝ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}

/-- Bounds for the conditional model on the actual selected lattice. -/
structure SampleFit (D M : ℕ) (t : ℝ)
    (q : ConeSelection m z ε δ c C (scaleT t) h S) [NeZero k]
    (G : WedgeGrid m k N γ C₀) : Prop where
  pos : 0 < scaleT t
  box : 0 < inner t
  draw : 0 < smooth t
  one : ∀ i, 1 ≤ divs D t i
  diag : ∀ i, (gateLevel D i)^2 * cov M D t i i ≤ price M t * gateLevel D i
  sized : ∀ P ∈ upper M t ∪ q.selSmall M, Prime P ∧ (P.absNorm:ℝ) < (c*(8*scaleT t))^6
  diagY : ∀ (j : Fin 6) (g : ℤ × ℤ) (i l : Fin D) (x : O × CubeDraw (smooth t) draws)
    (v : G.V), |q.selY (q.selSmall M) (upper M t) (divs D t i) (divs D t l) j G g x v|
      ≤ (G.V.card:ℝ)^γ
  bound : ∀ (j : Fin 6) (g : ℤ × ℤ) (i l : Fin D) (b : Bool) (r : ℕ),
    0 < r → r ≤ 4*D → 2*(r:ℝ)*(gateLevel D i + gateLevel D l) ≤ 24/5 →
    ∀ f : Slot r → G.V,
      models b (q.selSamples (inner t) (smooth t) draws) (q.selPay (inner t))
      (q.selX (q.selSmall M) (upper M t) (divs D t i) (divs D t l) j G g)
      (q.selY (q.selSmall M) (upper M t) (divs D t i) (divs D t l) j G g) f ≤
        ModelBound D γ G.V.card b f

theorem Plan.long_int (p : Plan m D selWalkPower) : 102 ≤ p.A := by
  have h := p.long.large.trans (mul_le_mul_of_nonneg_left p.long.gamma
    (Nat.cast_nonneg (α := ℝ) p.A))
  rw [mul_one] at h
  exact_mod_cast h

theorem Plan.small_Y [NeZero D] (p : Plan m D selWalkPower)
    (ht : 2 ≤ t) (hL : 0 ≤ selLog t ∧ 1 ≤ selLog t ∧ selLog t ≤ t^101) {n : ℝ} (hn : t^p.A ≤ n) :
    (selLog t)^67 ≤ n^p.γ := by
  have h₁ := Nat.pos_of_ne_zero (NeZero.ne D)
  have h₂ := p.long.moment_le p.order.pos ht hn hL.1 hL.2.2 (by omega : 1 ≤ 4*D)
  have h₃ : 67 ≤ selWalkPower 1 := Nat.le_add_right 67 _
  refine (pow_le_pow_right₀ hL.2.1 h₃).trans ?_
  exact (le_mul_of_one_le_right (pow_nonneg hL.1 _) (by linarith : 1 ≤ t)).trans h₂

theorem Plan.models [NeZero D] (p : Plan m D selWalkPower) (hz : z ≠ 0) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, ∀ {h ε δ C}
      (q : ConeSelection m z ε δ c C (scaleT t) h (shellSplit m z (scaleT t)))
      {N : ℕ} (G : WedgeGrid m p.k N p.γ p.C),
      t^p.A ≤ (G.V.card:ℝ) → (G.V.card:ℝ) ≤ t^(p.A+1) →
      SampleFit D (cutoff D p.A t) t q G := by
  filter_upwards [scaleT_log,selLog_bounds,selLog_atTop.eventually selScale_eventually,
    diagonal D,slot_level p.A D m z p.long_int,upper_pos hc,crt_bounded p.A D m,
    gap_small D p.A,(tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually
      (eventually_ge_atTop (100000:ℝ)),
    (tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop
      (by norm_num : (0:ℝ)<0.0001))).eventually (eventually_ge_atTop (geoConst K)),
    (cutoff_atTop D p.A).eventually (eventually_gt_atTop 0),
    eventually_ge_atTop (nrm z:ℝ), eventually_ge_atTop (2:ℝ)]
    with t hT hl hs hd hf hu hcrt hg ht hK hM hZ ht' h ε δ C q N G hn hn'
  let M := cutoff D p.A t
  have hL : 1 ≤ selLog t := by linarith only [hs.1]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := smooth_crt t ht hK
  obtain ⟨hp,hdis,hA,hJ⟩ := q.sel_sets hf.1 hf.2.1 hf.2.2.1
  have hp' : ∀ P ∈ upper M t ∪ q.selSmall M, Prime P ∧ (P.absNorm:ℝ) ≤ exp (selLog t) :=
    fun P hP => ⟨(hp P hP).1, (Nat.cast_le.mpr (hp P hP).2).trans hf.2.2.2⟩
  have hE (i : Fin D) : 1 ≤ divs D t i := (hd i).1
  refine ⟨hT.1,h₁,h₂,hE,fun i => (hd i).2 M,fun P hP => ⟨(hp P hP).1,
    (Nat.cast_le.mpr (hp P hP).2).trans_lt hu⟩,?_,?_⟩
  · intro j g i l x v
    exact (q.selY_bound hs (selUpper_prime M (selDiv 1 t))
      (fun P hP => (hp' P (mem_union_left _ hP)).2) (hE i) (hE l)
      (q.selSmall M) j G g x v).trans
        (p.small_Y ht' ⟨zero_le_one.trans hL,hL,hl.2.2⟩ hn)
  intro j g i l b r _ hr hdim f
  refine (q.selModels hs hp' hdis hA hJ h₁ h₂ h₃ h₄ (hE i) (hE l) hM
    (hcrt q i l r hdim) j G g hz (cutoff_sep D z ht' hZ G p.long.gamma hn') b f).trans ?_
  exact p.long.model p.order.pos ht' hn hn' (zero_le_one.trans hL) hl.2.2 hr (hg r hr) b f

variable (q : ConeSelection m z ε δ c C (scaleT t) h S)
variable [NeZero k] [NeZero N] (G : WedgeGrid m k N γ C₀)

/-- Remaining small-prime inequality for a test function. -/
def ScreenBound (q : ConeSelection m z ε δ c C (scaleT t) h S)
    (M n : ℕ) [Fintype (Γ n)] (j : Fin 6)
    (φ : AddChar (Γ n) ℂ → Fin D → ℝ) (Z : ℝ) : Prop :=
  let tests := fun x => gramValue (cov M D t)
    (fun i => layerTest (q.F n j) (gateLevel D) φ i x)
  ∑ x, q.selMask n (inner t) (q.selSmall M) j x * tests x ≤
    Z * (∑ x, tests x) + q.density^2 * totalMass (q.F n) / 500

lemma price_nonneg (M : ℕ) (t : ℝ) : 0 ≤ price M t := by
  have hκ := dedekindZeta_residue_pos K
  have h₀ := primeDensity_pos (selPrimes_prime M)
  have h₁ : 0 ≤ selLog t := log_natCast_nonneg _
  unfold price
  positivity

set_option maxHeartbeats 800000 in
theorem SampleFit.gain [NeZero D] [Fintype (Γ n)]
    (hs : SampleFit D M t q G) (ho : OrderPack D γ) (hk : 36/γ^2 ≤ (k:ℝ)^γ)
    (hc : 0 ≤ c) (hn : h + 4*inner t < n)
    (hi : Set.InjOn (gridMap n) (↑q.cell : Set O)) (j : Fin 6) (g : ℤ × ℤ)
    (haxis : ∀ v : G.V, ht (z*(unitScale m g:O)*(v:O)) ≤ inner t)
    {φ : AddChar (Γ n) ℂ → Fin D → ℝ}
    (hφ : ∀ ξ i, 0 ≤ φ ξ i) (hφ' : ∀ ξ, ∑ i, φ ξ i ≤ 1)
    (hf : ∀ ξ i, φ ξ i ≠ 0 → gateLevel D i ≤ G.localCost (gridMap n) z g ξ)
    (hloss : LossPack D γ G.V.card q.density
      (q.selPrice (inner t) (smooth t) draws) (totalMass (q.F n)))
    {Z : ℝ} (hZ : 0 ≤ Z) (hmain : Z*price M t ≤ 487/100*q.density)
    (hsmall : ScreenBound q M n j φ Z) :
    WedgeGrid.gain (q.F n j) (gateLevel D) φ ≤ 122/25*q.density * (∑ x, q.F n j x^2) +
      1/1000*q.density*totalMass (q.F n) := by
  have hp : ∀ P ∈ upper M t ∪ q.selSmall M, Prime P := fun P hP => (hs.sized P hP).1
  have hP := q.F_indicator hi
  have hm : 0 ≤ totalMass (q.F n) :=
    sum_nonneg fun i _ => sum_nonneg fun x _ => by rcases hP i x with h|h <;> simp [h]
  refine G.gate_gain (gridMap n) z g ho hk hφ hφ' hf (q.F n j)
    (q.selMask n (inner t) (q.selSmall M) j) (q.selMask_nonneg _ _ _ _)
    (fun x => by rcases hP j x with h|h <;> simp [h])
    (q.selU n (inner t) (upper M t) j (divs D t) G g) (cov M D t)
    (selCov_gram (selUpper_prime _ _) _) (fun i l => selCov_symm _ _ _)
    (q.selCenters (inner t) n)
    (fun x hx => q.sel_wedge_outside G g j x hx haxis)
    (fun x _ => q.selPrime_one hn hc hs.sized j G g hs.one x)
    (price_nonneg M t) hZ (q.density_pos hs.pos) hm (q.selPrice_pos hs.box)
    hloss hs.diag hsmall hmain le_rfl
    (q.selSamples (inner t) (smooth t) draws) (q.selPay (inner t))
    (fun x _ => q.selPay_nonneg _ _)
    (fun i l => q.selX (q.selSmall M) (upper M t) (divs D t i) (divs D t l) j G g)
    (fun i l => q.selY (q.selSmall M) (upper M t) (divs D t i) (divs D t l) j G g) ?_
    (fun i l _ x _ => hs.diagY j g i l x) (fun i l _ => hs.bound j g i l)
  intro i l
  refine q.sel_dom _ _ (fun x _ hx _ => q.selDiff_eq hn hp j G g (divs D t) i l haxis hx)
    (by omega) hs.draw hs.box

structure GateSystem (G : WedgeGrid m k N γ C₀) (π₀ : O →+ Γ n) (z : O) (T : ℕ) (θ : ℝ)
    (φ : (ℤ × ℤ) → AddChar (Γ n) ℂ → Fin D → ℝ) : Prop where
  pos : ∀ g ∈ unitSquare m T, ∀ ξ i, 0 ≤ φ g ξ i
  mass : ∀ g ∈ unitSquare m T, ∀ ξ, ∑ i, φ g ξ i ≤ 1
  support : ∀ g ∈ unitSquare m T, ∀ ξ i, φ g ξ i ≠ 0 → gateLevel D i ≤ G.localCost π₀ z g ξ
  cover : ∀ g ∈ unitSquare m T, ∀ ξ,
    θ < cost6 (edgeSymbol π₀ z (positions realPeriod) (unitPool m T) ξ) →
      G.localCost π₀ z g ξ ≤ localValue (gateLevel D) (φ g ξ) + 2*(D:ℝ)⁻¹

theorem gate_system [NeZero D] [Fintype (Γ n)] (π₀ : O →+ Γ n) (z : O) (T : ℕ) (θ : ℝ)
    (w : AddChar (Γ n) ℂ → ℝ)
    (hw : ∀ ξ, Ramp (θ/2) (θ/2)
      (cost6 (edgeSymbol π₀ z (positions realPeriod) (unitPool m T) ξ)) (w ξ))
    (u : (ℤ × ℤ) → AddChar (Γ n) ℂ → ℕ → ℝ)
    (hu : ∀ g ∈ unitSquare m T, ∀ ξ, ∀ i : ℕ, Ramp ((i+1:ℝ)*(D:ℝ)⁻¹) (D:ℝ)⁻¹
      (G.localCost π₀ z g ξ) (u g ξ i)) :
    GateSystem G π₀ z T θ (fun g ξ => gateWeight D (w ξ) (u g ξ)) := by
  have aux (g) (hg : g ∈ unitSquare m T) (ξ) :=
    gate_pack (D := D) (G.localCost_bounds π₀ z g ξ).2 (hw ξ).pos (hw ξ).le (hu g hg ξ)
  refine ⟨fun g hg ξ => (aux g hg ξ).1, fun g hg ξ => (aux g hg ξ).2.1,
    fun g hg ξ => (aux g hg ξ).2.2.1,fun g hg ξ h => (aux g hg ξ).2.2.2 ?_⟩
  exact (hw ξ).high (by linarith only [h])

/-- The one outstanding input is a small-prime estimate for a smooth choice of gates. -/
def ScreenTask [NeZero D] (p : Plan m D selWalkPower)
    (q : FiberShell m z ε δ c C t) (a : UnitGridChoice q) [Fintype (Γ a.n)]
    (θ : ℝ) : Prop :=
  ∀ {N : ℕ} [NeZero N] (G : WedgeGrid m p.k N p.γ p.C),
    t^p.A ≤ (G.V.card:ℝ) → (G.V.card:ℝ) ≤ t^(p.A+1) →
    ∃ φ, GateSystem (D := D) G (gridMap a.n) z (scaleT t) θ φ ∧
    ∃ Z : ℝ, 0 ≤ Z ∧ Z ≤ 1.005 * primeDensity (q.selSmall (cutoff D p.A t)) ∧
      ∀ g ∈ unitSquare m (scaleT t), ∀ j, ScreenBound q (cutoff D p.A t) a.n j (φ g) Z

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem Plan.fixed [NeZero D] (p : Plan m D selWalkPower)
    (hm : 0 < m) (hz : z ≠ 0) (hθ : 0 < θ) (hD : 2*(D:ℝ)⁻¹ ≤ θ/1000)
    (he : 0 < ε) (he' : ε ≤ 1/1000) (hδ : 0 < δ) (hc : 0 < c) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell m z ε δ c C t) (a : UnitGridChoice q)
      [Fintype (Γ a.n)], ScreenTask p q a θ →
      (𝔼 ξ, highLoss (gridMap a.n) z (positions realPeriod) (unitPool m (scaleT t))
        (q.F a.n) θ ξ) ≤ 49/10 * q.density * totalMass (q.F a.n) := by
  filter_upwards [p.schedule hm hθ,p.models hz hc,axis_small p.A z hm,
    grid_volume hδ,scaleT_log,density_floor m hz,slot_level p.A D m z p.long_int,
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (100000:ℝ)),
    eventually_gt_atTop (0:ℝ)] with t hsch hfit hax hvol hT hd hf htl ht q a inst htask
  obtain ⟨N,hN,hshift,G,hl,hu,hloss⟩ := hsch
  let : NeZero N := ⟨hN.ne'⟩
  obtain ⟨φ,hφ,Z,hZ,hZ',hsm⟩ := htask G hl hu
  have hs := hfit q G hl hu
  have hi := q.cell_injective a.inj
  have hP := q.F_indicator hi
  have hM : 0 ≤ totalMass (q.F a.n) :=
    sum_nonneg fun j _ => sum_nonneg fun x _ => by rcases hP j x with h|h <;> simp [h]
  have hmain : Z * price (cutoff D p.A t) t ≤ 487/100 * q.density := by
    have hh := q.selSmall_main hf.1 hf.2.1 hZ'
    rw [show (487:ℝ)/100 = 4.87 by norm_num]
    exact hh
  have hv := hvol (n := a.n) (by linarith only [a.lo,sq_nonneg (unitRoom (scaleT t))])
  have hp := q.density_pos hT.1
  have hp' := hd q
  have hls := hloss _ _ _ hp.le hM hp'
    (q.selPrice_mass hT.1 he he' a.level a.size hv ht hp')
  have hn := inner_size htl hT.2.1 a.lo
  refine G.high_fixed (gridMap a.n) z (scaleT t) hm p.one (q.F a.n) hP
    (gateLevel D) φ (fun i => (gateLevel_pos i).le) hφ.pos hp.le
    (ω := 2*(D:ℝ)⁻¹) (by linarith only [hD,hshift]) ?_ hφ.cover
  intro g hg j
  exact SampleFit.gain q G hs p.order p.large hc.le hn hi j g
    (hax G p.long.gamma hu g hg) (hφ.pos g hg) (hφ.mass g hg) (hφ.support g hg)
    hls hZ hmain (hsm g hg j)

theorem exists_fine_gates (hθ : 0 < θ) :
    ∃ D : ℕ, 0 < D ∧ 2*(D:ℝ)⁻¹ ≤ θ/1000 := by
  obtain ⟨D,hD⟩ := exists_nat_gt (2000/θ)
  have hd : 0 < (D:ℝ) := lt_trans (by positivity) hD
  refine ⟨D,Nat.cast_pos.mp hd,?_⟩
  rw [← div_eq_mul_inv,div_le_iff₀ hd]
  linarith [(div_lt_iff₀ hθ).mp hD]

end WedgeGrid
end
end Seven
end

-- Conclusion
section
/- From positivity of the six component sum to the polynomial quotient. -/
namespace Seven
noncomputable section

def PositivePairs (z : O) : Prop :=
  ∃ (b : O) (s U : Finset O) (P : Fin 6 → O → ℝ),
    (∀ u ∈ U, IsUnit u) ∧
    (∀ i x, P i x ≠ 0 → Prime (x + (b + z * positions realPeriod i))) ∧
    0 < pairSum z (positions realPeriod) s U P

lemma represents_zero : Represents (0 : O) :=
  ⟨root7 - 1, -(root7 - 1), root_prime, root_prime.neg, add_neg_cancel _⟩

theorem quotient_of_positive_pairs
    (h : ∀ z : O, z ≠ 0 → PositivePairs z) :
    ∀ z : Polynomial ℤ ⧸ Ideal.span ({seventh} : Set (Polynomial ℤ)),
      ∃ p q, Prime p ∧ Prime q ∧ p + q = z := by
  intro z
  apply represents_ringEquiv quotientEquiv
  by_cases hz : quotientEquiv z = 0
  · rw [hz]
    exact represents_zero
  obtain ⟨b, s, U, P, hu, hp, hs⟩ := h _ hz
  exact of_pairSum_pos (positions_units realPeriod period_equation) hu hp hs

end
end Seven
end

-- Reduction
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

open ConeSelection WedgeGrid WedgeWalk
open scoped BigOperators

variable {m D : ℕ} {z : O} {ε δ c C t θ : ℝ}

def tail (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)]
    (x : ℝ) :=
  𝔼 ξ, highLoss (gridMap g.n) z (positions realPeriod) (unitPool m (scaleT t))
    (q.F g.n) x ξ

theorem grid_pos {q : FiberShell m z ε δ c C t} (g : UnitGridChoice q) : 0 < g.n := by
  exact Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) g.lo)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem reduce_middle (hm : 0 < m) (hz : z ≠ 0) (he : 0 < ε) (he' : ε ≤ 1/1000)
    (hd : 0 < δ) (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ t : ℝ in atTop, Good t →
      ∀ (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)],
        tail q g (midCut t) ≤ 4.95 * q.density * totalMass (q.F g.n) → Represents z := by
  obtain ⟨K₀,B,B',hK,hs⟩ := range_exists hm
  have h₀ : 0 < exp (-B)/64 := by positivity
  have h₁ : 0 < exp (-B')/64 := by positivity
  obtain ⟨R,A,_,hA,ha⟩ := grid_represents hm hz he he' hd hc hC (4/(exp (-B)/64)) K₀
  have hmid := mid_loss_eventually (C:=C) hm hz he he' hd hc.le h₀ h₁ hK
    (by norm_num : (0:ℝ) < 0.05)
  filter_upwards [hs,ha,hmid,ready_all hm hz hc hA,ready_all hm hz hc le_rfl,
    slideReady_eventually hm z hd,scale_log_top.eventually (eventually_ge_atTop (R:ℝ))]
    with t hR hh hh' hr hr' hv hsize
  intro h q g inst htail
  have hn := grid_pos g
  have hb := hR.tables h hn hsize hr
  have hb' := hR.middle h hn hr'
  apply hh q g (q.slide_tableBound g hv he he' hc.le h₀ hK hb)
  exact (hh' q g hb').trans ((add_le_add htail le_rfl).trans_eq (by ring))

def Bridge (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)]
    (θ : ℝ) : Prop :=
  tail q g (midCut t) ≤ tail q g θ + 0.05 * q.density * totalMass (q.F g.n)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem reduce_fixed [NeZero D] (p : Plan m D selWalkPower) (hm : 0 < m)
    (hz : z ≠ 0) (hθ : 0 < θ) (hD : 2*(D:ℝ)⁻¹ ≤ θ/1000)
    (he : 0 < ε) (he' : ε ≤ 1/1000) (hd : 0 < δ) (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ t : ℝ in atTop, Good t →
      ∀ (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)],
        Bridge q g θ → ScreenTask p q g θ → Represents z := by
  filter_upwards [reduce_middle hm hz he he' hd hc hC,p.fixed hm hz hθ hD he he' hd hc C]
    with t h hfixed
  intro hr q g inst hb hs
  apply h hr q g
  exact hb.trans ((add_le_add (hfixed q g hs) le_rfl).trans_eq (by ring))

set_option maxRecDepth 4096 in
theorem reduce_shell [NeZero D] (p : Plan m D selWalkPower) (hm : 0 < m)
    (hz : z ≠ 0) (hθ : 0 < θ) (hD : 2*(D:ℝ)⁻¹ ≤ θ/1000)
    (he : 0 < ε) (he' : ε ≤ 1/1000)
    (h : ∀ δ c C : ℝ, 0 < δ → 0 < c → 0 < C → ∀ᶠ t : ℝ in atTop, Good t →
      ∀ (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)],
        Bridge q g θ ∧ ScreenTask p q g θ) : Represents z := by
  obtain ⟨δ,c,C,hd,hc,hC,hs⟩ := scaleT_unit_grid hm hz he he'
  obtain ⟨t,ht,⟨⟨q,⟨g⟩⟩,h₁,h₂⟩⟩ := good_late
    (hs.and ((h δ c C hd hc hC).and (reduce_fixed p hm hz hθ hD he he' hd hc hC)))
  let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
  obtain ⟨hb,hf⟩ := h₁ ht q g
  exact h₂ ht q g hb hf

end Aux
end
end Seven
end

-- PreScreen
section
open Finset Filter Real
open scoped Classical
namespace Seven
noncomputable section
namespace Aux
open ConeSelection

variable {m : ℕ} {z : O} {ε δ c C t : ℝ}

def auxGate (q : FiberShell m z ε δ c C t) (N : ℕ) [Fintype (Γ N)]
    (i j k : Fin 6) (a : ℝ) : Γ N → ℂ :=
  wedgeInv fun ξ => (Gate.gate (a^2/4)
    (‖edgeSymbol (gridMap N) z (positions realPeriod) (unitPool m (scaleT t)) ξ i j‖^2) : ℂ)
    * realTransform (q.F N k) ξ

def PreScreen (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) (D : ℝ) : Prop :=
  ∀ a, midCut t / 10 ≤ a → a ≤ 1 → ∀ i j : Fin 6, i ≠ j → ∀ k : Fin 6,
    ∃ (N : ℕ) (_ : Fintype (Γ N)), g.n ≤ N ∧ principalGrid N ≤ principalGrid g.n ∧
    ∃ W : Finset (AddChar (Γ N) ℂ), (W.card:ℝ) ≤ (t^100)^(highK t) ∧
    ∃ J : Γ N → ℂ, (∀ x, J x * q.slideSource N k x = q.slideSource N k x) ∧
      (∀ ξ ∉ W, fiberFourier J ξ = 0) ∧
      highStart t * (∑ x, ‖J x * auxGate q N i j k a x‖^2) ≤
        D / sqrt (sqrt a) * q.density * t^100 * ((∑ x, ‖auxGate q N i j k a x‖^2) +
          q.density * totalMass (q.F N))

end Aux
end
end Seven
end

