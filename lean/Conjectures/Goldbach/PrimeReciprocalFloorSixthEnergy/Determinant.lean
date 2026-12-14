import Conjectures.Goldbach.PrimeReciprocalFloorSixthEnergy.Arcs

/-! # The change of variables determinant and its harmonic gain -/

/-! Substitution on a finite collection of monomials of bounded weight. -/

noncomputable section
namespace ReciprocalFloor.Jet

open Finset MvPolynomial

variable {σ H : Type} [Field H]
abbrev EndP (σ H : Type) [Field H] := MvPolynomial σ H →ₐ[H] MvPolynomial σ H

def subMat (S : Finset (σ →₀ ℕ)) (φ : EndP σ H) : Matrix ↥S ↥S H :=
  Matrix.of fun i j => AddMonoidAlgebra.coeff (φ (monomial j.val 1)) i.val

lemma subMat_apply (S : Finset (σ →₀ ℕ)) (φ : EndP σ H) (i j : ↥S) :
    subMat S φ i j = AddMonoidAlgebra.coeff (φ (monomial j.val 1)) i.val := rfl

lemma subMat_coeff (S : Finset (σ →₀ ℕ)) (φ : EndP σ H)
    (p : MvPolynomial σ H) (h : p.support ⊆ S) (i : ↥S) :
    AddMonoidAlgebra.coeff (φ p) i.val = ∑ j : ↥S, subMat S φ i j * AddMonoidAlgebra.coeff p j.val := by
  have eq : p = ∑ a ∈ S, C (AddMonoidAlgebra.coeff p a) * monomial a 1 := by
    simp only [C_mul_monomial, mul_one]
    refine (as_sum p).trans (sum_subset h ?_)
    intro a ha hna
    simp only [notMem_support_iff.mp hna, map_zero]
  conv => lhs; rw [eq, map_sum, coeff_sum, Finset.sum_subtype S (fun a => Iff.rfl)]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, show φ (C (AddMonoidAlgebra.coeff p j.val)) = C (AddMonoidAlgebra.coeff p j.val) from φ.commutes _,
    coeff_C_mul, mul_comm, subMat_apply]

lemma sub_monomial_hom {w : σ → ℕ} (φ : EndP σ H)
    (hφ : ∀ i, (φ (X i)).IsWeightedHomogeneous w (w i)) (a : σ →₀ ℕ) :
    (φ (monomial a 1)).IsWeightedHomogeneous w (Finsupp.weight w a) := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod, map_prod, Finsupp.weight_apply, Finsupp.sum]
  apply IsWeightedHomogeneous.prod
  intro i _
  rw [map_pow]
  exact (hφ i).pow _

theorem subMat_mul {w : σ → ℕ} {D : ℕ} {S : Finset (σ →₀ ℕ)}
    (hS : ∀ α, α ∈ S ↔ Finsupp.weight w α ≤ D)
    (φ ψ : EndP σ H) (hψ : ∀ i, (ψ (X i)).IsWeightedHomogeneous w (w i)) :
    subMat S (φ.comp ψ) = subMat S φ * subMat S ψ := by
  ext i j
  rw [Matrix.mul_apply]
  refine subMat_coeff S φ (ψ (monomial j.val 1)) ?_ i
  intro a ha
  rw [hS, sub_monomial_hom ψ hψ j.val (mem_support_iff.mp ha)]
  exact (hS _).mp j.property

theorem subMat_tri [DecidableEq σ] (S : Finset (σ →₀ ℕ)) (φ : EndP σ H)
    (f : (σ →₀ ℕ) → ℕ)
    (h : ∀ a b : σ →₀ ℕ, f a ≤ f b → AddMonoidAlgebra.coeff (φ (monomial b 1)) a = if a = b then 1 else 0) :
    (subMat S φ).det = 1 := by
  classical
  rw [Matrix.det_apply', sum_eq_single_of_mem 1 (mem_univ _)]
  · simp [subMat_apply, h]
  intro π _ hπ
  suffices (∏ i, subMat S φ (π i) i) = 0 by rw [this, mul_zero]
  by_contra hn
  have hs (i : ↥S) (hl : f (π i).val ≤ f i.val) : π i = i := by
    by_contra ne
    have hp := prod_ne_zero_iff.mp hn i (mem_univ _)
    rw [subMat_apply, h _ _ hl, ite_eq_right (mt Subtype.ext ne)] at hp
    exact hp rfl
  have hle (i : ↥S) : f i.val ≤ f (π i).val := by
    by_contra! hlt
    exact hlt.ne (congrArg (fun j : ↥S => f j.val) (hs i hlt.le))
  apply hπ
  ext i : 1
  apply hs
  by_contra! hlt
  have lt := Finset.sum_lt_sum (s:=univ) (fun i _ => hle i) ⟨i,mem_univ _,hlt⟩
  exact lt.ne (Equiv.sum_comp π (fun j : ↥S => f j.val)).symm

end ReciprocalFloor.Jet
end

noncomputable section
namespace ReciprocalFloor.Jet
open Finset MvPolynomial

section Triangular
variable {σ H : Type} [Field H] [DecidableEq σ]
  (φ : MvPolynomial σ H →ₐ[H] MvPolynomial σ H)
  (f : (σ →₀ ℕ) →+ ℕ)

private lemma tri_product {b d : σ →₀ ℕ}
    (hb : ∀ a, f a ≤ f b → (φ (monomial b 1)).coeff a = if a = b then 1 else 0)
    (hd : ∀ a, f a ≤ f d → (φ (monomial d 1)).coeff a = if a = d then 1 else 0) :
    ∀ a, f a ≤ f (b + d) →
      (φ (monomial (b + d) 1)).coeff a = if a = b + d then 1 else 0 := by
  intro a ha
  have hm : monomial (b + d) (1 : H) = monomial b 1 * monomial d 1 := by
    rw [monomial_mul_monomial, one_mul]
  suffices (φ (monomial (b + d) 1)).coeff a = (monomial (b + d) (1 : H)).coeff a by
    simpa only [coeff_monomial, eq_comm] using this
  rw [hm, map_mul, coeff_mul, coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [← HasAntidiagonal.mem_antidiagonal.mp hx, map_add, map_add] at ha
  rw [coeff_monomial, coeff_monomial]
  rcases lt_trichotomy (f x.1) (f b) with h | h | h
  · have hn : x.1 ≠ b := fun e => h.ne (congrArg f e)
    rw [hb _ h.le]
    simp [hn, Ne.symm hn]
  · have hd' : f x.2 ≤ f d := by omega
    rw [hb _ h.le, hd _ hd']
    simp only [eq_comm]
  · have hd' : f x.2 < f d := by omega
    have hn : x.2 ≠ d := fun e => hd'.ne (congrArg f e)
    rw [hd _ hd'.le]
    simp [hn, Ne.symm hn]

theorem tri_monomial
    (h : ∀ (a : σ →₀ ℕ) (i : σ), f a ≤ f (Finsupp.single i 1) →
      (φ (X i)).coeff a = if a = Finsupp.single i 1 then 1 else 0) :
    ∀ a b : σ →₀ ℕ, f a ≤ f b → (φ (monomial b 1)).coeff a = if a = b then 1 else 0 := by
  have hzero : ∀ a, f a ≤ f 0 →
      (φ (monomial 0 1)).coeff a = if a = 0 then 1 else 0 := by
    intro a _
    rw [monomial_zero', algHom_C, algebraMap_eq]
    simp only [coeff_C, eq_comm]
  intro a b
  induction b using Finsupp.induction_linear generalizing a with
  | zero => exact hzero a
  | add b d hb hd => exact tri_product φ f hb hd a
  | single i n =>
    induction n generalizing a with
    | zero => simpa only [Finsupp.single_zero] using hzero a
    | succ n ih =>
      rw [Finsupp.single_add]
      exact tri_product φ f ih (fun z => h z i) a

end Triangular

section Linear
variable {J H : Type} [Field H] [Fintype J] {m : ℕ}

def linSub (m : ℕ) (T : Matrix J J H) : V m J H →ₐ[H] V m J H :=
  aeval fun p : Index m J => ∑ i, C (T i p.2) * X (p.1, i)

theorem linSub_X (T : Matrix J J H) (p : Index m J) :
    linSub m T (X p) = ∑ i, C (T i p.2) * X (p.1, i) := by
  rw [linSub, aeval_X]

theorem linSub_wh (T : Matrix J J H) (p : Index m J) :
    IsWeightedHomogeneous wt (linSub m T (X p)) (wt p) := by
  rw [linSub_X]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  simpa only [zero_add, wt] using
    (isWeightedHomogeneous_C wt (T i p.2)).mul (isWeightedHomogeneous_X H wt (p.1, i))

theorem linSub_mul (m : ℕ) (T U : Matrix J J H) :
    linSub m (T * U) = (linSub m T).comp (linSub m U) := by
  apply MvPolynomial.algHom_ext
  intro p
  rw [AlgHom.comp_apply, linSub_X, linSub_X, map_sum]
  simp only [Matrix.mul_apply, map_sum, sum_mul, map_mul, algHom_C, algebraMap_eq,
    linSub_X, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

variable [DecidableEq J]

theorem linSub_diagonal_X (d : J → H) (p : Index m J) :
    linSub m (Matrix.diagonal d) (X p) = C (d p.2) * X p := by
  rw [linSub_X, sum_eq_single p.2]
  · simp
  · intro i _ hi
    simp [Matrix.diagonal_apply_ne _ hi]
  · simp

theorem linSub_diagonal_monomial (d : J → H) (b : Index m J →₀ ℕ) :
    linSub m (Matrix.diagonal d) (monomial b 1) =
      C (∏ j, d j ^ (∑ a : Fin m, b (a, j))) * monomial b 1 := by
  rw [monic_monomial_eq, Finsupp.prod_fintype _ _ (by simp), map_prod]
  simp only [map_pow, linSub_diagonal_X, mul_pow, prod_mul_distrib]
  simp only [← map_pow C, ← map_prod C]
  congr 2
  rw [Fintype.prod_prod_type, prod_comm]
  exact prod_congr rfl fun j _ => prod_pow_eq_pow_sum univ (fun a => b (a, j)) (d j)

theorem linSub_transvection_X (t : Matrix.TransvectionStruct J H) (p : Index m J) :
    linSub m t.toMatrix (X p) =
      X p + if t.j = p.2 then C t.c * X (p.1, t.i) else 0 := by
  rw [linSub_X]
  simp only [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, Matrix.add_apply,
    Matrix.single_apply, Matrix.one_apply, map_add, add_mul, sum_add_distrib]
  by_cases h : t.j = p.2
  · simp [h, apply_ite C, ite_mul]
  · simp [h, apply_ite C, ite_mul]

theorem linSub_transvection_tri (t : Matrix.TransvectionStruct J H) :
    ∃ f : (Index m J →₀ ℕ) → ℕ,
      ∀ a b : Index m J →₀ ℕ, f a ≤ f b →
        (linSub m t.toMatrix (monomial b 1)).coeff a = if a = b then 1 else 0 := by
  let f : (Index m J →₀ ℕ) →+ ℕ := Finsupp.weight fun p => if p.2 = t.i then 1 else 0
  refine ⟨f, tri_monomial _ f ?_⟩
  intro a p ha
  rw [linSub_transvection_X]
  split
  next h =>
    have hne : Finsupp.single (p.1, t.i) 1 ≠ a := by
      intro he
      rw [← he] at ha
      simp [f, Finsupp.weight_single, ← h, Ne.symm t.hij] at ha
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X, coeff_X]
    simp [hne, eq_comm]
  next =>
    simp only [add_zero, coeff_X, eq_comm]

end Linear
end ReciprocalFloor.Jet
end

noncomputable section
namespace ReciprocalFloor.Jet
open Finset MvPolynomial

variable {J H : Type} [Field H] [Fintype J] [DecidableEq J]
  {m D q : ℕ} {S : Finset (Index m J →₀ ℕ)}

theorem subMat_diagonal (S : Finset (Index m J →₀ ℕ)) (d : J → H) :
    subMat S (linSub m (Matrix.diagonal d)) =
      Matrix.diagonal (fun b : ↥S => ∏ j, d j ^ (∑ a : Fin m, b.val (a,j))) := by
  ext a b
  rw [subMat_apply, linSub_diagonal_monomial, coeff_C_mul, coeff_monomial]
  by_cases h : a = b
  · subst a
    simp
  · have hn : b.val ≠ a.val := mt Subtype.ext (Ne.symm h)
    simp [hn, Matrix.diagonal_apply_ne _ h]

theorem det_linSub_diagonal (hq : ∀ j : J, (∑ α ∈ S, ∑ a : Fin m, α (a,j)) = q)
    (d : J → H) :
    (subMat S (linSub m (Matrix.diagonal d))).det = (Matrix.diagonal d).det ^ q := by
  rw [subMat_diagonal, Matrix.det_diagonal, Matrix.det_diagonal, prod_comm, ← prod_pow]
  refine prod_congr rfl fun j _ => ?_
  rw [prod_pow_eq_pow_sum, sum_coe_sort S (fun α => ∑ a : Fin m, α (a,j)), hq]

theorem det_linSub (hS : ∀ α, α ∈ S ↔ Finsupp.weight wt α ≤ D)
    (hq : ∀ j : J, (∑ α ∈ S, ∑ a : Fin m, α (a,j)) = q)
    (T : Matrix J J H) : (subMat S (linSub m T)).det = T.det ^ q := by
  refine Matrix.diagonal_transvection_induction
    (fun U => (subMat S (linSub m U)).det = U.det ^ q) T ?_ ?_ ?_
  · exact fun d _ => det_linSub_diagonal hq d
  · intro t
    obtain ⟨f, hf⟩ := linSub_transvection_tri (m := m) t
    rw [subMat_tri S _ f hf, t.det, one_pow]
  · intro U V hU hV
    rw [linSub_mul, subMat_mul hS _ _ (linSub_wh V), Matrix.det_mul,
      Matrix.det_mul, hU, hV, mul_pow]

end ReciprocalFloor.Jet
end

/-! For the determinant of a jet substitution only the linear terms matter.
After an inverse linear change the substitution is unitriangular in total degree. -/

noncomputable section
namespace ReciprocalFloor.Jet

open Finset
variable {F H J : Type} [Field F] [Field H] [Algebra F H] [Fintype J] {m : ℕ}
open MvPolynomial

private lemma small_coeff {σ : Type} [DecidableEq σ] (i : σ)
    (p : MvPolynomial σ H) (hp : p.coeff 0 = 0) (a : σ →₀ ℕ)
    (ha : Finsupp.degree a ≤ 1) : (X i * p).coeff a = 0 := by
  rw [coeff_X_mul']
  split
  · next h =>
      have le : Finsupp.single i 1 ≤ a :=
        Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h))
      have eq := congrArg Finsupp.degree (tsub_add_cancel_of_le le)
      rw [map_add, Finsupp.degree_single] at eq
      rw [(Finsupp.degree_eq_zero_iff _).mp (show Finsupp.degree (a - Finsupp.single i 1) = 0
        by omega), hp]
  · rfl

variable [DecidableEq J] [CharZero H] (δ : J → Derivation F H H)

theorem tc_linear (z : H) (k : Fin m) (a : Index m J →₀ ℕ)
    (ha : Finsupp.degree a ≤ 1) :
    (tc m δ (k.val+1) z).coeff a = (∑ j, C (δ j z) * X (k,j)).coeff a := by
  rw [tc_succ, mul_sum, coeff_sum, coeff_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [mul_sum, coeff_sum, sum_eq_single_of_mem k.val (by simp)]
  · rw [Nat.sub_self, tc_zero, xvar, dite_eq_left k.isLt]
    have e : C (((k.val : H)+1)⁻¹) * ((k.val : V m J H) + 1) = 1 := by
      rw [show (k.val : V m J H)+1 = C ((k.val:H)+1) by simp,
        ← map_mul, inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero k.val), map_one]
    rw [← mul_assoc, ← mul_assoc, e, one_mul, mul_comm]
  · intro b hb hne
    have hlt : b < k.val := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hb)) hne
    have hp : (tc m δ (k.val-b) (δ j z)).coeff 0 = 0 := by
      by_contra hn
      have := hom_tc δ _ _ hn
      rw [map_zero] at this
      omega
    rw [xvar, dite_eq_left (hlt.trans k.isLt), mul_assoc ((b : V m J H)+1),
      show (b : V m J H)+1 = C ((b:H)+1) by simp, coeff_C_mul, coeff_C_mul,
      small_coeff _ _ hp _ ha, mul_zero, mul_zero]

def changeMat (δ : J → Derivation F H H) (y : J → H) : Matrix J J H :=
  Matrix.of fun i j => δ i (y j)

theorem after_linear (y : J → H) (U : Matrix J J H) (p : Index m J) (a : Index m J →₀ ℕ)
    (ha : Finsupp.degree a ≤ 1) :
    (substArc m δ y (linSub m U (X p))).coeff a =
      (linSub m (changeMat δ y * U) (X p)).coeff a := by
  rw [linSub_mul, AlgHom.comp_apply, linSub_X U, map_sum, map_sum, coeff_sum, coeff_sum]
  apply sum_congr rfl
  intro j _
  rw [map_mul, map_mul, substArc_C, algHom_C, algebraMap_eq, coeff_C_mul, coeff_C_mul,
    substArc_X, wt, tc_linear _ _ _ _ ha, linSub_X]
  rfl

omit [CharZero H] in
private lemma linSub_one (p : Index m J) : linSub m (1 : Matrix J J H) (X p) = X p := by
  rw [linSub_X]
  simp [Matrix.one_apply]

theorem det_substArc {D q : ℕ} {S : Finset (Index m J →₀ ℕ)}
    (hS : ∀ α, α ∈ S ↔ Finsupp.weight wt α ≤ D)
    (hq : ∀ j : J, (∑ α ∈ S, ∑ a : Fin m, α (a,j)) = q)
    (y : J → H) (hT : (changeMat δ y).det ≠ 0) :
    (subMat S (substArc m δ y)).det = (changeMat δ y).det ^ q := by
  let U := (changeMat δ y)⁻¹
  have hu : changeMat δ y * U = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hT)
  have e : (subMat S ((substArc m δ y).comp (linSub m U))).det = 1 := by
    refine subMat_tri S _ Finsupp.degree (tri_monomial _ Finsupp.degree ?_)
    intro a p ha
    rw [Finsupp.degree_single] at ha
    rw [AlgHom.comp_apply, after_linear δ y U p a ha, hu, linSub_one, coeff_X]
    simp only [eq_comm]
  rw [subMat_mul hS _ _ (linSub_wh _), Matrix.det_mul, det_linSub hS hq] at e
  have ei : (changeMat δ y).det * U.det = 1 := by rw [← Matrix.det_mul, hu, Matrix.det_one]
  calc
    _ = (subMat S (substArc m δ y)).det * ((changeMat δ y).det * U.det) ^ q := by
      rw [ei, one_pow, mul_one]
    _ = _ := by rw [mul_pow, mul_left_comm, e, mul_one]

end ReciprocalFloor.Jet
end

noncomputable section
namespace ReciprocalFloor.Jet
open Finset Filter

section Slack
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) (D : ℕ) (S : Finset (ι →₀ ℕ))

def slack (α : ι →₀ ℕ) : ℕ := D - ∑ i, w i * α i

theorem sum_exp_slack (hS : ∀ α, α ∈ S ↔ (∑ i, w i * α i) ≤ D)
    (i : ι) (hi : 0 < w i) :
    (∑ α ∈ S, α i) = ∑ α ∈ S, slack w D α / w i := by
  let f (α : ι →₀ ℕ) := α.update i (slack w D α / w i)
  have balance (α : ι →₀ ℕ) (hα : α ∈ S) :
      (∑ j, w j * f α j) + w i * α i + slack w D α % w i = D := by
    have hnot (j : ι) (hj : j ∈ univ.erase i) : f α j = α j := by
      simp only [f, Finsupp.update_apply, (mem_erase.mp hj).1, ite_false]
    have hsum : (∑ j ∈ univ.erase i, w j * f α j) =
        ∑ j ∈ univ.erase i, w j * α j :=
      sum_congr rfl fun j hj => by rw [hnot j hj]
    have hval : f α i = slack w D α / w i := by simp [f, Finsupp.update_apply]
    have hsl : (∑ j, w j * α j) + slack w D α = D := Nat.add_sub_of_le ((hS α).mp hα)
    have hdiv := Nat.div_add_mod (slack w D α) (w i)
    rw [← sum_erase_add _ _ (mem_univ i), hsum, hval]
    rw [← sum_erase_add _ _ (mem_univ i)] at hsl
    omega
  have hf (α : ι →₀ ℕ) (hα : α ∈ S) : f α ∈ S := by
    apply (hS _).mpr
    have := balance α hα
    omega
  have hrev (α : ι →₀ ℕ) (hα : α ∈ S) : slack w D (f α) / w i = α i := by
    have hb := balance α hα
    have hm := Nat.mod_lt (slack w D α) hi
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm]
      unfold slack
      omega
    · rw [mul_comm, mul_add, mul_one]
      unfold slack
      omega
  have hff (α : ι →₀ ℕ) (hα : α ∈ S) : f (f α) = α := by
    change (f α).update i (slack w D (f α) / w i) = α
    rw [hrev α hα]
    exact (Finsupp.update_idem _ _ _ _).trans (Finsupp.update_self _ _)
  exact sum_nbij' f f hf hf hff hff fun α hα => (hrev α hα).symm

theorem card_mul_le_slack (hS : ∀ α, α ∈ S ↔ (∑ i, w i * α i) ≤ D)
    (hw : ∀ i, 0 < w i) :
    S.card * D ≤ (Fintype.card ι + 1) * ∑ α ∈ S, slack w D α := by
  have hrow (i : ι) : (∑ α ∈ S, w i * α i) ≤ ∑ α ∈ S, slack w D α := by
    rw [← mul_sum, sum_exp_slack w D S hS i (hw i), mul_sum]
    exact sum_le_sum fun α _ => Nat.mul_div_le _ _
  calc
    S.card * D = ∑ α ∈ S, ((∑ i, w i * α i) + slack w D α) :=
      (sum_const_nat fun α hα => Nat.add_sub_of_le ((hS α).mp hα)).symm
    _ = (∑ i, ∑ α ∈ S, w i * α i) + ∑ α ∈ S, slack w D α := by
      rw [sum_add_distrib, sum_comm]
    _ ≤ (∑ _i : ι, ∑ α ∈ S, slack w D α) + ∑ α ∈ S, slack w D α :=
      Nat.add_le_add_right (sum_le_sum fun i _ => hrow i) _
    _ = _ := by simp [add_mul]

end Slack

section SumExp
variable {m : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (D : ℕ) (S : Finset ((Fin m × J) →₀ ℕ))

def level (i : Fin m × J) : ℕ := i.1.val + 1

theorem sum_exp_eq (hS : ∀ α, α ∈ S ↔ (∑ i, level i * α i) ≤ D) (j : J) :
    (∑ α ∈ S, ∑ a : Fin m, α (a,j)) =
      ∑ α ∈ S, ∑ a : Fin m, slack level D α / (a.val + 1) := by
  rw [sum_comm, sum_comm (s := S) (t := univ)]
  exact sum_congr rfl fun a _ => sum_exp_slack level D S hS (a, j) (Nat.succ_pos _)

private theorem floor_lower (r a : ℕ) :
    (r : ℝ) * (1 / ((a : ℝ) + 1)) ≤ (↑(r / (a + 1)) : ℝ) + 1 := by
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ r (Nat.succ_pos a)).le

theorem exp_sum_lower (hS : ∀ α, α ∈ S ↔ (∑ i, level i * α i) ≤ D) (j : J) :
    (↑(∑ α ∈ S, slack level D α) : ℝ) * (∑ a ∈ range m, 1 / ((a : ℝ) + 1)) ≤
      (↑(∑ α ∈ S, ∑ a : Fin m, α (a,j)) : ℝ) + (S.card : ℝ) * m := by
  rw [sum_exp_eq D S hS j, ← Fin.sum_univ_eq_sum_range (fun a => 1 / ((a : ℝ) + 1)) m]
  simp only [Nat.cast_sum]
  rw [sum_mul]
  simp only [mul_sum]
  calc
    _ ≤ ∑ α ∈ S, ∑ a : Fin m, ((↑(slack level D α / (a.val + 1)) : ℝ) + 1) :=
      sum_le_sum fun α _ => sum_le_sum fun a _ => floor_lower _ _
    _ = _ := by simp [sum_add_distrib]

end SumExp

private theorem numeric_pick {s δ H L m n q E r : ℝ}
    (hs : 0 ≤ s) (hd : 0 < δ) (hn : 0 < n)
    (hS : n * L ≤ (r + 1) * s) (hH : (r + 1) * 7 ≤ H * δ)
    (hE : s * H ≤ E + n * m) (hL : q + δ * m < L) :
    n * (q + 6 * L) < δ * E := by
  have h₁ := mul_le_mul_of_nonneg_right hS (show (0 : ℝ) ≤ 7 by norm_num)
  have h₂ := mul_le_mul_of_nonneg_left hH hs
  have h₃ := mul_le_mul_of_nonneg_right hE hd.le
  have h₄ := mul_lt_mul_of_pos_left hL hn
  linarith only [h₁, h₂, h₃, h₄]

private theorem slack_multiple {J : Type} [Fintype J] [DecidableEq J] {m L : ℕ}
    (S : Finset ((Fin m × J) →₀ ℕ))
    (hS : ∀ α, α ∈ S ↔ (∑ i, level i * α i) ≤ (m + 1) * L) :
    S.card * L ≤ (Fintype.card J + 1) * ∑ α ∈ S, slack level ((m + 1) * L) α := by
  have h := card_mul_le_slack level _ S hS (fun i => Nat.succ_pos _)
  rw [Fintype.card_prod, Fintype.card_fin] at h
  apply le_of_mul_le_mul_left _ (Nat.succ_pos m)
  rw [mul_left_comm, ← mul_assoc (m + 1) (Fintype.card J + 1)]
  exact h.trans (Nat.mul_le_mul_right _ (by nlinarith))

theorem pick_bounds (J : Type) [Fintype J] [DecidableEq J] (j₀ : J) {δ : ℝ} (hd : 0 < δ) :
    ∃ m : ℕ, 0 < m ∧ ∀ C : ℕ, ∃ D : ℕ, 0 < D ∧
      ∀ S : Finset ((Fin m × J) →₀ ℕ),
        (∀ α, α ∈ S ↔ (∑ i : Fin m × J, (i.1.val + 1) * α i) ≤ D) →
        (↑S.card : ℝ) * ↑(12 * C + 6 * (D / (m + 1))) <
          δ * (↑(∑ α ∈ S, ∑ a : Fin m, α (a,j₀)) : ℝ) ∧
        ∀ j : J, (∑ α ∈ S, ∑ a : Fin m, α (a,j)) = ∑ α ∈ S, ∑ a : Fin m, α (a,j₀) := by
  obtain ⟨m, hm, hm'⟩ := ((eventually_gt_atTop 0).and
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
      (eventually_ge_atTop (((Fintype.card J : ℝ) + 1) * 7 / δ)))).exists
  refine ⟨m, hm, ?_⟩
  intro C
  obtain ⟨L, hL⟩ := exists_nat_gt (12 * (C : ℝ) + δ * m)
  have hp : 0 < L := by
    have hv : (0 : ℝ) < L := lt_of_le_of_lt (by positivity) hL
    exact_mod_cast hv
  refine ⟨(m + 1) * L, by positivity, ?_⟩
  intro S hS
  have h0 : 0 < S.card := card_pos.mpr ⟨0, (hS 0).mpr (by simp)⟩
  constructor
  · have hE := exp_sum_lower _ S hS j₀
    have hs := slack_multiple S hS
    have hR := (div_le_iff₀ hd).mp hm'
    rw [Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
    refine numeric_pick ?_ hd ?_ ?_ hR hE hL
    · positivity
    · exact_mod_cast h0
    · exact_mod_cast hs
  · intro j
    exact (sum_exp_eq _ S hS j).trans (sum_exp_eq _ S hS j₀).symm

theorem exists_cutoff (m : ℕ) (J : Type) [Fintype J] (D : ℕ) :
    ∃ S : Finset (Index m J →₀ ℕ), ∀ α, α ∈ S ↔ Finsupp.weight wt α ≤ D := by
  let h := Finsupp.finite_of_nat_weight_le (wt (m := m) (J := J))
    (fun i => Nat.succ_ne_zero _) D
  exact ⟨h.toFinset, fun _ => h.mem_toFinset⟩

theorem choose_cutoff (J : Type) [Fintype J] [DecidableEq J] (j₀ : J)
    {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ B : ℕ, ∃ (D q : ℕ) (S : Finset (Index m J →₀ ℕ)),
      0 < q ∧ (↑(S.card * (12 * B + 6 * (D / (m + 1)))) : ℝ) / q < ε ∧
      (∀ α, α ∈ S ↔ Finsupp.weight wt α ≤ D) ∧
      (∀ j : J, (∑ α ∈ S, ∑ a : Fin m, α (a,j)) = q) := by
  obtain ⟨m, hm, h⟩ := pick_bounds J j₀ he
  refine ⟨m, hm, ?_⟩
  intro B
  obtain ⟨D, _, hD⟩ := h B
  obtain ⟨S, hS⟩ := exists_cutoff m J D
  have hs (α : Index m J →₀ ℕ) :
      α ∈ S ↔ (∑ i : Fin m × J, (i.1.val + 1) * α i) ≤ D := by
    rw [hS, Finsupp.weight_eq_sum]
    simp [wt, mul_comm]
  obtain ⟨hi, hj⟩ := hD S hs
  let q := ∑ α ∈ S, ∑ a : Fin m, α (a,j₀)
  have hp : 0 < ε * (q : ℝ) := lt_of_le_of_lt (by positivity) hi
  have hq : (0 : ℝ) < q := pos_of_mul_pos_right hp he.le
  refine ⟨D, q, S, by exact_mod_cast hq, ?_, hS, hj⟩
  rw [div_lt_iff₀ hq, Nat.cast_mul]
  exact hi

end ReciprocalFloor.Jet
end
