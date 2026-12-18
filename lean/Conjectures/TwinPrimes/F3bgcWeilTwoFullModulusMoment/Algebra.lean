import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.PolynomialRank
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.SignedSurface

namespace FullMoment.Connection
open Polynomial Finset FullMoment.Forms FullMoment.Affine
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι] {B : ι → RingT} {D : RingT}

lemma multiplier (hd : ∀ i, delta B i ∣ D) :
    ∃ u : ι → ι → RingT, ∀ i l, l ≠ i → u i l * (B l - B i) = D := by
  have h (i l : ι) : ∃ a : RingT, l ≠ i → a * (B l - B i) = D := by
    by_cases hl : l ≠ i
    · have hv : B l - B i ∣ delta B i :=
        Finset.dvd_prod_of_mem (fun l => B l - B i) (mem_erase.mpr ⟨hl,mem_univ _⟩)
      obtain ⟨a,ha⟩ := hv.trans (hd i)
      exact ⟨a,fun _ => (mul_comm _ _).trans ha.symm⟩
    · exact ⟨0,fun he => (hl he).elim⟩
  choose u hu using h
  exact ⟨u,hu⟩

def unitAt (i : ι) : ι → RingT := Pi.single i 1

def couple (B u : ι → RingT) (i l : ι) := u l * derivative (B l - B i)

def off (B : ι → RingT) (u : ι → ι → RingT) (i : ι) :=
  ∑ l ∈ univ.erase i, couple B (u i) i l • (unitAt i - unitAt l)

def column (B : ι → RingT) (D : RingT) (u : ι → ι → RingT) (j : ℕ) (i : ι) :=
  (1/2:K) • off B u i - ((j:K)+1) • (derivative D • unitAt i)

def matrix (B : ι → RingT) (D : RingT) (u : ι → ι → RingT) (j : ℕ) :
    Module.End RingT (ι → RingT) where
  toFun f := ∑ i, f i • column B D u j i
  map_add' f g := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' a f := by simp only [RingHom.id_apply,Pi.smul_apply,smul_sum,smul_assoc]

omit [Fintype ι] in
lemma unit_deg (i l : ι) : (unitAt i l).natDegree = 0 := by
  by_cases h : l = i <;> simp [unitAt,h]

variable {u : ι → ι → RingT}

omit [Fintype ι] in
lemma couple_deg (hn : D ≠ 0) (hu : ∀ i l, l ≠ i → u i l * (B l - B i) = D)
    (i l : ι) (hl : l ≠ i) : (couple B (u i) i l).natDegree ≤ D.natDegree := by
  have he := hu i l hl
  have hz := mul_ne_zero_iff.mp (he.symm ▸ hn : u i l * (B l - B i) ≠ 0)
  rw [← he,natDegree_mul hz.1 hz.2]
  refine natDegree_mul_le.trans (Nat.add_le_add_left ?_ _)
  exact (natDegree_derivative_le _).trans (Nat.sub_le _ _)

lemma column_deg (hn : D ≠ 0) (hu : ∀ i l, l ≠ i → u i l * (B l - B i) = D)
    (j : ℕ) (i r : ι) : (column B D u j i r).natDegree ≤ D.natDegree := by
  rw [column, Pi.sub_apply,Pi.smul_apply,Pi.smul_apply]
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_smul_le _ _).trans ?_)
    ((natDegree_smul_le _ _).trans ?_))
  · rw [off,Finset.sum_apply]
    apply natDegree_sum_le_of_forall_le
    intro l hl
    rw [Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
    refine natDegree_mul_le.trans ?_
    have hs : (unitAt i r - unitAt l r).natDegree ≤ 0 := by
      exact (natDegree_sub_le _ _).trans (by simp only [unit_deg, max_self, le_refl])
    exact (Nat.add_le_add (couple_deg hn hu i l (mem_erase.mp hl).1) hs).trans (le_of_eq (add_zero _))
  · rw [Pi.smul_apply,smul_eq_mul]
    refine natDegree_mul_le.trans ?_
    rw [unit_deg,add_zero]
    exact (natDegree_derivative_le _).trans (Nat.sub_le _ _)

lemma matrix_bounded (hn : D ≠ 0) (hu : ∀ i l, l ≠ i → u i l * (B l - B i) = D)
    (j : ℕ) : bounded (matrix B D u j) D.natDegree := by
  intro n f hf
  apply band_iff.mpr
  intro r
  change ((∑ i, f i • column B D u j i) r).natDegree ≤ _
  rw [Finset.sum_apply]
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [Pi.smul_apply,smul_eq_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add (band_iff.mp hf i) (column_deg hn hu _ i _))

end
end FullMoment.Connection

namespace FullMoment.Connection
open Polynomial Finset FullMoment.Forms FullMoment.Affine
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι] {B : ι → RingT} {D : RingT} {u : ι → ι → RingT}
    {V : Type} [AddCommGroup V] [Module K V] {Φ : ℕ → ℕ → BiPoly →ₗ[K] V}

def reprVec (B : ι → RingT) : (ι → RingT) →ₗ[RingT] BiPoly where
  toFun f := ∑ i, C (f i) * omitOne B i
  map_add' f g := by simp only [Pi.add_apply,map_add,add_mul,sum_add_distrib]
  map_smul' a f := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,map_mul,
      Polynomial.smul_eq_C_mul,mul_sum,mul_assoc]

lemma reprVec_K (B : ι → RingT) (a : K) (f : ι → RingT) :
    reprVec B (a • f) = a • reprVec B f :=
  ((reprVec B).restrictScalars K).map_smul _ _

lemma gen_repr (B : ι → RingT) (Φ : ℕ → ℕ → BiPoly →ₗ[K] V) (j : ℕ) (f : ι → RingT) :
    gen B Φ j f = Φ j 0 (reprVec B f) := by
  change _ = Φ j 0 (∑ i, C (f i) * omitOne B i)
  rw [map_sum]
  rfl

lemma repr_unit (B : ι → RingT) (i : ι) : reprVec B (unitAt i) = omitOne B i := by
  change (∑ l, C (unitAt i l) * omitOne B l) = _
  rw [sum_eq_single i]
  · simp [unitAt]
  · intro l _ hl
    simp [unitAt,hl]
  · simp

lemma repr_off (hu : ∀ i l, l ≠ i → u i l * (B l - B i) = D)
    (i : ι) : reprVec B (off B u i) = C D * moving B i := by
  rw [off,map_sum,moving_eq,mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hli := (mem_erase.mp hl).1
  rw [map_smul,map_sub,repr_unit,repr_unit,Polynomial.smul_eq_C_mul,
    ← omit_diff B i l hli,← hu i l hli,couple,map_mul,map_mul]
  ring

lemma repr_column (hu : ∀ i l, l ≠ i → u i l * (B l - B i) = D)
    (j : ℕ) (i : ι) (a : RingT) :
    reprVec B (a • column B D u j i) =
    (1/2:K) • (C D * (C a * moving B i)) -
    ((j:K)+1) • (C (derivative D * a) * omitOne B i) := by
  rw [map_smul,column,map_sub,reprVec_K,reprVec_K,repr_off hu,map_smul,
    repr_unit,Polynomial.smul_eq_C_mul,Polynomial.smul_eq_C_mul,mul_sub,
    mul_smul_comm,mul_smul_comm,map_mul C]
  rw [mul_left_comm (C a) (C D),mul_left_comm (C a) (C (derivative D)),
    mul_assoc (C (derivative D))]

lemma matrix_phi (hp : PhiRelations Φ (biRoots B) D)
    (hu : ∀ i l, l ≠ i → u i l * (B l - B i) = D) (j : ℕ) (f : ι → RingT) :
    gen B Φ (j+1) (diff D (matrix B D u j) f) = 0 := by
  have he : diff D (matrix B D u j) f =
      D • (fun i => derivative (f i)) + ∑ i, f i • column B D u j i := rfl
  rw [he,map_add,gen_w hp,map_sum]
  change (∑ i, Φ j 0 (C (derivative (f i))*omitOne B i)) + _ = _
  rw [← sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [gen_repr,repr_column hu,map_sub,map_smul,map_smul,hp.w,← add_sub_assoc,
    move_phi hp,sub_self]

theorem finite_phi (hp : PhiRelations Φ (biRoots B) D) (hn : D ≠ 0)
    (hb : Function.Injective B) (he : 0 < Fintype.card ι) (hd : ∀ i, delta B i ∣ D) :
    ∃ T : Submodule K V, FiniteDimensional K T ∧
    Module.finrank K T ≤ Fintype.card ι * (D.natDegree+1) ∧ ∀ j m q, Φ j m q ∈ T := by
  obtain ⟨u,hu⟩ := multiplier hd
  let A := matrix B D u
  let p := fun j => gen B Φ (j+1)
  obtain ⟨T,hT,hbT,ht⟩ := saturation D hn le_rfl p (fun j => gen_w hp (j+1))
    A (matrix_bounded hn hu) (matrix_phi hp hu)
  refine ⟨T,hT,hbT,gen_all hp hb he hd T ?_⟩
  intro j f
  rw [← gen_w hp]
  exact ht _ _

end
end FullMoment.Connection

namespace FullMoment
open FullMoment.Forms FullMoment.Germ TgfqtLongProof.EvalSum Module
open scoped Classical
noncomputable section

variable {ι J : Type} [Fintype ι] [Fintype J] {B : ι → Polynomial K} {D : Polynomial K}
    {b : J → K} {W : J → Index (Fin 6)}

theorem polynomial_dimension (hb : Function.Injective B) (he : 0 < Fintype.card ι)
    (hn : D ≠ 0) (hd : ∀ i, Connection.delta B i ∣ D)
    (e : Forms.Order (Fin 6)) (hP : phaseForm b W = sixOver B D) :
    FiniteDimensional K (polynomialClasses sixMask ∅ b W e) ∧
      finrank K (polynomialClasses sixMask ∅ b W e) ≤ Fintype.card ι * (D.natDegree+1) := by
  obtain ⟨Φ,hΦ,hspan⟩ := polynomialClasses_six e hP
  obtain ⟨T,hT,hbT,ht⟩ := Connection.finite_phi hΦ hn hb he hd
  let U : Submodule K (Raw (Fin 6) (Fintype.card (Fin 6)) ⧸
    daggerBoundaries sixMask ∅ b W e (Fintype.card (Fin 6))) := T
  have : FiniteDimensional K U := hT
  have hle : polynomialClasses sixMask ∅ b W e ≤ U := by
    refine hspan.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨j,m,q,rfl⟩
    exact ht _ _ _
  exact ⟨Submodule.finiteDimensional_of_le hle,(Submodule.finrank_mono hle).trans hbT⟩

theorem ranks_of_lower (hb : Function.Injective B) (he : 0 < Fintype.card ι)
    (hn : D ≠ 0) (hd : ∀ i, Connection.delta B i ∣ D)
    (e : Forms.Order (Fin 6)) (hP : phaseForm b W = sixOver B D)
    (hc : ClearBelow sixMask ∅ b W e 5) (hf : FiniteDimensional K (daggerH sixMask ∅ b W e 5))
    (hl : finrank K (daggerH sixMask ∅ b W e 5) ≤ Fintype.card ι) :
    RanksFor (sixOver B D) (Fintype.card ι * (D.natDegree+1)) (Fintype.card ι) := by
  obtain ⟨f,r⟩ := polynomial_dimension hb he hn hd e hP
  exact ⟨J,inferInstance,b,W,e,hP,hc,f,r,hf,hl⟩

end
end FullMoment
