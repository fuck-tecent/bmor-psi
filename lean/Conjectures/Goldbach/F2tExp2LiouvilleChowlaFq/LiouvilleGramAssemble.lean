import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleGramSingle
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleSharpProduct
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleRowAssembly

namespace LiouvilleGramAssemble
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b2C
open Char2Chowla.Part29a Char2Chowla.Part29b LiouvilleMaskedPeriod LiouvilleUniformDual
open LiouvilleUniformDualBox LiouvilleGramBoxes LiouvilleGramSingle LiouvilleFibreQuotient
open LiouvilleSharpKernel LiouvilleSharpProduct
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private theorem group_cols {L : ℕ} (h : Fin L → K[X]) (hi : Function.Injective h)
    (f : K[X] → K[X] → ℤ) :
    (∏ i, f (split0K (h i)) (split1K (h i))) = ∏ u ∈ uShiftsK h, ∏ v ∈ vShiftsAtK h u, f u v := by
  have hm : ∀ i ∈ (univ : Finset (Fin L)), split0K (h i) ∈ uShiftsK h :=
    fun i _ => mem_image.mpr ⟨i,mem_univ _,rfl⟩
  rw [← prod_fiberwise_of_maps_to hm]
  apply prod_congr rfl
  intro u _
  unfold vShiftsAtK
  rw [prod_image]
  · exact prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  · intro i hI j hJ eq
    apply hi
    rw [frobenius_split_exists_K (h i),frobenius_split_exists_K (h j),
      (mem_filter.mp hI).2,(mem_filter.mp hJ).2, show split1K (h i) = split1K (h j) from eq]

private noncomputable def indexAt {L : ℕ} (h : Fin L → K[X]) (t : Fin L) (u v : K[X]) : Fin L :=
  if H : ∃ i, split0K (h i) = u ∧ split1K (h i) = v then H.choose else t

private theorem indexAt_prop {L : ℕ} (h : Fin L → K[X]) (t : Fin L) {u v : K[X]}
    (hv : v ∈ vShiftsAtK h u) :
    split0K (h (indexAt h t u v)) = u ∧ split1K (h (indexAt h t u v)) = v := by
  obtain ⟨i,hi,hv⟩ := mem_image.mp hv
  have H : ∃ i, split0K (h i) = u ∧ split1K (h i) = v := ⟨i,(mem_filter.mp hi).2,hv⟩
  simp only [indexAt,dite_eq_left H]
  exact H.choose_spec

private theorem indexAt_val {L : ℕ} (h : Fin L → K[X]) (hi : Function.Injective h)
    (t i : Fin L) : indexAt h t (split0K (h i)) (split1K (h i)) = i := by
  have hp := indexAt_prop h t (u := split0K (h i)) (v := split1K (h i))
    (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩)
  apply hi
  calc
    _ = _ := frobenius_split_exists_K (h (indexAt h t (split0K (h i)) (split1K (h i))))
    _ = _ := by rw [hp.1,hp.2]
    _ = _ := (frobenius_split_exists_K (h i)).symm

set_option maxHeartbeats 1200000 in
/-- A compatible denominator at every column and a verified fixed infinite-place sign
at every masked component suffice for the physical Gram box bound. -/
theorem box_of_signs {L k j : ℕ} (t : Fin L) (h d : Fin L → K[X]) (hi : Function.Injective h)
    (hd : ∀ i, (d i).Monic) {c : K} (hc : c ≠ 0) {F F' : K[X]} (base D : K[X])
    (hdX : ∀ i, d i*X ∣ D)
    (hlc : ∀ b : Bool, ∀ u ∈ uShiftsK h, (condPolyK F F' b u).leadingCoeff = c)
    (S S₀ : TDualAdmissibleSplitK h c F F' k j)
    (hR : S.R = D^2*S₀.R)
    (hdiv : ∀ b : Bool, ∀ i, d i ∣ condPolyK F F' b (split0K (h i)))
    (ε : Bool → Fin L → ℤ) (hε : ∀ b i, |ε b i| ≤ 1)
    (hs : ∀ x ∈ subBoxK ((k+1)/2) (k/2) 0, ∀ b : Bool, ∀ i,
      SignOn (d i) (condPolyK F F' b (split0K (h i))) base (split1K (h i)) c (ε b i) x) :
    |(box h d F F' base k : ℝ)| ≤ tdualSplitVdCRhsK S * (qK K:ℝ)^k := by
  let U := (univ : Finset Bool) ×ˢ uShiftsK h
  let Z := D*S₀.R
  let J (s : Bool × K[X]) (v : K[X]) := indexAt h t s.2 v
  let G (s : Bool × K[X]) := condPolyK F F' s.1 s.2
  let W (s : Bool × K[X]) (v : K[X]) := maskedOriginal (d (J s v)) (G s) base v
  let a (s : Bool × K[X]) (v : K[X]) := amp (d (J s v)) (G s) base v Z c (ε s.1 (J s v))
  let e (s : Bool × K[X]) (v : K[X]) := effective (d (J s v)) (G s)
  have heD (s : Bool × K[X]) (v : K[X]) : e s v ∣ D := by
    apply dvd_trans _ (hdX (J s v))
    unfold e effective
    split_ifs
    · exact dvd_refl _
    · exact dvd_mul_right _ _
  have hdD (i : Fin L) : d i ∣ D := (dvd_mul_right (d i) X).trans (hdX i)
  have hstep : S.R = D*Z := by rw [hR]; dsimp [Z]; ring
  have hzS : Z ∣ S.R := hstep ▸ dvd_mul_left Z D
  have hfac (s : Bool × K[X]) {v : K[X]} (hv : v ∈ vShiftsAtK h s.2) : d (J s v) ∣ G s := by
    have H := hdiv s.1 (J s v)
    rw [(indexAt_prop h t hv).1] at H
    exact H
  have hmon (s : Bool × K[X]) (hs : s ∈ U) : (C c⁻¹*G s).Monic :=
    monic_C_inv_mul_of_leadingCoeff hc (hlc s.1 s.2 (mem_product.mp hs).2)
  have hfull (s : Bool × K[X]) (hs : s ∈ U) : sqfullPartK (C c⁻¹*G s) ∣ S₀.R := by
    rcases s with ⟨b,u⟩
    have hu := (mem_product.mp hs).2
    cases b
    · exact S₀.hsqfR0 _ hu
    · exact S₀.hsqfR1 _ hu
  have hrad (P : K[X]) (hP : Irreducible P) : P∣Z ↔ P∣S.R := by
    rw [hR]
    change P ∣ D*S₀.R ↔ P ∣ D^2*S₀.R
    simp only [hP.prime.dvd_mul, pow_two, or_self]
  have hsum : box h d F F' base k = ∑ x ∈ subBoxK ((k+1)/2) (k/2) 0,
      ∏ s ∈ U, ∏ v ∈ vShiftsAtK h s.2, W s v x := by
    unfold box
    apply sum_congr rfl
    intro x _
    have hg (b : Bool) : (∏ u ∈ uShiftsK h, ∏ v ∈ vShiftsAtK h u, W (b,u) v x) =
        ∏ i, maskedOriginal (d i) (condPolyK F F' b (split0K (h i))) base (split1K (h i)) x := by
      rw [← group_cols h hi]
      apply prod_congr rfl
      intro i _
      simp only [W,J,indexAt_val h hi t,G]
    unfold gramTerm
    have hdf : ∀ i, d i ∣ F + split0K (h i) := hdiv false
    have hdg : ∀ i, d i ∣ F' + split0K (h i) := hdiv true
    rw [masked_column h d hd, masked_column h d hd, ite_eq_left hdf, ite_eq_left hdg]
    change _ = ∏ s ∈ (univ : Finset Bool) ×ˢ uShiftsK h, ∏ v ∈ vShiftsAtK h s.2, W s v x
    rw [prod_product, Fintype.prod_bool,hg true,hg false,mul_comm]
    rfl
  rw [hsum]
  apply LiouvilleSharpProduct.bound hc base hlc S e W a
  · exact fun s _ v _ x => amp_abs _ _ _ _ _ _ (hε _ _) x
  · intro s hs v hv
    apply amp_period (hd _) (heD s v) ((hdD _).trans (hstep ▸ dvd_mul_right _ _)) (hstep ▸ dvd_refl _) _ _
    have hm := hmon s hs
    have heq := effective_mul_modulus (hd _) (hfac s hv) c⁻¹
    have hq : modulus (d (J s v)) (G s) c ∣ C c⁻¹*G s :=
      ⟨e s v,heq.symm.trans (mul_comm _ _)⟩
    exact (sqfullPart_dvd_of_dvd hm.ne_zero hq).trans ((hfull s hs).trans (dvd_mul_left _ _))
  · intro x hx s hsu v hv
    have hp := indexAt_prop h t hv
    have hsign := hs x hx s.1 (J s v)
    change SignOn _ (condPolyK F F' _ (split0K (h (indexAt h t s.2 v)))) _
      (split1K (h (indexAt h t s.2 v))) _ _ _ at hsign
    rw [hp.1,hp.2] at hsign
    have hF := factor hc (hd (J s v)) (hfac s hv) (hmon s hsu)
      ((heD s v).trans (dvd_mul_right D S₀.R)) _ x hsign
    rw [LiouvilleRowAssembly.good_congr_mod hrad,prod_mul_distrib] at hF
    change W s v x = a s v x * _ * _
    exact hF.trans (mul_assoc _ _ _).symm

end LiouvilleGramAssemble
