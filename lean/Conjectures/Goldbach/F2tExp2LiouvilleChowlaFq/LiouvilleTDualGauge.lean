import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleDilatedGauge
import Conjectures.Goldbach.F2tExp2QuadAnfSarnak.Upstream.Part30aGlobalWalshU2FqSlice1

namespace LiouvilleTDualGauge

open Polynomial Finset
open Char2Chowla.Part1 Char2Chowla.Part27a1 Char2Chowla.Part27a3A
open Char2Chowla.Part27b2C Char2Chowla.Part29a Char2Chowla.Part30a
open LiouvilleDilatedGauge
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The bit representing an integer sign. -/
def signBit (z : ℤ) : ZMod 2 := if z = 1 then 0 else 1

theorem signZ2_signBit {z : ℤ} (hz : |z| = 1) : signZ2 (signBit z) = z := by
  rcases abs_choice z with h | h
  · have hz' : z = 1 := h.symm.trans hz
    subst z; decide
  · have hz' : z = -1 := by omega
    subst z; decide

/-- Any sign annihilated by three multiplicative differences is an ANF phase of degree at most two. -/
theorem quadraticPhase_of_threeShift {G : Type*} [AddCommGroup G] (f : G → ℤ)
    (hf : ∀ x, |f x| = 1) (h3 : ∀ a b c x, deltaList [a,b,c] f x = 1) :
    ANFDegreeLeK 2 (fun x => signBit (f x)) := by
  intro ds x
  let l : List G := [ds 0, ds 1, ds 2]
  have hsh (ε : Fin 3 → Bool) : bitShiftSum l ε = ∑ i : Fin 3, if ε i then ds i else 0 := by
    unfold bitShiftSum
    apply sum_congr rfl
    intro i _
    fin_cases i <;> rfl
  have h := h3 (ds 0) (ds 1) (ds 2) x
  rw [deltaList_eq_prod_bits] at h
  change (∏ ε : Fin 3 → Bool, f (x + bitShiftSum l ε)) = 1 at h
  simp_rw [hsh] at h
  have hs : signZ2 (∑ ε : Fin 3 → Bool, signBit (f (x + ∑ i : Fin 3, if ε i then ds i else 0))) = 1 := by
    rw [← prod_signZ2_K]
    simpa only [signZ2_signBit (hf _)] using h
  by_contra hne
  have hbad : signZ2 (∑ ε : Fin 3 → Bool, signBit (f (x + ∑ i : Fin 3, if ε i then ds i else 0))) = -1 := by
    simp [signZ2, hne]
  omega

theorem dilQuadSign_sq (P M b u : K[X]) (x : K[X] × K[X]) :
    dilQuadSign P M (b^2) u x = 1 := by
  have ho : split1K (b^2) = 0 := by
    rw [sq, split1_mul_K, mul_comm (split0K b), CharTwo.add_self_eq_zero]
  unfold dilQuadSign
  split_ifs with hP
  · let _ : Fact (Irreducible P) := ⟨hP⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    simp [dilQuadPhaseAux, ho, dilQuadTerm, signZ2_zero]
  · rfl

/-- The same gauge after the Part29 T-dual affine change of coordinates. -/
noncomputable def localGauge (P M d u : K[X]) (γ : K) (b : Bool) (c x : K[X] × K[X]) : ℤ :=
  dilQuadSign P M d u (tdualAffineK γ b c x)

theorem localGauge_three (P M d u : K[X]) (γ : K) (b : Bool) (c a₁ a₂ a₃ x : K[X] × K[X]) :
    deltaList [a₁,a₂,a₃] (localGauge P M d u γ b c) x = 1 := by
  unfold localGauge
  rw [deltaList_comp_tdualAffineK]
  exact deltaList_three_dilQuadSign_eq_one _ _ _ _ _ _ _ _

/-- All singletons at the same prime recombine into one existing T-dual factor. -/
theorem common_prime_product {P M : K[X]} {U : Finset K[X]} (hU : U.Nonempty)
    (d m : K[X] → K[X]) (γ : K) (b : Bool) (c x : K[X] × K[X])
    (hP : Irreducible P) (hd : ∀ u ∈ U, (d u).Monic) (hn : ∀ u ∈ U, ¬P ∣ d u)
    (hm : ∀ u ∈ U, P ∣ m u) (hM : ∀ u ∈ U, d u * m u = M)
    (hdiv : ∀ u ∈ U, d u ∣ frobNormMapK (tdualAffineK γ b c x) + u) :
    (∏ u ∈ U, chiDilSingleP (m u) (d u) u P (tdualAffineK γ b c x)) =
      chiMultiPK_tdual γ b c M U P x * ∏ u ∈ U, localGauge P M (d u) u γ b c x := by
  calc
    _ = ∏ u ∈ U, (chiMultiPK M {u} P (tdualAffineK γ b c x) *
          localGauge P M (d u) u γ b c x) := by
      apply prod_congr rfl
      intro u hu
      rw [chiDilSingleP_eq_undilated_mul_quad hP (hd u hu) (hn u hu) (hm u hu) (hdiv u hu), hM u hu]
      rfl
    _ = _ := by rw [prod_mul_distrib, prod_chiMultiPK_singleton _ hU]; rfl

/-- A finite product of T-dual gauges with unrelated primes, moduli and affine maps
has a single phase of algebraic normal-form degree at most two. -/
theorem finite_gauges_anf {ι : Type*} (s : Finset ι) (P M d u : ι → K[X])
    (γ : ι → K) (b : ι → Bool) (c : ι → K[X] × K[X]) :
    ∃ Φ : K[X] × K[X] → ZMod 2, ANFDegreeLeK 2 Φ ∧
      ∀ x, (∏ i ∈ s, localGauge (P i) (M i) (d i) (u i) (γ i) (b i) (c i) x) = signZ2 (Φ x) := by
  let f := fun x => ∏ i ∈ s, localGauge (P i) (M i) (d i) (u i) (γ i) (b i) (c i) x
  have hb : ∀ x, |f x| = 1 := by
    intro x
    simp [f, Finset.abs_prod, localGauge, abs_dilQuadSign]
  refine ⟨fun x => signBit (f x), quadraticPhase_of_threeShift f hb ?_, fun x => (signZ2_signBit (hb x)).symm⟩
  intro a₁ a₂ a₃ x
  unfold f
  rw [deltaList_finset_prod]
  simp only [localGauge_three, prod_const_one]

end LiouvilleTDualGauge
