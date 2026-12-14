import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series01
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series06
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series07
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series11
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series18
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series20
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series33
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series35
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series36
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.RingTheory.PowerSeries.Trunc

private theorem normalizePolynomialLCM {L : Type*} [CommMonoidWithZero L] [NormalizedGCDMonoid L] (f g : L) :
    normalize (lcm f g) = lcm f g := normalize_lcm f g

-- Adapted for this bundle from SuperPolyChar2.Part41eFrozenRows. See entry for licenses and changes.
section Part41eFrozenRows
namespace SuperPolyChar2.Part41e

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a2A GoldbachF2tExp2CorrAux.Part27a2B
open GoldbachF2tExp2CorrAux.Part27a3A GoldbachF2tExp2CorrAux.Part27a3B GoldbachF2tExp2CorrAux.Part27b2A
open GoldbachF2tExp2CorrAux.Part27b2C SuperPolyChar2.Part34
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
noncomputable def freezeMod {k : ℕ} (D : Fin k → K[X]) : K[X] :=
  X^2 * ∏ i, (sqfullPartK (D i))^2

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem freeze_degree {k H : ℕ} (D : Fin k → K[X])
    (hD : ∀ i, (sqfullPartK (D i)).natDegree ≤ H) :
    (freezeMod D).natDegree ≤ 2+2*k*H := by
  classical
  have hm (i) : ((sqfullPartK (D i))^2).Monic := (sqfullPartK_monic _).pow _
  rw [freezeMod, natDegree_mul (pow_ne_zero _ X_ne_zero)
    (Polynomial.monic_prod_of_monic _ _ (fun i _ => hm i)).ne_zero,
    natDegree_prod_of_monic _ _ (fun i _ => hm i),natDegree_pow,natDegree_X]
  have hsum := Finset.sum_le_sum (s := (univ : Finset (Fin k)))
    (f := fun i => ((sqfullPartK (D i))^2).natDegree) (g := fun _ => 2*H)
    (fun i _ => by rw [(sqfullPartK_monic (D i)).natDegree_pow]; nlinarith [hD i])
  simp at hsum
  simp only [natDegree_pow, mul_one]
  nlinarith

set_option maxHeartbeats 4000000 in
private theorem split_square_dvd {A B : K[X]} (h : A^2 ∣ B) :
    A ∣ (splitPairK B).1 ∧ A ∣ (splitPairK B).2 := by
  obtain ⟨v,rfl⟩ := h
  change A ∣ split0K (A^2*v) ∧ A ∣ split1K (A^2*v)
  rw [split0K_mul_sq,split1K_mul_sq]
  exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩

set_option maxHeartbeats 4000000 in
theorem squarefull_factor_on_class {k : ℕ} (D : Fin k → K[X]) (i : Fin k) (U v : K[X]) :
    chiSingleHcanK (D i) 0 (splitPairK (U+freezeMod D*v)) =
    chiSingleHcanK (D i) 0 (splitPairK U) := by
  have hd : (sqfullPartK (D i))^2 ∣ freezeMod D*v :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun j => (sqfullPartK (D j))^2) (mem_univ i)) _) _
  rw [splitPairK_add]
  exact chiSingleHcanK_periodic (dvd_refl _) _ _ (split_square_dvd hd).1 (split_square_dvd hd).2

set_option maxHeartbeats 4000000 in
theorem odd_row_on_class {k d : ℕ} (D : Fin k → K[X]) (i : Fin k) (U v : K[X])
    (hmon : (D i).Monic) (hdeg : (D i).natDegree = d) (hd : 1 ≤ d)
    (hU : (U+freezeMod D*v).natDegree ≤ d) :
    muK ((U+freezeMod D*v)^2+X*(D i)^2) =
      oddInfSignK K d * chiSingleHcanK (D i) 0 (splitPairK U) *
        ∏ P ∈ irredSuppK (sqfreePartK (D i)), chiMultiPK (D i) {0} P (splitPairK (U+freezeMod D*v)) := by
  let V := U+freezeMod D*v
  have h := single_crt_split_of_sign_K (M := D i) (u := 0) hmon (splitPairK V) (oddInfSignK K d)
  simp only [frobNormMapK_splitPairK,add_zero] at h
  have hf := h (fun W hcop hW => muK_frob_single_odd hd hU hmon hdeg hcop hW)
  dsimp only [V] at hf
  rwa [squarefull_factor_on_class] at hf

set_option maxHeartbeats 4000000 in
theorem axis_product_on_class {k d : ℕ} (π : K[X]) (G : Fin k → K[X]) (w₀ v : K[X])
    (hπ : Irreducible π) (hπm : π.Monic) (hG : ∀ i, (G i).Monic)
    (hd : 1 ≤ d) (hdeg : ∀ i, (π * G i).natDegree = 2*d+1)
    (hgood : ∀ i, ¬π ∣ SuperPolyChar2.Part32a.axisD π (G i))
    (hw : (π * (w₀ + freezeMod (fun j => SuperPolyChar2.Part32a.axisD π (G j))*v)).natDegree ≤ d) :
    let D := fun j => SuperPolyChar2.Part32a.axisD π (G j)
    let U := fun j => SuperPolyChar2.Part32a.axisE π (G j)+π*w₀
    let R := freezeMod D
    (∏ i, muK (G i + π*(w₀+R*v)^2)) =
      (∏ i, -oddInfSignK K d * chiSingleHcanK (D i) 0 (splitPairK (U i))) *
      ∏ i, ∏ P ∈ irredSuppK (sqfreePartK (D i)),
        chiMultiPK (D i) {0} P (splitPairK (U i + R*(π*v))) := by
  classical
  dsimp only
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  let D := fun j => SuperPolyChar2.Part32a.axisD π (G j)
  let E := SuperPolyChar2.Part32a.axisE π (G i)
  let R := freezeMod D
  have hp := SuperPolyChar2.Part32a.axisD_monic_and_deg_of_odd_prod hπm (hG i) (hdeg i)
  have he : E+π*(w₀+R*v) = (E+π*w₀)+R*(π*v) := by ring
  have hU : ((E+π*w₀)+R*(π*v)).natDegree ≤ d := by
    rw [←he]
    exact (Polynomial.natDegree_add_le ..).trans (max_le hp.2.2 hw)
  have hrow := odd_row_on_class D i (E+π*w₀) (π*v) hp.1 hp.2.1 hd hU
  rw [SuperPolyChar2.Part32a.muK_axis_case1 hπ (hgood i)]
  change -muK ((E+π*(w₀+R*v))^2+X*(D i)^2) = _
  rw [he,hrow]
  ring

end SuperPolyChar2.Part41e

end Part41eFrozenRows

-- Adapted for this bundle from SuperPolyChar2.Part41gMarkedFactors. See entry for licenses and changes.
section Part41gMarkedFactors
namespace SuperPolyChar2.Part41g

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a3A GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part41a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
noncomputable def unmarked (D P : K[X]) := (irredSuppK (sqfreePartK D)).erase P

set_option maxHeartbeats 4000000 in
private noncomputable def rowEntry (D P c U : K[X]) (j : ↥(unmarked D P)) : PrimeFactor K where
  prime := j.1
  conductor := D
  shifts := {0}
  slope := c
  offset := U
  irreducible := irreducible_of_mem_irredSuppK (Finset.mem_of_mem_erase j.2)

set_option maxHeartbeats 4000000 in
noncomputable def rowBin (m : ℕ) (D P c U : K[X]) : Bin (degreeLT K m) :=
  polynomialBin m (∏ p ∈ unmarked D P, p) univ (rowEntry D P c U)
    (fun j _ => Finset.dvd_prod_of_mem id j.2)

set_option maxHeartbeats 4000000 in
theorem rowBin_value (m : ℕ) (D P c U : K[X]) (x : degreeLT K m) :
    (rowBin m D P c U).mask x * (rowBin m D P c U).phase x =
    ∏ p ∈ unmarked D P, (chiMultiPK D {0} p (splitPairK (U+c*x.1)) : ℝ) := by
  classical
  unfold rowBin
  rw [polynomialBin_factorization]
  exact (Finset.prod_subtype (unmarked D P) (fun _ => Iff.rfl)
    (fun p : K[X] => (chiMultiPK D {0} p (splitPairK (U+c*x.1)) : ℝ))).symm

variable {k : ℕ} (i₀ : Fin k) (D P U : Fin k → K[X]) (c : K[X])
    (hirr : ∀ i, Irreducible (P i))

set_option maxHeartbeats 4000000 in
private noncomputable def markerEntry (i : Fin k) : PrimeFactor K :=
  ⟨P i, D i, {0}, c, U i, hirr i⟩

set_option maxHeartbeats 4000000 in
noncomputable def otherMarkerBin (m : ℕ) : Bin (degreeLT K m) :=
  polynomialBin m (∏ i ∈ univ.erase i₀, P i) (univ.erase i₀) (markerEntry D P U c hirr)
    (fun _ hi => Finset.dvd_prod_of_mem P hi)

set_option maxHeartbeats 4000000 in
private theorem withBins_list_value {G : Type*} [AddCommGroup G] (bs : List (Bin G)) (f : G → ℝ) (x : G) :
    withBins bs f x = (bs.map (fun b => b.mask x * b.phase x)).prod * f x := by
  induction bs with
  | nil => simp [withBins]
  | cons b bs ih => simp only [withBins,List.map_cons,List.prod_cons,ih]; ring

set_option maxHeartbeats 4000000 in
noncomputable def markedBins (m : ℕ) : List (Bin (degreeLT K m)) :=
  (List.finRange k).map (fun i => rowBin m (D i) (P i) c (U i)) ++
    [otherMarkerBin i₀ D P U c hirr m]

set_option maxHeartbeats 4000000 in
@[simp] theorem markedBins_length (m : ℕ) :
    (markedBins i₀ D P U c hirr m).length = k+1 := by simp [markedBins]

set_option maxHeartbeats 4000000 in
theorem markedBins_value (m : ℕ)
    (hmark : ∀ i, P i ∈ irredSuppK (sqfreePartK (D i))) (x : degreeLT K m) :
    withBins (markedBins i₀ D P U c hirr m)
      (fun y => (chiMultiPK (D i₀) {0} (P i₀) (splitPairK (U i₀+c*y.1)) : ℝ)) x =
    ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)),
      (chiMultiPK (D i) {0} p (splitPairK (U i+c*x.1)) : ℝ) := by
  classical
  let f := fun (i : Fin k) (p : K[X]) => (chiMultiPK (D i) {0} p (splitPairK (U i+c*x.1)) : ℝ)
  have hm : (otherMarkerBin i₀ D P U c hirr m).mask x *
      (otherMarkerBin i₀ D P U c hirr m).phase x = ∏ i ∈ univ.erase i₀, f i (P i) := by
    exact polynomialBin_factorization m _ (univ.erase i₀) (markerEntry D P U c hirr)
      (fun _ hi => Finset.dvd_prod_of_mem P hi) x
  rw [withBins_list_value]
  simp only [markedBins,List.map_append,List.map_map,List.map_cons,List.map_nil,List.prod_append,
    List.prod_cons,List.prod_nil,mul_one,Function.comp_def,rowBin_value,hm,← Fin.prod_univ_def]
  change ((∏ i, ∏ p ∈ unmarked (D i) (P i), f i p) *
    (∏ i ∈ univ.erase i₀, f i (P i))) * f i₀ (P i₀) = _
  rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i₀), ←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_erase_mul _ _ (hmark i)

set_option maxHeartbeats 4000000 in
theorem oneBin_value (m : ℕ) (D P c U : K[X]) (hmark : P ∈ irredSuppK (sqfreePartK D))
    (x : degreeLT K m) :
    withBins [rowBin m D P c U]
      (fun y => (chiMultiPK D {0} P (splitPairK (U+c*y.1)) : ℝ)) x =
      ∏ p ∈ irredSuppK (sqfreePartK D), (chiMultiPK D {0} p (splitPairK (U+c*x.1)) : ℝ) := by
  simp only [withBins]
  rw [←mul_assoc,rowBin_value]
  exact Finset.prod_erase_mul _ _ hmark

omit [Fintype K] [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem row_modulus_spec {D P Q : K[X]} (hmon : D.Monic)
    (hP : P ∈ irredSuppK (sqfreePartK D)) (hQm : Q.Monic) (hQi : Irreducible Q)
    (hexcl : Q ∉ unmarked D P) :
    let B := ∏ p ∈ unmarked D P, p
    B.Monic ∧ B.natDegree+P.natDegree ≤ D.natDegree ∧ IsCoprime B Q := by
  classical
  let S := sqfreePartK D
  have hSm := sqfreePartK_monic D
  have hm (p) (hp : p ∈ unmarked D P) := monic_of_mem_irredSuppK (Finset.mem_of_mem_erase hp)
  refine ⟨Polynomial.monic_prod_of_monic _ _ hm, ?_, ?_⟩
  · rw [Polynomial.natDegree_prod_of_monic _ _ hm]
    apply (Part41d.row_bin_budget hSm.ne_zero hP).trans
    exact Polynomial.natDegree_le_of_dvd
      (show S ∣ D from ⟨sqfullPartK D, monic_eq_sqfreePartK_mul_sqfullPartK hmon⟩) hmon.ne_zero
  · apply IsCoprime.prod_left
    intro p hp
    have hirr := irreducible_of_mem_irredSuppK (Finset.mem_of_mem_erase hp)
    apply hirr.coprime_iff_not_dvd.mpr
    intro h
    exact hexcl ((monic_prime_dvd_prime_eq (hm p hp) hQm
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hQi) h) ▸ hp)

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem other_modulus_spec {k T : ℕ} (i₀ : Fin k) (P : Fin k → K[X])
    (hmon : ∀ i, (P i).Monic) (hprime : ∀ i, Irreducible (P i))
    (hdist : Function.Injective P) (hd : ∀ i, (P i).natDegree=T) :
    let B := ∏ i ∈ univ.erase i₀, P i
    B.Monic ∧ B.natDegree = (k-1)*T ∧ IsCoprime B (P i₀) := by
  classical
  refine ⟨Polynomial.monic_prod_of_monic _ _ (fun i _ => hmon i), ?_, ?_⟩
  · rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => hmon i)]
    simp [hd, Finset.card_erase_of_mem]
  · apply IsCoprime.prod_left
    intro i hi
    apply (hprime i).coprime_iff_not_dvd.mpr
    intro h
    exact (Finset.ne_of_mem_erase hi) (hdist (monic_prime_dvd_prime_eq
      (hmon i) (hmon i₀) (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hprime i))
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hprime i₀)) h))

end SuperPolyChar2.Part41g

end Part41gMarkedFactors

-- Adapted for this bundle from SuperPolyChar2.Part41g2ProductEstimate. See entry for licenses and changes.
section Part41g2ProductEstimate
namespace SuperPolyChar2.Part41g

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a3A GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part41a SuperPolyChar2.Part41f SuperPolyChar2.Part39a
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (n : ℕ) : Fintype (degreeLT K n) := fintypeDegreeLTK K n

set_option maxHeartbeats 4000000 in
private theorem withBins_scalar {G : Type*} [AddCommGroup G] (bs : List (Bin G)) (f g : G → ℝ) (x : G) :
    withBins bs (fun y => g y * f y) x = g x * withBins bs f x := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [withBins,ih]; ring

set_option maxHeartbeats 4000000 in
private theorem raw_target {P D : K[X]} (c U : K[X]) {m : ℕ} (x : degreeLT K m) :
    target P D 1 c (splitPairK U) 0 0 x =
      (chiMultiPK D {0} P (splitPairK (U+c*x.1)) : ℝ) := by
  unfold target SuperPolyChar2.Part32b.chiMultiPK_genLam
  congr 2
  apply frobNormMapK_injective
  rw [SuperPolyChar2.Part32b.frobNormMapK_genLamAffineK,
      frobNormMapK_splitPairK,frobNormMapK_splitPairK,frobNormMapK_splitPairK]
  ring

set_option maxHeartbeats 4000000 in
theorem good_marked_product {k T d m J : ℕ} (i₀ : Fin k) (D P U : Fin k → K[X]) (c : K[X])
    (hmon : ∀ i, (D i).Monic) (hd : ∀ i, (D i).natDegree ≤ d)
    (hPm : ∀ i, (P i).Monic) (hPi : ∀ i, Irreducible (P i))
    (hPT : ∀ i, (P i).natDegree = T) (hdist : Function.Injective P)
    (hmark : ∀ i, P i ∈ irredSuppK (sqfreePartK (D i)))
    (hiso : ∀ i, i ≠ i₀ → ¬ P i₀ ∣ D i)
    (hdiv : P i₀ ∣ D i₀) (hsimple : ¬(P i₀)^2 ∣ D i₀) (hc : ¬ P i₀ ∣ c)
    (hbudget : k*T ≤ d) (hm : 2*T ≤ m) (hJ : J ≤ T) (hmargin : d-T+J ≤ m)
    (l : degreeLT K m →+ ZMod 2) (a : ZMod 2) :
    |wAvg (fun x : degreeLT K m => (GoldbachF2tExp2CorrAux.Part1.signZ2 (a+l x):ℝ) *
      ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)),
        (chiMultiPK (D i) {0} p (splitPairK (U i+c*x.1)) : ℝ))|^(8^(if k=1 then 1 else k+1)) ≤
        2/Real.sqrt ((qK K:ℝ)^T) + ((2:ℝ)^(3*(if k=1 then 1 else k+1))-1)*((qK K:ℝ)^J)⁻¹ := by
  classical
  let Q := P i₀
  let _ : Fact (Irreducible Q) := ⟨hPi i₀⟩
  let _ : CharP (AdjoinRoot Q) 2 := charPAdjoinRootK Q
  let _ : Fintype (AdjoinRoot Q) := fintypeAdjoinRootK Q
  let _ : Module (ZMod 2) (AdjoinRoot Q) := AddCommGroup.zmodModule (fun x => by rw [two_nsmul,CharTwo.add_self_eq_zero])
  let bs := if k=1 then [rowBin m (D i₀) Q c (U i₀)] else markedBins i₀ D P U c hPi m
  have hlen : bs.length = if k=1 then 1 else k+1 := by dsimp [bs]; split <;> simp
  have hbs : bs ≠ [] := by intro hz; rw [hz] at hlen; dsimp at hlen; split at hlen <;> omega
  have hunit : IsCoprime c Q := ((hPi i₀).coprime_iff_not_dvd.mpr hc).symm
  have hrow (i : Fin k) :
      ∃ B : K[X], (rowBin m (D i) (P i) c (U i)).subgroup = binSubgroup m B ∧ B ≠ 0 ∧
        IsCoprime ((1*c)*B) Q ∧ J ≤ m-B.natDegree := by
    have he : Q ∉ unmarked (D i) (P i) := by
      by_cases hi : i=i₀
      · subst i
        exact Finset.notMem_erase _ _
      · intro hx
        have hv := ((mem_irredSuppK_iff (sqfreePartK_monic (D i)).ne_zero).mp
          (Finset.mem_of_mem_erase hx)).2.2
        exact hiso i hi (dvd_trans hv ⟨_,monic_eq_sqfreePartK_mul_sqfullPartK (hmon i)⟩)
    obtain ⟨hBm,hBd,hcop⟩ := row_modulus_spec (hmon i) (hmark i) (hPm i₀) (hPi i₀) he
    refine ⟨_,rfl,hBm.ne_zero,by simpa using hunit.mul_left hcop,?_⟩
    rw [hPT] at hBd
    have := hd i
    omega
  have hbins (b) (hb : b ∈ bs) : ∃ B : K[X], b.subgroup = binSubgroup m B ∧ B ≠ 0 ∧
        IsCoprime ((1*c)*B) Q ∧ J ≤ m-B.natDegree := by
    dsimp only [bs] at hb
    split at hb
    · exact (List.mem_singleton.mp hb) ▸ hrow i₀
    · rw [markedBins,List.mem_append] at hb
      rcases hb with hb | hb
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
        exact hrow i
      · have he := List.mem_singleton.mp hb
        subst b
        obtain ⟨hBm,hBd,hcop⟩ := other_modulus_spec i₀ P hPm hPi hdist hPT
        refine ⟨_,rfl,hBm.ne_zero,by simpa using hunit.mul_left hcop,?_⟩
        rw [hBd]
        have hk : 0< k := Nat.pos_of_ne_zero (fun hz => by have := i₀.isLt; omega)
        have he : (k-1)*T+T=k*T := by conv_rhs => rw [show k=(k-1)+1 by omega,Nat.add_mul,one_mul]
        omega
  have H := good_fibre_walsh (P:=Q) (D:=D i₀) (hPm i₀) 1 c (by simpa using hc)
    hdiv hsimple (hPT i₀ ▸ hm) (hPT i₀ ▸ hJ) bs hbs hbins (splitPairK (U i₀)) 0 0 l a
  have he (x : degreeLT K m) :
      withBins bs (target Q (D i₀) 1 c (splitPairK (U i₀)) 0 0) x =
        ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)), (chiMultiPK (D i) {0} p (splitPairK (U i+c*x.1)):ℝ) := by
    simp_rw [show target Q (D i₀) 1 c (splitPairK (U i₀)) 0 0 =
        (fun y : degreeLT K m => (chiMultiPK (D i₀) {0} Q (splitPairK (U i₀+c*y.1)):ℝ)) from funext (raw_target c (U i₀))]
    dsimp only [bs]
    split
    · rename_i hk
      subst k
      have hi : i₀ = 0 := Subsingleton.elim _ _
      simpa [Fin.prod_univ_one, Q, hi] using oneBin_value m (D i₀) (P i₀) c (U i₀) (hmark i₀) x
    · exact markedBins_value i₀ D P U c hPi m hmark x
  simp_rw [show withBins bs (fun x => (GoldbachF2tExp2CorrAux.Part1.signZ2 (a+l x):ℝ) *
      target Q (D i₀) 1 c (splitPairK (U i₀)) 0 0 x) =
      (fun x => (GoldbachF2tExp2CorrAux.Part1.signZ2 (a+l x):ℝ) * ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)),
       (chiMultiPK (D i) {0} p (splitPairK (U i+c*x.1)):ℝ)) from
      funext (fun x => (withBins_scalar ..).trans (congrArg _ (he x)))] at H
  simpa only [hlen,Q,hPT] using H

end SuperPolyChar2.Part41g

end Part41g2ProductEstimate

-- Adapted for this bundle from SuperPolyChar2.Part41n2DilatedFibre. See entry for licenses and changes.
section Part41n2DilatedFibre
namespace SuperPolyChar2.Part41n

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a3A GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part41a SuperPolyChar2.Part41g SuperPolyChar2.Part41f SuperPolyChar2.Part39a
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite37x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


set_option maxHeartbeats 4000000 in
private theorem withBins_value {G : Type*} [AddCommGroup G] (bs : List (Bin G)) (f : G → ℝ) (x : G) :
    withBins bs f x = (bs.map (fun b => b.mask x*b.phase x)).prod * f x := by
  induction bs with
  | nil => simp [withBins]
  | cons b bs ih => simp only [withBins,List.map_cons,List.prod_cons,ih]; ring

set_option maxHeartbeats 4000000 in
private theorem target_eq_raw {P D : K[X]} (c U : K[X]) {m : ℕ} (x : degreeLT K m) :
    target P D 1 c (splitPairK U) 0 0 x = (chiMultiPK D {0} P (splitPairK (U+c*x.1)) : ℝ) := by
  unfold target Part32b.chiMultiPK_genLam
  congr 2
  apply frobNormMapK_injective
  rw [Part32b.frobNormMapK_genLamAffineK,frobNormMapK_splitPairK,frobNormMapK_splitPairK,
    frobNormMapK_splitPairK]
  ring

set_option maxHeartbeats 4000000 in
theorem marked_dilated_walsh {k m J : ℕ} (i₀ : Fin k) (D P U c : Fin k → K[X])
    (hmon : ∀ i, (D i).Monic) (hPm : ∀ i, (P i).Monic) (hir : ∀ i, Irreducible (P i))
    (hinj : Function.Injective P) (hmark : ∀ i, P i ∈ irredSuppK (sqfreePartK (D i)))
    (hiso : ∀ i, i≠i₀ → ¬ P i₀ ∣ D i) (hdiv : P i₀ ∣ D i₀) (hsimple : ¬(P i₀)^2 ∣ D i₀)
    (hc : ¬ P i₀ ∣ c i₀) (hJ : J ≤ (P i₀).natDegree) (hbox : 2*(P i₀).natDegree ≤ m)
    (hrow : ∀ i, (D i).natDegree+J ≤ m+(P i).natDegree)
    (hothers : (∑ i ∈ univ.erase i₀,(P i).natDegree)+J ≤ m)
    (l : degreeLT K m →+ ZMod 2) (a : ZMod 2) :
    |wAvg (fun x : degreeLT K m => (GoldbachF2tExp2CorrAux.Part1.signZ2 (a+l x):ℝ) *
      ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)), (chiMultiPK (D i) {0} p
        (splitPairK (U i+c i*x.1)):ℝ))|^(8^(k+1)) ≤
      2/Real.sqrt ((qK K:ℝ)^(P i₀).natDegree) + ((2:ℝ)^(3*(k+1))-1)*((qK K:ℝ)^J)⁻¹ := by
  classical
  let Q := P i₀
  let _ : Fact (Irreducible Q) := ⟨hir i₀⟩
  let _ : CharP (AdjoinRoot Q) 2 := charPAdjoinRootK Q
  let _ : Fintype (AdjoinRoot Q) := fintypeAdjoinRootK Q
  let _ : Module (ZMod 2) (AdjoinRoot Q) := AddCommGroup.zmodModule
    (fun x => by rw [two_nsmul,CharTwo.add_self_eq_zero])
  let E : Fin k → PrimeFactor K := fun i => ⟨P i,D i,{0},c i,U i,hir i⟩
  let S := univ.erase i₀
  let B := ∏ i ∈ S, P i
  let tail := polynomialBin m B S E (fun i hi => Finset.dvd_prod_of_mem P hi)
  let row := fun i => rowBin m (D i) (P i) (c i) (U i)
  let bs := (List.finRange k).map row ++ [tail]
  have hlen : bs.length=k+1 := by simp [bs]
  have hn : bs≠[] := by intro hz; rw [hz] at hlen; simp at hlen
  have hunit : IsCoprime (c i₀) Q := ((hir i₀).coprime_iff_not_dvd.mpr hc).symm
  have hfits (b : Bin (degreeLT K m)) (hb : b∈ bs) :
      ∃ Y : K[X], b.subgroup = binSubgroup m Y ∧ Y≠0 ∧ IsCoprime ((1*c i₀)*Y) Q ∧ J ≤ m-Y.natDegree := by
    rcases List.mem_append.mp hb with hr | ht
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      have havoid : Q ∉ unmarked (D i) (P i) := by
        by_cases he : i=i₀
        · subst i; exact Finset.notMem_erase _ _
        · intro hp
          have hv := ((mem_irredSuppK_iff (sqfreePartK_monic (D i)).ne_zero).mp
            (Finset.mem_of_mem_erase hp)).2.2
          exact hiso i he (dvd_trans hv ⟨_,monic_eq_sqfreePartK_mul_sqfullPartK (hmon i)⟩)
      obtain ⟨hm,hd,hcp⟩ := row_modulus_spec (hmon i) (hmark i) (hPm i₀) (hir i₀) havoid
      exact ⟨_,rfl,hm.ne_zero,by simpa using hunit.mul_left hcp,by have := hrow i; omega⟩
    · have he := List.mem_singleton.mp ht
      subst b
      have hm : B.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => hPm i)
      have hd : B.natDegree=∑ i ∈ S,(P i).natDegree :=
        Polynomial.natDegree_prod_of_monic _ _ (fun i _ => hPm i)
      have hcp : IsCoprime B Q := by
        apply IsCoprime.prod_left
        intro i hi
        apply (hir i).coprime_iff_not_dvd.mpr
        intro hz
        exact (Finset.ne_of_mem_erase hi) (hinj (monic_prime_dvd_prime_eq (hPm i) (hPm i₀)
          (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hir i))
          (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hir i₀)) hz))
      exact ⟨B,rfl,hm.ne_zero,by simpa using hunit.mul_left hcp,by rw [hd]; dsimp [S]; omega⟩
  have H := good_fibre_walsh (P:=Q) (D:=D i₀) (hPm i₀) 1 (c i₀) (by simpa using hc)
    hdiv hsimple hbox hJ bs hn hfits (splitPairK (U i₀)) 0 0 l a
  have hv (x : degreeLT K m) : withBins bs (fun y => (GoldbachF2tExp2CorrAux.Part1.signZ2 (a+l y):ℝ) *
        target Q (D i₀) 1 (c i₀) (splitPairK (U i₀)) 0 0 y) x =
      (GoldbachF2tExp2CorrAux.Part1.signZ2 (a+l x):ℝ) * ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)),
        (chiMultiPK (D i) {0} p (splitPairK (U i+c i*x.1)):ℝ) := by
    let g (i : Fin k) (p : K[X]) := (chiMultiPK (D i) {0} p (splitPairK (U i+c i*x.1)):ℝ)
    have ht : tail.mask x*tail.phase x = ∏ i ∈ S, g i (P i) :=
      polynomialBin_factorization m B S E _ x
    rw [withBins_value,target_eq_raw]
    simp only [bs,row,List.map_append,List.map_map,List.map_cons,List.map_nil,List.prod_append,
      List.prod_cons,List.prod_nil,mul_one,Function.comp_def,rowBin_value,ht,←Fin.prod_univ_def]
    change ((∏ i,∏ p ∈ unmarked (D i) (P i),g i p) * (∏ i ∈ S,g i (P i))) *
      (_*g i₀ (P i₀)) = _ * _
    have hg : (∏ i,∏ p ∈ unmarked (D i) (P i),g i p) *
        ((∏ i ∈ S,g i (P i))*g i₀ (P i₀)) = ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)),g i p := by
      rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i₀),←Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ => Finset.prod_erase_mul _ _ (hmark i))
    rw [←hg]; ring
  rw [funext hv] at H
  simpa only [hlen] using H

end SuperPolyChar2.Part41n

end Part41n2DilatedFibre

-- Adapted for this bundle from SuperPolyChar2.Part63LowDiagonalFrozenCubic. See entry for licenses and changes.
section Part63LowDiagonalFrozenCubic
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a2A
open GoldbachF2tExp2CorrAux.Part27a2B GoldbachF2tExp2CorrAux.Part27a3A GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2C
open Part32a Part39a
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite37x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite37x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def compactLowActualRow (s Q e Z : K[X]) : K[X] := s^2*Q*Z+e

set_option maxHeartbeats 4000000 in
abbrev compactLowOdd (π s Q e Z : K[X]) : K[X] :=
  axisD (π*Q) (compactLowActualRow s Q e Z)

set_option maxHeartbeats 4000000 in
abbrev compactLowEven (π s Q e Z : K[X]) : K[X] :=
  axisE (π*Q) (compactLowActualRow s Q e Z)

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_actual_row_monic {a : ℕ} {s Q e Z : K[X]}
    (hZ : IsMonicOfDegree Z a) (hs : s.Monic) (hQ : Q.Monic)
    (he : e.degree < ((2*s.natDegree+Q.natDegree+a:ℕ):WithBot ℕ)) :
    IsMonicOfDegree (compactLowActualRow s Q e Z) (2*s.natDegree+Q.natDegree+a) := by
  have hmon := ((hs.pow 2).mul hQ).mul hZ.monic
  have hdeg : (s^2*Q*Z).natDegree = 2*s.natDegree+Q.natDegree+a := by
    rw [((hs.pow 2).mul hQ).natDegree_mul hZ.monic,(hs.pow 2).natDegree_mul hQ,
      hZ.natDegree_eq,natDegree_pow]
  have hh : e.degree < (s^2*Q*Z).degree := by rwa [degree_eq_natDegree hmon.ne_zero,hdeg]
  exact ⟨(natDegree_add_eq_left_of_degree_lt hh).trans hdeg,hmon.add_of_left hh⟩

set_option maxHeartbeats 4000000 in
private theorem compactLow_actual_row_shape {a r k : ℕ} {π s Q e Z : K[X]}
    (hπ : IsMonicOfDegree π r) (hZ : IsMonicOfDegree Z a)
    (hs : s.Monic) (hQ : Q.Monic) (hk : r+a=2*k+1)
    (he : e.degree < ((2*s.natDegree+Q.natDegree+a:ℕ):WithBot ℕ)) :
    (compactLowOdd π s Q e Z).Monic ∧
      (compactLowOdd π s Q e Z).natDegree = k+s.natDegree+Q.natDegree ∧
      (compactLowEven π s Q e Z).natDegree ≤ k+s.natDegree+Q.natDegree := by
  have hY := compactLow_actual_row_monic hZ hs hQ he
  have hdeg : ((π*Q)*compactLowActualRow s Q e Z).natDegree =
      2*(k+s.natDegree+Q.natDegree)+1 := by
    rw [(hπ.monic.mul hQ).natDegree_mul hY.monic,hπ.monic.natDegree_mul hQ,
      hπ.natDegree_eq,hY.natDegree_eq]
    omega
  exact axisD_monic_and_deg_of_odd_prod (hπ.monic.mul hQ) hY.monic hdeg

set_option maxHeartbeats 4000000 in
theorem compactLow_actual_row_translate (π s Q e Z W : K[X]) :
    compactLowOdd π s Q e (Z+π*W^2) = compactLowOdd π s Q e Z ∧
    compactLowEven π s Q e (Z+π*W^2) = compactLowEven π s Q e Z+π*s*Q*W := by
  have h : (π*Q)*compactLowActualRow s Q e (Z+π*W^2) =
      (π*Q)*compactLowActualRow s Q e Z+(π*s*Q*W)^2 := by
    unfold compactLowActualRow
    ring
  have h₀ : split0K ((π*s*Q*W)^2) = π*s*Q*W := by
    simpa using split0K_frob (π*s*Q*W) 0
  have h₁ : split1K ((π*s*Q*W)^2) = 0 := by
    simpa using split1K_frob (π*s*Q*W) 0
  simp only [compactLowOdd,compactLowEven,axisD,axisE,h,split1K_add,split0K_add,h₀,h₁,add_zero,and_self]

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_square_fibre_monic {a r m : ℕ} {π Z W : K[X]}
    (hπ : IsMonicOfDegree π r) (hZ : IsMonicOfDegree Z a)
    (ha : r+2*m=a+1) (hw : W.degree < (m:WithBot ℕ)) :
    IsMonicOfDegree (Z+π*W^2) a := by
  by_cases hW : W=0
  · simpa [hW] using hZ
  · have hwm : W.natDegree < m := by
      rw [degree_eq_natDegree hW] at hw
      exact WithBot.coe_lt_coe.mp hw
    have hltN : r+2*W.natDegree < a := by omega
    have hh : (π*W^2).degree < Z.degree := by
      rw [degree_eq_natDegree hZ.monic.ne_zero,degree_eq_natDegree
        (mul_ne_zero hπ.monic.ne_zero (pow_ne_zero 2 hW)),
        Polynomial.natDegree_mul hπ.monic.ne_zero (pow_ne_zero 2 hW),
        Polynomial.natDegree_pow,hZ.natDegree_eq,hπ.natDegree_eq]
      exact WithBot.coe_lt_coe.mpr hltN
    exact ⟨(natDegree_add_eq_left_of_degree_lt hh).trans hZ.natDegree_eq,hZ.monic.add_of_left hh⟩

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_true_coprime_row {π s Q e Z W : K[X]} (hπ : Irreducible π)
    (hP : ¬ π ∣ compactLowActualRow s Q e Z) (he : IsCoprime (s^2*Q) e) :
    IsCoprime (π*Q) (compactLowActualRow s Q e (Z+π*W^2)) := by
  let Y := compactLowActualRow s Q e (Z+π*W^2)
  have h₁ : IsCoprime π Y := hπ.coprime_iff_not_dvd.mpr fun hd =>
    hP (by
      have hh : compactLowActualRow s Q e Z = Y-π*(s^2*Q*W^2) := by
        unfold Y compactLowActualRow
        ring
      rw [hh]
      exact dvd_sub hd (dvd_mul_right ..))
  have h₂ := he.of_isCoprime_of_dvd_left (dvd_mul_left Q (s^2))
  obtain ⟨a,b,hh⟩ := h₂
  refine h₁.mul_left ⟨a-b*s^2*(Z+π*W^2),b,?_⟩
  unfold Y compactLowActualRow
  linear_combination hh

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_mu_sq {P : K[X]} (hP : Squarefree P) : muK P ^ 2 = 1 := by
  unfold muK
  rw [ite_eq_left hP,← pow_mul,mul_comm,pow_mul]
  norm_num

set_option maxHeartbeats 4000000 in
private theorem compactLow_frozen_sign_of_odd {D : Fin 2 → K[X]} {i : Fin 2} {V Y U S : K[X]}
    {d : ℕ} (hmon : (D i).Monic) (hdeg : (D i).natDegree = d) (hd : 1 ≤ d)
    (hV : Squarefree V) (hco : IsCoprime V Y) (hS : Part41e.freezeMod D ∣ S)
    (hU : (U+S).natDegree ≤ d)
    (he : V*Y = (U+S)^2+X*(D i)^2) :
    muK Y = (muK V * oddInfSignK K d * chiSingleHcanK (D i) 0 (splitPairK U)) *
      ∏ P ∈ irredSuppK (sqfreePartK (D i)),
        chiMultiPK (D i) {0} P (splitPairK (U+S)) := by
  obtain ⟨v,rfl⟩ := hS
  have h := Part41e.odd_row_on_class D i U v hmon hdeg hd hU
  rw [← he,muK_mul_coprime hco] at h
  calc
    _ = muK V * (muK V * muK Y) := by
      rw [←mul_assoc,←pow_two,compactLow_mu_sq hV,one_mul]
    _ = _ := by rw [h]; ring

set_option maxHeartbeats 4000000 in
def compactLowFreeze (C : Fin 2 → K[X]) (R : K[X]) : K[X] :=
  lcm (Part41e.freezeMod C) R

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem compactLowFreeze_monic (C : Fin 2 → K[X]) {R : K[X]} (hR : R.Monic) :
    (compactLowFreeze C R).Monic := by
  have hfc : (Part41e.freezeMod C).Monic := by
    unfold Part41e.freezeMod
    exact monic_X.pow 2 |>.mul
      (monic_prod_of_monic _ _ (fun j _ => (sqfullPartK_monic (C j)).pow _))
  unfold compactLowFreeze
  rw [← normalizePolynomialLCM]
  exact monic_normalize (ne_zero_of_dvd_ne_zero (mul_ne_zero hfc.ne_zero hR.ne_zero)
    (lcm_dvd_mul ..))

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem compactLowFreeze_degree (C : Fin 2 → K[X]) {R : K[X]} {H : ℕ}
    (hR : R.Monic) (hRh : R.natDegree ≤ H) (hCh : ∀ i, (sqfullPartK (C i)).natDegree ≤ H) :
    (compactLowFreeze C R).natDegree ≤ 5*H+2 := by
  have hfc : (Part41e.freezeMod C).Monic := by
    unfold Part41e.freezeMod
    exact monic_X.pow 2 |>.mul
      (monic_prod_of_monic _ _ (fun j _ => (sqfullPartK_monic (C j)).pow _))
  have hl := natDegree_le_of_dvd (lcm_dvd_mul (Part41e.freezeMod C) R)
    (mul_ne_zero hfc.ne_zero hR.ne_zero)
  rw [hfc.natDegree_mul hR] at hl
  have hd := Part41e.freeze_degree C hCh
  unfold compactLowFreeze
  omega

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem compactLowFreeze_target_unit {P R : K[X]} (C : Fin 2 → K[X]) {H : ℕ}
    (hp : Irreducible P) (hH : 1 ≤ H) (hpH : H < P.natDegree)
    (hR : R.Monic) (hRh : R.natDegree ≤ H) (hCh : ∀ i, (sqfullPartK (C i)).natDegree ≤ H) :
    ¬ P ∣ compactLowFreeze C R := by
  have hsmall (F : K[X]) (hf : F.Monic) (hh : F.natDegree ≤ H) : IsCoprime P F := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hh' := natDegree_le_of_dvd h hf.ne_zero
    omega
  have hx : IsCoprime P (X : K[X]) := hsmall _ monic_X (natDegree_X.trans_le hH)
  have hF : IsCoprime P (Part41e.freezeMod C) := by
    unfold Part41e.freezeMod
    exact (hx.pow_right).mul_right (IsCoprime.prod_right
      fun j _ => (hsmall _ (sqfullPartK_monic _) (hCh j)).pow_right)
  intro h
  exact (hp.coprime_iff_not_dvd.mp (hF.mul_right (hsmall _ hR hRh)))
    (h.trans (lcm_dvd_mul ..))

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_class_mem {R : K[X]} (hR : R.Monic) {m : ℕ} (hfit : R.natDegree ≤ m)
    (w : degreeLT K R.natDegree) (v : degreeLT K (m-R.natDegree)) :
    w.val+R*v.val ∈ degreeLT K m := by
  apply add_mem
  · rw [Polynomial.mem_degreeLT]
    exact (Polynomial.mem_degreeLT.mp w.2).trans_le (WithBot.coe_le_coe.mpr hfit)
  · by_cases hz : v.val=0
    · simp [hz]
    · apply mem_degreeLTK_of_natDegree_lt
      rw [Polynomial.natDegree_mul hR.ne_zero hz]
      have := natDegree_lt_of_mem_degreeLTK v.2 hz
      omega

set_option maxHeartbeats 4000000 in
theorem compactLow_frozen_pair_product {a r k m : ℕ} {π Z R : K[X]}
    (hp : IsMonicOfDegree π r) (hir : Irreducible π)
    (hZ : IsMonicOfDegree Z a) (ha : r+2*m=a+1) (hk : r+a=2*k+1) (hk₀ : 1 ≤ k)
    (s Q e : Fin 2 → K[X]) (hs : ∀ i, (s i).Monic) (hQm : ∀ i, (Q i).Monic)
    (hQsq : ∀ i, Squarefree (Q i)) (hπQ : ∀ i, ¬ π ∣ Q i)
    (hπA : ∀ i, ¬ π ∣ compactLowActualRow (s i) (Q i) (e i) Z)
    (heC : ∀ i, IsCoprime ((s i)^2*Q i) (e i))
    (he : ∀ i, (e i).degree < ((2*(s i).natDegree+(Q i).natDegree+a:ℕ):WithBot ℕ))
    (hR : R.Monic)
    (hCut : (compactLowFreeze (fun i => compactLowOdd π (s i) (Q i) (e i) Z) R).natDegree ≤ m) :
    let C := fun i => compactLowOdd π (s i) (Q i) (e i) Z
    let Rf := compactLowFreeze C R
    ∀ w : degreeLT K Rf.natDegree,
    ∃ b : ℝ, |b| ≤ 1 ∧ ∀ x : degreeLT K (m-Rf.natDegree),
      (∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) (Z+π*(w.val+Rf*x.val)^2)):ℝ)) =
        b * (∏ i, ∏ P ∈ irredSuppK (sqfreePartK (C i)),
          (chiMultiPK (C i) {0} P (splitPairK
            (compactLowEven π (s i) (Q i) (e i) Z + (π*s i*Q i)*w.val +
              ((π*s i*Q i)*Rf)*x.val)):ℝ)) := by
  intro C Rf w
  let d (i : Fin 2) := k+(s i).natDegree+(Q i).natDegree
  let U (i : Fin 2) := compactLowEven π (s i) (Q i) (e i) Z + (π*s i*Q i)*w.val
  let L (i : Fin 2) := (π*s i*Q i)*Rf
  let c (i : Fin 2) : ℤ :=
    muK (π*Q i) * oddInfSignK K (d i) * chiSingleHcanK (C i) 0 (splitPairK (U i))
  let b : ℝ := ∏ i, (c i:ℝ)
  refine ⟨b,?_,?_⟩
  · unfold b
    rw [Finset.abs_prod]
    apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro i _
    exact_mod_cast (show |c i| ≤ 1 by
      unfold c
      rw [abs_mul,abs_mul,abs_oddInfSignK,mul_one]
      exact (mul_le_mul (abs_muK_le_one _) (abs_chiSingleHcanK_le_one ..)
        (abs_nonneg _) zero_le_one).trans_eq (by norm_num))
  · intro x
    let W := w.val+Rf*x.val
    have hRm : Rf.Monic := compactLowFreeze_monic C hR
    have hW : W.degree < (m:WithBot ℕ) :=
      Polynomial.mem_degreeLT.mp (compactLow_class_mem hRm hCut w x)
    have hZm := compactLow_square_fibre_monic hp hZ ha hW
    unfold b
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have h₀ := compactLow_actual_row_shape hp hZ (hs i) (hQm i) hk (he i)
    have h₁ := compactLow_actual_row_shape hp hZm (hs i) (hQm i) hk (he i)
    have ht := compactLow_actual_row_translate π (s i) (Q i) (e i) Z W
    have hU : compactLowEven π (s i) (Q i) (e i) (Z+π*W^2) = U i + L i*x.val := by
      rw [ht.2]
      unfold U L W
      ring
    have hfreeze : Part41e.freezeMod C ∣ L i*x.val :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_lcm_left (Part41e.freezeMod C) R) _) _
    have hSq : Squarefree (π*Q i) := squarefree_mul_of_isCoprime
      (hir.coprime_iff_not_dvd.mpr (hπQ i)) hir.squarefree (hQsq i)
    have hCo : IsCoprime (π*Q i) (compactLowActualRow (s i) (Q i) (e i) (Z+π*W^2)) :=
      compactLow_true_coprime_row hir (hπA i) (heC i)
    have heq : (π*Q i)*compactLowActualRow (s i) (Q i) (e i) (Z+π*W^2) =
        (U i+L i*x.val)^2+X*(C i)^2 := by
      calc
        _ = (compactLowEven π (s i) (Q i) (e i) (Z+π*W^2))^2 +
            X*(compactLowOdd π (s i) (Q i) (e i) (Z+π*W^2))^2 := axis_frob_identity _ _
        _ = _ := by rw [hU,ht.1]
    have hd : 1 ≤ d i := by unfold d; omega
    have hUF : (U i+L i*x.val).natDegree ≤ d i := by rw [← hU]; exact h₁.2.2
    have hμ := compactLow_frozen_sign_of_odd h₀.1 h₀.2.1 hd hSq hCo hfreeze hUF heq
    exact_mod_cast hμ

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_mark_simple {P C : K[X]} (hp : P.Monic) (hir : Irreducible P)
    (hC : C.Monic) (hdiv : P ∣ C) (hS : ¬ P^2 ∣ C) :
    P ∈ irredSuppK (sqfreePartK C) := by
  have h0 := (dvd_iff_multK_pos hp hir.prime hC.ne_zero).mp hdiv
  have h1 : ¬ 2 ≤ multK C P := fun hh => hS ((pow_dvd_iff_multK_le hp hir.prime hC.ne_zero 2).mpr hh)
  exact mem_irredSuppK_sqfreePartK.mpr
    ⟨(mem_irredSuppK_iff hC.ne_zero).mpr ⟨hp,hir,hdiv⟩,by omega⟩

set_option maxHeartbeats 4000000 in
theorem compactLow_good_fibre_cubic {a r k m H : ℕ} {π Z R : K[X]}
    (hp : IsMonicOfDegree π r) (hπ : Irreducible π)
    (hZ : IsMonicOfDegree Z a) (ha : r+2*m=a+1) (hk : r+a=2*k+1)
    (hk₀ : 1 ≤ k) (hH : 1 ≤ H)
    (s Q e P : Fin 2 → K[X]) (ρ : Fin 2 → ℕ)
    (hs : ∀ i, (s i).Monic) (hQm : ∀ i, (Q i).Monic)
    (hQsq : ∀ i, Squarefree (Q i))
    (hπQ : ∀ i, ¬ π ∣ Q i)
    (hπA : ∀ i, ¬ π ∣ compactLowActualRow (s i) (Q i) (e i) Z)
    (heC : ∀ i, IsCoprime ((s i)^2*Q i) (e i))
    (he : ∀ i, (e i).degree < ((2*(s i).natDegree+(Q i).natDegree+a:ℕ):WithBot ℕ))
    (hPw : ∀ i, P i ∈ compactLowWitnessPool (ρ i) ((s 1)^2*Q 1) ((s 0)^2*Q 0))
    (hρ : Function.Injective ρ)
    (hR : R.Monic) (hRh : R.natDegree ≤ H)
    (hGood :
      let C := fun i => compactLowOdd π (s i) (Q i) (e i) Z
      (∀ i, P i ∣ C i ∧ ¬(P i)^2 ∣ C i) ∧ ¬ P 0 ∣ C 1 ∧
        (∀ i, (sqfullPartK (C i)).natDegree ≤ H))
    (hGap : ∀ i, 2*(s i).natDegree+(Q i).natDegree+r+6*H+2 ≤ ρ i)
    (hRoom : 2*ρ 0+5*H+2 ≤ m) (hOther : ρ 1+6*H+2 ≤ m) :
    let C := fun i => compactLowOdd π (s i) (Q i) (e i) Z
    let Rf := compactLowFreeze C R
    ∀ w : degreeLT K Rf.natDegree,
    |wAvg (fun x : degreeLT K (m-Rf.natDegree) =>
        ∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) (Z+π*(w.val+Rf*x.val)^2)):ℝ))|^(512:ℕ) ≤
      2 / Real.sqrt ((qK K:ℝ)^(ρ 0)) + 511*((qK K:ℝ)^H)⁻¹ := by
  intro C Rf w
  have hGs : (∀ i, P i ∣ C i ∧ ¬(P i)^2 ∣ C i) ∧ ¬ P 0 ∣ C 1 ∧
        (∀ i, (sqfullPartK (C i)).natDegree ≤ H) := hGood
  obtain ⟨hMarkers,hIso,hFull⟩ := hGs
  have hRf : Rf.natDegree ≤ 5*H+2 := compactLowFreeze_degree C hR hRh hFull
  have hfit : Rf.natDegree ≤ m := by omega
  obtain ⟨b,hb,hSign⟩ :=
    compactLow_frozen_pair_product hp hπ hZ ha hk hk₀ s Q e hs hQm hQsq hπQ hπA heC he hR hfit w
  let U (i : Fin 2) := compactLowEven π (s i) (Q i) (e i) Z+(π*s i*Q i)*w.val
  let L (i : Fin 2) := (π*s i*Q i)*Rf
  let g (x : degreeLT K (m-Rf.natDegree)) : ℝ :=
    ∏ i, ∏ Q' ∈ irredSuppK (sqfreePartK (C i)),
      (chiMultiPK (C i) {0} Q' (splitPairK (U i+L i*x.val)):ℝ)
  have hPC (i : Fin 2) := compactLowWitnessPool_spec.mp (hPw i)
  have hPi : Function.Injective P := by
    intro i j h
    exact hρ ((hPC i).2.2.1.symm.trans ((congrArg natDegree h).trans (hPC j).2.2.1))
  have hC' (i : Fin 2) := compactLow_actual_row_shape hp hZ (hs i) (hQm i) hk (he i)
  have hmark (i : Fin 2) : P i ∈ irredSuppK (sqfreePartK (C i)) :=
    compactLow_mark_simple (hPC i).1 (hPC i).2.1 (hC' i).1 (hMarkers i).1 (hMarkers i).2
  have hIso' (i : Fin 2) (hi : i ≠ 0) : ¬ P 0 ∣ C i := by
    have h : i = 1 := by fin_cases i <;> simp_all
    rwa [h]
  have hpdeg : (P 0).natDegree = ρ 0 := (hPC 0).2.2.1
  have hg0 := hGap 0
  have hg1 := hGap 1
  have hpdegH : H < (P 0).natDegree := by omega
  have hnoRf : ¬ P 0 ∣ Rf := compactLowFreeze_target_unit C (hPC 0).2.1 hH hpdegH hR hRh hFull
  have hnoπ : ¬ P 0 ∣ π := by
    intro hd
    have hn := natDegree_le_of_dvd hd hp.monic.ne_zero
    rw [hp.natDegree_eq,hpdeg] at hn
    omega
  have hnoL₀ : ¬ P 0 ∣ s 0*Q 0 := by
    intro hd
    apply (hPC 0).2.2.2
    exact hd.trans ⟨((s 1)^2*Q 1)*s 0,by ring⟩
  have hUnit : ¬ P 0 ∣ L 0 := by
    intro hL
    rcases (hPC 0).2.1.prime.dvd_or_dvd hL with h | h
    · rw [mul_assoc] at h
      exact ((hPC 0).2.1.prime.dvd_or_dvd h).elim hnoπ hnoL₀
    · exact hnoRf h
  have hGeom (i : Fin 2) :
      (C i).natDegree+H ≤ m-Rf.natDegree+(P i).natDegree := by
    have h := hGap i
    rw [(hC' i).2.1,(hPC i).2.2.1]
    omega
  have hErase : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have hTail : (∑ i ∈ univ.erase (0:Fin 2), (P i).natDegree)+H ≤ m-Rf.natDegree := by
    rw [hErase,sum_singleton,(hPC 1).2.2.1]
    omega
  have hLeaf := Part41n.marked_dilated_walsh (m := m-Rf.natDegree) (J := H) (0 : Fin 2)
    C P U L (fun i => (hC' i).1) (fun i => (hPC i).1) (fun i => (hPC i).2.1)
    hPi hmark hIso' (hMarkers 0).1 (hMarkers 0).2 hUnit hpdegH.le
    (by omega) hGeom hTail 0 0
  have hG : |wAvg g|^(512:ℕ) ≤
      2 / Real.sqrt ((qK K:ℝ)^(ρ 0)) + 511*((qK K:ℝ)^H)⁻¹ := by
    rw [hpdeg] at hLeaf
    simp only [AddMonoidHom.zero_apply,add_zero,GoldbachF2tExp2CorrAux.Part1.signZ2_zero,
      Int.cast_one,one_mul] at hLeaf
    change |wAvg g|^(512:ℕ) ≤ 2 / Real.sqrt ((qK K:ℝ)^(ρ 0)) +
      ((2:ℝ)^9-1)*((qK K:ℝ)^H)⁻¹ at hLeaf
    rw [show (2:ℝ)^9-1 = 511 by norm_num] at hLeaf
    exact hLeaf
  let u (x : degreeLT K (m-Rf.natDegree)) :=
    ∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) (Z+π*(w.val+Rf*x.val)^2)):ℝ)
  have hEq (x : degreeLT K (m-Rf.natDegree)) : u x = b*g x := hSign x
  have hAvg : wAvg u = b*wAvg g := by
    unfold wAvg
    simp only [hEq,← Finset.mul_sum,mul_div_assoc]
  change |wAvg u|^(512:ℕ) ≤ _
  rw [hAvg,abs_mul]
  exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_le_of_le_one_left (abs_nonneg _) hb) _).trans hG

end
end SuperPolyChar2.Part63

end Part63LowDiagonalFrozenCubic

-- Adapted for this bundle from SuperPolyChar2.Part63CompactAxisMultiBin. See entry for licenses and changes.
section Part63CompactAxisMultiBin
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a3A GoldbachF2tExp2CorrAux.Part27b2A
open Part41a Part41f Part39a
open scoped Classical
noncomputable section
noncomputable local instance localFinite37x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J m H : ℕ}

set_option maxHeartbeats 4000000 in
def compactAxisRest (D : K[X]) (P : Fin J → K[X]) : Finset K[X] :=
  irredSuppK (sqfreePartK D) \ univ.image P

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem compact_axis_rest_degree {D : K[X]} {P : Fin J → K[X]}
    (j₀ : Fin J) (hD : D.Monic) (hinj : Function.Injective P)
    (hP : ∀ j, P j ∈ irredSuppK (sqfreePartK D)) :
    (∏ p ∈ compactAxisRest D P, p).natDegree + (∑ j, (P j).natDegree) ≤ D.natDegree := by
  have hsub : univ.image P ⊆ irredSuppK (sqfreePartK D) := by
    intro p hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    exact hP j
  have hb := Part41d.row_bin_budget (sqfreePartK_monic D).ne_zero (hP j₀)
  rw [sum_erase_add _ _ (hP j₀),←sum_sdiff hsub,sum_image hinj.injOn] at hb
  have hm (p) (hp : p ∈ compactAxisRest D P) :=
    monic_of_mem_irredSuppK (mem_sdiff.mp hp).1
  rw [Polynomial.natDegree_prod_of_monic _ _ hm]
  exact hb.trans (natDegree_le_of_dvd
    (show sqfreePartK D ∣ D from ⟨_,monic_eq_sqfreePartK_mul_sqfullPartK hD⟩) hD.ne_zero)

set_option maxHeartbeats 4000000 in
private def compactRestEntry (D : K[X]) (P : Fin J → K[X]) (c U : K[X])
    (i : ↥(compactAxisRest D P)) : PrimeFactor K :=
  ⟨i.1,D,{0},c,U,irreducible_of_mem_irredSuppK (mem_sdiff.mp i.2).1⟩

set_option maxHeartbeats 4000000 in
private def compactRestBin (m : ℕ) (D : K[X]) (P : Fin J → K[X]) (c U : K[X]) :
    Bin (degreeLT K m) :=
  polynomialBin m (∏ p ∈ compactAxisRest D P, p) univ (compactRestEntry D P c U)
    (fun i _ => dvd_prod_of_mem id i.2)

set_option maxHeartbeats 4000000 in
private theorem compact_rest_bin_value (D : K[X]) (P : Fin J → K[X]) (c U : K[X])
    (x : degreeLT K m) :
    (compactRestBin m D P c U).mask x * (compactRestBin m D P c U).phase x =
    ∏ p ∈ compactAxisRest D P, (chiMultiPK D {0} p (splitPairK (U+c*x.1)) : ℝ) := by
  unfold compactRestBin
  rw [polynomialBin_factorization]
  exact (Finset.prod_subtype (compactAxisRest D P) (fun _ => Iff.rfl)
    (fun p : K[X] => (chiMultiPK D {0} p (splitPairK (U+c*x.1)) : ℝ))).symm

set_option maxHeartbeats 4000000 in
private def compactSingleBin (m : ℕ) (D P c U : K[X]) (hP : Irreducible P) :
    Bin (degreeLT K m) :=
  polynomialBin m P (univ : Finset Unit) (fun _ => ⟨P,D,{0},c,U,hP⟩) (fun _ _ => dvd_rfl)

set_option maxHeartbeats 4000000 in
private theorem compact_single_bin_value (D P c U : K[X]) (hP : Irreducible P)
    (x : degreeLT K m) :
    (compactSingleBin m D P c U hP).mask x * (compactSingleBin m D P c U hP).phase x =
      (chiMultiPK D {0} P (splitPairK (U+c*x.1)) : ℝ) := by
  unfold compactSingleBin
  rw [polynomialBin_factorization]
  simp only [Fintype.prod_unique]
  rfl

variable (j₀ : Fin J) (D U c : Fin 2 → K[X]) (P : Fin 2 → Fin J → K[X])
    (hir : ∀ i j, Irreducible (P i j))

set_option maxHeartbeats 4000000 in
private def compactMultiBins (m : ℕ) : List (Bin (degreeLT K m)) :=
  (List.finRange 2).map (fun i => compactRestBin m (D i) (P i) (c i) (U i)) ++
    ((univ : Finset (Fin 2 × Fin J)).erase (0,j₀)).toList.map
      (fun z => compactSingleBin m (D z.1) (P z.1 z.2) (c z.1) (U z.1) (hir z.1 z.2))

set_option maxHeartbeats 4000000 in
private theorem compact_bins_length (m : ℕ) :
    (compactMultiBins j₀ D U c P hir m).length = 2*J+1 := by
  have hj := j₀.isLt
  simp only [compactMultiBins,List.length_append,List.length_map,List.length_finRange,
    Finset.length_toList,Finset.card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_prod,Fintype.card_fin]
  omega

set_option maxHeartbeats 4000000 in
private theorem compact_with_bins {G : Type*} [AddCommGroup G]
    (bs : List (Bin G)) (f : G → ℝ) (x : G) :
    withBins bs f x = (bs.map (fun b => b.mask x*b.phase x)).prod * f x := by
  induction bs with
  | nil => simp [withBins]
  | cons b bs ih => simp only [withBins,List.map_cons,List.prod_cons,ih]; ring

set_option maxHeartbeats 4000000 in
private theorem compact_target_raw {p A : K[X]} (v w : K[X]) (x : degreeLT K m) :
    target p A 1 v (splitPairK w) 0 0 x =
      (chiMultiPK A {0} p (splitPairK (w+v*x.1)) : ℝ) := by
  unfold target Part32b.chiMultiPK_genLam
  congr 2
  apply frobNormMapK_injective
  rw [Part32b.frobNormMapK_genLamAffineK,frobNormMapK_splitPairK,frobNormMapK_splitPairK,
    frobNormMapK_splitPairK]
  ring

set_option maxHeartbeats 4000000 in
private theorem compact_bins_value (hinj : ∀ i, Function.Injective (P i))
    (hmark : ∀ i j, P i j ∈ irredSuppK (sqfreePartK (D i)))
    (x : degreeLT K m) :
    withBins (compactMultiBins j₀ D U c P hir m)
      (target (P 0 j₀) (D 0) 1 (c 0) (splitPairK (U 0)) 0 0) x =
      ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)),
        (chiMultiPK (D i) {0} p (splitPairK (U i+c i*x.1)) : ℝ) := by
  let g (i : Fin 2) (p : K[X]) := (chiMultiPK (D i) {0} p (splitPairK (U i+c i*x.1)):ℝ)
  rw [compact_with_bins,compact_target_raw]
  simp only [compactMultiBins,List.map_append,List.map_map,List.prod_append,Function.comp_def,
    compact_rest_bin_value,compact_single_bin_value,← Fin.prod_univ_def,Finset.prod_map_toList]
  change ((∏ i, ∏ p ∈ compactAxisRest (D i) (P i),g i p) *
    (∏ z ∈ (univ : Finset (Fin 2 × Fin J)).erase (0,j₀),g z.1 (P z.1 z.2))) *
    g 0 (P 0 j₀) = _
  rw [mul_assoc,prod_erase_mul _ (fun z => g z.1 (P z.1 z.2)) (mem_univ (0,j₀)),
    Fintype.prod_prod_type,←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hsub : univ.image (P i) ⊆ irredSuppK (sqfreePartK (D i)) := by
    intro p hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    exact hmark i j
  have h := prod_sdiff (f:=g i) hsub
  rw [prod_image (hinj i).injOn] at h
  exact h

set_option maxHeartbeats 4000000 in
private theorem compact_bins_fit (hD : ∀ i, (D i).Monic)
    (hinj : ∀ i, Function.Injective (P i))
    (hmark : ∀ i j, P i j ∈ irredSuppK (sqfreePartK (D i)))
    (hiso : ¬ P 0 j₀ ∣ D 1) (hc : ¬ P 0 j₀ ∣ c 0)
    (hrow : ∀ i, (D i).natDegree+H ≤ m+∑ j, (P i j).natDegree)
    (hshort : ∀ i j, (P i j).natDegree+H ≤ m)
    (b : Bin (degreeLT K m)) (hb : b ∈ compactMultiBins j₀ D U c P hir m) :
    ∃ B : K[X], b.subgroup = binSubgroup m B ∧ B ≠ 0 ∧
      IsCoprime ((1*c 0)*B) (P 0 j₀) ∧ H ≤ m-B.natDegree := by
  have hPm (i j) := monic_of_mem_irredSuppK (hmark i j)
  have hunit := ((hir 0 j₀).coprime_iff_not_dvd.mpr hc).symm
  have hdvd (i) (p : K[X]) (hp : p ∈ irredSuppK (sqfreePartK (D i))) : p ∣ D i :=
    (((mem_irredSuppK_iff (sqfreePartK_monic (D i)).ne_zero).mp hp).2.2).trans
      ⟨_,monic_eq_sqfreePartK_mul_sqfullPartK (hD i)⟩
  have hcp (i) (p : K[X]) (hp : p ∈ irredSuppK (sqfreePartK (D i)))
      (hne : i = 0 → p ≠ P 0 j₀) : IsCoprime p (P 0 j₀) := by
    apply (irreducible_of_mem_irredSuppK hp).coprime_iff_not_dvd.mpr
    intro hx
    have he := monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hp) (hPm 0 j₀)
      (irreducible_of_mem_irredSuppK hp).prime (hir 0 j₀).prime hx
    by_cases hi : i = 0
    · exact hne hi he
    · have hi' : i = 1 := by omega
      exact hiso (by rw [← hi',← he]; exact hdvd i p hp)
  rcases List.mem_append.mp hb with h | h
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    let B := ∏ p ∈ compactAxisRest (D i) (P i), p
    have hBm : B.Monic := Polynomial.monic_prod_of_monic _ _
      (fun p hp => monic_of_mem_irredSuppK (mem_sdiff.mp hp).1)
    have hco : IsCoprime B (P 0 j₀) := by
      apply IsCoprime.prod_left
      intro p hp
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
      apply hcp i p h₁
      rintro rfl he
      exact h₂ (mem_image.mpr ⟨j₀,mem_univ _,he.symm⟩)
    refine ⟨B,rfl,hBm.ne_zero,by simpa using hunit.mul_left hco,?_⟩
    have hb' := compact_axis_rest_degree j₀ (hD i) (hinj i) (hmark i)
    have hr := hrow i
    unfold B
    omega
  · obtain ⟨⟨i,j⟩,hij,rfl⟩ := List.mem_map.mp h
    have hne : (i,j) ≠ (0,j₀) := ne_of_mem_erase (Finset.mem_toList.mp hij)
    have hco := hcp i (P i j) (hmark i j) (by
      rintro rfl he
      exact hne (Prod.ext rfl (hinj 0 he)))
    refine ⟨P i j,rfl,(hPm i j).ne_zero,by simpa using hunit.mul_left hco,?_⟩
    have := hshort i j
    omega

include hir in

set_option maxHeartbeats 4000000 in
theorem compact_axis_multi_walsh (hD : ∀ i, (D i).Monic)
    (hinj : ∀ i, Function.Injective (P i))
    (hmark : ∀ i j, P i j ∈ irredSuppK (sqfreePartK (D i)))
    (hiso : ¬ P 0 j₀ ∣ D 1) (hdiv : P 0 j₀ ∣ D 0) (hsimple : ¬(P 0 j₀)^2 ∣ D 0)
    (hc : ¬ P 0 j₀ ∣ c 0)
    (hrow : ∀ i, (D i).natDegree+H ≤ m+∑ j, (P i j).natDegree)
    (hshort : ∀ i j, (P i j).natDegree+H ≤ m)
    (hH : H ≤ (P 0 j₀).natDegree) (hbox : 2*(P 0 j₀).natDegree ≤ m) :
    |wAvg (fun x : degreeLT K m => ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)),
      (chiMultiPK (D i) {0} p (splitPairK (U i+c i*x.1)):ℝ))|^(8^(2*J+1)) ≤
      2/Real.sqrt ((qK K:ℝ)^(P 0 j₀).natDegree) +
        ((2:ℝ)^(3*(2*J+1))-1)*((qK K:ℝ)^H)⁻¹ := by
  let Q := P 0 j₀
  let _ : Fact (Irreducible Q) := ⟨hir 0 j₀⟩
  let _ : CharP (AdjoinRoot Q) 2 := charPAdjoinRootK Q
  let _ : Fintype (AdjoinRoot Q) := fintypeAdjoinRootK Q
  let _ : Module (ZMod 2) (AdjoinRoot Q) := AddCommGroup.zmodModule
    (fun x => by rw [two_nsmul,CharTwo.add_self_eq_zero])
  let bs := compactMultiBins j₀ D U c P hir m
  have hlen : bs.length = 2*J+1 := compact_bins_length j₀ D U c P hir m
  have hn : bs ≠ [] := by intro hz; rw [hz] at hlen; simp at hlen
  have hPm := monic_of_mem_irredSuppK (hmark 0 j₀)
  have ht := good_fibre_walsh (P:=Q) (D:=D 0) hPm 1 (c 0) (by simpa using hc)
    hdiv hsimple hbox hH bs hn
    (compact_bins_fit j₀ D U c P hir hD hinj hmark hiso hc hrow hshort)
    (splitPairK (U 0)) 0 0 0 0
  rw [hlen] at ht
  simp only [AddMonoidHom.zero_apply,add_zero,GoldbachF2tExp2CorrAux.Part1.signZ2_zero,
    Int.cast_one,one_mul] at ht
  have he := funext (compact_bins_value (m:=m) j₀ D U c P hir hinj hmark)
  unfold bs Q at ht
  rw [he] at ht
  exact ht

end
end SuperPolyChar2.Part63

end Part63CompactAxisMultiBin

-- Adapted for this bundle from SuperPolyChar2.Part64EvenRowPhase. See entry for licenses and changes.
section Part64EvenRowPhase
namespace SuperPolyChar2.Part64

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a2A GoldbachF2tExp2CorrAux.Part27a2B
open GoldbachF2tExp2CorrAux.Part27a3A GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2C
open SuperPolyChar2.Part50InfinityBridge SuperPolyChar2.Part50SwanBridge SuperPolyChar2.Part34
open scoped Classical

noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem goldbachEvenRow_monic {E D : K[X]} {m : ℕ} (hE : E.IsMonicOfDegree m)
    (hD : D ≠ 0) (hd : D.natDegree+1=m) :
    (E^2+X*D^2).IsMonicOfDegree (2*m) := by
  have h0 : (X*D^2).degree < (E^2).degree := by
    rw [degree_eq_natDegree (mul_ne_zero X_ne_zero (pow_ne_zero 2 hD)),
      degree_eq_natDegree (pow_ne_zero 2 hE.monic.ne_zero),
      natDegree_mul X_ne_zero (pow_ne_zero 2 hD),natDegree_X,
      natDegree_pow,natDegree_pow,hE.natDegree_eq]
    exact_mod_cast (show 1+2*D.natDegree<2*m by omega)
  exact ⟨by rw [natDegree_add_eq_left_of_degree_lt h0,natDegree_pow,hE.natDegree_eq],
    (hE.monic.pow 2).add_of_left h0⟩

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem goldbachEvenRow_oddInfinityZero (R Q : K[X]) :
    oddInfinityResidue 0 R Q = R.coeff 0*R.coeff 1*(Q.coeff 0)⁻¹^2 := by
  change PowerSeries.coeff 0
    ((R : PowerSeries K)*(R.derivative : PowerSeries K)*((Q : PowerSeries K)⁻¹)^2) = _
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,map_pow,
    PowerSeries.constantCoeff_inv,Polynomial.constantCoeff_coe,coeff_derivative,
    zero_add,Nat.cast_zero,mul_one]

set_option maxHeartbeats 4000000 in
theorem goldbachEvenRow_infty {E D : K[X]} {m : ℕ} (hE : E.IsMonicOfDegree m)
    (hD : D ≠ 0) (hd : D.natDegree+1=m) :
    infSignK E D = GoldbachF2tExp2CorrAux.Part1.signZ2
      (((2*m:ℕ):ZMod 2) +
        trK ((m:K)*(E.coeff (m-1)*D.leadingCoeff⁻¹^2) + (m:K)*(1+((m-1:ℕ):K))) +
        (if cnConst (2*m)=1 then trK (1:K) else 0)) := by
  have hdp : D.natDegree = m-1 := by omega
  have hF := goldbachEvenRow_monic hE hD hd
  have h1 : 1 ≤ E.natDegree := by rw [hE.natDegree_eq]; omega
  have hR : E.reverse.coeff 1 = E.coeff (m-1) := by
    rw [coeff_reverse,revAt_le h1,hE.natDegree_eq]
  have hs := infSignK_eq_explicit E D m (m-1) 0 hE.monic.ne_zero hD hE.natDegree_eq hdp
    (by omega : m=m-1+0+1)
  dsimp only at hs
  rw [hs, hF.natDegree_eq, goldbachEvenRow_oddInfinityZero, evenInfinityResidue, ite_eq_left rfl,
    zero_add, coeff_zero_reverse, coeff_zero_reverse, hE.monic.leadingCoeff, one_mul,hR]

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem goldbachEvenRow_top_freeze {E S : K[X]} {m : ℕ} (hE : E.IsMonicOfDegree m)
    (_hm : 0 < m) (hS : S.degree < ((m-1:ℕ):WithBot ℕ)) :
    (E+S).IsMonicOfDegree m ∧ (E+S).coeff (m-1)=E.coeff (m-1) := by
  have hlt : S.degree < E.degree := by
    rw [degree_eq_natDegree hE.monic.ne_zero,hE.natDegree_eq]
    exact hS.trans_le (by exact_mod_cast Nat.sub_le m 1)
  refine ⟨⟨by rw [natDegree_add_eq_left_of_degree_lt hlt,hE.natDegree_eq],hE.monic.add_of_left hlt⟩,?_⟩
  rw [coeff_add,coeff_eq_zero_of_degree_lt hS,add_zero]

set_option maxHeartbeats 4000000 in
theorem goldbachEvenRow_finite_CRT {E D : K[X]} (hD : D ≠ 0)
    (hF : (E^2+X*D^2).Monic) :
    let M := oddModulus D
    let G := C D.leadingCoeff⁻¹*E
    muK (E^2+X*D^2) =
      infSignK E D * chiSingleHcanK M 0 (splitPairK G) *
        ∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK M {0} P (splitPairK G) := by
  intro M G
  let c := D.leadingCoeff
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hD
  have hM : M.Monic := oddModulus_monic hD
  have hCM : D = C c*M := by
    change D=C c*(C c⁻¹*D)
    rw [←mul_assoc,←map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
  have hm : muK (G^2+X*M^2) = muK (E^2+X*D^2) := by
    change muK ((C c⁻¹*E)^2+X*(C c⁻¹*D)^2) = _
    rw [scaled_frobCoordinates,muK_C_mul (pow_ne_zero 2 (inv_ne_zero hc))]
  have hLocal :
      ∀ W : K[X], IsCoprime G M → M^2 ∣ G*W-1 →
        muK (G^2+X*M^2) = infSignK E D * GoldbachF2tExp2CorrAux.Part1.signZ2 (trK (phiDFK M G W)) := by
    intro W hcop hW
    rw [hm]
    exact muK_eq_infSignK_mul_phiDFK hc hM hCM hF
      (hcop.of_isCoprime_of_dvd_left (show E ∣ C c⁻¹*E from dvd_mul_left ..)) hW
  have h := single_crt_split_of_sign_K (u := (0:K[X])) hM (splitPairK G) (infSignK E D)
  simp only [frobNormMapK_splitPairK,add_zero] at h
  rw [←hm]
  exact h hLocal

set_option maxHeartbeats 4000000 in
theorem goldbachEvenRow_on_class {E D S : K[X]} {m : ℕ}
    (hE : E.IsMonicOfDegree m) (hm : 0 < m) (hD : D ≠ 0) (hd : D.natDegree+1=m)
    (hSmall : S.degree < ((m-1:ℕ):WithBot ℕ))
    (hPeriod : (sqfullPartK (oddModulus D))^2 ∣ S) :
    let M := oddModulus D
    muK ((E+S)^2+X*D^2) =
      (infSignK E D * chiSingleHcanK M 0 (splitPairK (C D.leadingCoeff⁻¹*E))) *
      ∏ P ∈ irredSuppK (sqfreePartK M),
        chiMultiPK M {0} P (splitPairK (C D.leadingCoeff⁻¹*(E+S))) := by
  intro M
  obtain ⟨hES,hcoeff⟩ := goldbachEvenRow_top_freeze hE hm hSmall
  have hInf : infSignK (E+S) D = infSignK E D := by
    rw [goldbachEvenRow_infty hES hD hd,goldbachEvenRow_infty hE hD hd,hcoeff]
  have hCRT := goldbachEvenRow_finite_CRT (E:=E+S) hD (goldbachEvenRow_monic hES hD hd).monic
  dsimp only at hCRT
  rw [hCRT,hInf]
  have hRep : chiSingleHcanK M 0 (splitPairK (C D.leadingCoeff⁻¹*(E+S))) =
      chiSingleHcanK M 0 (splitPairK (C D.leadingCoeff⁻¹*E)) := by
    rw [mul_add,splitPairK_add]
    have hDiv : (sqfullPartK M)^2 ∣ C D.leadingCoeff⁻¹*S := dvd_mul_of_dvd_right hPeriod _
    obtain ⟨v,hv⟩ := hDiv
    exact chiSingleHcanK_periodic (dvd_refl _) _ _
      (by change sqfullPartK M ∣ split0K (C D.leadingCoeff⁻¹*S)
          rw [hv,split0K_mul_sq]; exact dvd_mul_right ..)
      (by change sqfullPartK M ∣ split1K (C D.leadingCoeff⁻¹*S)
          rw [hv,split1K_mul_sq]; exact dvd_mul_right ..)
  rw [hRep]

end
end SuperPolyChar2.Part64

end Part64EvenRowPhase

-- Adapted for this bundle from SuperPolyChar2.Part64EvenRowActual. See entry for licenses and changes.
section Part64EvenRowActual
namespace SuperPolyChar2.Part64

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a2B GoldbachF2tExp2CorrAux.Part27a3A
open GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2C
open SuperPolyChar2.Part50SwanBridge
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem goldbachEvenRow_dvd_scale {c : K} {P D : K[X]} (hc : c ≠ 0) :
    P ∣ C c*D ↔ P ∣ D := by
  constructor
  · intro h
    have h' := dvd_mul_of_dvd_right h (C c⁻¹)
    rwa [←mul_assoc,←map_mul,inv_mul_cancel₀ hc,map_one,one_mul] at h'
  · exact fun h => dvd_mul_of_dvd_right h _

set_option maxHeartbeats 4000000 in
theorem goldbachEvenRow_actual_on_class {E D S : K[X]} {m : ℕ}
    (hE : E.IsMonicOfDegree m) (hm : 0 < m) (hD : D ≠ 0) (hd : D.natDegree+1=m)
    (hSmall : S.degree < ((m-1:ℕ):WithBot ℕ))
    (hPeriod : (sqfullPartK D)^2 ∣ S) :
    muK ((E+S)^2+X*D^2) =
      (infSignK E D * chiSingleHcanK (oddModulus D) 0 (splitPairK (C D.leadingCoeff⁻¹*E))) *
      ∏ P ∈ irredSuppK (sqfreePartK D), chiMultiPK D {0} P (splitPairK (E+S)) := by
  have hh := (goldbachEvenRow_oddModulus_support hD).2
  have hP : (sqfullPartK (oddModulus D))^2 ∣ S := by rw [hh.2]; exact hPeriod
  have h := goldbachEvenRow_on_class hE hm hD hd hSmall hP
  dsimp only at h
  rw [h,hh.1]
  apply congrArg (fun z : ℤ => (infSignK E D *
    chiSingleHcanK (oddModulus D) 0 (splitPairK (C D.leadingCoeff⁻¹*E)))*z)
  apply prod_congr rfl
  intro P _
  exact goldbachEvenRow_chi_scale P D (E+S) (inv_ne_zero (leadingCoeff_ne_zero.mpr hD))

end
end SuperPolyChar2.Part64

end Part64EvenRowActual

-- Adapted for this bundle from SuperPolyChar2.Part64EvenRowLeaf. See entry for licenses and changes.
section Part64EvenRowLeaf
namespace SuperPolyChar2.Part64

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a2B GoldbachF2tExp2CorrAux.Part27a3A
open GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2C
open SuperPolyChar2.Part39a SuperPolyChar2.Part50SwanBridge
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem goldbachLow_finite_row_norm {D : K[X]} (hD : D ≠ 0) (U : K[X]) :
    (∏ p ∈ irredSuppK (sqfreePartK (oddModulus D)), (chiMultiPK (oddModulus D) {0} p
      (splitPairK (C D.leadingCoeff⁻¹*U)):ℝ)) =
    (∏ p ∈ irredSuppK (sqfreePartK D), (chiMultiPK D {0} p (splitPairK U):ℝ)) := by
  rw [(goldbachEvenRow_oddModulus_support hD).2.1]
  refine Finset.prod_congr rfl fun p _ => ?_
  exact congrArg (fun z : ℤ => (z:ℝ)) (goldbachEvenRow_chi_scale p D U
    (inv_ne_zero (leadingCoeff_ne_zero.mpr hD)))

set_option maxHeartbeats 4000000 in
theorem goldbachLow_finite_affine_norm {k : ℕ} (D U L : Fin k → K[X])
    (hn : ∀ i, D i ≠ 0) (x : K[X]) :
    let c (i : Fin k) := (D i).leadingCoeff⁻¹
    let N (i : Fin k) := oddModulus (D i)
    let V (i : Fin k) := Polynomial.C (c i)*U i
    let A (i : Fin k) := Polynomial.C (c i)*L i
    (∏ i, ∏ p ∈ irredSuppK (sqfreePartK (N i)), (chiMultiPK (N i) {0} p
      (splitPairK (V i+A i*x)):ℝ)) =
    (∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)), (chiMultiPK (D i) {0} p
      (splitPairK (U i+L i*x)):ℝ)) := by
  intro c N V A
  refine Finset.prod_congr rfl fun i _ => ?_
  have he : V i+A i*x=Polynomial.C (c i)*(U i+L i*x) := by unfold V A; ring
  rw [he]
  exact goldbachLow_finite_row_norm (hn i) (U i+L i*x)

end
end SuperPolyChar2.Part64

end Part64EvenRowLeaf

-- Adapted for this bundle from SuperPolyChar2.Part48aVaughan. See entry for licenses and changes.
section Part48aVaughan
namespace SuperPolyChar2.Part48a

open Polynomial PowerSeries Finset GoldbachF2tExp2CorrAux.Part27a1 Part47j Part47c Part47a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {m : K[X]}

set_option maxHeartbeats 4000000 in
noncomputable def cut (u : ℕ) (f : PowerSeries ℂ) : PowerSeries ℂ :=
  (PowerSeries.trunc (u+1) f : ℂ[X])

set_option maxHeartbeats 4000000 in
noncomputable def squareSeries (χ : PolynomialCharacter m) :=
  PowerSeries.expand 2 (by decide) (LSeries (Part46l.sqChar χ))

set_option maxHeartbeats 4000000 in
theorem vaughan_mobius (χ : PolynomialCharacter m) (u v : ℕ) :
    let M := weightedSeries χ muK
    let L := LSeries χ
    M = cut u M + cut v M - L * cut u M * cut v M +
      (M-cut u M)*(1-L*cut v M) := by
  intro M L
  have h : M*L=1 := mobius_series_mul_L χ
  linear_combination cut v M * h

set_option maxHeartbeats 4000000 in
theorem vaughan_liouville [CharP K 2] (χ : PolynomialCharacter m) (u v : ℕ) :
    let M := weightedSeries χ muK
    let A := weightedSeries χ lambdaK
    let L := LSeries χ
    let S := squareSeries χ
    A = cut v A + cut u M*S - L*cut u M*cut v A +
      (M-cut u M)*(S-L*cut v A) := by
  intro M A L S
  have h : M*L=1 := mobius_series_mul_L χ
  have hS : A=S*M := liouville_series χ
  linear_combination hS + cut v A*h

set_option maxHeartbeats 4000000 in
theorem coeff_cut (f : PowerSeries ℂ) (u n : ℕ) :
    PowerSeries.coeff n (cut u f) = if n≤ u then PowerSeries.coeff n f else 0 := by
  simp only [cut,Polynomial.coeff_coe,PowerSeries.coeff_trunc,Nat.lt_succ_iff]

set_option maxHeartbeats 4000000 in
theorem nonprincipal_typeI_zero (χ : PolynomialCharacter m) (hm : m.Monic)
    (hnp : ¬χ.IsPrincipal) {u v n : ℕ} (hbudget : m.natDegree+u+v ≤ n)
    (a b : PowerSeries ℂ) :
    PowerSeries.coeff n (LSeries χ * cut u a * cut v b) = 0 := by
  have vanishes : ∀ i j k : ℕ, i+j+k=n →
      χ.monicSum i * PowerSeries.coeff j (cut u a) * PowerSeries.coeff k (cut v b) = 0 := by
    intro i j k hsum
    rw [coeff_cut,coeff_cut]
    split_ifs with hj hk hk
    · rw [Part46l.monic_sum_zero hm χ hnp (by omega),zero_mul,zero_mul]
    all_goals ring
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro xy hxy
  rw [PowerSeries.coeff_mul,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have hx := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
  have hi := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  simpa only [SuperPolyChar2.Part47j.LSeries,PowerSeries.coeff_mk] using vanishes ij.1 ij.2 xy.2 (by omega)

set_option maxHeartbeats 4000000 in
theorem mobius_high_coefficient (χ : PolynomialCharacter m) (hm : m.Monic)
    (hnp : ¬χ.IsPrincipal) {u v n : ℕ} (hu : u< n) (hv : v< n)
    (hbudget : m.natDegree+u+v ≤ n) :
    weightedCoeff χ muK n =
      PowerSeries.coeff n ((weightedSeries χ muK-cut u (weightedSeries χ muK)) *
        (1-LSeries χ*cut v (weightedSeries χ muK))) := by
  have H := congrArg (PowerSeries.coeff n) (vaughan_mobius χ u v)
  simpa only [map_add,map_sub,coeff_weightedSeries,coeff_cut,ite_eq_right hu.not_ge,
    ite_eq_right hv.not_ge,nonprincipal_typeI_zero χ hm hnp hbudget,zero_add,sub_zero] using H

set_option maxHeartbeats 4000000 in
theorem liouville_high_coefficient [CharP K 2] (χ : PolynomialCharacter m) (hm : m.Monic)
    (hnp : ¬χ.IsPrincipal) {u v n : ℕ} (hv : v< n) (hbudget : m.natDegree+u+v ≤ n) :
    weightedCoeff χ lambdaK n =
      PowerSeries.coeff n (cut u (weightedSeries χ muK) * squareSeries χ) +
      PowerSeries.coeff n ((weightedSeries χ muK-cut u (weightedSeries χ muK)) *
        (squareSeries χ-LSeries χ*cut v (weightedSeries χ lambdaK))) := by
  have H := congrArg (PowerSeries.coeff n) (vaughan_liouville χ u v)
  simpa only [map_add,map_sub,coeff_weightedSeries,coeff_cut,ite_eq_right hv.not_ge,
    nonprincipal_typeI_zero χ hm hnp hbudget,zero_add,sub_zero] using H

set_option maxHeartbeats 4000000 in
theorem short_remainders_zero [CharP K 2] (χ : PolynomialCharacter m) {k v : ℕ} (hk : k≤ v) :
    PowerSeries.coeff k (1-LSeries χ*cut v (weightedSeries χ muK)) = 0 ∧
      PowerSeries.coeff k (squareSeries χ-LSeries χ*cut v (weightedSeries χ lambdaK)) = 0 := by
  have same (f : PowerSeries ℂ) : PowerSeries.coeff k (LSeries χ*cut v f) =
      PowerSeries.coeff k (LSeries χ*f) := by
    simp only [PowerSeries.coeff_mul]
    apply sum_congr rfl
    intro ij hij
    have hi := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [coeff_cut,ite_eq_left (by omega)]
  constructor
  · rw [map_sub,same,mul_comm,mobius_series_mul_L,sub_self]
  · have he : LSeries χ * weightedSeries χ lambdaK = squareSeries χ := by
      rw [liouville_series,mul_left_comm,mul_comm (LSeries χ),mobius_series_mul_L,mul_one]
      rfl
    rw [map_sub,same,he,sub_self]

set_option maxHeartbeats 4000000 in
theorem p4_degree_budget {n M H g Δ : ℕ} (hg : g≤ H) (hmod : M+Δ+H ≤ n/2) :
    let n' := n-g
    M + n'/4+n'/4 ≤ n' ∧ M≤ n' ∧ g+n'=n := by
  dsimp
  omega

set_option maxHeartbeats 4000000 in
theorem p4_progression_reduction {m h : K[X]} (hm : m.Monic) (hh : h ≠ 0)
    (n Δ : ℕ) (hbudget : m.natDegree+Δ+h.natDegree≤ n/2) :
    let g := GoldbachF2tExp2CorrAux.Part29b.monicGcdK m h
    let M := m /ₘ g
    let a := h /ₘ g
    let n' := n-g.natDegree
    IsCoprime M a ∧ m=g*M ∧ m.natDegree+n'/4+n'/4≤ n' ∧
      progressionSum n m h muK = muK g*progressionSum n' M a
        (fun F => if IsCoprime g F then muK F else 0) ∧
      progressionSum n m h lambdaK = lambdaK g*progressionSum n' M a lambdaK := by
  intro g M a n'
  obtain ⟨hg,_hm,hmg,hhg,hcop⟩ := Part36b2a.coprime_quotient_by_monicGcdK (b:=h) hm
  change g.Monic at hg
  change m=g*M at hmg
  change h=g*a at hhg
  have budget := p4_degree_budget (g:=g.natDegree) (natDegree_le_of_dvd ⟨a,hhg⟩ hh) hbudget
  refine ⟨hcop,hmg,budget.1,?_,?_⟩
  · simpa only [←hmg,←hhg,budget.2.2,n'] using mobius_progression_common_factor hg n' M a
  · simpa only [←hmg,←hhg,budget.2.2,n'] using liouville_progression_common_factor hg n' M a

set_option maxHeartbeats 4000000 in
private theorem long_coeff (χ : PolynomialCharacter m) (B : PowerSeries ℂ)
    (n u v : ℕ) (hz : ∀ k≤ v, PowerSeries.coeff k B=0) :
    PowerSeries.coeff n ((weightedSeries χ muK-cut u (weightedSeries χ muK))*B) =
      ∑ A ∈ (range (n+1)).filter (fun A => u< A ∧ v< n-A),
        weightedCoeff χ muK A * PowerSeries.coeff (n-A) B := by
  rw [PowerSeries.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_filter]
  apply sum_congr rfl
  intro A _
  rw [map_sub,coeff_cut,coeff_weightedSeries]
  by_cases ha : A≤ u
  · simp [ha,not_lt.mpr ha]
  · by_cases hb : n-A≤ v
    · simp [not_lt.mpr hb,hz _ hb]
    · simp [ha,lt_of_not_ge ha,lt_of_not_ge hb]

set_option maxHeartbeats 4000000 in
theorem mobius_bilinear_layers [CharP K 2] (χ : PolynomialCharacter m) (hm : m.Monic)
    (hnp : ¬χ.IsPrincipal) {u v n : ℕ} (hu : u< n) (hv : v< n)
    (hbudget : m.natDegree+u+v ≤ n) :
    weightedCoeff χ muK n =
      ∑ A ∈ (range (n+1)).filter (fun A => u< A ∧ v< n-A),
        weightedCoeff χ muK A * PowerSeries.coeff (n-A)
          (1-LSeries χ*cut v (weightedSeries χ muK)) := by
  rw [mobius_high_coefficient χ hm hnp hu hv hbudget]
  exact long_coeff χ _ n u v (fun k hk => (short_remainders_zero χ hk).1)

set_option maxHeartbeats 4000000 in
theorem liouville_bilinear_layers [CharP K 2] (χ : PolynomialCharacter m) (hm : m.Monic)
    (hnp : ¬χ.IsPrincipal) {u v n : ℕ} (hv : v< n) (hbudget : m.natDegree+u+v ≤ n) :
    weightedCoeff χ lambdaK n =
      PowerSeries.coeff n (cut u (weightedSeries χ muK)*squareSeries χ) +
      ∑ A ∈ (range (n+1)).filter (fun A => u< A ∧ v< n-A),
        weightedCoeff χ muK A * PowerSeries.coeff (n-A)
          (squareSeries χ-LSeries χ*cut v (weightedSeries χ lambdaK)) := by
  rw [liouville_high_coefficient χ hm hnp hv hbudget]
  congr 1
  exact long_coeff χ _ n u v (fun k hk => (short_remainders_zero χ hk).2)

set_option maxHeartbeats 4000000 in
theorem square_coefficient (χ : PolynomialCharacter m) (n u : ℕ) :
    PowerSeries.coeff n (cut u (weightedSeries χ muK)*squareSeries χ) =
      ∑ A ∈ (range (n+1)).filter (fun A => A≤ u ∧ 2∣n-A),
        weightedCoeff χ muK A * (Part46l.sqChar χ).monicSum ((n-A)/2) := by
  rw [PowerSeries.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_filter]
  apply sum_congr rfl
  intro A _
  simp only [coeff_cut,squareSeries,PowerSeries.coeff_expand,coeff_weightedSeries,SuperPolyChar2.Part47j.LSeries,PowerSeries.coeff_mk]
  by_cases hA : A≤ u <;> by_cases he : 2∣n-A <;> simp [hA,he]

end SuperPolyChar2.Part48a

end Part48aVaughan

