import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Standard
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Window
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Jets
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.LocalPolynomials

noncomputable section
namespace FullMoment.Affine

open Function

variable {I : Type} {d : I → ℕ}
variable {A B : (I → K) → I → K}

structure BandOp (d : I → ℕ) (A : (I → K) → I → K) : Prop where
  add : ∀ f g, A (f+g) = A f + A g
  smul : ∀ (a : K) f, A (a • f) = a • A f
  band : ∃ k : ℕ, ∀ (f : I → K) (i : I) (L : ℝ), 0 ≤ L →
    (∀ j, d i ≤ d j + k → d j ≤ d i + k → ‖f j‖ ≤ L) → ‖A f i‖ ≤ L

namespace BandOp

lemma bound (ha : BandOp d A) (f : I → K) (L : ℝ) (hL : 0 ≤ L)
    (h : ∀ i, ‖f i‖ ≤ L) (i : I) : ‖A f i‖ ≤ L := by
  obtain ⟨_,hk⟩ := ha.band
  exact hk f i L hL (fun j _ _ => h j)

lemma oc (ha : BandOp d A) {f : I → K} (hf : OC d f) : OC d (A f) := by
  obtain ⟨k,hk⟩ := ha.band
  obtain ⟨ρ,C,hρ,hρ1,hC,hf⟩ := hf
  refine ⟨ρ,C / ρ^k,hρ,hρ1,by positivity,fun i =>
    hk f i _ (by positivity) (fun j hj _ => (hf _).trans ?_)⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hρ1.le hj) hC

lemma zero (d : I → ℕ) : BandOp d (fun _ => 0) := by
  refine ⟨by simp,by simp,0,fun f i L hL h => ?_⟩
  simpa using hL

lemma identity (d : I → ℕ) : BandOp d (fun f => f) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,0,fun _ i _ _ h => h i le_rfl le_rfl⟩

lemma plus (ha : BandOp d A) (hb : BandOp d B) :
    BandOp d (fun f => A f + B f) := by
  refine ⟨fun f g => ?_,fun a f => ?_,?_⟩
  · rw [ha.add,hb.add]; abel
  · rw [ha.smul,hb.smul,smul_add]
  obtain ⟨k,hk⟩ := ha.band
  obtain ⟨m,hm⟩ := hb.band
  refine ⟨k+m,fun f i L hL h => ?_⟩
  rw [Pi.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (hk f i L hL fun j _ _ => h j (by omega) (by omega))
      (hm f i L hL fun j _ _ => h j (by omega) (by omega)))

lemma minus (ha : BandOp d A) (hb : BandOp d B) :
    BandOp d (fun f => A f - B f) := by
  refine ⟨fun f g => ?_,fun a f => ?_,?_⟩
  · rw [ha.add,hb.add]; abel
  · rw [ha.smul,hb.smul,smul_sub]
  obtain ⟨k,hk⟩ := ha.band
  obtain ⟨m,hm⟩ := hb.band
  refine ⟨k+m,fun f i L hL h => ?_⟩
  rw [Pi.sub_apply,sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (hk f i L hL fun j _ _ => h j (by omega) (by omega))
      (by rw [norm_neg]; exact hm f i L hL fun j _ _ => h j (by omega) (by omega)))

lemma comp (ha : BandOp d A) (hb : BandOp d B) :
    BandOp d (fun f => A (B f)) := by
  refine ⟨fun f g => by rw [hb.add,ha.add],fun a f => by rw [hb.smul,ha.smul],?_⟩
  obtain ⟨k,hk⟩ := ha.band
  obtain ⟨m,hm⟩ := hb.band
  refine ⟨k+m,fun f i L hL h => hk _ i L hL fun j _ _ => hm _ j L hL fun t _ _ => ?_⟩
  exact h t (by omega) (by omega)

lemma iter (ha : BandOp d A) (n : ℕ) : BandOp d (A^[n]) := by
  induction n with
  | zero => exact identity d
  | succ n ih =>
    rw [iterate_succ']
    exact ha.comp ih

lemma sum {J : Type} (s : Finset J) (C : J → (I → K) → I → K) (h : ∀ i ∈ s, BandOp d (C i)) :
    BandOp d (fun f => ∑ i ∈ s, C i f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero d
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).plus (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma scale (ha : BandOp d A) (a : K) (h : ‖a‖ ≤ 1) :
    BandOp d (fun f => a • A f) := by
  refine ⟨fun f g => by rw [ha.add,smul_add],fun b f => by rw [ha.smul,smul_comm a b],?_⟩
  obtain ⟨k,hk⟩ := ha.band
  refine ⟨k,fun f i L hL hh => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (hk f i L hL hh)

lemma coord (u : I → I) (a : I → K) (k : ℕ) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hu : ∀ i, d i ≤ d (u i) + k ∧ d (u i) ≤ d i + k) :
    BandOp d (fun f i => a i * f (u i)) := by
  refine ⟨fun f g => ?_,fun b f => ?_,k,fun f i L hL hh => ?_⟩
  · funext i; simp [mul_add]
  · funext i; simp [mul_left_comm]
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans (hh _ (hu i).1 (hu i).2)

lemma branch (p : I → Prop) [DecidablePred p] (u : (i : I) → p i → I) (a : I → K)
    (k : ℕ) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hu : ∀ i h, d i ≤ d (u i h) + k ∧ d (u i h) ≤ d i + k) :
    BandOp d (fun f i => if h : p i then a i * f (u i h) else 0) := by
  refine ⟨fun f g => ?_,fun b f => ?_,k,fun f i L hL hh => ?_⟩
  · funext i; by_cases h : p i <;> simp [h,mul_add]
  · funext i; by_cases h : p i <;> simp [h,mul_left_comm]
  split
  · rename_i h
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans (hh _ (hu i h).1 (hu i h).2)
  simpa using hL

end BandOp
end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial Function

variable {I : Type} (d : I → ℕ) {D : Polynomial K} {e c M : ℕ} {P : BiPoly}

lemma band_plainPart (D : Polynomial K) (r s : Fin D.natDegree) :
    BandOp (uvDeg d D) (plainPart D r s) := by
  have ht := BandOp.branch (d := uvDeg d D) (fun z => z.1.2 = r)
    (fun z _ => ((z.1.1,s),z.2)) (fun _ => 1) D.natDegree (by simp) (by
      intro z h
      have := z.1.2.isLt
      simp only [uvDeg,laurentDeg,frontDeg]
      omega)
  simpa [plainPart] using! ht

lemma band_plainShift (D : Polynomial K) : BandOp (uvDeg d D) (plainShift D) := by
  have ht := BandOp.coord (d := uvDeg d D) (fun z => (z.1,z.2-1)) (fun _ => 1) 1
    (by simp) (by intro z; simp only [uvDeg,laurentDeg]; omega)
  simpa [plainShift] using! ht

lemma band_plainMulPart (hd : Mono D) (r : Fin D.natDegree) :
    BandOp (uvDeg d D) (plainMulPart hd r) := by
  unfold plainMulPart
  by_cases h : r.val+1 < D.natDegree
  · simp only [dite_eq_left h]
    exact band_plainPart d D _ _
  simp only [dite_eq_right h]
  refine ((band_plainShift d D).comp (band_plainPart d D _ _)).minus ?_
  exact BandOp.sum Finset.univ (fun s q => D.coeff s.val • plainPart D s r q)
    (fun s _ => (band_plainPart d D s r).scale _ (hd.norm _))

lemma band_plainMulT (hd : Mono D) : BandOp (uvDeg d D) (plainMulT hd) :=
  BandOp.sum Finset.univ (plainMulPart hd) (fun r _ => band_plainMulPart d hd r)

lemma band_plainPoly (hd : Mono D) {A : Polynomial K} (ha : ∀ n, ‖A.coeff n‖ ≤ 1) :
    BandOp (uvDeg d D) (plainPoly hd A) :=
  BandOp.sum (Finset.range (A.natDegree+1)) (fun r q => A.coeff r • (plainMulT hd)^[r] q)
    (fun r _ => ((band_plainMulT d hd).iter r).scale _ (ha r))

lemma band_stdPartX (D : Polynomial K) (r s : Fin e) :
    BandOp (stdDeg d e D) (stdPartX r s) := by
  have ht := BandOp.branch (d := stdDeg d e D) (fun z => z.1.1.1.2 = r)
    (fun z _ => ((((z.1.1.1.1,s),z.1.1.2),z.1.2),z.2)) (fun _ => 1) e (by simp) (by
      intro z h
      have := z.1.1.1.2.isLt
      simp only [stdDeg,uvDeg,outDeg,laurentDeg,frontDeg]
      omega)
  simpa [stdPartX] using! ht

lemma band_stdShiftG (e : ℕ) (D : Polynomial K) : BandOp (stdDeg d e D) stdShiftG := by
  have ht := BandOp.coord (d := stdDeg d e D)
    (fun z => (((z.1.1.1,z.1.1.2-1),z.1.2),z.2)) (fun _ => 1) 1
    (by simp) (by intro z; simp only [stdDeg,uvDeg,outDeg,laurentDeg,frontDeg]; omega)
  simpa [stdShiftG] using! ht

set_option maxHeartbeats 700000 in
lemma band_stdMulXpart (he : 0 < P.natDegree) (hd : Mono D)
    (hP : GoodPoly c M P) (r : Fin P.natDegree) :
    BandOp (stdDeg d P.natDegree D) (stdMulXpart P he hd r) := by
  unfold stdMulXpart
  by_cases h : r.val+1 < P.natDegree
  · simp only [dite_eq_left h]
    exact band_stdPartX d D _ _
  simp only [dite_eq_right h]
  refine ((band_stdShiftG d P.natDegree D).comp (band_stdPartX d D (firstX he) r)).minus ?_
  exact BandOp.sum Finset.univ (fun s : Fin P.natDegree => fun q => plainPoly hd (P.coeff s.val) (stdPartX s r q))
    (fun s _ => (band_plainPoly (outDeg d P.natDegree) hd (hP.norm s.val)).comp
      (band_stdPartX d D s r))

lemma band_stdMulX (he : 0 < P.natDegree) (hd : Mono D) (hP : GoodPoly c M P) :
    BandOp (stdDeg d P.natDegree D) (stdMulX P he hd) :=
  BandOp.sum Finset.univ (stdMulXpart P he hd) (fun r _ => band_stdMulXpart d he hd hP r)

lemma band_stdBiAct (he : 0 < P.natDegree) (hd : Mono D) (hP : GoodPoly c M P)
    {A : BiPoly} (ha : ∀ x t, ‖(A.coeff x).coeff t‖ ≤ 1) :
    BandOp (stdDeg d P.natDegree D) (stdBiAct P he hd A) :=
  BandOp.sum (Finset.range (A.natDegree+1))
    (fun r q => plainPoly hd (A.coeff r) ((stdMulX P he hd)^[r] q))
    (fun r _ => (band_plainPoly (outDeg d P.natDegree) hd (ha r)).comp
      ((band_stdMulX d he hd hP).iter r))

lemma band_stdOutX (e : ℕ) (D : Polynomial K) : BandOp (stdDeg d e D) stdOutX :=
  BandOp.branch (d := stdDeg d e D) (fun z => z.1.1.1.2.val+1 < e)
    (fun z h => ((((z.1.1.1.1,⟨z.1.1.1.2.val+1,h⟩),z.1.1.2),z.1.2),z.2))
    (fun z => ((z.1.1.1.2.val+1:ℕ):K)) 1
    (fun _ => IsUltrametricDist.norm_natCast_le_one K _)
    (by intro z h; simp only [stdDeg,uvDeg,outDeg,laurentDeg,frontDeg]; omega)

lemma band_stdLog (e : ℕ) (D : Polynomial K) : BandOp (stdDeg d e D) stdLog := by
  refine BandOp.coord (d := stdDeg d e D)
    (fun z => (((z.1.1.1,z.1.1.2+1),z.1.2),z.2)) (fun z => ((z.1.1.2:K)+1/2)) 1 ?_
    (by intro z; simp only [stdDeg,uvDeg,outDeg,laurentDeg,frontDeg]; omega)
  intro z
  refine (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (IsUltrametricDist.norm_intCast_le_one K _) ?_)
  have ht : ‖(2:K)‖ = 1 := by
    rw [← Nat.cast_ofNat (n:=2),norm_nat_three]
    exact Padic.norm_natCast_eq_one_iff.mpr (by decide)
  rw [norm_div,norm_one,ht,div_one]

lemma band_standardDX (he : 0 < P.natDegree) (hd : Mono D) (hP : GoodPoly c M P) :
    BandOp (stdDeg d P.natDegree D) (standardDX P he hd) := by
  refine (band_stdOutX d _ D).plus ((band_stdBiAct d he hd hP
    (A := derivative P) ?_).comp (band_stdLog d _ D))
  intro x t
  rw [coeff_derivative,← Nat.cast_add_one,← C_eq_natCast,coeff_mul_C,norm_mul]
  exact mul_le_one₀ (hP.norm x.succ t) (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K _)

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial Function

variable {I : Type} {d : I → ℕ} {D : Polynomial K} {c M : ℕ} {P : BiPoly}

theorem standardDX_add (he : 0 < P.natDegree) (hd : Mono D) (hP : GoodPoly c M P)
    (f g : StdCore I P.natDegree D → K) :
    standardDX P he hd (f+g) = standardDX P he hd f + standardDX P he hd g :=
  (band_standardDX (fun _ : I => 0) he hd hP).add f g

theorem standardDX_smul (he : 0 < P.natDegree) (hd : Mono D) (hP : GoodPoly c M P)
    (a : K) (f : StdCore I P.natDegree D → K) :
    standardDX P he hd (a • f) = a • standardDX P he hd f :=
  (band_standardDX (fun _ : I => 0) he hd hP).smul a f

theorem standardDX_bound (he : 0 < P.natDegree) (hd : Mono D) (hP : GoodPoly c M P)
    (f : StdCore I P.natDegree D → K) (L : ℝ) (hL : 0 ≤ L)
    (h : ∀ i, ‖f i‖ ≤ L) (i : StdCore I P.natDegree D) :
    ‖standardDX P he hd f i‖ ≤ L :=
  (band_standardDX (fun _ : I => 0) he hd hP).bound f L hL h i

theorem standardDX_band (d : I → ℕ) (he : 0 < P.natDegree) (hd : Mono D) (hP : GoodPoly c M P) :
    ∃ k : ℕ, ∀ (f : StdCore I P.natDegree D → K) (i : StdCore I P.natDegree D)
      (L : ℝ), 0 ≤ L → (∀ j, stdDeg d P.natDegree D i ≤ stdDeg d P.natDegree D j + k →
        stdDeg d P.natDegree D j ≤ stdDeg d P.natDegree D i + k → ‖f j‖ ≤ L) →
      ‖standardDX P he hd f i‖ ≤ L :=
  (band_standardDX d he hd hP).band

theorem OC.standardDX (he : 0 < P.natDegree) (hd : Mono D) (hP : GoodPoly c M P)
    {f : StdCore I P.natDegree D → K} (hf : OC (stdDeg d P.natDegree D) f) :
    OC (stdDeg d P.natDegree D) (standardDX P he hd f) :=
  (band_standardDX d he hd hP).oc hf

def stdDXMap (I : Type) (he : 0 < P.natDegree) (hd : Mono D) (hP : GoodPoly c M P) :
    (StdCore I P.natDegree D → K) →ₗ[K] (StdCore I P.natDegree D → K) where
  toFun := standardDX P he hd
  map_add' := standardDX_add he hd hP
  map_smul' := standardDX_smul he hd hP

end FullMoment.Affine
end

namespace FullMoment.Affine
open Dwork Polynomial
open scoped Classical
noncomputable section

abbrev XCore (I : Type) (e : ℕ) (D : Polynomial K) := UVCore (I × Fin (e-1)) D
abbrev xDeg {I : Type} (d : I → ℕ) (e : ℕ) (D : Polynomial K) := uvDeg (frontDeg d (e-1)) D

variable {I : Type} {d : I → ℕ} {e : ℕ} {D : Polynomial K}

def embed (v : XCore I e D → K) : StdCore I e D → K :=
  fun z => if h : z.1.1.1.2.val < e-1 ∧ z.1.1.2 = 0 then
    v (((z.1.1.1.1,⟨z.1.1.1.2.val,h.1⟩),z.1.2),z.2) else 0

structure ExactX (d : I → ℕ) (P : BiPoly) (he : 0 < P.natDegree) (hd : Mono D) : Prop where
  onto : ∀ y, OC (stdDeg d P.natDegree D) y → ∃ f v,
    OC (stdDeg d P.natDegree D) f ∧ OC (xDeg d P.natDegree D) v ∧
      standardDX P he hd f + embed v = y
  zero : ∀ f v, OC (stdDeg d P.natDegree D) f → OC (xDeg d P.natDegree D) v →
    standardDX P he hd f + embed v = 0 → f = 0 ∧ v = 0

lemma OC.embed {v : XCore I e D → K} (hv : OC (xDeg d e D) v) :
    OC (stdDeg d e D) (FullMoment.Affine.embed v) := by
  obtain ⟨ρ,C,hρ,hρ',hC,hv⟩ := hv
  refine ⟨ρ,C,hρ,hρ',hC,fun z => ?_⟩
  rw [FullMoment.Affine.embed]
  split
  · rename_i h
    simpa only [stdDeg,xDeg,uvDeg,frontDeg,outDeg,laurentDeg,h.2,Int.natAbs_zero,add_zero]
      using hv (((z.1.1.1.1,⟨z.1.1.1.2.val,h.1⟩),z.1.2),z.2)
  · rw [norm_zero]
    positivity

lemma embed_add (v w : XCore I e D → K) :
    embed (e := e) (v + w) = embed v + embed w := by
  funext z
  simp only [embed,Pi.add_apply]
  split <;> simp

lemma embed_const (a : K) (v : XCore I e D → K) :
    embed (e := e) (a • v) = a • embed v := by
  funext z
  simp only [embed,Pi.smul_apply]
  split <;> simp

lemma embed_zero : embed (e := e) (0 : XCore I e D → K) = 0 := by
  funext z
  simp [embed]

end
end FullMoment.Affine

namespace FullMoment.Connection
open Polynomial Finset Dwork FullMoment.Germ FullMoment.Forms FullMoment.Kummer
open scoped Classical
noncomputable section

def CompatibleDen (G : Affine.BiPoly) (D : RingT) : Prop :=
  ∃ (S : RingT) (A H : ℕ), Separator G S ∧ (∀ i, ‖S.coeff i‖ ≤ 1) ∧
    ∀ a m : ℕ, ∃ u : RingT, u.natDegree ≤ H*(a+m) ∧ (∀ i, ‖u.coeff i‖ ≤ 1) ∧
      ∀ i, ‖(D^(A*(a+m)) - S^a*u).coeff i‖ ≤ (1/3:ℝ)^m

variable {ι : Type} [Fintype ι] {U V S W D : RingT} {G : Affine.BiPoly}

lemma bounded_mul {L M : ℝ} (hU : Bound U L) (hV : Bound V M) :
    Bound (U*V) (L*M) := by
  intro i
  rw [coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hU.nonneg hV.nonneg)
  intro z _
  rw [norm_mul]
  exact mul_le_mul (hU _) (hV _) (norm_nonneg _) hU.nonneg

lemma approximate_pow {H : ℕ} (he : W = S*U + V) (hW : Bound W 1)
    (hU : Bound U 1) (hV : Bound V (1/3)) (hwd : W.natDegree ≤ H)
    (hud : U.natDegree ≤ H) (hvd : V.natDegree ≤ H) (a m : ℕ) :
    ∃ u : RingT, u.natDegree ≤ H*(a+m) ∧ Bound u 1 ∧
      Bound (W^(a+m) - S^a*u) ((1/3:ℝ)^m) := by
  induction a generalizing m with
  | zero =>
    refine ⟨W^m, ?_, hW.pow m, ?_⟩
    · rw [natDegree_pow,zero_add,Nat.mul_comm]
      exact Nat.mul_le_mul_right _ hwd
    intro i
    rw [zero_add,pow_zero,one_mul,sub_self,coeff_zero,norm_zero]
    positivity
  | succ a ia =>
    induction m with
    | zero =>
      refine ⟨0, by simp, fun i => by simp, ?_⟩
      rw [mul_zero,sub_zero,pow_zero]
      exact hW.pow _
    | succ m im =>
      obtain ⟨x,hx,hxb,hxe⟩ := ia (m+1)
      obtain ⟨y,hy,hyb,hye⟩ := im
      refine ⟨U*x+V*y,?_,?_,?_⟩
      · apply natDegree_add_le_of_degree_le
        · refine natDegree_mul_le.trans ((Nat.add_le_add hud hx).trans ?_)
          exact le_of_eq (by ring)
        · refine natDegree_mul_le.trans ((Nat.add_le_add hvd hy).trans ?_)
          exact le_of_eq (by ring)
      · exact (Bound.mul_left hU hxb).add (Bound.mul_left (hV.mono (by norm_num)) hyb)
      · have hx' := Bound.mul_left (show Bound (S*U) 1 by
          rw [show S*U = W-V by rw [he,add_sub_cancel_right]]
          exact hW.sub (hV.mono (by norm_num))) hxe
        have hy' := bounded_mul hV hye
        rw [← pow_succ'] at hy'
        have hr : W^(a+1+(m+1)) - S^(a+1)*(U*x+V*y) =
            S*U*(W^(a+(m+1)) - S^a*x) + V*(W^(a+1+m) - S^(a+1)*y) := by
          rw [Nat.add_succ, pow_succ' W, show a+(m+1) = a+1+m by omega, pow_succ' S]
          conv_lhs => lhs; lhs; rw [he]
          ring
        rw [hr]
        exact hx'.add hy'

lemma compatible_of_approx {A : ℕ} (hs : Separator G S) (hS : Bound S 1) (hD : Bound D 1)
    (hU : Bound U 1) (he : Bound (D^A - S*U) (1/3)) : CompatibleDen G D := by
  let H := (D^A).natDegree + U.natDegree + (D^A - S*U).natDegree
  refine ⟨S,A,H,hs,hS,fun a m => ?_⟩
  rw [pow_mul]
  exact approximate_pow (show D^A = S*U + (D^A-S*U) by abel) (hD.pow A) hU he
    (by unfold H; omega) (by unfold H; omega) (by unfold H; omega) a m

lemma compatible_exact {B : ι → RingT} (hb : Function.Injective B)
    (he : 0 < Fintype.card ι) (hD : ∀ i, ‖D.coeff i‖ ≤ 1) (hd : ∀ i, delta B i ∣ D) :
    CompatibleDen (biRoots B) D := by
  refine compatible_of_approx (A:=2) (sep_delta hb he hd) (Bound.pow hD 2) hD Bound.one ?_
  intro i
  rw [mul_one, sub_self, coeff_zero, norm_zero]
  norm_num

lemma prod_power_dvd {J : Type} (s : Finset J) (f : J → Poly) (P : Poly)
    (h : ∀ j ∈ s, ∃ k : ℕ, f j ∣ P^k) : ∃ k : ℕ, ∏ j ∈ s, f j ∣ P^k := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert i s hi ih =>
    obtain ⟨k,hk⟩ := h i (mem_insert_self _ _)
    obtain ⟨l,hl⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    exact ⟨k+l,by rw [prod_insert hi,pow_add]; exact mul_dvd_mul hk hl⟩

lemma one_third_bound (A : Polynomial ℤ) (h : A.map (Int.castRingHom (ZMod 3)) = 0) :
    Bound (A.map (Int.castRingHom K)) (1/3) := by
  intro i
  have he : ((A.coeff i : ℤ): ZMod 3) = 0 := by
    have hi := congrArg (fun p : Poly => p.coeff i) h
    change (A.map (Int.castRingHom (ZMod 3))).coeff i = _ at hi
    rw [coeff_map] at hi
    exact hi
  have h' := teichCoeff_norm 1 (A.coeff i)
  rw [he, teichCoeff_zero, sub_zero] at h'
  rw [coeff_map,one_div]
  exact h'

def diffInteger (b : ι → Poly) : Polynomial ℤ :=
  ∏ i, ∏ l ∈ univ.erase i, (intRepresentative (b l) - intRepresentative (b i))

lemma diffInteger_lift (b : ι → Poly) :
    (diffInteger b).map (Int.castRingHom K) = ∏ i, delta (liftUni ∘ b) i := by
  simp only [diffInteger,Polynomial.map_prod,Polynomial.map_sub,delta,Function.comp_apply,liftUni]

lemma diffInteger_power {b : ι → Poly} {P : Poly}
    (hd : ∀ i j, i ≠ j → ∃ m : ℕ, b i - b j ∣ P^m) :
    ∃ k : ℕ, (diffInteger b).map (Int.castRingHom (ZMod 3)) ∣ P^k := by
  simp only [diffInteger,Polynomial.map_prod,Polynomial.map_sub,intRepresentative_mod]
  exact prod_power_dvd _ _ _ fun i _ => prod_power_dvd _ _ _
    (fun l hl => hd l i (mem_erase.mp hl).1)

lemma compatible_lift {b : ι → Poly} {P : Poly} (hb : Function.Injective b)
    (he : 0 < Fintype.card ι) (hd : ∀ i j, i ≠ j → ∃ m : ℕ, b i - b j ∣ P^m) :
    CompatibleDen (biRoots (liftUni ∘ b)) (liftUni P) := by
  obtain ⟨k,hk⟩ := diffInteger_power hd
  let T := ∏ i, delta (liftUni ∘ b) i
  have hs : Separator (biRoots (liftUni ∘ b)) (T^2) :=
    sep_delta (liftUni_injective.comp hb) he (fun i => dvd_prod_of_mem _ (mem_univ i))
  have ht : Bound T 1 := by
    intro i
    unfold T
    rw [← diffInteger_lift, coeff_map]
    exact norm_intCast_padicComplex_le_one (p:=3) ((diffInteger b).coeff i)
  have hu : ((diffInteger b).map (Int.castRingHom (ZMod 3)))^2 ∣ P^(k*2) := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hk 2
  obtain ⟨u,hu⟩ := hu
  refine compatible_of_approx (A:=k*2) hs (ht.pow 2) (liftUni_norm P) (liftUni_norm u) ?_
  let F := (intRepresentative P)^(k*2) - (diffInteger b)^2 * intRepresentative u
  have hf : F.map (Int.castRingHom (ZMod 3)) = 0 := by
    unfold F
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_pow,
      intRepresentative_mod, intRepresentative_mod,hu,sub_self]
  have hf' := one_third_bound F hf
  unfold F at hf'
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_pow,
    diffInteger_lift] at hf'
  exact hf'


end
end FullMoment.Connection
