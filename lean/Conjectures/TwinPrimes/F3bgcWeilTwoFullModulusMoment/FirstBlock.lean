import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Arrange
import Mathlib.Algebra.Polynomial.Derivative

namespace FullMoment.Forms.Slots
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section

variable {J ι : Type} [Fintype J] [Fintype ι] {b : ι → Polynomial K} {Δ : Polynomial K} {c : ℕ}

abbrev plainSpace (b : ι → Polynomial K) (Δ : Polynomial K) :=
  plainOut Affine.noDeg b Δ

abbrev plainSource := Koszul.OCV (Five Empty)

def plainProj (b : ι → Polynomial K) (Δ : Polynomial K) (x : plainSource) :=
  Affine.secondProj (dworkGamma 3) (biRoots b) Δ
    (asFive (ytx Empty) noIndex x.val)

structure Good (b : ι → Polynomial K) (Δ : Polynomial K) (c : ℕ) : Prop where
  nonempty : 0 < Fintype.card ι
  main : Affine.Mono Δ
  weight : 0 < c
  bound : Affine.GoodPoly c (c*(biRoots b).natDegree) (biRoots b)

lemma Good.deg (h : Good b Δ c) : 0 < (biRoots b).natDegree := by
  rw [Connection.roots_degree]
  exact h.nonempty

lemma Good.of_lift {u : ι → Poly} (hne : 0 < Fintype.card ι)
    (hd : Affine.Mono Δ) (hc : 0 < c) (hb : ∀ i, (u i).natDegree ≤ c) :
    Good (liftUni ∘ u) Δ c := ⟨hne,hd,hc,liftUni_good u hb⟩

def Good.plainMap (h : Good b Δ c) : plainSource →ₗ[K] plainSpace b Δ :=
  (Affine.vwMap (Affine.outDeg Affine.noDeg (biRoots b).natDegree)
    h.main gamma_norm_three).comp
    ((Affine.firstMap Affine.noDeg h.weight h.deg (Connection.roots_monic _)
      h.bound gamma_norm_three).comp
      (fiveEquiv (ytx Empty) noIndex noIndex_total h.weight).toLinearMap)

lemma Good.plainMap_apply (h : Good b Δ c) (x : plainSource) :
    (h.plainMap x).val = plainProj b Δ x := rfl

lemma Good.plainMap_surj (h : Good b Δ c) : Function.Surjective h.plainMap :=
  (Affine.vwMap_surj _ h.main gamma_norm_three).comp
    ((Affine.firstMap_surj Affine.noDeg h.weight h.deg (Connection.roots_monic _)
      h.bound gamma_norm_three).comp
      (fiveEquiv (ytx Empty) noIndex noIndex_total h.weight).surjective)

variable {a : J → K} {W : J → Index (Fin 6)}

theorem Good.six (h : Good b Δ c) (e : Order (Fin 6)) (he : phaseForm a W = sixOver b Δ) :
    ∃ E : Fin 6 → Module.End K (plainSpace b Δ),
      Koszul.Reduces univ (Koszul.direction sixMask ∅ a W) {0,1} E 4 ∧
      ∀ i ∈ ({0,1} : Finset (Fin 6)), ∀ x : plainSource,
        E i (h.plainMap x) = h.plainMap (reduced standalone sixMask ∅ a W i x) := by
  have hb : BlockEqs (loc standalone) b Δ (sixOver b Δ) 0 := by
    rw [standalone_loc]
    exact sixOver_block b Δ
  obtain ⟨E,hE,hact⟩ := plain standalone e hb he standalone_masks noIndex noIndex_total
    h.weight h.deg (Connection.roots_monic _) h.bound h.main
  rw [standalone_rest] at hE hact
  exact ⟨E,hE,fun i hi x => Subtype.ext (hact i hi x)⟩

theorem Good.six_low (h : Good b Δ c) (e : Order (Fin 6))
    (he : phaseForm a W = sixOver b Δ) :
    ClearBelow sixMask ∅ a W e 4 := by
  obtain ⟨_,hE,_⟩ := h.six e he
  exact hE.below_full e

end
end FullMoment.Forms.Slots

namespace FullMoment.Forms.Slots
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section

variable {J ι : Type} [Fintype J] [Fintype ι] {b : ι → Poly} {Δ : Poly} {c n M : ℕ}

abbrev chainSpace (n : ℕ) (b : ι → Poly) (Δ : Poly) :=
  chainOut (total (I := ChainBlock n)) (liftUni ∘ b) (liftUni Δ)

abbrev chainSource (n : ℕ) := Koszul.OCV (Five (Option (ChainBlock n)))

def chainProj (n M : ℕ) (b : ι → Poly) (Δ : Poly) (x : chainSource n) :=
  Affine.chainProj (dworkGamma 3) (biRoots (liftUni ∘ b)) (liftUni Δ) M
    (asFive (ytx (Option (ChainBlock n))) residual x.val)

def Good.chainMap (h : Good (liftUni ∘ b) (liftUni Δ) c) (n M : ℕ) : chainSource n →ₗ[K] chainSpace n b Δ :=
  let d := total (I := ChainBlock n)
  let m := (biRoots (liftUni ∘ b)).natDegree
  (Affine.chainMapVW (Affine.outDeg d m) h.main gamma_norm_three M).comp
    ((Affine.shuffleMap d m).toLinearMap.comp
      ((Affine.firstMap (Affine.lineDeg d) h.weight h.deg (Connection.roots_monic _)
        h.bound gamma_norm_three).comp
        (fiveEquiv (ytx (Option (ChainBlock n))) residual
          (total_line (Equiv.refl _)) h.weight).toLinearMap))

lemma Good.chainMap_apply (h : Good (liftUni ∘ b) (liftUni Δ) c) (x : chainSource n) :
    (h.chainMap n M x).val = chainProj n M b Δ x := rfl

lemma Good.chainMap_surj (h : Good (liftUni ∘ b) (liftUni Δ) c) (n M : ℕ) :
    Function.Surjective (h.chainMap n M) :=
  let d := total (I := ChainBlock n)
  let m := (biRoots (liftUni ∘ b)).natDegree
  (Affine.chainMapVW_surj (Affine.outDeg d m) h.main gamma_norm_three M).comp
    ((Affine.shuffleMap d m).surjective.comp
      ((Affine.firstMap_surj (Affine.lineDeg d) h.weight h.deg (Connection.roots_monic _)
        h.bound gamma_norm_three).comp
        (fiveEquiv (ytx (Option (ChainBlock n))) residual
          (total_line (Equiv.refl _)) h.weight).surjective))

variable {a : J → K} {W : J → Index (Option (ChainBlock (n+1)))} {z : K}

abbrev firstPhase (b : ι → Poly) (Δ : Poly) (n M : ℕ) (z : K) :=
  fullChainForm (n+1) (fullSixForm b Δ) ((1 : K) • edgeOver K (n+1) M) z

theorem Good.firstBlock (h : Good (liftUni ∘ b) (liftUni Δ) c) (e : Order (Option (ChainBlock (n+1))))
    (hM : 0 < M) (he : phaseForm a W = firstPhase b Δ n M z) :
    ∃ E : Option (ChainBlock (n+1)) → Module.End K (chainSpace n b Δ),
      Koszul.Reduces univ (Koszul.direction (chainPlusMask (n+1)) {none} a W)
        (rest (first n)) E 4 ∧
      ∀ i ∈ rest (first n), ∀ x : chainSource n,
        E i (h.chainMap n M x) =
          h.chainMap n M (reduced (first n) (chainPlusMask (n+1)) {none} a W i x) := by
  have hb : BlockEqs (loc (first n)) (liftUni ∘ b) (liftUni Δ) (firstPhase b Δ n M z)
      (edge (first n) M) := by
    rw [edge,first_loc]
    exact fullChain_block_integer b Δ 1 z M 0
  obtain ⟨E,hE,hact⟩ := chain (first n) e M hM hb he (first_masks n) h.weight h.deg
    (Connection.roots_monic _) h.bound h.main
  exact ⟨E,hE,fun i hi x => Subtype.ext (hact i hi x)⟩

theorem Good.first_low (h : Good (liftUni ∘ b) (liftUni Δ) c) (e : Order (Option (ChainBlock (n+1))))
    (hM : 0 < M) (he : phaseForm a W = firstPhase b Δ n M z) :
    ClearBelow (chainPlusMask (n+1)) {none} a W e 4 := by
  obtain ⟨_,hE,_⟩ := h.firstBlock e hM he
  exact hE.below_full e

end
end FullMoment.Forms.Slots

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {c : ℕ}

def biMul (P : BiPoly) (f : Src I → K) : Src I → K :=
  fun z => mulBy P (fun j => f (z.1,j)) z.2

def delayX (n : ℕ) (f : Src I → K) : Src I → K :=
  fun z => if z.2.2 < n then 0 else f (z.1,z.2.1,z.2.2-n)

lemma biMul_mono (m : ℕ) (A : Polynomial K) (f : Src I → K) :
    biMul (monomial m A) f = delayX m (baseMul A f) := by
  funext z
  unfold biMul mulBy delayX baseMul
  by_cases hz : z.2.2 < m
  · rw [ite_eq_left hz]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [coeff_monomial,Finsupp.single_apply,ite_eq_right (by omega : m ≠ p.1)]
    simp
  rw [ite_eq_right hz,Finset.sum_eq_single (m,z.2.2-m)]
  · simp [mulD]
  · intro p hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hh : m ≠ p.1 := by
      intro he
      exact hne (Prod.ext he.symm (by omega))
    rw [coeff_monomial,Finsupp.single_apply,ite_eq_right hh]
    simp
  intro he
  exact (he (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega))).elim

lemma biMul_add (A B : BiPoly) (f : Src I → K) :
    biMul (A+B) f = biMul A f + biMul B f := by
  funext z
  simp only [biMul,mulBy,coeff_add,add_mul,Finset.sum_add_distrib,Pi.add_apply]

lemma biMul_plus (A : BiPoly) (f g : Src I → K) :
    biMul A (f+g) = biMul A f + biMul A g := by
  funext z
  simp only [biMul,mulBy,Pi.add_apply,mul_add,Finset.sum_add_distrib]

lemma biMul_minus (A : BiPoly) (f g : Src I → K) :
    biMul A (f-g) = biMul A f - biMul A g := by
  funext z
  simp only [biMul,mulBy,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

lemma biMul_C (A : Polynomial K) (f : Src I → K) :
    biMul (C A) f = baseMul A f := by
  rw [show (C A : BiPoly) = monomial 0 A by
    rw [← C_mul_X_pow_eq_monomial,pow_zero,mul_one],biMul_mono]
  funext z
  simp [delayX]

lemma baseMul_one (f : Src I → K) : baseMul 1 f = f := by
  rw [show (1 : Polynomial K) = monomial 0 1 by
    rw [← C_mul_X_pow_eq_monomial,pow_zero,map_one,one_mul],baseMul_mono]
  funext z
  simp [tDelay]

lemma biMul_Xpow (m : ℕ) (f : Src I → K) :
    biMul (X^m) f = delayX m f := by
  rw [show (X^m : BiPoly) = monomial m 1 by
    rw [← C_mul_X_pow_eq_monomial,map_one,one_mul],biMul_mono,baseMul_one]

lemma delayX_add (m n : ℕ) (f : Src I → K) :
    delayX (m+n) f = delayX m (delayX n f) := by
  funext z
  simp only [delayX,Nat.sub_sub]
  split_ifs <;> first | rfl | omega

lemma baseMul_delay (m : ℕ) (A : Polynomial K) (f : Src I → K) :
    baseMul A (delayX m f) = delayX m (baseMul A f) := by
  funext z
  by_cases h : z.2.2 < m <;> simp [baseMul,delayX,h,mulD]

lemma biMul_mul (A B : BiPoly) (f : Src I → K) :
    biMul (A*B) f = biMul A (biMul B f) := by
  induction A using Polynomial.induction_on' with
  | add A C ha hc => rw [add_mul,biMul_add,biMul_add,ha,hc]
  | monomial m a =>
    induction B using Polynomial.induction_on' with
    | add B C hb hc => rw [mul_add,biMul_add,biMul_add,biMul_plus,hb,hc]
    | monomial n b =>
      rw [monomial_mul_monomial,biMul_mono,biMul_mono,biMul_mono,baseMul_delay,
        baseMul_mul,delayX_add]

lemma OC.delayX {f : Src I → K} (hf : OC (srcDeg d c) f) (m : ℕ) :
    OC (srcDeg d c) (delayX m f) := by
  refine (hf.select (e := srcDeg d c) (fun z => (z.1,z.2.1,z.2.2-m)) (c*m)
    ?_).zero_if (fun z => z.2.2 < m)
  intro z
  simp only [srcDeg,pairWt,xdeg,Nat.add_assoc]
  rw [← Nat.mul_add]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left c (by omega)) _) _

lemma OC.biMul {f : Src I → K} (hf : OC (srcDeg d c) f) (A : BiPoly) :
    OC (srcDeg d c) (biMul A f) := by
  induction A using Polynomial.induction_on' with
  | add A B ha hb => rw [biMul_add]; exact ha.add hb
  | monomial m a => rw [biMul_mono]; exact (hf.baseMul _).delayX _

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {c e : ℕ} {π : K} {P : BiPoly}

def shiftG (q : Laurent I) : Laurent I := fun z => q (z.1,z.2-1)

lemma expandX_mulS (he : 0 < e) (f : Row (Core I e)) :
    expandX he (mulS f) = delayX e (expandX he f) := by
  funext z
  obtain ⟨⟨i,b⟩,t,n⟩ := z
  rcases lt_or_ge n e with hn | hn
  · simp [expandX,mulS,groupX,delayX,hn,Nat.div_eq_of_lt hn]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [expandX,mulS,groupX,delayX,Nat.add_div_right _ he,Nat.add_mod_right]

lemma biMul_toOrig (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P)
    {f : Row (Core I P.natDegree)} (hf : OC (pairDeg (coreDeg d P.natDegree)) f) :
    biMul P (toOrig P he f) = toOrig P he (mulS f) := by
  unfold toOrig
  rw [expandX_mulS]
  have hu : OC (pairWt (lineDeg d) (xdeg c)) (expandX he f) := hf.expandX he c
  funext z
  exact congrFun (basisM_shift hc he hp hP (hu.atFiber z.1)) z.2

lemma yProj_mulS (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) {f : Row I} (hf : OC (pairDeg d) f) :
    yProj π (mulS f) = shiftG (yProj π f) := by
  funext z
  obtain ⟨i,ℓ⟩ := z
  unfold shiftG yProj
  dsimp only [toAxis]
  by_cases h : 0 < ℓ
  · rw [show (-ℓ).toNat = 0 by omega,show (-(ℓ-1)).toNat = 0 by omega,tailD,tailD]
    refine tsum_congr fun k => ?_
    unfold Scale lastIdx along mulS
    dsimp only
    rw [ite_eq_right (by omega : ¬ (ℓ.toNat+k=0)),show ℓ.toNat+k-1 = (ℓ-1).toNat+k by omega]
  have hu := hf.mulS.scale (kummer_regular hπ).bound (lastIdx_le d)
  rw [show ℓ.toNat = 0 by omega,show (ℓ-1).toNat = 0 by omega,tailD_succ hu]
  have hz : Scale lastIdx (kummerCoeff π) (mulS f) (i,0,(-ℓ).toNat) = 0 := by simp [Scale,mulS]
  rw [hz,zero_add,tailD,tailD]
  refine tsum_congr fun k => ?_
  unfold Scale lastIdx along mulS
  dsimp only
  rw [ite_eq_right (by omega : ¬ (0+1+k=0)),show 0+1+k-1 = 0+k by omega,
    show (-ℓ).toNat+1 = (-(ℓ-1)).toNat by omega]

lemma sourceYProj_self (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    {f : Src I → K} (hf : OC (srcDeg d c) f) :
    sourceYProj π P (biMul P f) = shiftG (sourceYProj π P f) := by
  have hx := hf.toPower hc he hp hP
  have heq := biMul_toOrig hc he hp hP hx
  rw [toOrig_power hc he hp hP hf] at heq
  unfold sourceYProj
  rw [heq,toPower_orig hc he hp hP hx.mulS,yProj_mulS hπ hx]

lemma biMul_const (A : BiPoly) (a : K) (f : Src I → K) :
    biMul A (a • f) = a • biMul A f := by
  funext z
  simp only [biMul,mulBy,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun b _ => mul_left_comm _ _ _))

def yEuler (f : Src I → K) : Src I → K := fun z => ((z.1.2:K)+1/2) * f z

lemma sourceY_bi (π : K) (P : BiPoly) (f : Src I → K) :
    sourceY π P f = yEuler f + π • byV (biMul P f) := by
  funext z
  simp only [sourceY,yEuler,byV,biMul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_ite,mul_zero]

lemma biMul_byV (A : BiPoly) (f : Src I → K) :
    biMul A (byV f) = byV (biMul A f) := by
  funext z
  by_cases h : z.1.2 = 0 <;> simp [biMul,byV,mulBy,h]

lemma biMul_yEuler (A : BiPoly) (f : Src I → K) :
    biMul A (yEuler f) = yEuler (biMul A f) := by
  funext z
  simp only [biMul,mulBy,yEuler,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun b _ => mul_left_comm _ _ _))

lemma biMul_sourceY (A : BiPoly) (π : K) (P : BiPoly) (f : Src I → K) :
    biMul A (sourceY π P f) = sourceY π P (biMul A f) := by
  rw [sourceY_bi,sourceY_bi,biMul_plus,biMul_yEuler,biMul_const,biMul_byV,
    ← biMul_mul,← biMul_mul,mul_comm A P]

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {c e : ℕ} {π : K} {P : BiPoly}

def yLift (π : K) (q : Laurent I) : Row I :=
  Scale lastIdx (fun n => (kummerCoeff π n)⁻¹) (yAxis q)

lemma OC.yLift (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) {q : Laurent I} (hq : OC (laurentDeg d) q) :
    OC (pairDeg d) (yLift π q) :=
  hq.yAxis.scale (kummer_regular hπ).inv (lastIdx_le d)

lemma yLift_proj (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (q : Laurent I) : yProj π (yLift π q) = q := by
  have hs : Scale lastIdx (kummerCoeff π) (yLift π q) = yAxis q :=
    funext fun z => mul_inv_cancel_left₀ ((kummer_regular hπ).ne (lastIdx z)) _
  funext z
  change tailD (Scale lastIdx (kummerCoeff π) (yLift π q)) (toAxis z) = q z
  rw [hs,tailD,tsum_eq_single 0]
  · have h₀ : along (toAxis z) 0 = toAxis z := rfl
    rw [h₀,yAxis,ite_eq_left (by simp only [toAxis]; omega : (toAxis z).2.1 = 0 ∨ (toAxis z).2.2 = 0),
      fromAxis_toAxis]
  intro k hk
  simp only [yAxis,along]
  exact ite_eq_right (by omega)

def repY (π : K) (P : BiPoly) (he : 0 < P.natDegree) (q : Laurent (Core I P.natDegree)) :
    Src I → K := toOrig P he (yLift π q)

variable {q : Laurent (Core I P.natDegree)} {f : Src I → K}

lemma OC.repY (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hq : OC (laurentDeg (coreDeg d P.natDegree)) q) :
    OC (srcDeg d c) (repY π P he q) :=
  (hq.yLift hπ).toOrig he hp hP

lemma repY_proj (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hq : OC (laurentDeg (coreDeg d P.natDegree)) q) :
    sourceYProj π P (repY π P he q) = q := by
  rw [repY,sourceYProj,toPower_orig hc he hp hP (hq.yLift hπ),yLift_proj hπ]

def redBi (π : K) (P : BiPoly) (he : 0 < P.natDegree) (A : BiPoly)
    (q : Laurent (Core I P.natDegree)) : Laurent (Core I P.natDegree) :=
  sourceYProj π P (biMul A (repY π P he q))

lemma OC.redBi (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hq : OC (laurentDeg (coreDeg d P.natDegree)) q) (A : BiPoly) :
    OC (laurentDeg (coreDeg d P.natDegree)) (redBi π P he A q) :=
  ((hq.repY he hp hP hπ).biMul A).sourceYProj hc he hp hP hπ

lemma sourceYProj_bi_zero (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg d c) f) (A : BiPoly) (h : sourceYProj π P f = 0) :
    sourceYProj π P (biMul A f) = 0 := by
  obtain ⟨a,ha,ha'⟩ := (sourceY_exact hc he hp hP hπ hf).mpr h
  exact (sourceY_exact hc he hp hP hπ (hf.biMul A)).mp
    ⟨_,ha.biMul A,by rw [← ha',biMul_sourceY]⟩

theorem sourceYProj_bi (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg d c) f) (A : BiPoly) :
    sourceYProj π P (biMul A f) = redBi π P he A (sourceYProj π P f) := by
  have hq := hf.sourceYProj hc he hp hP hπ
  have hr := hq.repY he hp hP hπ
  have hsub : OC (srcDeg d c) (f-repY π P he (sourceYProj π P f)) := hf.sub hr
  have hx := sourceYProj_bi_zero hc he hp hP hπ hsub A (by
    rw [sourceYProj_sub hc he hp hP hπ hf hr,repY_proj hc he hp hP hπ hq,sub_self])
  rw [biMul_minus,sourceYProj_sub hc he hp hP hπ (hf.biMul A) (hr.biMul A)] at hx
  exact sub_eq_zero.mp hx

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {P : BiPoly} {c : ℕ}

def coeffBi (A : BiPoly) (i : IDX) : K := (A.coeff i.2).coeff i.1

def stepDer (s : IDX) (u : IDX → ℕ) (f : BSeq) : BSeq :=
  fun j => (u (j+s):K) * f (j+s)

def cc (a : K) : BiPoly := C (C a)

lemma coeffBi_cc (a : K) (A : BiPoly) (j : IDX) :
    coeffBi (cc a * A) j = a * coeffBi A j := by
  rw [coeffBi,cc,coeff_C_mul,coeff_C_mul]
  rfl

lemma coeffBi_add (A B : BiPoly) (j : IDX) :
    coeffBi (A+B) j = coeffBi A j + coeffBi B j := by
  simp only [coeffBi,coeff_add]

lemma OC.stepDer {f : BSeq} (hf : OC (xdeg c) f) (s : IDX) (u : IDX → ℕ) :
    OC (xdeg c) (stepDer s u f) :=
  (hf.select (e := xdeg c) (fun j => j+s) 0 (by
    intro j; simp only [xdeg,Prod.fst_add,Prod.snd_add,Nat.mul_add]; omega)).moves
      (fun j => u (j+s))

lemma mulBy_sum (A : BiPoly) (q : IDX → BiPoly) (x y : BSeq)
    (h : ∀ j, HasSum (fun i => coeffBi (q i) j * x i) (y j)) (j : IDX) :
    HasSum (fun i => coeffBi (A * q i) j * x i) (mulBy A y j) := by
  simp only [coeffBi,mulBy,coeff_mul,finsetSum_coeff,Finset.sum_mul,mul_assoc]
  refine hasSum_sum fun a _ => ?_
  refine hasSum_sum fun b _ => ?_
  exact (h (b.2,a.2)).mul_left _

lemma basisM_sum (hc : 0 < c) (hp : P.Monic) (hP : GoodPoly c (c*P.natDegree) P)
    {f : BSeq} (hf : OC (xdeg c) f) (j : IDX) :
    HasSum (fun i => coeffBi (basisT P i) j * f i) (act (basisM P) f j) :=
  (((basisM_tri hp hP).columns.row_oc hf j).summable (xdeg_large hc)).hasSum

lemma stepDer_sum (hc : 0 < c) (hp : P.Monic) (hP : GoodPoly c (c*P.natDegree) P)
    {f : BSeq} (hf : OC (xdeg c) f) (s : IDX) (u : IDX → ℕ)
    (hu : ∀ j, u j ≠ 0 → s ≤ j) (j : IDX) :
    HasSum (fun i => coeffBi (cc (u i) * basisT P (i-s)) j * f i)
      (act (basisM P) (stepDer s u f) j) := by
  let H := fun i => coeffBi (cc (u i) * basisT P (i-s)) j * f i
  have hi : Function.Injective (fun i : IDX => i+s) := fun _ _ h => add_right_cancel h
  have hz (i : IDX) (h : i ∉ Set.range (fun i : IDX => i+s)) : H i = 0 := by
    have he : u i = 0 := by
      by_contra hne
      exact h ⟨i-s,Prod.ext (Nat.sub_add_cancel (hu i hne).1) (Nat.sub_add_cancel (hu i hne).2)⟩
    simp [H,coeffBi_cc,he]
  apply (hi.hasSum_iff hz).mp
  apply HasSum.congr_fun (basisM_sum hc hp hP (hf.stepDer s u) j)
  intro i
  have he : i+s-s = i := Prod.ext (Nat.add_sub_cancel i.1 s.1) (Nat.add_sub_cancel i.2 s.2)
  simp only [Function.comp_apply,H,coeffBi_cc,stepDer,he]
  ring

def sG (P : BiPoly) : IDX := (0,P.natDegree)
def ordG (P : BiPoly) (i : IDX) := i.2/P.natDegree

lemma ordG_ne (_he : 0 < P.natDegree) (j : IDX) (h : ordG P j ≠ 0) : sG P ≤ j := by
  exact ⟨Nat.zero_le _,le_of_not_gt fun hlt => h (Nat.div_eq_of_lt hlt)⟩

def ChainIdentity (P : BiPoly) (B : BiPoly → BiPoly)
    (s : IDX) (u v : IDX → ℕ) : Prop :=
  (∀ A j, coeffBi (B A) j = (u (j+s):K) * coeffBi A (j+s)) ∧
  (∀ j, v j ≠ 0 → s ≤ j) ∧
  (∀ i, B (basisT P i) = cc (v i) * basisT P (i-s) +
    B P * (cc (ordG P i) * basisT P (i-sG P)))

theorem basisM_chain (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) {f : BSeq} (hf : OC (xdeg c) f)
    {B : BiPoly → BiPoly} {s : IDX} {u v : IDX → ℕ} (h : ChainIdentity P B s u v) :
    stepDer s u (act (basisM P) f) =
      act (basisM P) (stepDer s v f) +
        mulBy (B P) (act (basisM P) (stepDer (sG P) (ordG P) f)) := by
  funext j
  have h₁ := (basisM_sum hc hp hP hf (j+s)).mul_left (u (j+s):K)
  have h₂ := (stepDer_sum hc hp hP hf s v h.2.1 j).add
    (mulBy_sum (B P) (fun i => cc (ordG P i) * basisT P (i-sG P)) f _
      (stepDer_sum hc hp hP hf _ _ (ordG_ne he)) j)
  apply h₁.unique
  apply HasSum.congr_fun h₂
  intro i
  have hh := h.1 (basisT P i) j
  rw [h.2.2,coeffBi_add] at hh
  rw [← add_mul,hh,mul_assoc]

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

def dt (A : BiPoly) : BiPoly :=
  AddMonoidAlgebra.ofCoeff (A.coeff.mapRange Polynomial.derivative (map_zero _))

lemma dt_coeff (A : BiPoly) (n : ℕ) : (dt A).coeff n = derivative (A.coeff n) := rfl

lemma dt_mul (A B : BiPoly) : dt (A*B) = dt A * B + A * dt B := by
  ext n
  simp only [dt_coeff,coeff_add,coeff_mul,map_sum,derivative_mul,Finset.sum_add_distrib]

lemma dt_pow (A : BiPoly) (n : ℕ) :
    dt (A^n) = cc (n:K) * A^(n-1) * dt A := by
  induction n with
  | zero =>
    have h : dt 1 = 0 := by
      ext j
      simp only [dt_coeff,coeff_one,coeff_zero]
      split <;> simp
    simp [h,cc]
  | succ n ih =>
    cases n with
    | zero => simp [cc]
    | succ n =>
      rw [pow_succ,dt_mul,ih,Nat.succ_sub_one,Nat.succ_sub_one,pow_succ]
      simp only [cc,Nat.cast_succ,map_add,map_one]
      ring

lemma dt_C (A : Polynomial K) : dt (C A) = C (derivative A) := by
  ext n
  rw [dt_coeff,coeff_C,coeff_C]
  split <;> simp

lemma dt_X_pow (n : ℕ) : dt (X^n) = 0 := by
  ext j
  rw [dt_coeff,coeff_X_pow,coeff_zero]
  split <;> simp

def sX : IDX := (0,1)
def sT : IDX := (1,0)
def modG (P : BiPoly) (i : IDX) := i.2 % P.natDegree

variable {P : BiPoly}

lemma basisX_down (he : 0 < P.natDegree) (n : ℕ) :
    derivative (X^(n % P.natDegree)) * P^(n/P.natDegree) =
      cc ((n % P.natDegree:ℕ):K) * basisX P (n-1) := by
  rw [derivative_X_pow,cc,map_natCast]
  by_cases h : n % P.natDegree = 0
  · simp [h]
  have h₀ := Nat.mod_add_div n P.natDegree
  have ht : n % P.natDegree-1 < P.natDegree := by
    have := Nat.mod_lt n he
    omega
  have h₁ : (n-1) % P.natDegree = n % P.natDegree-1 := by
    rw [show n-1 = n % P.natDegree-1+P.natDegree*(n/P.natDegree) by omega,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]
  have h₂ : (n-1)/P.natDegree = n/P.natDegree := by
    rw [show n-1 = n % P.natDegree-1+P.natDegree*(n/P.natDegree) by omega,
      Nat.add_mul_div_left _ _ he,Nat.div_eq_of_lt ht,zero_add]
  rw [basisX,h₁,h₂,mul_assoc]
  simp only [map_natCast]

lemma basisX_prev (he : 0 < P.natDegree) (n : ℕ) :
    cc ((n/P.natDegree:ℕ):K) * basisX P (n-P.natDegree) =
      cc ((n/P.natDegree:ℕ):K) * (X^(n % P.natDegree) * P^(n/P.natDegree-1)) := by
  rcases lt_or_ge n P.natDegree with h | h
  · simp [cc,Nat.div_eq_of_lt h]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Nat.add_sub_cancel,basisX,Nat.add_mod_right,Nat.add_div_right _ he,Nat.add_sub_cancel]

lemma dx_identity (he : 0 < P.natDegree) :
    ChainIdentity P derivative sX Prod.snd (modG P) := by
  refine ⟨?_,?_,?_⟩
  · intro A j
    simp only [coeffBi,coeff_derivative,sX,Prod.snd_add,Prod.fst_add,Nat.add_zero,
      Nat.cast_succ]
    rw [show (j.2:Polynomial K)+1 = C ((j.2:K)+1) by simp,
      mul_comm _ (C _),coeff_C_mul]
  · intro j hj
    exact ⟨Nat.zero_le _,Nat.pos_of_ne_zero (fun hz => hj (by simp [modG,hz]))⟩
  intro i
  simp only [basisT,sG,sX,modG,ordG,Prod.fst_sub,Prod.snd_sub,Nat.sub_zero]
  rw [derivative_mul,derivative_C,zero_mul,zero_add]
  conv_lhs => rw [basisX,derivative_mul,basisX_down he,derivative_pow]
  rw [mul_left_comm (cc ((i.2/P.natDegree:ℕ):K)) (C (X^i.1)),basisX_prev he]
  simp only [cc,map_natCast]
  ring

lemma dt_identity (he : 0 < P.natDegree) :
    ChainIdentity P dt sT Prod.fst Prod.fst := by
  refine ⟨?_,?_,?_⟩
  · intro A j
    simp only [coeffBi,dt_coeff,coeff_derivative,sT,Prod.snd_add,Prod.fst_add,Nat.add_zero,
      Nat.cast_succ,mul_comm]
  · intro j hj
    exact ⟨Nat.pos_of_ne_zero hj,Nat.zero_le _⟩
  intro i
  simp only [basisT,sG,sT,ordG,Prod.fst_sub,Prod.snd_sub,Nat.sub_zero]
  rw [dt_mul,dt_C,derivative_X_pow,map_mul]
  have hb : dt (basisX P i.2) =
      X^(i.2 % P.natDegree) * (cc ((i.2/P.natDegree:ℕ):K) * P^(i.2/P.natDegree-1) * dt P) := by
    rw [basisX,dt_mul,dt_X_pow,zero_mul,zero_add,dt_pow]
  rw [hb,mul_left_comm (cc ((i.2/P.natDegree:ℕ):K)) (C (X^i.1)),basisX_prev he]
  unfold cc
  ring

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {c e : ℕ} {π : K} {P : BiPoly}

def stepSrc (s : IDX) (u : IDX → ℕ) (f : Src I → K) : Src I → K :=
  fun z => stepDer s u (fun j => f (z.1,j)) z.2

def horizSrc (π : K) (A : BiPoly) (s : IDX) (u : IDX → ℕ) (f : Src I → K) : Src I → K :=
  stepSrc s u f + biMul A (π • byV f)

lemma OC.stepSrc {f : Src I → K} (hf : OC (srcDeg d c) f) (s : IDX) (u : IDX → ℕ) :
    OC (srcDeg d c) (stepSrc s u f) :=
  (hf.select (e := srcDeg d c) (fun z => (z.1,z.2+s)) 0 (by
    intro z; simp only [srcDeg,pairWt,xdeg,Prod.fst_add,Prod.snd_add,Nat.mul_add]; omega)).moves
      (fun z => u (z.2+s))

lemma OC.byV_all {f : Src I → K} (hf : OC (srcDeg d c) f) :
    OC (srcDeg d c) (FullMoment.Affine.byV f) :=
  (hf.select (e := srcDeg d c) (fun z => ((z.1.1,z.1.2-1),z.2)) 1
    (by intro z; simp only [srcDeg,pairWt,lineDeg]; omega)).zero_if (fun z => z.1.2 = 0)

lemma OC.horizSrc {f : Src I → K} (hf : OC (srcDeg d c) f) (π : K)
    (A : BiPoly) (s : IDX) (u : IDX → ℕ) : OC (srcDeg d c) (horizSrc π A s u f) :=
  (hf.stepSrc s u).add ((hf.byV_all.const π).biMul A)

def coreX (f : Row (Core I e)) : Row (Core I e) := fun z =>
  if h : z.1.2.val+1 < e then ((z.1.2.val+1:ℕ):K) *
    f ((z.1.1,⟨z.1.2.val+1,h⟩),z.2) else 0

def coreT (f : Row (Core I e)) : Row (Core I e) :=
  fun z => ((z.1.1.2+1:ℕ):K) * f (((z.1.1.1,z.1.1.2+1),z.1.2),z.2)

lemma expandX_coreT (he : 0 < e) (f : Row (Core I e)) :
    expandX he (coreT f) = stepSrc sT Prod.fst (expandX he f) := by
  funext z
  simp [expandX,coreT,stepSrc,stepDer,sT,groupX]

lemma expandX_coreX (he : 0 < P.natDegree) (f : Row (Core I P.natDegree)) :
    expandX he (coreX f) = stepSrc sX (modG P) (expandX he f) := by
  funext z
  obtain ⟨⟨i,b⟩,t,n⟩ := z
  have h₀ := Nat.mod_add_div n P.natDegree
  have h₁ := Nat.mod_lt n he
  by_cases h : n % P.natDegree+1 < P.natDegree
  · have hx : (n+1) % P.natDegree = n % P.natDegree+1 := by
      conv_lhs => rw [show n+1 = n % P.natDegree+1 + P.natDegree*(n/P.natDegree) by omega]
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
    have hy : (n+1)/P.natDegree = n/P.natDegree := by
      conv_lhs => rw [show n+1 = n % P.natDegree+1 + P.natDegree*(n/P.natDegree) by omega]
      rw [Nat.add_mul_div_left _ _ he,Nat.div_eq_of_lt h,zero_add]
    unfold stepSrc stepDer expandX groupX coreX modG
    dsimp only
    rw [dite_eq_left h]
    simp only [sX,Prod.fst_add,Prod.snd_add,hx,hy,Nat.add_zero]
  have hx : (n+1) % P.natDegree = 0 := by
    rw [show n+1 = P.natDegree*(n/P.natDegree+1) by rw [Nat.mul_add,Nat.mul_one]; omega,
      Nat.mul_mod_right]
  unfold stepSrc stepDer expandX groupX coreX modG
  dsimp only
  rw [dite_eq_right h]
  simp only [sX,Prod.snd_add,hx,Nat.cast_zero,zero_mul]

lemma OC.coreX (he : 0 < P.natDegree) {f : Row (Core I P.natDegree)}
    (hf : OC (pairDeg (coreDeg d P.natDegree)) f) :
    OC (pairDeg (coreDeg d P.natDegree)) (coreX f) := by
  have h := ((hf.expandX he 1).stepSrc sX (modG P)).compressX he (by decide)
  rw [← expandX_coreX,compress_expand] at h
  exact h

lemma OC.coreT (he : 0 < e) {f : Row (Core I e)}
    (hf : OC (pairDeg (coreDeg d e)) f) :
    OC (pairDeg (coreDeg d e)) (coreT f) := by
  have h := ((hf.expandX he 1).stepSrc sT Prod.fst).compressX he (by decide)
  rw [← expandX_coreT,compress_expand] at h
  exact h

lemma expandX_head (he : 0 < P.natDegree) (f : Row (Core I P.natDegree)) :
    expandX he (headTerm f) = stepSrc (sG P) (ordG P) (expandX he f) := by
  funext z
  simp only [expandX,headTerm,groupX,stepSrc,stepDer,sG,ordG,Prod.fst_add,Prod.snd_add,
    Nat.add_zero,Nat.add_div_right _ he,Nat.add_mod_right,Nat.cast_succ]

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {c e : ℕ} {π : K} {P : BiPoly}

lemma toOrig_cross (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (π : K)
    {f : Row (Core I P.natDegree)} (hf : OC (pairDeg (coreDeg d P.natDegree)) f) :
    toOrig P he (rawCross π f) = toOrig P he (headTerm f) + π • byV (toOrig P he f) := by
  have hx : OC (pairWt (lineDeg d) (xdeg c)) (expandX he (headTerm f)) :=
    hf.headTerm.expandX he c
  have hy : OC (pairWt (lineDeg d) (xdeg c)) (expandX he f) := hf.expandX he c
  funext z
  obtain ⟨⟨i,b⟩,j⟩ := z
  cases b with
  | zero =>
    simp only [toOrig,actFib,expandX,rawCross,groupX,ite_true,add_zero,byV,
      Pi.add_apply,Pi.smul_apply,smul_zero]
  | succ b =>
    have hs := act_linear (basisM_tri hp hP).columns hc
      (hx.atFiber (i,b+1)) (hy.atFiber (i,b)) 1 π j
    simp only [one_mul] at hs
    simp only [toOrig,actFib,expandX,rawCross,groupX,Nat.succ_ne_zero,ite_false,
      Nat.add_sub_cancel,byV,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact hs

theorem toOrig_der (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (π : K)
    {f g : Row (Core I P.natDegree)} (hf : OC (pairDeg (coreDeg d P.natDegree)) f)
    {B : BiPoly → BiPoly} {s : IDX} {u v : IDX → ℕ} (h : ChainIdentity P B s u v)
    (hg : expandX he g = stepSrc s v (expandX he f)) :
    horizSrc π (B P) s u (toOrig P he f) =
      toOrig P he g + biMul (B P) (toOrig P he (rawCross π f)) := by
  rw [horizSrc,toOrig_cross hc he hp hP π hf,biMul_plus,← add_assoc]
  apply congrArg (fun z => z + biMul (B P) (π • byV (toOrig P he f)))
  have hu : OC (pairWt (lineDeg d) (xdeg c)) (expandX he f) := hf.expandX he c
  unfold toOrig
  rw [hg,expandX_head]
  funext z
  exact congrFun (basisM_chain hc he hp hP (hu.atFiber z.1) h) z.2

def outX (q : Laurent (Core I e)) : Laurent (Core I e) := fun z =>
  if h : z.1.2.val+1 < e then ((z.1.2.val+1:ℕ):K) *
    q ((z.1.1,⟨z.1.2.val+1,h⟩),z.2) else 0

def outT (q : Laurent (Core I e)) : Laurent (Core I e) :=
  fun z => ((z.1.1.2+1:ℕ):K) * q (((z.1.1.1,z.1.1.2+1),z.1.2),z.2)

lemma yProj_component (π : K) (f g : Row I) (i j : I) (ℓ : ℤ) (a : K)
    (h : ∀ n m, f (i,n,m) = a * g (j,n,m)) :
    yProj π f (i,ℓ) = a*yProj π g (j,ℓ) := by
  simp only [yProj,tailD,Scale,lastIdx,toAxis,along,h]
  rw [← tsum_mul_left]
  exact tsum_congr fun k => mul_left_comm _ _ _

lemma yProj_coreT (π : K) (f : Row (Core I e)) :
    yProj π (coreT f) = outT (yProj π f) := by
  funext z
  exact yProj_component π _ _ _ _ _ _ (fun _ _ => rfl)

lemma yProj_coreX (π : K) (f : Row (Core I e)) :
    yProj π (coreX f) = outX (yProj π f) := by
  funext z
  obtain ⟨⟨⟨i,t⟩,r⟩,ℓ⟩ := z
  unfold outX
  dsimp only
  split
  · rename_i hr
    apply yProj_component
    intro n m
    unfold coreX
    dsimp only
    rw [dite_eq_left hr]
  rename_i hr
  have hh := yProj_component π (coreX f) f ((i,t),r) ((i,t),r) ℓ 0
    (fun n m => by unfold coreX; dsimp only; rw [dite_eq_right hr,zero_mul])
  exact hh.trans (zero_mul _)

lemma project_der (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    {f g : Row (Core I P.natDegree)} (hf : OC (pairDeg (coreDeg d P.natDegree)) f)
    {B : BiPoly → BiPoly} {s : IDX} {u v : IDX → ℕ} (h : ChainIdentity P B s u v)
    (hg : expandX he g = stepSrc s v (expandX he f))
    (hg' : OC (pairDeg (coreDeg d P.natDegree)) g) :
    sourceYProj π P (horizSrc π (B P) s u (toOrig P he f)) =
      yProj π g + redBi π P he (B P) (laurentConn (yProj π f)) := by
  have hx := (hf.rawCross hπ).toOrig he hp hP
  rw [toOrig_der hc he hp hP π hf h hg,
    sourceYProj_add hc he hp hP hπ (hg'.toOrig he hp hP) (hx.biMul _),
    sourceYProj_bi hc he hp hP hπ hx,sourceYProj,toPower_orig hc he hp hP hg',
    sourceYProj,toPower_orig hc he hp hP (hf.rawCross hπ),yProj_cross hπ hf]

theorem sourceYProj_dx (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    {f : Src I → K} (hf : OC (srcDeg d c) f) :
    sourceYProj π P (horizSrc π (derivative P) sX Prod.snd f) =
      outX (sourceYProj π P f) +
        redBi π P he (derivative P) (laurentConn (sourceYProj π P f)) := by
  have hu := hf.toPower hc he hp hP
  have heq := project_der hc he hp hP hπ hu (dx_identity he) (expandX_coreX he _) (hu.coreX he)
  rw [toOrig_power hc he hp hP hf,yProj_coreX] at heq
  exact heq

theorem sourceYProj_dt (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    {f : Src I → K} (hf : OC (srcDeg d c) f) :
    sourceYProj π P (horizSrc π (dt P) sT Prod.fst f) =
      outT (sourceYProj π P f) +
        redBi π P he (dt P) (laurentConn (sourceYProj π P f)) := by
  have hu := hf.toPower hc he hp hP
  have heq := project_der hc he hp hP hπ hu (dt_identity he) (expandX_coreT he _) (hu.coreT he)
  rw [toOrig_power hc he hp hP hf,yProj_coreT] at heq
  exact heq

end FullMoment.Affine
end
