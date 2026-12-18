import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.StackRows
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.SpeedLayer
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Extension

namespace FullMoment.Affine.HVar
open Polynomial Filter Topology Finset FullMoment.Kummer
open scoped Classical
noncomputable section
variable {D : Polynomial K} {e n : ℕ} {ρ σ : ℝ}


variable {S U : Polynomial K} {N : ℕ} {A : Fin (e-1) → BiPoly}

def rowSlice (e : ℕ) (D : Polynomial K) (n : ℕ) (z : XCore (Rows e D n) e D)
    (x : Rows e D (n+1) → K) : Rows e D n → K :=
  fun i => x (((i,z.1.1.2),z.1.2),z.2)

lemma oc_rowSlice {x : Rows e D (n+1) → K} (hx : OC (rowDegree e D (n+1)) x)
    (z : XCore (Rows e D n) e D) :
    OC (rowDegree e D n) (rowSlice e D n z x) :=
  hx.select (e := rowDegree e D n) (fun i => (((i,z.1.1.2),z.1.2),z.2)) 0
    (by intro i; simp only [rowDegree,xDeg,uvDeg,frontDeg,laurentDeg]; omega)

lemma xRowSolution (hd : Mono D) (hu : Bound U 1) (he : Bound (D^N-S*U) (1/3))
    {I : Type} {d : I → ℕ} {x y v : XCore I e D → K}
    (hx : OC (xDeg d e D) x) (hy : OC (xDeg d e D) y) (hv : OC (xDeg d e D) v)
    (h : plainPoly hd S y = (plainPoly hd S (plainT hd x) + xMatrix hd e A x) + plainPoly hd S v) :
    y = TBlock.regularX hd S U N e A x + v := by
  have ht := GermExpansion.oc_deriv hd hx
  have hq : y - plainT hd x - v = TBlock.liftedX hd S U N e A x := by
    refine TBlock.liftedX_solution hd hu he ((hy.sub ht).sub hv) ?_
    change xPlain_map hd _ S (y - plainT hd x - v) = _
    rw [map_sub,map_sub]
    change plainPoly hd S y - plainPoly hd S (plainT hd x) - plainPoly hd S v = _
    rw [h]
    abel
  rw [TBlock.regularX,← hq]
  abel

lemma rowSolution (hd : Mono D) (hu : Bound U 1) (he : Bound (D^N-S*U) (1/3))
    (i : Fin n) {x y v : Rows e D n → K}
    (hx : OC (rowDegree e D n) x) (hy : OC (rowDegree e D n) y) (hv : OC (rowDegree e D n) v)
    (h : rowS hd e S n i y = rowA hd e S A n i x + rowS hd e S n i v) :
    y = rowReg hd e S U N A n i x + v := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.lastCases with
    | last =>
      simp only [rowS,rowPoly,rowA,rowOn_last] at h
      rw [rowReg,rowOn_last]
      exact xRowSolution hd hu he (d := rowDegree e D n) hx hy hv h
    | cast i =>
      simp only [rowS,rowPoly,rowA,rowOn_cast] at h
      rw [rowReg,rowOn_cast]
      funext z
      have hl : rowS hd e S n i (rowSlice e D n z y) =
          rowA hd e S A n i (rowSlice e D n z x) + rowS hd e S n i (rowSlice e D n z v) :=
        funext fun j => congrFun h (((j,z.1.1.2),z.1.2),z.2)
      exact congrFun (ih i (oc_rowSlice hx z) (oc_rowSlice hy z) (oc_rowSlice hv z) hl) z.1.1.1

end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Polynomial Filter Topology Finset FullMoment.Kummer
open scoped Classical
noncomputable section
variable {D : Polynomial K} {e n : ℕ} {ρ σ : ℝ}

variable {S U : Polynomial K} {M N l : ℕ} {A : Fin (e-1) → BiPoly}
    {π : K} {a : TBlock.Primary D.natDegree} {hd : Mono D}

open FullMoment.Forms FullMoment.Forms.Koszul

def rowDir (hd : Mono D) (e M n : ℕ) (i : Fin n) : RowSystem e D n :=
  rowGrad hd e M n i + neighbors hd e n i

def beforeDir (π : K) (hd : Mono D) (e M n : ℕ) (i : Fin n)
    (x : Line (Rows e D n)) (k : ℕ) : Rows e D n → K :=
  if k = 0 then 0 else π • rowDir hd e M n i (fun j => x (j,k-1))

abbrev PosRows (e : ℕ) (D : Polynomial K) (n : ℕ) := ↥(oc (lineDeg (rowDegree e D n)))

structure PositiveRows {J : Type} (h : J) (tag : Fin n → J)
    (π : K) (hd : Mono D) (e M : ℕ) (S : Polynomial K) (A : Fin (e-1) → BiPoly)
    (c : K) (E : J → Module.End K (PosRows e D n)) : Prop where
  hdir : ∀ x, (E h x).val = positiveEuler π (potential hd e M n + c • id) x.val
  tdir : ∀ i : Fin n, ∀ x, ∀ k : ℕ,
    rowS hd e S n i (fun j => (E (tag i) x).val (j,k)) =
      rowA hd e S A n i (fun j => x.val (j,k)) +
        rowS hd e S n i (beforeDir π hd e M n i x.val k)

end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Polynomial Filter Topology Finset FullMoment.Kummer
open scoped Classical
noncomputable section
variable {D : Polynomial K} {e n : ℕ} {ρ σ : ℝ}


variable {S U : Polynomial K} {M N : ℕ} {A : Fin (e-1) → BiPoly}

abbrev RowOp (e : ℕ) (D : Polynomial K) (n : ℕ) (ρ σ : ℝ) (T : RowSystem e D n) :=
  Op (rowWt e D n ρ) (rowWt e D n ρ) σ T

lemma rowPositive (e : ℕ) (D : Polynomial K) (n : ℕ) (hr : 0 < ρ) (i : Rows e D n) :
    0 < rowWt e D n ρ i := pow_pos hr _

lemma rowOn_op (p : XFamily e D) (hr : 0 < ρ)
    (hp : ∀ {I : Type} {b : I → ℝ}, (∀ i, 0 < b i) →
      Op (TBlock.xWt e b ρ D) (TBlock.xWt e b ρ D) σ (@p I))
    (n : ℕ) (i : Fin n) : RowOp e D n ρ σ (rowOn e D (@p) n i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    unfold RowOp
    rw [rowWt_step]
    induction i using Fin.lastCases with
    | last =>
      rw [rowOn_last]
      exact hp (rowPositive e D n hr)
    | cast i =>
      rw [rowOn_cast]
      exact (ih i).liftRow e D hr

lemma rowReg_op (hd : Mono D) (hu : Bound U 1) (he : Bound (D^N-S*U) (1/3))
    (ha : ∀ j i, Bound ((A j).coeff i) 1)
    (hr : 1 < ρ) (hk : ρ^TBlock.regDegree D S U N e A ≤ 3)
    (n : ℕ) (i : Fin n) :
    RowOp e D n ρ (ρ^TBlock.regDegree D S U N e A) (rowReg hd e S U N A n i) :=
  rowOn_op (fun {_} => TBlock.regularX hd S U N e A) (zero_lt_one.trans hr)
    (fun hb => TBlock.regularX_op hd hu he ha hb hr hk) n i

lemma rowPoly_op (hd : Mono D) (e : ℕ) {P : Polynomial K} (hp : Bound P 1) (hr : 1 ≤ ρ)
    (n : ℕ) (i : Fin n) :
    RowOp e D n ρ (ρ^P.natDegree) (rowPoly hd e P n i) :=
  rowOn_op (fun {_} => plainPoly hd P) (zero_lt_one.trans_le hr)
    (fun hb => TBlock.poly_op hd hp (fun z => hb z.1) hr) n i

lemma rowInv_op (e : ℕ) (D : Polynomial K) (M : ℕ) (hr : 1 ≤ ρ) (n : ℕ) (i : Fin n) :
    RowOp e D n ρ (ρ^M) (rowInv e D M n i) := by
  refine rowOn_op (fun {_} => (plainUnshift D)^[M]) (zero_lt_one.trans_le hr) ?_ n i
  intro I b hb
  have h : ∀ (x : XCore I e D → K) (z : XCore I e D),
      (plainUnshift D)^[M] x z = x (z.1,z.2+M) := by
    intro x z
    induction M generalizing z with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply',plainUnshift,ih]
      simp only [Nat.cast_succ]
      rw [add_right_comm,add_assoc]
  have hρ := zero_lt_one.trans_le hr
  refine ⟨by positivity,?_,?_,?_⟩
  · intro x y _ _; funext z; simp only [h,Pi.add_apply]
  · intro a x _; funext z; simp only [h,Pi.smul_apply]
  · intro L x _ hx z
    rw [h]
    exact TBlock.unshift_size (fun z : I × Fin (e-1) => hb z.1) hr hx M z

lemma row_zero_op (e : ℕ) (D : Polynomial K) (n : ℕ) {ρ σ : ℝ} (hs : 0 ≤ σ) :
    RowOp e D n ρ σ 0 := by
  refine ⟨hs,by intros; simp,by intros; simp,?_⟩
  intro L x hL _ z
  simpa using mul_nonneg hs hL

lemma rowLift_op {T : RowSystem e D n} (ht : RowOp e D n ρ σ T) (hr : 0 < ρ) :
    RowOp e D (n+1) ρ σ (rowLift e D T) := by
  unfold RowOp
  rw [rowWt_step]
  exact ht.liftRow e D hr

lemma rowX_op (hd : Mono D) (e : ℕ) (hr : 1 ≤ ρ) (n : ℕ) (i : Fin n) :
    RowOp e D n ρ ρ (rowX hd e n i) := by
  have hx : Bound (X : Polynomial K) 1 := by
    intro k;rw [coeff_X];split <;> simp
  simpa [natDegree_X] using rowPoly_op hd e hx hr n i

lemma leftX_op (hd : Mono D) (e : ℕ) (hr : 1 ≤ ρ) (n : ℕ) :
    RowOp e D n ρ ρ (leftX hd e n) := by
  cases n with
  | zero => exact row_zero_op e D 0 (zero_le_one.trans hr)
  | succ n => exact rowX_op hd e hr (n+1) (Fin.last n)

lemma neighbors_op (hd : Mono D) (e : ℕ) (hr : 1 ≤ ρ) (n : ℕ) (i : Fin n) :
    RowOp e D n ρ ρ (neighbors hd e n i) := by
  have hρ := zero_lt_one.trans_le hr
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.lastCases with
    | last =>
      rw [neighbors_last]
      exact rowLift_op (leftX_op hd e hr n) hρ
    | cast i =>
      rw [neighbors_cast]
      have h : RowOp e D (n+1) ρ ρ
          (if i.val+1 = n then rowX hd e (n+1) (Fin.last n) else 0) := by
        split
        · exact rowX_op hd e hr _ _
        · exact row_zero_op e D _ hρ.le
      exact ((rowLift_op (ih i) hρ).plus h (rowPositive e D _ hρ)).mono (max_le le_rfl le_rfl)

lemma potential_op (hd : Mono D) (e M : ℕ) (hr : 1 ≤ ρ) (n : ℕ) :
    RowOp e D n ρ (ρ^(M+2)) (potential hd e M n) := by
  have hρ := zero_lt_one.trans_le hr
  induction n with
  | zero => exact row_zero_op e D 0 (by positivity)
  | succ n ih =>
    rw [potential]
    have hw := rowPositive e D (n+1) hρ
    have hx : Bound ((X : Polynomial K)^(M+2)) 1 := by
      intro k;rw [coeff_X_pow];split <;> simp
    have hp := rowPoly_op hd e hx hr (n+1) (Fin.last n)
    rw [natDegree_X_pow] at hp
    have ht := ((rowLift_op ih hρ).plus hp hw).plus (rowInv_op e D M hr (n+1) (Fin.last n)) hw
    have hcross := (rowX_op hd e hr (n+1) (Fin.last n)).comp (rowLift_op (leftX_op hd e hr n) hρ)
    rw [← sq] at hcross
    exact (ht.plus hcross hw).mono (max_le
      (max_le (max_le le_rfl le_rfl) (pow_le_pow_right₀ hr (by omega)))
      (pow_le_pow_right₀ hr (by omega)))

end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Polynomial Filter Topology Finset FullMoment.Kummer
open scoped Classical
noncomputable section
variable {D : Polynomial K} {e n : ℕ} {ρ σ : ℝ}

variable {S U : Polynomial K} {M N l : ℕ} {A : Fin (e-1) → BiPoly}
    {π : K} {a : TBlock.Primary D.natDegree} {hd : Mono D}

def GradBound (hd : Mono D) (M l : ℕ) (a : TBlock.Primary D.natDegree) : Prop :=
  ∀ {I : Type} {b : I → ℝ} {ρ : ℝ}, (∀ j, 0 < b j) → 1 ≤ ρ →
    Op (TBlock.wt b ρ D.natDegree) (TBlock.wt b ρ D.natDegree) (ρ^M)
      (fun x => TBlock.gradient hd M x - TBlock.main a l x)

lemma rowGrad_error (e : ℕ) (hg : GradBound hd M l a) (hr : 1 ≤ ρ) (n : ℕ) (i : Fin n) :
    RowOp e D n ρ (ρ^M)
      (fun x => rowGrad hd e M n i x - rowMain e D a l n i x) := by
  have hρ := zero_lt_one.trans_le hr
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    unfold RowOp
    rw [rowWt_step]
    induction i using Fin.lastCases with
    | last =>
      rw [rowGrad,rowOn_last,rowMain_last]
      exact hg (fun z => rowPositive e D n hρ z.1) hr
    | cast i =>
      rw [rowGrad,rowOn_cast,rowMain_cast]
      exact (ih i).liftRow e D hρ

lemma rowDir_error (e : ℕ) (hg : GradBound hd M l a)
    (hm : 0 < M) (hr : 1 ≤ ρ) (n : ℕ) (i : Fin n) :
    RowOp e D n ρ (ρ^M) (fun x => rowDir hd e M n i x - rowMain e D a l n i x) := by
  have hw := rowPositive e D n (zero_lt_one.trans_le hr)
  have h := (rowGrad_error e hg hr n i).plus (neighbors_op hd e hr n i) hw
  refine (h.mono (max_le le_rfl (le_self_pow₀ hr hm.ne'))).congr hw ?_
  intro x _
  rw [rowDir,Pi.add_apply]
  abel

lemma rowDir_op (e : ℕ) (hg : GradBound hd M l a) (hm : 0 < M)
    (hl : 0 < l) (hn : M+1 = D.natDegree*l) (hr : 1 ≤ ρ) (n : ℕ) (i : Fin n) :
    RowOp e D n ρ (ρ^(M+1)) (rowDir hd e M n i) := by
  have hw := rowPositive e D n (zero_lt_one.trans_le hr)
  have ht := rowMain_op e D a hl (zero_lt_one.trans_le hr) n i
  rw [← hn] at ht
  have h := (rowDir_error e hg hm hr n i).plus ht hw
  refine (h.mono (max_le (pow_le_pow_right₀ hr (by omega)) le_rfl)).congr hw ?_
  exact fun x _ => sub_add_cancel _ _

def scaledDir (π : K) (hd : Mono D) (e M : ℕ) (S U : Polynomial K) (N : ℕ)
    (A : Fin (e-1) → BiPoly) (n : ℕ) (i : Fin n) : ROp (Rows e D n) :=
  fun x => liftHRow (rowDir hd e M n i) x +
    π⁻¹ • slideH (-1) (liftHRow (rowReg hd e S U N A n i) x)

def hPotential (π : K) (hd : Mono D) (e M n : ℕ) : ROp (Rows e D n) :=
  fun x => π • slideH 1 (liftHRow (potential hd e M n) x)

lemma scaledDir_shift (π : K) (hd : Mono D) (e M : ℕ) (S U : Polynomial K) (N : ℕ)
    (A : Fin (e-1) → BiPoly) (n : ℕ) (i : Fin n) (x : Row (Rows e D n)) :
    scaledDir π hd e M S U N A n i (slideH 1 x) =
      slideH 1 (scaledDir π hd e M S U N A n i x) := by
  funext z
  simp only [scaledDir,liftHRow,slideH,Pi.add_apply,Pi.smul_apply,
    show z.2-(-1)-1 = z.2-1-(-1) by omega]

lemma hPotential_shift (π : K) (hd : Mono D) (e M n : ℕ) (x : Row (Rows e D n)) :
    hPotential π hd e M n (slideH 1 x) = slideH 1 (hPotential π hd e M n x) := rfl

lemma hPotential_op (π : K) (hd : Mono D) (e M n : ℕ) (hr : 1 < ρ) :
    Op (radial (rowWt e D n ρ) ρ) (radial (rowWt e D n ρ) ρ) (‖π‖*(ρ*ρ^(M+2)))
      (hPotential π hd e M n) := by
  have hρ := zero_lt_one.trans hr
  have h := ((slideH_op (rowPositive e D n hρ) hr 1).comp
    ((potential_op hd e M hr.le n).liftHRow hρ)).scale π
  rw [Int.natAbs_one,pow_one] at h
  exact h

lemma scaledDir_error (hu : Bound U 1) (he : Bound (D^N-S*U) (1/3))
    (ha : ∀ j i, Bound ((A j).coeff i) 1)
    (hg : GradBound hd M l a) (hm : 0 < M)
    (hr : 1 < ρ) (hk : ρ^TBlock.regDegree D S U N e A ≤ 3)
    (ht : ‖π‖⁻¹ * ρ^(TBlock.regDegree D S U N e A + 1) < ρ^(M+1))
    (n : ℕ) (i : Fin n) :
    ∃ τ, τ < ρ^(M+1) ∧ Op (radial (rowWt e D n ρ) ρ) (radial (rowWt e D n ρ) ρ) τ
      (fun x => scaledDir π hd e M S U N A n i x - liftHRow (rowMain e D a l n i) x) := by
  have hρ := zero_lt_one.trans hr
  have hw := rowPositive e D n hρ
  have h := ((slideH_op hw hr (-1)).comp ((rowReg_op hd hu he ha hr hk n i).liftHRow hρ)).scale π⁻¹
  rw [norm_inv,Int.natAbs_neg,Int.natAbs_one,pow_one,← pow_succ'] at h
  have h' := ((rowDir_error e hg hm hr.le n i).liftHRow hρ).plus h (radial_pos hw hr)
  refine ⟨_,max_lt (pow_lt_pow_right₀ hr (Nat.lt_succ_self M)) ht,h'.congr (radial_pos hw hr) ?_⟩
  intro x _
  change (liftHRow (rowDir hd e M n i) x - liftHRow (rowMain e D a l n i) x) +
    π⁻¹ • slideH (-1) (liftHRow (rowReg hd e S U N A n i) x) = _
  rw [scaledDir]
  abel

end
end FullMoment.Affine.HVar

namespace FullMoment.Affine
open Filter Topology Finset HVar
open scoped Classical
noncomputable section

variable {I : Type} {e n : ℕ} {D : Polynomial K} {ρ q : ℝ}

lemma OC.dom_scaled {d w : I → ℕ} {x : I → K} (hx : OC d x)
    (t : ℕ) (ht : ∀ i, w i ≤ t*d i) (k : ℕ) :
    ∃ ρ : ℝ, 1 < ρ ∧ ρ^k ≤ 3 ∧ Dom (fun i => ρ^w i) x := by
  obtain ⟨s,C,hs,hs1,hC,hx⟩ := hx
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 1, s*r^t < 1 := by
    have h : Continuous (fun r : ℝ => s*r^t) := by fun_prop
    exact ((h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simp [hs1])))
  have h2 : ∀ᶠ r : ℝ in 𝓝[>] 1, r^k < 3 := by
    have h : Continuous (fun r : ℝ => r^k) := by fun_prop
    exact ((h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by norm_num)))
  have h3 : ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,h1,h2⟩ := (h3.and (h1.and h2)).exists
  change 1 < r at hr
  have h0 := zero_lt_one.trans hr
  refine ⟨r,hr,h2.le,C,hC,fun i => ?_⟩
  refine (mul_le_mul (hx i) (pow_le_pow_right₀ hr.le (ht i)) (pow_nonneg h0.le _)
    (mul_nonneg hC (pow_nonneg hs.le _))).trans ?_
  rw [pow_mul,mul_assoc,← mul_pow]
  exact mul_le_of_le_one_right hC (pow_le_one₀ (mul_nonneg hs.le (pow_nonneg h0.le _)) h1.le)

lemma HVar.Dom.oc_loss {d w : I → ℕ} {x : I → K} (hx : Dom (fun i => ρ^w i) x)
    (hr : 1 < ρ) (N : ℕ) (hn : ∀ i, d i ≤ w i + N) : OC d x := by
  obtain ⟨C,hC,hx⟩ := hx
  have h0 := zero_lt_one.trans hr
  refine ⟨ρ⁻¹,C*ρ^N,by positivity,inv_lt_one_of_one_lt₀ hr,by positivity,fun i => ?_⟩
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos h0 _)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le (hn i)) (norm_nonneg _)).trans ?_
  rw [pow_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hx i) (pow_nonneg h0.le _)

lemma row_radial_weight (e : ℕ) (D : Polynomial K) (n : ℕ) (ρ : ℝ) :
    radial (rowWt e D n ρ) ρ = fun i => ρ^(laurentDeg (rowWeight e D n) i) := by
  funext i
  rw [radial,rowWt,laurentDeg,pow_add]

lemma HVar.Dom.row_oc_zero {x : Rows e D n → K} (hx : Dom (rowWt e D n ρ) x)
    (hr : 1 < ρ) : OC (rowDegree e D n) x :=
  Dom.oc_loss (w := rowWeight e D n) hx hr _ (fun i => rowDegree_le i)

lemma HVar.Dom.row_oc {x : Laurent (Rows e D n)} (hx : Dom (radial (rowWt e D n ρ) ρ) x)
    (hr : 1 < ρ) : OC (laurentDeg (rowDegree e D n)) x := by
  rw [row_radial_weight] at hx
  apply Dom.oc_loss hx hr (n*(e+D.natDegree))
  intro i
  have := rowDegree_le i.1
  simp only [laurentDeg]
  omega

lemma OC.row_dom_zero {x : Rows e D n → K} (hx : OC (rowDegree e D n) x) (k : ℕ) :
    ∃ ρ : ℝ, 1 < ρ ∧ ρ^k ≤ 3 ∧ Dom (rowWt e D n ρ) x :=
  hx.dom_scaled (w := rowWeight e D n) (D.natDegree+1) (fun i => rowWeight_le i) k

lemma OC.row_dom {x : Laurent (Rows e D n)} (hx : OC (laurentDeg (rowDegree e D n)) x) (k : ℕ) :
    ∃ ρ : ℝ, 1 < ρ ∧ ρ^k ≤ 3 ∧ Dom (radial (rowWt e D n ρ) ρ) x := by
  simp only [row_radial_weight]
  apply hx.dom_scaled (D.natDegree+1) _ k
  intro i
  have := rowWeight_le i.1
  simp only [laurentDeg,Nat.mul_add,Nat.add_mul,Nat.one_mul] at *
  omega

lemma Rapid.row_pos {x : Line (Rows e D n)}
    (hx : Rapid q (lineDeg (rowWeight e D n)) x) (hr : 1 < ρ) (hrq : ρ < q) :
    Dom (radial (rowWt e D n ρ) ρ) (posH x) := by
  have h0 := zero_lt_one.trans hr
  obtain ⟨C,hC,hh⟩ := hx ρ⁻¹ (inv_lt_inv₀ (h0.trans hrq) h0 |>.mpr hrq)
    (inv_lt_one_of_one_lt₀ hr)
  rw [row_radial_weight]
  refine ⟨C,hC,fun u => ?_⟩
  rw [posH]
  split
  · rw [norm_zero,zero_mul];exact hC
  · rename_i hu
    have h := hh (u.1,u.2.toNat)
    rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos h0 _)] at h
    simpa only [lineDeg,laurentDeg,show u.2.toNat = u.2.natAbs by omega] using h


end
end FullMoment.Affine
