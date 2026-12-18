import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Speed


namespace FullMoment.Affine
open Filter Topology Finset
open scoped Classical
noncomputable section

variable {I J : Type} {d : I → ℕ} {e : J → ℕ} {q : ℝ} {f : I → K} {π : K}

open HVar.TBlock
variable {D : Polynomial K} {M : ℕ}

def costV (d : I → ℕ) (M : ℕ) (D : Polynomial K) (z : UVCore I D × ℕ) :=
  d z.1.1.1 + deg z.1.1.2 z.1.2 + (M+2)*z.2

lemma Rapid.monoT (hq : 1 < q) (hd : Mono D) {g : Src I → K}
    (hg : Rapid q (inputVW d M) g) :
    Rapid q (inputVW d M) (actT (triInv id (monoMat D)) g) := by
  intro ρ hr hs
  have hρ := lt_trans (by positivity : 0 < q⁻¹) hr
  obtain ⟨C,hC,hg⟩ := hg ρ hr hs
  refine ⟨C,hC,fun z => ?_⟩
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
  intro n
  by_cases h : triInv id (monoMat D) z.2.1 n = 0
  · rw [h,zero_mul,norm_zero]
    positivity
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hd.tri.inverse.norm _ _)).trans ((hg _).trans ?_)
  have ht : z.2.1 ≤ n := hd.tri.inverse.weight _ _ h
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hρ.le hs.le (by simp only [inputVW]; omega)) hC

lemma cost_axis (r : Fin D.natDegree) (z : ℤ) (n : ℕ) :
    deg r z ≤ r.val + D.natDegree * ((z+1).toNat + n) + ((-(z+1)).toNat + n) + 1 := by
  unfold deg
  split
  next ht =>
    have h := Nat.mul_le_mul_left D.natDegree (by omega : z.toNat ≤ (z+1).toNat+n)
    omega
  next => omega

def beforeV (d : I → ℕ) (M : ℕ) (D : Polynomial K) (z : Pair (UVCore I D)) :=
  costV d M D (z.1,z.2.2)

lemma Rapid.toBeforeV (hq : 1 < q) (hd : Mono D) {g : Src I → K}
    (hg : Rapid q (inputVW d M) g) :
    Rapid q (beforeV d M D) (forward D 1 g) := by
  intro ρ hr hs
  have hρ := lt_trans (by positivity : 0 < q⁻¹) hr
  obtain ⟨C,hC,hg⟩ := (hg.monoT hq hd) ρ hr hs
  obtain ⟨B,hB,hb⟩ := (shiftM_cols (u := 1) (by simp)).norm
  refine ⟨B*C/ρ,by positivity,fun z => ?_⟩
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
  intro n
  rw [norm_mul]
  refine (mul_le_mul (hb _ _) (hg _) (norm_nonneg _) hB).trans ?_
  rw [← mul_assoc,div_mul_eq_mul_div,le_div_iff₀ hρ,mul_assoc,← pow_succ]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hs.le ?_) (by positivity)
  simp only [beforeV,costV,inputVW,ungroupT,coord,along,toAxis]
  have h := cost_axis (D:=D) z.1.1.2 z.1.2 n
  omega

lemma Rapid.normal (hq : 1 < q) (hd : Mono D) (hπ : ‖π‖^2 = (3:ℝ)⁻¹)
    {g : Src I → K} (hg : Rapid q (inputVW d M) g) :
    Rapid q (costV d M D) (normal π D 1 g) := by
  have hl (z) : lastIdx z ≤ beforeV d M D z := by
    simp only [lastIdx,beforeV,costV]
    have h := Nat.le_mul_of_pos_left z.2.2 (by omega : 0 < M+2)
    omega
  have hu : Rapid q (beforeV d M D) (Scale lastIdx (vOut π) (forward D 1 g)) :=
    Rapid.scale hq (hg.toBeforeV hq hd) (vOut_regular hπ).bound hl
  have ht (z : UVCore I D × ℕ) (n : ℕ) :
      costV d M D z ≤ beforeV d M D (along (z.1,0,z.2) n) := by
    simp only [along,beforeV,costV]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _
  have hv : Rapid q (costV d M D) (vProj π (forward D 1 g)) :=
    Rapid.tail (F:=fun (z : UVCore I D × ℕ) n => along (z.1,0,z.2) n)
      (e:=costV d M D) hq hu ht
  intro ρ hr hs
  have hρ := lt_trans (by positivity : 0 < q⁻¹) hr
  obtain ⟨C,hC,hv⟩ := hv ρ hr hs
  refine ⟨C,hC,fun z => ?_⟩
  refine plus_bound.iter (factor 1 z.1) (fun n => vProj π (forward D 1 g) (z.1,n))
    z.2 _ (by positivity) (fun k hk => ?_)
  refine (hv (z.1,k)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hs.le ?_) hC)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _

end
end FullMoment.Affine

namespace FullMoment.Affine
open Filter Topology Finset
open scoped Classical
noncomputable section

variable {I J : Type} {d : I → ℕ} {e : J → ℕ} {q : ℝ} {f : I → K} {π : K}

open HVar.TBlock
variable {D : Polynomial K} {M c l : ℕ} {P : BiPoly}

def tCharge (d : I → ℕ) (D : Polynomial K) (z : UVCore I D) :=
  d z.1.1 + deg z.1.2 z.2

def tagCharge (d : I → ℕ) (D : Polynomial K) (z : VTag I D) :=
  tCharge (lineDeg d) D (byTag D z)

lemma deg_slide {b : ℕ} (i : Fin b) (z : ℤ) (t : ℕ) : deg i z ≤ deg i (z+t) + t := by
  unfold deg
  split
  next ht =>
    rw [ite_eq_left (by omega)]
    have h := Nat.mul_le_mul_left b (show z.toNat ≤ (z+t).toNat by omega)
    omega
  next =>
    split <;> omega

lemma cost_slide (p : VTag I D) (a n : ℕ) (hn : 0+a ≤ n) :
    tagCharge d D p ≤ costV (lineDeg d) M D (byTag D (slide M a p),n) := by
  simp only [tagCharge,tCharge,byTag,slide,costV,lineDeg]
  have ht := deg_slide p.1.1.2 p.2 (M*a)
  have hu := Nat.mul_le_mul_left M (by omega : a ≤ n)
  rw [Nat.add_mul]
  omega

lemma Rapid.vw (hq : 1 < q) (hd : Mono D) (hπ : ‖π‖^2 = (3:ℝ)⁻¹)
    {g : Src (I × ℕ) → K} (hg : Rapid q (inputVW (lineDeg d) M) g) :
    Rapid q (tagCharge d D) (chainVWProj π D M g) := by
  intro ρ hr hs
  have hρ := lt_trans (by positivity : 0 < q⁻¹) hr
  obtain ⟨C,hC,hg⟩ := (hg.normal hq hd hπ) ρ hr hs
  have hπ' : ‖-π‖^2 = (3 : ℝ)⁻¹ := by rwa [norm_neg]
  refine ⟨C,hC,fun z => ?_⟩
  unfold chainVWProj res0 twistV expTwist
  rw [Finset.sum_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro a _
  rw [expTerm,Pi.smul_apply,smul_eq_mul,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (expCoeff_norm_le hπ' a)).trans ?_
  refine B_pow_bound M a _ 0 _ (by positivity) (fun t ht => ?_)
  exact (hg _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hρ.le hs.le (cost_slide z a t ht)) hC)

def xCharge (d : I → ℕ) (l : ℕ) (D : Polynomial K) : XCore I l D → ℕ :=
  tCharge (fun z : I × Fin (l-1) => d z.1) D

lemma Rapid.block (hq : 1 < q) (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hd : Mono D) (hπ : ‖π‖^2 = (3:ℝ)⁻¹)
    {g : Src (Aux (I × ℕ)) → K} (hg : Rapid q (inputBlock d c P.natDegree M) g) :
    Rapid q (tCharge (gCost (lineDeg d) c P.natDegree) D)
      (toStd _ D (chainProj π P D M g)) := by
  refine ((hg.first hq hc he hp hP hπ).vw hq hd hπ).select hq (stdH _ D) ?_
  intro z
  simp only [tagCharge,byTag,tCharge,stdH,Equiv.coe_fn_mk,gCost,lineDeg]
  omega

end
end FullMoment.Affine
