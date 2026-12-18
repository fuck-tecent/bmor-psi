import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Rate
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Leading
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.FirstActions

namespace FullMoment.Affine
open Filter Topology Finset
open scoped Classical
noncomputable section

variable {I J : Type} {d : I → ℕ} {e : J → ℕ} {q : ℝ} {f : I → K} {π : K}


def Rapid (q : ℝ) (d : I → ℕ) (f : I → K) : Prop :=
  ∀ ρ : ℝ, q⁻¹ < ρ → ρ < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖f i‖ ≤ C * ρ^(d i)

lemma Rapid.of_bound (hq : 1 < q) {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ i, ‖f i‖ * q^(d i) ≤ C) : Rapid q d f := by
  intro ρ hρ _
  refine ⟨C,hc,fun i => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hρ.le (d i)) hc)
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact hf _

lemma Rapid.smul (hf : Rapid q d f) (z : K) : Rapid q d (z • f) := by
  intro ρ hr hs
  obtain ⟨C,hC,hf⟩ := hf ρ hr hs
  refine ⟨‖z‖*C,by positivity,fun i => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf i) (norm_nonneg _)

lemma Rapid.select (hq : 1 < q) (hf : Rapid q d f) (g : J → I)
    (he : ∀ j, e j ≤ d (g j)) : Rapid q e (f ∘ g) := by
  intro ρ hr hs
  obtain ⟨C,hC,hf⟩ := hf ρ hr hs
  have hρ := lt_trans (by positivity : 0 < q⁻¹) hr
  exact ⟨C,hC,fun j => (hf _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hs.le (he j)) hC)⟩

lemma Rapid.diag (h : 1 < q) (hf : Rapid q d f) (a : I → K) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ i, ‖a i‖ ≤ B * ((d i : ℝ) + 1)) : Rapid q d (fun i => a i * f i) := by
  intro σ hqσ hσ1
  obtain ⟨ρ,hρq,hρσ⟩ := exists_between hqσ
  have hρ := lt_trans (by positivity : 0 < q⁻¹) hρq
  have hσ := hρ.trans hρσ
  obtain ⟨C,hC,hf⟩ := hf ρ hρq (hρσ.trans hσ1)
  let q := ρ/σ
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q < 1 := (div_lt_one hσ).mpr hρσ
  have hu : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * q^n) atTop (𝓝 0) := by
    simp_rw [add_mul, one_mul]
    simpa using (tendsto_self_mul_const_pow_of_lt_one hq.le hq1).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1)
  obtain ⟨D,hup⟩ := hu.bddAbove_range
  have hD (n : ℕ) : ((n : ℝ) + 1) * q^n ≤ D := hup (Set.mem_range_self n)
  have hD' : 0 ≤ D := zero_le_one.trans (by simpa using hD 0)
  refine ⟨B*C*D,by positivity,fun i => ?_⟩
  rw [norm_mul]
  refine (mul_le_mul (ha i) (hf i) (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = B*C*(((d i:ℝ)+1)*q^(d i)) * σ^(d i) := by
      unfold q
      rw [div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hD _) (by positivity))
      (by positivity)

lemma Rapid.scale {g : I → ℕ} (hq : 1 < q) (hf : Rapid q d f) {c : ℕ → K}
    (hc : LinearBound c) (he : ∀ i, g i ≤ d i) : Rapid q d (Scale g c f) := by
  obtain ⟨B,hB,hc⟩ := hc
  refine hf.diag hq (fun i => c (g i)) hB (fun i => (hc _).trans ?_)
  gcongr
  exact he _

lemma Rapid.tail {F : J → ℕ → I} (hq : 1 < q) (hf : Rapid q d f)
    (he : ∀ j n, e j ≤ d (F j n)) : Rapid q e (fun j => ∑' n, f (F j n)) := by
  intro ρ hr hs
  obtain ⟨C,hC,hf⟩ := hf ρ hr hs
  have hρ := lt_trans (by positivity : 0 < q⁻¹) hr
  refine ⟨C,hC,fun j => ?_⟩
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
  exact fun n => (hf _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hs.le (he j n)) hC)

lemma Rapid.zProj (hq : 1 < q) (hπ : ‖π‖^2 = (3:ℝ)⁻¹)
    {g : Line I} (hg : Rapid q (lineDeg d) g) :
    Rapid q d (zProj π g) :=
  (hg.scale hq (kummer_regular hπ).bound (g:=Prod.snd) (by simp [lineDeg])).tail
    (F:=fun i n => (i,0+n)) hq (by simp [lineDeg])

end
end FullMoment.Affine

namespace FullMoment.Affine
open Filter Topology Finset
open scoped Classical
noncomputable section

variable {I J : Type} {d : I → ℕ} {e : J → ℕ} {q : ℝ} {f : I → K} {π : K}

variable {R : J → ℕ} {A : J → J → K} {P : BiPoly} {c l M : ℕ}

lemma Rapid.tri (hq : 1 < q) (ha : Tri e R A)
    {g : I × J → K} (hg : Rapid q (pairWt d e) g) : Rapid q (pairWt d e) (actFib A g) := by
  intro ρ hr hs
  have hρ := lt_trans (by positivity : 0 < q⁻¹) hr
  obtain ⟨C,hC,hg⟩ := hg ρ hr hs
  refine ⟨C,hC,fun z => ?_⟩
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
  intro j
  by_cases h : A z.2 j = 0
  · rw [h,zero_mul,norm_zero]
    positivity
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ha.norm _ _)).trans ((hg _).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hρ.le hs.le (Nat.add_le_add_left (ha.weight _ _ h) _)) hC))

def inputY (d : I → ℕ) (c l : ℕ) : Src I → ℕ :=
  pairWt (fun z : I × ℕ => d z.1 + c*l*z.2) (xdeg c)

def outputY (d : I → ℕ) (c l : ℕ) (z : Core I l × ℤ) : ℕ :=
  d z.1.1.1 + z.1.1.2 + c*z.1.2.val + c*l*z.2.natAbs

lemma Rapid.y (hq : 1 < q) (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3:ℝ)⁻¹)
    {g : Src I → K} (hg : Rapid q (inputY d c P.natDegree) g) :
    Rapid q (outputY d c P.natDegree) (sourceYProj π P g) := by
  let D : Pair (Core I P.natDegree) → ℕ := fun z =>
    inputY d c P.natDegree (ungroupX z)
  have hu : Rapid q D (toPower P g) :=
    (hg.tri hq (basisM_tri hp hP).inverse).select hq ungroupX (fun _ => le_rfl)
  have hl (z) : lastIdx z ≤ D z := by
    simp only [lastIdx,D,inputY,ungroupX,pairWt,xdeg]
    have ht := Nat.le_mul_of_pos_left z.2.2 (Nat.mul_pos hc he)
    omega
  refine (hu.scale hq (kummer_regular hπ).bound hl).tail
    (F := fun z n => along (toAxis z) n) hq ?_
  intro z n
  have ht : z.2.natAbs = z.2.toNat + (-z.2).toNat := by omega
  simp only [D,inputY,ungroupX,pairWt,xdeg,outputY,along,toAxis,ht,Nat.mul_add,← Nat.mul_assoc]
  omega

def inputVW (d : I → ℕ) (M : ℕ) (z : Src I) :=
  d z.1.1 + (M+2)*z.1.2 + z.2.1 + z.2.2

def inputBlock (d : I → ℕ) (c l M : ℕ) :=
  inputY (fun z : Aux (I × ℕ) => d z.1.1.1 + z.1.1.2 + (M+2)*z.1.2 + z.2) c l

def gCost (d : I → ℕ) (c l : ℕ) (z : Out I l) :=
  d z.1.1 + c*z.1.2.val + c*l*z.2.natAbs

lemma Rapid.first (hq : 1 < q) (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3:ℝ)⁻¹)
    {g : Src (Aux (I × ℕ)) → K} (hg : Rapid q (inputBlock d c P.natDegree M) g) :
    Rapid q (inputVW (lineDeg (gCost d c P.natDegree)) M) (firstProj π P g ∘ shuffleH) := by
  apply (hg.y hq hc he hp hP hπ).select hq (fun z => packOut (shuffleH z))
  intro z
  simp only [inputVW, lineDeg,gCost,outputY,shuffleH,Equiv.coe_fn_mk,packOut]
  omega

end
end FullMoment.Affine
