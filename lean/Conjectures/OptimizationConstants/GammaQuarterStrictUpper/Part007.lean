import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Sqrt
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part002
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part003
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part004
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part005
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part006

-- 来源单元：GammaChartHeight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open NumberField Polynomial Real

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chartPair {K : Type*} [Field K] (square : Bool) (z v : K) : Fin 2 → K :=
  if square then ![z^3*v,2*z^4] else ![2*z^2*v/3,8*z^3/9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chartDegree (square : Bool) : ℕ := if square then 4 else 3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cleared_monomial_height {K : Type*} [Field K] [NumberField K]
    (z : K) (raw : Fin 2 → K) (D d : ℕ) (hD : 0 < D) (A : ℝ) (hA : 1 ≤ A)
    (c : Fin 2 → ℤ) (e : Fin 2 → ℕ) (he : ∀ i, e i ≤ d)
    (hsize : ∀ i, |(c i : ℝ)| ≤ A * (D : ℝ))
    (clr : ∀ i, (D : K) * raw i = (c i : K) * z ^ (e i)) :
    absAffLogHeight raw ≤ log D + log A + d*absAffLogHeight (fun _ : Unit => z) := by
  apply height_of_local_budgets _ _ D d A hD hA
  · intro v i
    let B := ⨆ k, v (affineLift (fun _ : Unit => z) k)
    have hB : 1 ≤ B := one_le_iSup_affineLift v.val _
    have hz : v z ≤ B := apply_le_iSup_affineLift v.val (fun _ : Unit => z) ()
    have hpow := (pow_le_pow_left₀ (apply_nonneg v.val _) hz (e i)).trans (pow_le_pow_right₀ hB
        (he i))
    have dn : v (D : K) = D := by
      rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
    have cn : v (c i:K) = |(c i:ℝ)| := by
      rw [← InfinitePlace.norm_embedding_eq,map_intCast,Complex.norm_intCast]
    have eqn := congrArg (fun t => v t) (clr i)
    simp only [map_mul,map_pow,dn,cn] at eqn
    have bnd := mul_le_mul (hsize i) hpow (pow_nonneg (apply_nonneg v.val _) _) (by positivity)
    change v (raw i) ≤ A*B^d
    apply (mul_le_mul_iff_right₀ (show (0:ℝ)<D by exact_mod_cast hD)).mp
    calc _ = |(c i:ℝ)| * v z^e i := by linarith only [eqn]
         _ ≤ _ := bnd
         _ = _ := by ring
  · intro v i
    rw [clr,map_mul,map_pow]
    let B := ⨆ k, v (affineLift (fun _ : Unit => z) k)
    have hB : 1 ≤ B := one_le_iSup_affineLift v.val _
    have hz : v z ≤ B := apply_le_iSup_affineLift v.val (fun _ : Unit => z) ()
    have hpow := (pow_le_pow_left₀ (apply_nonneg v.val _) hz (e i)).trans (pow_le_pow_right₀ hB
        (he i))
    exact (mul_le_mul (finite_integer v _) hpow (pow_nonneg (apply_nonneg v.val _) _)
        zero_le_one).trans_eq (one_mul _)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart_pair_height {K : Type*} [Field K] [NumberField K] (square : Bool)
    (z : K) (a : ℤ) (q : ℕ) (hq : 0 < q) :
    absAffLogHeight (chartPair square z ((a:K)/q)) ≤
      rationalLogHeight a q + (chartDegree square:ℝ)*absAffLogHeight (fun _ : Unit => z)+10 := by
  let H := max |(a:ℝ)| (q:ℝ)
  let e : Fin 2 → ℕ := if square then ![3,4] else ![2,3]
  let c : Fin 2 → ℤ := if square then ![9*a,18*(q:ℤ)] else ![6*a,8*(q:ℤ)]
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hqK : (q:K)≠0 := Nat.cast_ne_zero.mpr hq.ne'
  have hH : (q:ℝ)≤H := le_max_right _ _
  have hH' : |(a:ℝ)|≤H := le_max_left _ _
  have hHp : 0<H := hqr.trans_le hH
  have hA : 1≤2*H/q := (le_div_iff₀ hqr).mpr (by linarith)
  have size (i : Fin 2) : |(c i:ℝ)| ≤ 2*H/q*((9*q:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,show 2*H/q*(9*q)=18*H by field_simp; ring]
    cases square <;> fin_cases i <;> simp [c,abs_mul,abs_of_nonneg hqr.le] <;> linarith
  have bound := cleared_monomial_height z (chartPair square z ((a:K)/q)) (9*q) (chartDegree square)
    (by omega) (2*H/q) hA c e (by intro i; cases square <;> fin_cases i <;> decide) size (by
        intro i; cases square <;> fin_cases i <;> simp [c,e,chartPair] <;> field_simp <;> ring)
  have sumlog : log ((9*q : ℕ):ℝ)+log (2*H/q)=log 18+log H := by
    rw [← Real.log_mul (by positivity) (by positivity),← Real.log_mul (by norm_num) hHp.ne']
    congr 1; push_cast; field_simp; ring
  have l18 : log 18 ≤ 10 := by
    have t := Real.log_le_log (by norm_num : (0:ℝ)<18) (by norm_num : (18:ℝ)≤2^5)
    rw [Real.log_pow] at t
    norm_num at t
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [sumlog] at bound
  change _ ≤ log H + _ + 10
  linarith




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def RootHeightComparison : Prop :=
  ∀ (Q : Polynomial ℤ) (z : ℂ), Irreducible Q → 0<Q.natDegree →
    Q.eval₂ (Int.castRingHom ℂ) z=0 →
    ∃ (F : IntermediateField ℚ ℂ) (_nf : NumberField F) (u : F),
      (u:ℂ)=z ∧ Module.finrank ℚ F ≤ Q.natDegree ∧
      (Q.natDegree:ℝ)*absAffLogHeight (fun _ : Unit => u) ≤
        log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def PeriodPairSeparation (D : ℕ) (square : Bool) (x y K : ℝ) : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (α : Fin 2 → F) (d : ℕ) (H : ℝ),
    Module.finrank ℚ F ≤ d → d ≤ D → 1000000 ≤ H → absAffLogHeight α ≤ H →
    exp (-(K*d*H)) ≤ max ‖((α 0: F):ℂ) - chartPair square (x:ℂ) (y:ℂ) 0‖
      ‖((α 1:F):ℂ) - chartPair square (x:ℂ) (y:ℂ) 1‖

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem separation_from_period_pair_all (D : ℕ) (square : Bool) (x y m K : ℝ) (hK : 0 ≤ K)
    (compare : RootHeightComparison) (separate : PeriodPairSeparation D square x y K) :
    ∀ (a : ℤ) (q : ℕ), 0 < q → 1000000 ≤ rationalLogHeight a q →
      RootSeparation D square x y ((a : ℝ) / q) m (rationalLogHeight a q) K
        (chartDegree square) := by
  intro a q hq hH Q z hQ hd hD hM hz
  obtain ⟨F,nf,u,hu,dim,mass⟩ := compare Q z hQ hd hz
  let α := chartPair square u ((a:F)/q)
  let h := rationalLogHeight a q
  let b := absAffLogHeight (fun _ : Unit => u)
  let c : ℝ := chartDegree square
  have hb : 0≤b := by
    unfold b absAffLogHeight relAffLogHeight
    exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)
  have hc : 0≤c := Nat.cast_nonneg _
  have hα : absAffLogHeight α ≤ h+c*b+10 := chart_pair_height square u a q hq
  have hp := separate F α Q.natDegree (h+c*b+10) dim hD (by nlinarith [mul_nonneg hc hb]) hα
  have cmp : exp (-(K*Q.natDegree*(h+10)+c*K*log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure))) ≤
      exp (-(K*Q.natDegree*(h+c*b+10))) := by
    apply Real.exp_le_exp.mpr
    change (Q.natDegree:ℝ)*b ≤ _ at mass
    nlinarith [mul_le_mul_of_nonneg_left mass (mul_nonneg hc hK)]
  apply cmp.trans
  convert hp using 1
  cases square <;> simp [chartDistance,chartPair,α,hu] <;> norm_cast

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem separation_from_period_pair (D : ℕ) (square : Bool) (x y m K : ℝ) (hK : 0 ≤ K)
    (compare : RootHeightComparison) (separate : PeriodPairSeparation D square x y K) :
    RationalRootSeparation D square x y m K (chartDegree square) :=
  fun a q _ ↦ separation_from_period_pair_all D square x y m K hK compare separate a q

end GammaMeasure

end
end

-- 来源单元：GammaRootLattice
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open AddSubgroup Finset Polynomial

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cyclic_extension_index {G : Type*} [AddCommGroup G] (L : AddSubgroup G)
    (x : G) (c : ℤ) (hc : c • x ∈ L) :
    L.relIndex (L ⊔ zmultiples x) ∣ c.natAbs := by
  rw [relIndex_sup_left,← range_zmultiplesHom,← index_comap]
  rw [← Int.index_zmultiples]
  exact index_dvd_of_le (zmultiples_le.mpr hc)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def powerLattice {K : Type*} [Field K] (z : K) : ℕ → AddSubgroup K
  | 0 => ⊥
  | k+1 => powerLattice z k ⊔ zmultiples (z^k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem power_lattice_contains {K : Type*} [Field K] (z : K) {i k : ℕ} (hi : i < k) :
    z^i ∈ powerLattice z k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases eqn : i=k
    · subst i; exact (le_sup_right : zmultiples (z^k) ≤ powerLattice z (k+1)) (mem_zmultiples _)
    · exact (le_sup_left : powerLattice z k ≤ powerLattice z (k+1)) (ih (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem power_lattice_index {K : Type*} [Field K] (z : K) (Q : Polynomial ℤ)
    (root : Q.eval₂ (Int.castRingHom K) z = 0) (k : ℕ) :
    (powerLattice z Q.natDegree).relIndex (powerLattice z (Q.natDegree+k)) ∣
        Q.leadingCoeff.natAbs^k := by
  have step (j : ℕ) : (powerLattice z (Q.natDegree+j)).relIndex (powerLattice z
      (Q.natDegree+j+1)) ∣ Q.leadingCoeff.natAbs := by
    apply cyclic_extension_index
    let L := powerLattice z (Q.natDegree+j)
    have sumMem : ∑ i ∈ range Q.natDegree, (Q.coeff i:K)*z^(i+j) ∈ L := by
      apply L.sum_mem
      intro i hi
      rw [← zsmul_eq_mul]
      exact L.zsmul_mem (power_lattice_contains z (Nat.add_lt_add_right (mem_range.mp hi) j)) _
    apply L.neg_mem sumMem |> Eq.mpr ?_
    congr 1
    rw [zsmul_eq_mul,← eq_neg_of_add_eq_zero_left (show
      (Q.leadingCoeff:K)*z^(Q.natDegree+j)+(∑ i ∈ range Q.natDegree, (Q.coeff i:K)*z^(i+j))=0 by
        rw [eval₂_eq_sum_range,sum_range_succ] at root
        simp only [Int.coe_castRingHom] at root
        simp_rw [pow_add,← mul_assoc,← sum_mul]
        rw [← add_mul,add_comm]
        simpa only [coeff_natDegree,root,zero_mul] using congrArg (fun w : K => w*z^j) root)]
  induction k with
  | zero => simp
  | succ k ih =>
    have inc : ∀ j, powerLattice z Q.natDegree ≤ powerLattice z (Q.natDegree+j) := by
      intro j; induction j with
      | zero => simp
      | succ j ih => exact ih.trans le_sup_left
    rw [Nat.add_succ,pow_succ,← relIndex_mul_relIndex _ _ _ (inc k) (show powerLattice z
        (Q.natDegree+k) ≤ powerLattice z (Q.natDegree+k+1) from le_sup_left)]
    exact Nat.mul_dvd_mul ih (step k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shifted_mem_power_lattice {K : Type*} [Field K] (z : K) (k d : ℕ) :
    ∀ x ∈ powerLattice z d, z^k*x ∈ powerLattice z (d+k) := by
  induction d with
  | zero => simp [powerLattice]
  | succ d ih =>
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨e,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
    have inc : powerLattice z (d+k) ≤ powerLattice z (d+1+k) := by
      rw [show d+1+k=(d+k)+1 by omega]; exact le_sup_left
    rw [mul_add,show z^k*(e • z^d) = e • z^(k+d) by simp only [zsmul_eq_mul,pow_add]; ring]
    exact add_mem (inc (ih _ ha)) (zsmul_mem (power_lattice_contains z (by omega : k+d<d+1+k)) _)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def latticeEnlargement {K : Type*} [Field K] (L : AddSubgroup K) (x : K) :=
  L ⊔ L.map (AddMonoidHom.mulLeft x)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lattice_enlargement_index {K : Type*} [Field K] (z : K) (Q : Polynomial ℤ)
    (hQ : Q ≠ 0) (root : Q.eval₂ (Int.castRingHom K) z = 0) (L : AddSubgroup K)
    (hL : L ≤ powerLattice z Q.natDegree) (hi : L.relIndex (powerLattice z Q.natDegree) ≠ 0)
    (k : ℕ) :
    L.relIndex (latticeEnlargement L (z^k)) ≤ L.relIndex (powerLattice z
        Q.natDegree)*Q.leadingCoeff.natAbs^k := by
  let A := powerLattice z Q.natDegree
  let B := powerLattice z (Q.natDegree+k)
  have ab : A≤B := by
    dsimp [A,B]; induction k with
    | zero => simp
    | succ k ih => exact ih.trans le_sup_left
  have contain : latticeEnlargement L (z^k) ≤ B := by
    refine sup_le (hL.trans ab) ?_
    rintro _ ⟨a,ha,rfl⟩
    exact shifted_mem_power_lattice z k _ a (hL ha)
  have dv := power_lattice_index z Q root k
  have pos : 0<Q.leadingCoeff.natAbs^k := pow_pos (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr
      hQ)) _
  have nz : A.relIndex B≠0 := fun zero => pos.ne' (zero_dvd_iff.mp (zero ▸ dv))
  have eqn := relIndex_mul_relIndex L A B hL ab
  have total := (mul_ne_zero hi nz : L.relIndex A*A.relIndex B≠0)
  rw [eqn] at total
  exact (relIndex_le_of_le_right contain total).trans (eqn ▸ Nat.mul_le_mul_left _
      (Nat.le_of_dvd pos dv))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_height_of_lattice_indices {K : Type*} [Field K] (z : K) (Q : Polynomial ℤ)
    (hQ : Q ≠ 0) (root : Q.eval₂ (Int.castRingHom K) z = 0) (L : AddSubgroup K)
    (hL : L ≤ powerLattice z Q.natDegree) (hi : L.relIndex (powerLattice z Q.natDegree) ≠ 0)
    (v : ℝ) (hpow : ∀ k : ℕ, v^k ≤ L.relIndex (latticeEnlargement L (z^k))) :
    v ≤ Q.leadingCoeff.natAbs := by
  by_contra! hv
  have cpos : (0:ℝ)<Q.leadingCoeff.natAbs := by
    exact_mod_cast Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hQ)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (L.relIndex (powerLattice z Q.natDegree):ℝ)
      ((one_lt_div cpos).mpr hv)
  rw [div_pow,lt_div_iff₀ (pow_pos cpos k)] at hk
  have up := lattice_enlargement_index z Q hQ root L hL hi k
  exact hk.not_ge ((hpow k).trans (by exact_mod_cast up))

end GammaMeasure

end
end

-- 来源单元：GammaFiniteHeight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open NumberField Finset AddSubgroup
variable {K : Type*} [Field K] [NumberField K]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def integralLattice (K : Type*) [Field K] [NumberField K] : AddSubgroup K :=
  (algebraMap (𝓞 K) K).toAddMonoidHom.range

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def finiteHeight (x : K) : ℝ := ∏ᶠ v : FinitePlace K, max 1 (v x)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem finite_support (x : K) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K => max 1 (v x)) := by
  by_cases hx : x=0
  · simp [hx,Function.hasFiniteMulSupport_one]
  apply (FinitePlace.hasFiniteMulSupport hx).subset
  intro v hv
  simp only [Function.mem_mulSupport] at hv ⊢
  exact fun h => hv (by rw [h,max_self])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finiteHeight_pow (x : K) (k : ℕ) : finiteHeight (x^k) = finiteHeight x ^ k := by
  unfold finiteHeight
  rw [finprod_pow (finite_support x)]
  apply finprod_congr
  intro v
  rw [map_pow]
  rcases le_total (v x) 1 with h|h
  · rw [max_eq_left h,one_pow,max_eq_left (pow_le_one₀ (show 0 ≤ v x from apply_nonneg v.val _) h)]
  · rw [max_eq_right h,max_eq_right (one_le_pow₀ h)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cleared_finite_height (x : K) (m : ℕ) (hm : 0 < m)
    (a : 𝓞 K) (ha : (m : K) * x = a) :
    let J := Ideal.span ({(m:𝓞 K)} : Set (𝓞 K))
    let I := Ideal.span ({(m:𝓞 K),a} : Set (𝓞 K))
    I.absNorm*finiteHeight x=(J.absNorm:ℝ) := by
  intro J I
  let pair : Fin 2 → 𝓞 K := ![m,a]
  have pairnz : pair≠0 := by
    intro eq; have h := congrFun eq 0; exact (Nat.cast_ne_zero.mpr hm.ne' : (m:𝓞 K)≠0) h
  have eqp := NumberField.absNorm_mul_finprod_finitePlace_eq_one pairnz
  have pp : Set.range pair = {(m:𝓞 K),a} := by ext z; simp [pair,eq_comm,or_comm]
  rw [pp] at eqp
  have loc (v : FinitePlace K) : (⨆ i, v ((pair i:𝓞 K):K)) = v (m:K)*max 1 (v x) := by
    have H : (⨆ i, v ((pair i:𝓞 K):K)) = max (v (m:K)) (v (a:K)) := by
      apply le_antisymm
      · apply ciSup_le; intro i; fin_cases i <;> simp [pair]
      · apply max_le
        · exact Finite.le_ciSup_of_le (f:=fun i => v ((pair i:𝓞 K):K)) 0 (by simp [pair])
        · exact Finite.le_ciSup_of_le (f:=fun i => v ((pair i:𝓞 K):K)) 1 (by simp [pair])
    rw [H,← ha,map_mul,mul_max_of_nonneg _ _ (show 0 ≤ v (m:K) from apply_nonneg v.val _),mul_one]
  have mf := FinitePlace.hasFiniteMulSupport (Nat.cast_ne_zero.mpr hm.ne' : (m:K)≠0)
  simp_rw [loc] at eqp
  rw [finprod_mul_distrib mf (finite_support x)] at eqp
  let one : Unit → 𝓞 K := fun _ => m
  have onenz : one≠0 := by intro eq; exact (Nat.cast_ne_zero.mpr hm.ne' : (m:𝓞 K)≠0) (congrFun
      eq ())
  have eq1 := NumberField.absNorm_mul_finprod_finitePlace_eq_one onenz
  have op : Set.range one = {(m:𝓞 K)} := Set.range_const
  rw [op] at eq1
  have loc1 (v : FinitePlace K) : (⨆ i, v ((one i:𝓞 K):K)) = v (m:K) := by simp [one]
  simp_rw [loc1] at eq1
  change (I.absNorm:ℝ)*((∏ᶠ v : FinitePlace K, v (m:K))*finiteHeight x)=1 at eqp
  change (J.absNorm:ℝ)*(∏ᶠ v : FinitePlace K, v (m:K))=1 at eq1
  have nz : (∏ᶠ v : FinitePlace K, v (m:K)) ≠ 0 := fun h => by simp [h] at eq1
  exact mul_right_cancel₀ nz (by linear_combination eqp-eq1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finiteHeight_eq_relIndex (x : K) :
    finiteHeight x = ((integralLattice K).relIndex (latticeEnlargement (integralLattice K) x):ℝ)
        := by
  obtain ⟨m, hm, a, ha, hN⟩ :=
    NumberField.exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  let J := Ideal.span ({(m:𝓞 K)} : Set (𝓞 K))
  let I := Ideal.span ({(m:𝓞 K),a} : Set (𝓞 K))
  let O := integralLattice K
  let T := latticeEnlargement O x
  let f : 𝓞 K →+ K := (AddMonoidHom.mulLeft (m:K)⁻¹).comp (algebraMap (𝓞 K) K).toAddMonoidHom
  have mn : (m:K)≠0 := Nat.cast_ne_zero.mpr hm
  have app (e : 𝓞 K) : f e = (m:K)⁻¹*(e:K) := rfl
  have inj : Function.Injective f := by
    intro a b eq; apply Subtype.ext; exact mul_left_cancel₀ (inv_ne_zero mn) eq
  have mapJ : J.toAddSubgroup.map f = O := by
    ext y; constructor
    · rintro ⟨e,he,rfl⟩
      obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton'.mp (show e ∈ J from he)
      refine ⟨s,?_⟩
      rw [app]; change (s:K)=_; push_cast; field_simp
    · rintro ⟨s,rfl⟩
      refine ⟨s*m,Ideal.mem_span_singleton'.mpr ⟨s,rfl⟩,?_⟩
      rw [app]; change _=(s:K); push_cast; field_simp
  have ha' : (m:K)*x=(a:K) := ha
  have mapI : I.toAddSubgroup.map f = T := by
    ext y; constructor
    · rintro ⟨e,he,rfl⟩
      obtain ⟨s,t,rfl⟩ := Ideal.mem_span_pair.mp (show e ∈ I from he)
      refine AddSubgroup.mem_sup.mpr ⟨(s:K),⟨s,rfl⟩,x*(t:K),⟨(t:K),⟨t,rfl⟩,rfl⟩,?_⟩
      rw [app]; push_cast; field_simp; linear_combination (t:K) * ha'
    · intro hy
      obtain ⟨_,⟨s,rfl⟩,_,⟨_,⟨t,rfl⟩,rfl⟩,rfl⟩ := AddSubgroup.mem_sup.mp (show y ∈ O ⊔ _ from hy)
      refine ⟨s*m+t*a,Ideal.mem_span_pair.mpr ⟨s,t,rfl⟩,?_⟩
      rw [app]; change _=(s:K)+x*(t:K); push_cast; field_simp; linear_combination -(t:K) * ha'
  have ij : J ≤ I := Ideal.span_mono (by simp)
  have idx := AddSubgroup.relIndex_mul_index (show J.toAddSubgroup ≤ I.toAddSubgroup from ij)
  rw [← Ideal.absNorm_eq_index,← Ideal.absNorm_eq_index] at idx
  have eqn := cleared_finite_height x m (Nat.pos_of_ne_zero hm) a ha
  change (I.absNorm:ℝ)*finiteHeight x = (J.absNorm:ℝ) at eqn
  have hI : (I.absNorm:ℝ) ≠ 0 := by
    change (↑((Ideal.span {(m:𝓞 K),a}).absNorm):ℝ)≠0
    rw [hN]; positivity
  have rel : O.relIndex T=J.toAddSubgroup.relIndex I.toAddSubgroup := by
    rw [← mapJ,← mapI,relIndex_map_map_of_injective _ _ inj]
  change finiteHeight x = (O.relIndex T:ℝ)
  rw [rel]; apply mul_left_cancel₀ hI
  rw [eqn,mul_comm,← Nat.cast_mul,idx]

end GammaMeasure

end
end

-- 来源单元：GammaBasisLattice
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Module Finset Polynomial NumberField AddSubgroup

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def basisLattice {K ι : Type*} [Field K] [Algebra ℚ K] (b : Basis ι ℚ K) : AddSubgroup K :=
  (Submodule.span ℤ (Set.range b)).toAddSubgroup

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_lattice_clear {K ι κ : Type*} [Field K] [Algebra ℚ K] [Finite ι] [Finite κ]
    (b : Basis ι ℚ K) (c : Basis κ ℚ K) :
    ∃ n : ℕ, n ≠ 0 ∧ (basisLattice b).map (nsmulAddMonoidHom n) ≤ basisLattice c := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  classical
  let coeff (ij : ι × κ) := c.repr (b ij.1) ij.2
  let n := ∏ ij, (coeff ij).den
  refine ⟨n, Finset.prod_ne_zero_iff.mpr (fun ij _ => (coeff ij).den_ne_zero), ?_⟩
  have gen (i : ι) : n • b i ∈ basisLattice c := by
    have hx : n • b i = ∑ j, (n • (coeff (i,j))) • c j := by
           conv_lhs => rw [← c.sum_repr (b i)]
           simp only [Finset.smul_sum, smul_assoc, coeff]
    rw [hx]
    apply AddSubgroup.sum_mem
    intro j _
    let a := coeff (i,j)
    obtain ⟨k, hk⟩ : a.den ∣ n := Finset.dvd_prod_of_mem _ (Finset.mem_univ (i,j))
    have eqn : n • a = ((k:ℤ)*a.num:ℤ) := by
      change (n:ℚ)*a = _
      have iden := (div_eq_iff (Nat.cast_ne_zero.mpr a.den_ne_zero : (a.den:ℚ) ≠ 0)).mp
          a.num_div_den
      rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, iden]
      ring
    change (n • a) • c j ∈ _
    rw [eqn,Int.cast_smul_eq_zsmul ℚ]
    exact (basisLattice c).zsmul_mem (Submodule.subset_span (Set.mem_range_self j)) _
  rintro _ ⟨x,hx,rfl⟩
  let I := Submodule.span ℤ (Set.range b)
  have xb : (x:K) = ∑ i, ((b.restrictScalars ℤ).repr (⟨x,hx⟩:I) i) • b i := by
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Basis.restrictScalars_apply] using
      (congrArg Subtype.val ((b.restrictScalars ℤ).sum_repr (⟨x,hx⟩:I))).symm
  change n • x ∈ _
  nth_rw 1 [xb]
  rw [Finset.smul_sum]
  exact (basisLattice c).sum_mem (fun i _ => by
    rw [smul_comm]; exact (basisLattice c).zsmul_mem (gen i) _)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_lattice_comparison {K ι κ : Type*} [Field K] [Algebra ℚ K] [Finite ι] [Finite κ]
    (b : Basis ι ℚ K) (c : Basis κ ℚ K) :
    ∃ n : ℕ, n ≠ 0 ∧ (basisLattice b).map (nsmulAddMonoidHom n) ≤ basisLattice c ∧
      ((basisLattice b).map (nsmulAddMonoidHom n)).relIndex (basisLattice c) ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  obtain ⟨n,hn,inc⟩ := basis_lattice_clear b c
  obtain ⟨m,hm,rev⟩ := basis_lattice_clear c b
  refine ⟨n,hn,inc,?_⟩
  have sub : (basisLattice c).map (nsmulAddMonoidHom (n*m)) ≤
      (basisLattice b).map (nsmulAddMonoidHom n) := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨m • x, rev ⟨x,hx,rfl⟩,?_⟩
    exact (mul_smul n m x).symm
  let S := Submodule.span ℤ (Set.range c)
  let : Module.Free ℤ S := Module.Free.of_basis (c.restrictScalars ℤ)
  let : Module.Finite ℤ S := Module.Finite.of_basis (c.restrictScalars ℤ)
  let : Module.Free ℤ (basisLattice c).toIntSubmodule := ‹Module.Free ℤ S›
  let : Module.Finite ℤ (basisLattice c).toIntSubmodule := ‹Module.Finite ℤ S›
  have dv := AddSubgroup.relIndex_dvd_of_le_left (basisLattice c) sub
  rw [AddSubgroup.relIndex_map_nsmul] at dv
  intro zero
  rw [zero,zero_dvd_iff] at dv
  exact (pow_ne_zero _ (mul_ne_zero hn hm)) dv

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem integral_basis_lattice (K : Type*) [Field K] [NumberField K] :
    basisLattice (integralBasis K) = integralLattice K := by
  ext x
  exact mem_span_integralBasis K

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_lattice_powers {K : Type*} [Field K] [Algebra ℚ K] (pb : PowerBasis ℚ K) :
    basisLattice pb.basis = powerLattice pb.gen pb.dim := by
  apply le_antisymm
  · change (Submodule.span ℤ (Set.range pb.basis)).toAddSubgroup ≤ _
    apply (show Submodule.span ℤ (Set.range pb.basis) ≤ (powerLattice pb.gen
        pb.dim).toIntSubmodule from ?_)
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [pb.basis_eq_pow]
    exact power_lattice_contains pb.gen i.isLt
  · suffices ∀ k ≤ pb.dim, powerLattice pb.gen k ≤ basisLattice pb.basis from this _ le_rfl
    intro k
    induction k with
    | zero => simp [powerLattice]
    | succ k ih =>
      intro hk
      apply sup_le (ih (by omega))
      exact zmultiples_le.mpr (by
        rw [← pb.basis_eq_pow ⟨k,by omega⟩]
        exact Submodule.subset_span (Set.mem_range_self _))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finiteHeight_le_leadingCoeff_of_powerBasis {K : Type*} [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (Q : Polynomial ℤ) (hQ : Q ≠ 0)
    (hd : pb.dim = Q.natDegree) (root : Q.eval₂ (Int.castRingHom K) pb.gen = 0) :
    finiteHeight pb.gen ≤ Q.leadingCoeff.natAbs := by
  obtain ⟨n,hn,inc,idx⟩ := basis_lattice_comparison (integralBasis K) pb.basis
  rw [integral_basis_lattice,basis_lattice_powers,hd] at inc idx
  apply finite_height_of_lattice_indices pb.gen Q hQ root _ inc idx
  intro k
  rw [← finiteHeight_pow, finiteHeight_eq_relIndex]
  let f := nsmulAddMonoidHom (α := K) n
  let O := integralLattice K
  let x := pb.gen ^ k
  have comm : (latticeEnlargement O x).map f = latticeEnlargement (O.map f) x := by
    unfold latticeEnlargement
    rw [AddSubgroup.map_sup,AddSubgroup.map_map,AddSubgroup.map_map]
    congr 2
    ext t
    exact map_nsmul (AddMonoidHom.mulLeft x) n t |>.symm
  have inj := AddSubgroup.nsmulAddMonoidHom_injective_of_isTorsionFree (M := K) hn
  exact le_of_eq (by
    change (O.relIndex (latticeEnlargement O x):ℝ) = ((O.map f).relIndex (latticeEnlargement
        (O.map f) x):ℝ)
    rw [← comm,relIndex_map_map_of_injective _ _ inj])

end GammaMeasure

end
end

-- 来源单元：GammaRootHeight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open NumberField Finset Polynomial Module
open scoped IntermediateField

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem arch_factor {K : Type*} [Field K] [NumberField K] (pb : PowerBasis ℚ K) :
    ∏ w : InfinitePlace K, (max 1 (w pb.gen)) ^ w.mult =
      ((minpoly ℚ pb.gen).map (algebraMap ℚ ℂ)).mahlerMeasure := by
  classical
  let x := pb.gen
  have emb : ∏ w : InfinitePlace K, (max 1 (w x)) ^ w.mult =
      ∏ φ : K →ₐ[ℚ] ℂ, max 1 ‖φ x‖ := by
    rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun f => max 1 ‖f x‖)
      (fun φ => max 1 ‖φ x‖) fun _ => by simp [RingHom.equivRatAlgHom_apply]]
    rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => max 1 ‖φ x‖)]
    have h (w : InfinitePlace K) (φ) (hφ : φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset _)) :
        max 1 ‖φ x‖ = max 1 (w x) := by rw [← (Finset.mem_filter.mp hφ).2, InfinitePlace.apply]
    simp_rw [Finset.prod_congr rfl (h _), Finset.prod_const, InfinitePlace.card_filter_mk_eq]
  rw [emb,mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  rw [((minpoly.monic pb.isIntegral_gen).map _).leadingCoeff, norm_one, one_mul]
  rw [Fintype.prod_equiv pb.liftEquiv' (fun σ : K →ₐ[ℚ] ℂ => max 1 ‖σ x‖)
      (fun y => max 1 ‖(y:ℂ)‖) (fun _ => rfl)]
  rw [Finset.prod_mem_multiset, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr]
  · exact nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable ℚ pb.gen))
  · intro _; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scalar_affine_height {K : Type*} [Field K] [NumberField K] (x : K) :
    mulAffHeight (fun _ : Unit => x) =
      (∏ w : InfinitePlace K, (max 1 (w x)) ^ w.mult) * finiteHeight x := by
  classical
  have hi (v : AbsoluteValue K ℝ) :
      (⨆ i, v (affineLift (fun _ : Unit => x) i)) = max 1 (v x) := by
    apply le_antisymm
    · apply ciSup_le
      intro i
      cases i <;> simp [affineLift]
    · exact max_le (one_le_iSup_affineLift v _) (apply_le_iSup_affineLift v (fun _ : Unit => x) ())
  rw [mulAffHeight, NumberField.mulHeight_eq (affineLift_ne_zero _)]
  change _ = _ * (∏ᶠ v : FinitePlace K, max 1 (v x))
  congr 1
  · apply Finset.prod_congr rfl
    intro w _
    rw [show (⨆ i, w (affineLift (fun _ : Unit => x) i)) = max 1 (w x) from hi w.val]
  · apply finprod_congr
    intro v
    exact hi v.val



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root_height_comparison : RootHeightComparison := by
  intro Q z hQ hd root
  have comp (F : Type) [Field F] [Algebra ℚ F] :
      (algebraMap ℚ F).comp (Int.castRingHom ℚ) = Int.castRingHom F := Subsingleton.elim _ _
  let R := Q.map (Int.castRingHom ℚ)
  have hir : Irreducible R := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (hQ.isPrimitive hd.ne')).mp hQ
  have rz : aeval z R = 0 := by
    change Q.eval₂ _ z = 0 at root
    rw [aeval_def, show R = Q.map (Int.castRingHom ℚ) from rfl, eval₂_map, comp ℂ]
    exact root
  have hz : IsIntegral ℚ z := (isAlgebraic_iff_isIntegral.mp ⟨R,hir.ne_zero,rz⟩)
  let F := ℚ⟮z⟯
  let pb : PowerBasis ℚ F := IntermediateField.adjoin.powerBasis hz
  let : FiniteDimensional ℚ F := pb.finite
  let : NumberField F := NumberField.of_module_finite ℚ F
  have vz : (pb.gen:ℂ) = z := rfl
  have ru : R.aeval pb.gen = 0 := by
    apply (algebraMap F ℂ).injective
    simpa [← aeval_algebraMap_apply, vz] using rz
  have fac := minpoly.Irreducible.eq_minpoly hir ru
  have dr : R.natDegree = Q.natDegree := Q.natDegree_map_eq_of_injective (Int.cast_injective (α
      := ℚ))
  have dc : pb.dim = Q.natDegree := by
    rw [← dr]
    conv_rhs => rw [fac,natDegree_C_mul (leadingCoeff_ne_zero.mpr hir.ne_zero)]
    exact pb.natDegree_minpoly.symm
  refine ⟨F,inferInstance,pb.gen,vz,(pb.finrank.trans dc).le,?_⟩
  rw [← dc,← pb.finrank,← relAffLogHeight_eq_finrank_mul_abs,relAffLogHeight_eq_log_mulAffHeight]
  apply Real.log_le_log (mulAffHeight_pos _)
  have qr : Q.eval₂ (Int.castRingHom F) pb.gen = 0 := by
    rw [aeval_def, show R = Q.map (Int.castRingHom ℚ) from rfl, eval₂_map, comp F] at ru
    exact ru
  have up := finiteHeight_le_leadingCoeff_of_powerBasis pb Q hQ.ne_zero dc qr
  rw [scalar_affine_height, arch_factor pb]
  have cfac := congrArg (Polynomial.map (algebraMap ℚ ℂ)) fac
  have cf : Q.map (Int.castRingHom ℂ) = C (Q.leadingCoeff:ℂ) * (minpoly ℚ pb.gen).map
      (algebraMap ℚ ℂ) := by
    change (Q.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) =
      (C (Q.map (Int.castRingHom ℚ)).leadingCoeff * minpoly ℚ pb.gen).map (algebraMap ℚ ℂ) at cfac
    rw [Polynomial.map_map, comp ℂ, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.leadingCoeff_map_of_injective (Int.cast_injective (α := ℚ))] at cfac
    simpa only [Int.coe_castRingHom,map_intCast] using cfac
  rw [cf,mahlerMeasure_mul,mahlerMeasure_const,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (mahlerMeasure_nonneg _)
  simpa [Complex.norm_intCast,Int.natCast_natAbs] using up

end GammaMeasure

end
end

-- 来源单元：GammaDiskShape
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
namespace GammaMeasure

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure DiskCell where
  lowerDegree : ℕ
  upperDegree : ℕ
  rows : ℕ
  width : ℕ
  verticalDegree : ℕ
  rankTenths : ℕ
  outerTenths : ℕ
  jetScale : ℕ
  slope : ℕ
  nodes : ℕ
  sumEnergy : ℕ
  sumOrdinate : ℕ
  deriving DecidableEq, Repr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def DiskCell.degreeTriple (c : DiskCell) : ℕ × ℕ × ℕ :=
  (c.lowerDegree, c.upperDegree, c.slope)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def DiskCell.valid (c : DiskCell) : Bool :=
  c.lowerDegree > 0 && c.lowerDegree ≤ c.upperDegree && c.rows % 2 == 1 &&
    c.width % 2 == 1 && 3 ≤ c.rows && c.rows ≤ c.width && c.width ≤ 200000000 &&
    c.rows ≤ c.verticalDegree && 10 < c.rankTenths && 10 < c.outerTenths &&
    0 < c.jetScale && 0 < c.slope && 1 < c.nodes && 0 < c.sumEnergy


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def DiskRowSeparation (row : ℕ × ℕ × ℕ) (square : Bool) (x y : ℝ) : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (α : Fin 2 → F) (H : ℝ),
    Module.finrank ℚ F ≤ row.2.1 → 1000000 ≤ H → absAffLogHeight α ≤ H →
    Real.exp (-(row.2.2:ℝ)*H) ≤ max ‖((α 0:F):ℂ)-chartPair square (x:ℂ) (y:ℂ) 0‖
      ‖((α 1:F):ℂ)-chartPair square (x:ℂ) (y:ℂ) 1‖

end GammaMeasure

end
end

-- 来源单元：GammaCellSeparation
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Real Finset NumberField LSG.Weierstrass
namespace DiskCell

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def I (c : DiskCell) (hex : Bool) := diskColumns hex c.rows c.width
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def node (hex : Bool) := columnNode hex (chartOmega hex)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def radius (c : DiskCell) (hex : Bool) := chartOmega hex*c.width/2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def inner (c : DiskCell) (hex : Bool) := c.radius hex+chartOmega hex
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def outer (c : DiskCell) (hex : Bool) := c.inner hex*c.outerTenths/10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rankRatio (c : DiskCell) : ℝ := (c.rankTenths:ℝ)/10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x (c : DiskCell) : ℝ := c.jetScale*1000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def A (c : DiskCell) := c.rankRatio*c.rows/(c.verticalDegree+1)+1/c.x
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def V (c : DiskCell) := (4*c.A*c.verticalDegree+3*c.verticalDegree/c.x)/c.rows+1/c.x
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Q (c : DiskCell) := 1/(c.rankRatio-1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def logPrefix (c : DiskCell) (hex : Bool) :=
  let n := (c.I hex).card-1
  (n:ℝ)*log (chartOmega hex)+certificateNeighborSum .logarithm hex n
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gain (c : DiskCell) (hex : Bool) := diskGain (c.I hex) (node hex) (c.radius hex) (c.inner
    hex) (c.outer hex)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dimRate (c : DiskCell) := log ((c.A*c.x+1)*(c.verticalDegree+1))/c.x
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def height (c : DiskCell) (hex : Bool) (z : ℝ) :=
  heightRate hex c.rows c.verticalDegree c.jetScale c.A c.x z
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def initial (c : DiskCell) (hex : Bool) := initialRate hex c.rows c.verticalDegree c.A c.x
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cost (c : DiskCell) (hex : Bool) :=
  c.upperDegree*(c.height hex c.V+c.Q*c.height hex 1)+c.Q*c.initial hex+
    (1+c.Q)*(c.upperDegree+1)*c.dimRate/2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def logSigma (hex : Bool) (R : ℝ) := log 8+π*(R+1)^2/(2*latticeSpacing hex*(chartOmega hex)^2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def growth (c : DiskCell) (hex : Bool) :=
  outerRate c.verticalDegree c.A c.x (c.outer hex) (logSigma hex (c.outer hex))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def common (c : DiskCell) (hex : Bool) :=
  commonErrorRate hex c.rows c.verticalDegree c.A c.x (logSigma hex (c.inner hex))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hermite (c : DiskCell) (hex : Bool) :=
  let I := c.I hex
  let n := I.card-1
  let X := diskCardX I (node hex) (c.radius hex) (c.logPrefix hex)
  max (X (c.inner hex)) (X (c.outer hex)-c.gain hex) +
    certificateNeighborSum .reciprocal hex n/2 + certificateNeighborSum .reciprocalSquare hex n/4 +
    log (2*(I.card:ℝ)*c.x^2)/c.x



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure Margins (c : DiskCell) (hex : Bool) : Prop where
  count : 2 ≤ (c.I hex).card
  smallDimension : 1 ≤ log ((c.A*c.x+1)*(c.verticalDegree+1))
  smallHermite : 2 ≤ log (2*((c.I hex).card:ℝ)*c.x^2)
  contraction : c.cost hex+c.growth hex+log 3/c.x < c.gain hex
  separation : c.cost hex+(max (c.hermite hex+log 64) (c.V*log 64)+c.common hex)+log 3/c.x <
    c.slope/(c.jetScale+1/1000000:ℝ)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem logSigma_nonneg (hex : Bool) (R : ℝ) : 0≤logSigma hex R := by
  unfold logSigma
  have h := spacing_pos hex
  positivity


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem size_bounds_of_valid (c : DiskCell) (valid : c.valid = true) :
    8 < (c.A * c.x + 1) * (c.verticalDegree + 1) ∧ 10 < c.x := by
  have hs : 0 < c.jetScale ∧ 0 < c.rankTenths ∧ 0 < c.rows ∧ 3 ≤ c.verticalDegree := by
    simp [DiskCell.valid] at valid
    omega
  obtain ⟨hs, hr, hm, hb⟩ := hs
  have scale : (1 : ℝ) ≤ c.jetScale := by exact_mod_cast hs
  have order : 10 < c.x := by unfold x; linarith
  have hx : c.x ≠ 0 := by linarith
  have hb' : (3 : ℝ) ≤ c.verticalDegree := by exact_mod_cast hb
  have denom : (c.verticalDegree : ℝ) + 1 ≠ 0 := by positivity
  have pos : 0 < c.rankRatio * c.rows * c.x := by
    unfold rankRatio
    exact mul_pos (mul_pos (div_pos (Nat.cast_pos.mpr hr) (by norm_num))
      (Nat.cast_pos.mpr hm)) (by linarith)
  have identity : (c.A * c.x + 1) * (c.verticalDegree + 1) =
      c.rankRatio * c.rows * c.x + 2 * (c.verticalDegree + 1) := by
    unfold A
    field_simp
    ring
  exact ⟨identity ▸ (by linarith), order⟩

end DiskCell

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart_separation_at_height (c : DiskCell) (hex sign : Bool) (ok : c.valid = true)
    (margins : c.Margins hex) {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) (params : Fin 2 → K) (nonzero : params 0 ≠ 0) (H Δ : ℝ)
    (Hmin : 1000000 ≤ H) (height : absAffLogHeight params ≤ H)
    (degree : (Module.finrank ℚ K : ℝ) ≤ c.upperDegree)
    (rs : ∀ n : ℕ, log ((Icc 1 n).lcm id : ℕ) ≤ (1.03883:ℝ)*n)
    (period : 2≤chartOmega hex)
    (sgn : hex=true → CM.equianharmonic.derivWeierstrassP CM.hexNode =
      (if sign then (1:ℂ) else -1)*Complex.I)
    (near : ∀ k, ‖φ (params k)‖ ≤ 4) (beta : ‖chartBeta hex‖≤4) (theta : ‖chartTheta hex‖≤2)
    (dx : ‖chartBeta hex-φ (params 0)‖≤Δ) (dy : ‖chartTheta hex-φ (params 1)‖≤Δ)
    (sigmaBound : ∀ (R : ℝ), 0≤R → ∀ z : ℂ, ‖z‖≤R+1 →
      ‖sigma (chartPeriods hex) z‖ ≤ exp (DiskCell.logSigma hex R)) :
    exp (-(c.slope:ℝ)*H)<Δ := by
  obtain ⟨loD,hiD,odd,oddW,size,width,widthMax,vb,rankScale,outerScale,tau,slope,nn,_⟩ :
    0<c.lowerDegree ∧ c.lowerDegree≤c.upperDegree ∧ c.rows % 2=1 ∧ c.width % 2=1 ∧
    3≤c.rows ∧ c.rows≤c.width ∧ c.width≤200000000 ∧ c.rows≤c.verticalDegree ∧
    10<c.rankTenths ∧ 10<c.outerTenths ∧ 0<c.jetScale ∧ 0<c.slope ∧ 1<c.nodes ∧ 0<c.sumEnergy := by
      simpa [DiskCell.valid,and_assoc] using ok
  let M := c.rows
  let b := c.verticalDegree
  let t := initialOrder c.jetScale H
  let a := horizontalDegree c.rankRatio M b t
  let T := finalOrder M a b
  have τpos : 0<(c.jetScale:ℝ) := by exact_mod_cast tau
  have hrank : 1<c.rankRatio := by
    unfold DiskCell.rankRatio
    exact (lt_div_iff₀ (by norm_num)).mpr (by exact_mod_cast rankScale)
  have mpos : 0<M := by dsimp [M]; omega
  have bpos : 1≤b := by dsimp [b]; omega
  have xp : 0<c.x := by unfold DiskCell.x; positivity
  have aPos : 0≤c.A := by have := hrank.le; unfold DiskCell.A; positivity
  have vPos : 0≤c.V := by unfold DiskCell.V; positivity
  have qPos : 0≤c.Q := by apply one_div_nonneg.mpr; linarith
  obtain ⟨low,tall,hA,hV,hQ⟩ := row_rounding H 1000000 c.jetScale c.rankRatio M b
    (by norm_num) Hmin τpos hrank mpos vb
  change c.x ≤ (t:ℝ) at low
  change (t:ℝ) ≤ _ at tall
  change (a:ℝ) ≤ c.A*t at hA
  change (T:ℝ) ≤ c.V*t at hV
  have tpos : 0<t := Nat.cast_pos.mp (xp.trans_le low)
  obtain ⟨_,cap,orders⟩ := row_capacity c.rankRatio M b t hrank mpos vb tpos
  let _ : NeZero M := ⟨mpos.ne'⟩
  let _ : NeZero T := ⟨(tpos.trans orders).ne'⟩
  have rowRank := row_rank_cutoff mpos a b
  have dpos := (norm_nonneg _).trans dx
  have hH : (c.jetScale:ℝ)*H ≤ t := Nat.le_ceil _
  have Rpos : 0 ≤ c.radius hex := by dsimp [DiskCell.radius]; positivity
  have innerpos : 0<c.inner hex := by unfold DiskCell.inner; linarith
  have radii : c.inner hex < c.outer hex := by
    apply (lt_div_iff₀ (by norm_num : (0:ℝ)<10)).mpr
    exact mul_lt_mul_of_pos_left (by exact_mod_cast outerScale) innerpos
  let e₀ := log 64+c.common hex
  let e₁ := c.V*log 64+c.common hex
  let G := diskG0 (c.I hex) (DiskCell.node hex) (c.radius hex) (c.inner hex) (c.outer hex)
    (c.logPrefix hex) (certificateNeighborSum .reciprocal hex ((c.I hex).card-1))
      (certificateNeighborSum .reciprocalSquare hex ((c.I hex).card-1)) t
  have hheight (z : ℝ) (hz : 0≤z) : 0≤c.height hex z := by
    have lb := log_nonneg (by exact_mod_cast bpos : (1:ℝ)≤b)
    have lx := log_nonneg (xFactor_one hex)
    have l4 := log_nonneg (by norm_num : (1:ℝ)≤4)
    have lc := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) M] : 1≤3*((M:ℝ)+4))
    change 0 ≤ z*(log 4+1.03883*(1+log b))+c.A*log (xFactor hex)+b/c.jetScale+b*log
        (3*((M:ℝ)+4))/c.x
    positivity
  have hi : 0≤c.initial hex := by
    have lx := log_nonneg (xFactor_one hex)
    have lc := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) M] : 1≤4*((M:ℝ)+4))
    change 0≤log 4+c.A*log (xFactor hex)+b*log (4*((M:ℝ)+4))/c.x
    positivity
  have h₀ := hheight 1 zero_le_one
  have tnon : 0≤(t:ℝ) := by positivity
  have det := chart_disk_determinant φ hex sign params nonzero odd size width vb rowRank cap
      orders.le
    H c.upperDegree (t*c.height hex 1) (t*c.height hex c.V) (t*c.initial hex)
    (c.inner hex) (c.outer hex) (exp (DiskCell.logSigma hex (c.inner hex)))
    (exp (DiskCell.logSigma hex (c.outer hex))) Δ (exp (t*e₀)) (exp (t*e₁)) (exp (t*c.growth hex))
    height degree (mul_nonneg tnon h₀) (mul_nonneg tnon hi) (exp_pos _).le (exp_pos _).le
        (exp_pos _) rs period margins.count
    (by unfold DiskCell.inner DiskCell.radius; linarith) radii sgn near beta theta dx dy
    (exp_pos _).le (exp_pos _).le
    (fun z hz => sigmaBound _ innerpos.le z (by linarith)) (sigmaBound _ (innerpos.trans radii).le)
    (fun k hk => normalized_entry_height hex xp low τpos hH bpos (by simpa using
        (Nat.cast_le.mpr hk.le : (k:ℝ)≤t)) hA)
    (fun k hk => normalized_entry_height hex xp low τpos hH bpos (by
      simpa [mul_comm] using (Nat.cast_le.mpr hk.le).trans hV) hA)
    (fun k hk => normalized_entry_norm hex xp low (by exact_mod_cast hk.le) hA)
    (fun k hk => by
      split
      · rename_i h
        simpa only [e₀,DiskCell.common,one_mul] using normalized_entry_error hex xp low hA
            (DiskCell.logSigma_nonneg ..)
          bpos (z:=1) (by simpa using (Nat.cast_le.mpr h.le : (k:ℝ)≤t))
      · exact normalized_entry_error hex xp low hA (DiskCell.logSigma_nonneg ..)
          bpos (by simpa [mul_comm] using (Nat.cast_le.mpr hk.le).trans hV))
    (normalized_outer_bound xp low hA (innerpos.trans radii).le (DiskCell.logSigma_nonneg ..))
  let L := (a+1)*(b+1)
  let q := ((M*t:ℕ):ℝ)/((L:ℝ)-(M*t:ℕ))
  have qnon : 0≤q := by apply div_nonneg (by positivity); exact sub_nonneg.mpr (Nat.cast_le.mpr
      cap.le)
  have dim : log (L:ℝ) ≤ t*c.dimRate := by
    have v := row_log_dimension xp low aPos (Nat.cast_nonneg a) (by positivity : 0<(b:ℝ)+1) hA
        margins.smallDimension
    have up := (div_le_iff₀ (xp.trans_le low)).mp v
    simpa [DiskCell.dimRate,L,mul_comm] using up
  have dp : 0≤c.dimRate := div_nonneg (by linarith [margins.smallDimension]) xp.le
  have cost := row_determinant_cost tnon (Nat.cast_nonneg c.upperDegree) qnon hQ h₀ hi dp
    (le_refl (t*c.height hex c.V)) (le_refl (t*c.height hex 1)) (le_refl (t*c.initial hex)) dim
  have gn := Finset.card_pos.mp (Nat.zero_lt_of_lt margins.count)
  have g := uniform_diskG0 (c.I hex) (DiskCell.node hex) (c.radius hex) (c.inner hex) (c.outer hex)
    (c.logPrefix hex) (certificateNeighborSum .reciprocal hex ((c.I hex).card-1))
    (certificateNeighborSum .reciprocalSquare hex ((c.I hex).card-1)) c.x t gn xp low tpos
        margins.smallHermite
  change log G ≤ t*c.hermite hex at g
  have GG : 0<G := by unfold G diskG0; positivity
  have early : G*exp (t*e₀) ≤ exp (t*(c.hermite hex+e₀)) := by
    rw [← log_le_iff_le_exp (by positivity),log_mul GG.ne' (exp_pos _).ne',log_exp]; linarith
  apply separation_from_disk_margins xp low (by positivity) tall (Nat.cast_nonneg c.slope) dpos det
    cost le_rfl early le_rfl margins.contraction
  change c.cost hex + max (c.hermite hex+e₀) e₁ + log 3/c.x < _
  dsimp only [e₀,e₁]
  rw [← add_assoc, max_add_add_right]
  exact margins.separation
end GammaMeasure

end
end

-- 来源单元：GammaThetaGrowth
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Complex Filter Finset
open scoped Topology

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lattice_gaussian (a u : ℝ) (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a*((n:ℝ)+u)^2)) ∧
    ∑' n : ℤ, Real.exp (-a*((n:ℝ)+u)^2) ≤ 2/(1-Real.exp (-a)) := by
  let e := Equiv.addRight (-⌊u⌋)
  let f (n : ℤ) := Real.exp (-a*((n:ℝ)+u)^2)
  let g (n : ℤ) := f (e n)
  have low := Int.floor_le u
  have high := Int.lt_floor_add_one u
  have q₀ := (Real.exp_pos (-a)).le
  have q₁ : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have major := summable_geometric_of_lt_one q₀ q₁
  have bound (n : ℕ) : g n ≤ Real.exp (-a)^n ∧ g (-(n+1 : ℤ)) ≤ Real.exp (-a)^n := by
    change Real.exp (-a*((((n:ℤ)+ -⌊u⌋:ℤ):ℝ)+u)^2) ≤ _ ∧
      Real.exp (-a*((((-(n+1:ℤ))+ -⌊u⌋:ℤ):ℝ)+u)^2) ≤ _
    simp only [Int.cast_add,Int.cast_neg,Int.cast_natCast,
      Int.cast_one,← Real.exp_nat_mul,Real.exp_le_exp]
    have hsq : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (show n ≤ n^2 by nlinarith [Nat.le_mul_self n])
    constructor <;> apply mul_le_mul_of_nonpos_left _ (by linarith : -a≤0) |>.trans_eq (mul_comm
        _ _)
    · nlinarith [sq_nonneg (u-⌊u⌋),mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr low)]
    · nlinarith [sq_nonneg ((⌊u⌋:ℝ)+1-u),mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr
        high.le)]
  have plus : Summable (fun n : ℕ => g n) := major.of_nonneg_of_le (fun n =>
    (Real.exp_pos _).le) (fun n => (bound n).1)
  have minus : Summable (fun n : ℕ => g (-(n+1:ℤ))) := major.of_nonneg_of_le (fun n =>
    (Real.exp_pos _).le) (fun n => (bound n).2)
  have gs := Summable.of_nat_of_neg_add_one plus minus
  refine ⟨(e.summable_iff).mp gs,?_⟩
  change ∑' n, f n ≤ _
  rw [← e.tsum_eq f]
  change ∑' n, g n ≤ _
  rw [tsum_of_nat_of_neg_add_one plus minus]
  have p := plus.tsum_le_tsum (fun n => (bound n).1) major
  have m := minus.tsum_le_tsum (fun n => (bound n).2) major
  rw [tsum_geometric_of_lt_one q₀ q₁] at p m
  linarith [show (2:ℝ)/(1-Real.exp (-a)) = 2*(1-Real.exp (-a))⁻¹ by ring]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def jacobiTerm (τ w : ℂ) (n : ℤ) : ℂ :=
  I * (-1:ℂ)^n * Complex.exp (I*(Real.pi:ℂ)*τ*((n:ℂ)+1/2)^2 + 2*I*((n:ℂ)+1/2)*w)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jacobiTerm_norm (τ w : ℂ) (n : ℤ) :
    ‖jacobiTerm τ w n‖ =
      Real.exp (-Real.pi*τ.im*((n:ℝ)+1/2)^2-2*((n:ℝ)+1/2)*w.im) := by
  simp only [jacobiTerm,norm_mul,norm_I,norm_zpow,norm_neg,norm_one,one_zpow,one_mul,
    Complex.norm_exp,Complex.add_re]
  congr 1
  simp [Complex.mul_re,Complex.mul_im,pow_two]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem theta_series_bound (τ w : ℂ) (hτ : 0 < τ.im) :
    ‖∑' n : ℤ, jacobiTerm τ w n‖ ≤
      Real.exp (w.im^2/(Real.pi*τ.im))*(2/(1-Real.exp (-Real.pi*τ.im))) := by
  let a := Real.pi*τ.im
  have ha : 0<a := mul_pos Real.pi_pos hτ
  have eqn (n : ℤ) : ‖jacobiTerm τ w n‖ =
      Real.exp (w.im^2/a)*Real.exp (-a*((n:ℝ)+(1/2+w.im/a))^2) := by
    rw [jacobiTerm_norm,← Real.exp_add]; congr 1; dsimp only [a]; field_simp
        [Real.pi_ne_zero,hτ.ne']; ring
  obtain ⟨hs,hb⟩ := lattice_gaussian a (1/2+w.im/a) ha
  have hnorm : Summable (fun n => ‖jacobiTerm τ w n‖) := by
    simpa only [eqn] using hs.mul_left (Real.exp (w.im^2/a))
  apply (norm_tsum_le_tsum_norm hnorm).trans
  simp_rw [eqn]
  rw [tsum_mul_left]
  simpa only [a,neg_mul] using mul_le_mul_of_nonneg_left hb (Real.exp_pos (w.im^2/a)).le



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem theta_partial_product (w : ℂ) (r : ℝ) (hr : ‖w‖ = r) (hr₁ : r < 1) (n : ℕ) :
    1-3*r/(1-r) ≤ ∏ k ∈ range n, ‖1-w^(k+1)‖^3 := by
  have h₀ : 0 ≤ r := hr ▸ norm_nonneg _
  let P (k : ℕ) := ∏ j ∈ range k, ‖1-w^(j+1)‖^3
  have g (k : ℕ) : 1-3*r*(1-r^k)/(1-r) ≤ P k := by
    induction k with
    | zero => simp [P]
    | succ k ih =>
      have hq := pow_nonneg h₀ (k+1)
      have hq' : r^(k+1) ≤ 1 := pow_le_one₀ h₀ hr₁.le
      have tri : 1-r^(k+1) ≤ ‖1-w^(k+1)‖ := by
        have h := norm_sub_norm_le (1:ℂ) (w^(k+1))
        simpa [norm_pow,hr] using h
      have cube := pow_le_pow_left₀ (sub_nonneg.mpr hq') tri 3
      have fac : 1-3*r^(k+1) ≤ (1-r^(k+1))^3 := by
        nlinarith [mul_nonneg (sq_nonneg (r^(k+1))) (show 0 ≤ 3-r^(k+1) by linarith)]
      have rk : 0 ≤ 3*r*(1-r^k)/(1-r) := div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr
          (pow_le_one₀ (n:=k) h₀ hr₁.le))) (by linarith)
      have id : 3*r*(1-r^(k+1))/(1-r) = 3*r*(1-r^k)/(1-r)+3*r^(k+1) := by
        rw [pow_succ]; field_simp [sub_ne_zero.mpr hr₁.ne']; ring
      rw [id,show P (k+1)=P k*‖1-w^(k+1)‖^3 by simp [P,prod_range_succ]]
      by_cases small : 0 ≤ 1-3*r*(1-r^k)/(1-r)
      · have hmul := (mul_le_mul_of_nonneg_left (fac.trans cube) small).trans
          (mul_le_mul_of_nonneg_right ih (pow_nonneg (norm_nonneg _) 3))
        nlinarith [mul_nonneg rk hq]
      · exact (by linarith : 1-(3*r*(1-r^k)/(1-r)+3*r^(k+1)) ≤ 0).trans (by dsimp [P]; positivity)
  apply le_trans _ (g n)
  have d := div_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ)≤3 by
    norm_num) h₀) (pow_nonneg h₀ n)) (sub_nonneg.mpr hr₁.le)
  linarith only [show 3*r*(1-r^n)/(1-r)=3*r/(1-r)-3*r*r^n/(1-r) by ring,d]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sigma_growth_from_theta (L : PeriodPair) (ω : ℝ) (τ den : ℂ)
    (hω : 0 < ω) (hτ : 0 < τ.im)
    (theta : ∀ z : ℂ, LSG.Weierstrass.sigma L z =
      (ω/(Real.pi:ℂ))*Complex.exp (((Real.pi/(2*τ.im*ω^2):ℝ):ℂ)*z^2)*
        (∑' n : ℤ, jacobiTerm τ ((Real.pi:ℂ)*z/ω) n)/den)
    (product : Tendsto
      (fun N : ℕ => (2*Real.exp (-Real.pi*τ.im/4))*
        ∏ k ∈ range N, ‖1-(Complex.exp (2*I*(Real.pi:ℂ)*τ))^(k+1)‖^3) atTop (𝓝 ‖den‖))
    (numer : 2/(1-Real.exp (-Real.pi*τ.im)) < 3)
    (denom : 1/2 < (2*Real.exp (-Real.pi*τ.im/4))*
        (1-3*Real.exp (-2*Real.pi*τ.im)/(1-Real.exp (-2*Real.pi*τ.im))))
    (period : 6*ω/Real.pi < 8) (z : ℂ) :
    ‖LSG.Weierstrass.sigma L z‖ ≤ 8*Real.exp (Real.pi/(2*τ.im*ω^2)*‖z‖^2) := by
  let B := Real.pi/(2*τ.im*ω^2)
  let w := (Real.pi:ℂ)*z/ω
  have nome : ‖Complex.exp (2*I*(Real.pi:ℂ)*τ)‖=Real.exp (-2*Real.pi*τ.im) := by
    rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re,Complex.mul_im]
  have ds : 1/2 < ‖den‖ := by
    apply denom.trans_le (ge_of_tendsto' product _)
    intro n
    apply mul_le_mul_of_nonneg_left (theta_partial_product _ _ nome _ n) (by positivity)
    exact Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos Real.pi_pos hτ])
  have wi : w.im= Real.pi*z.im/ω := by
    simp only [div_eq_mul_inv, mul_im, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        inv_im, neg_zero, normSq_ofReal, mul_inv_rev, mul_zero, add_zero, inv_re,
        zero_add, mul_eq_mul_left_iff, mul_eq_zero, Real.pi_ne_zero, false_or, w]
    left
    field_simp [hω.ne']
  have ex : ((B:ℂ)*z^2).re + w.im^2/(Real.pi*τ.im) = B*‖z‖^2 := by
    rw [wi,Complex.sq_norm,Complex.normSq_apply]
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    dsimp only [B]
    field_simp [Real.pi_ne_zero,hτ.ne',hω.ne']; ring
  have outer := theta_series_bound τ w hτ
  have up := outer.trans (mul_le_mul_of_nonneg_left numer.le (Real.exp_pos _).le)
  rw [theta,norm_div,norm_mul,norm_mul,Complex.norm_exp]
  change ‖(ω:ℂ)/(Real.pi:ℂ)‖ * Real.exp ((B:ℂ)*z^2).re * ‖∑' n, jacobiTerm τ w n‖ / ‖den‖ ≤ _
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hω,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  apply (div_le_iff₀ (by linarith : 0<‖den‖)).mpr
  have non := mul_nonneg (div_nonneg hω.le Real.pi_pos.le) (Real.exp_pos ((B:ℂ)*z^2).re).le
  have h := mul_le_mul_of_nonneg_left up non
  calc
    _ ≤ _ := h
    _ = (3*ω/Real.pi)*Real.exp (B*‖z‖^2) := by rw [← ex,Real.exp_add]; ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (show 3*ω/Real.pi ≤ 8*‖den‖ by
        linarith only [ds, period, show 6 * ω / Real.pi =
            2 * (3 * ω / Real.pi) by ring]) (Real.exp_pos (B * ‖z‖ ^ 2)).le
      linarith only [h,show (8:ℝ)*‖den‖*Real.exp (B*‖z‖^2)=8*Real.exp (B*‖z‖^2)*‖den‖ by ring]

end GammaMeasure

end
end

-- 来源单元：GammaSigmaOrbit
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
open Complex LSG.Weierstrass Filter
open scoped Topology

namespace GammaSigmaOrbit

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pair (u : ℂ) :
    weierstrassFactor u * weierstrassFactor (-u) = (1-u^2)*Complex.exp (u^2) := by
  unfold weierstrassFactor
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 1
  · ring
  · congr 1
    ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_orbit (u : ℂ) :
    (weierstrassFactor u * weierstrassFactor (-u)) *
      (weierstrassFactor (I*u) * weierstrassFactor (-(I*u))) = 1-u^4 := by
  rw [pair, pair, mul_pow, Complex.I_sq, neg_one_mul, mul_mul_mul_comm, ← Complex.exp_add,
    /- 字段或引理 -/ add_neg_cancel, Complex.exp_zero, mul_one]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_orbit (r u : ℂ) (hr : r ^ 2 + r + 1 = 0) :
    (weierstrassFactor u * weierstrassFactor (-u)) *
      (weierstrassFactor (r*u) * weierstrassFactor (-(r*u))) *
      (weierstrassFactor (r^2*u) * weierstrassFactor (-(r^2*u))) = 1-u^6 := by
  have cube : r^3=1 := by linear_combination (r-1)*hr
  have four : r^4=r := by linear_combination r*cube
  have six : r^6=1 := by linear_combination (r^3+1)*cube
  rw [pair, pair, pair]
  have rearr (a b c d e f : ℂ) : a*b*(c*d)*(e*f) = a*c*e*(b*d*f) := by ring
  rw [rearr, ← Complex.exp_add, ← Complex.exp_add]
  have hz : u^2+(r*u)^2+(r^2*u)^2=0 := by
    linear_combination u^2*(hr+four)
  rw [hz, Complex.exp_zero, mul_one]
  linear_combination (-u^2+u^4)*hr + (-u^2+u^4)*four + (u^4-u^6)*six

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_product_le {ι : Type*} (S : Finset ι) (u : ι → ℂ) (d : ℕ) :
    ‖∏ i ∈ S, (1-u i^d)‖ ≤ Real.exp (∑ i ∈ S, ‖u i‖^d) := by
  rw [norm_prod, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
  intro i _
  calc
    ‖1-u i^d‖ ≤ ‖(1:ℂ)‖+‖u i^d‖ := norm_sub_le ..
    _ = 1+‖u i‖^d := by simp
    _ ≤ Real.exp _ := by linarith [Real.add_one_le_exp (‖u i‖^d)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_scalar (r : ℝ) (hr : r ^ 2 ≤ 1 / 2) : 3 * r^4 ≤ Real.pi / 2 * r^2 := by
  nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr),
    mul_nonneg (sq_nonneg r) (sub_nonneg.mpr Real.pi_gt_three.le)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_scalar (r : ℝ) (hr : r ^ 2 ≤ 3 / 4) :
    (64/27)*(5/4)*r^6 ≤ Real.pi/Real.sqrt 3*r^2 := by
  have h₄ : r^4≤(3/4:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0≤3/4+r^2 by positivity)]
  have hs : Real.sqrt 3 ≤ 9/5 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hπ : (5/3:ℝ) ≤ Real.pi / Real.sqrt 3 := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [Real.pi_gt_three]
  nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr h₄),
    mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hπ)]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem radial_shell_budgets (N : ℕ) :
    (∑ i ∈ Finset.range (N+1), 1/((i:ℝ)+1)^3) + 1/(2*((N:ℝ)+1)^2) ≤ 3/2 ∧
    (∑ i ∈ Finset.range (N+1), 1/((i:ℝ)+1)^5) + 1/(4*((N:ℝ)+1)^4) ≤ 5/4 := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rcases ih with ⟨ih3, ih5⟩
    have step3 : 1/((n:ℝ)+2)^3 + 1/(2*((n:ℝ)+2)^2) ≤ 1/(2*((n:ℝ)+1)^2) := by
      field_simp
      ring_nf
      nlinarith [sq_nonneg (n:ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3,
        pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4, pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 5,
        pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 6, pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 7]
    have step5 : 1/((n:ℝ)+2)^5 + 1/(4*((n:ℝ)+2)^4) ≤ 1/(4*((n:ℝ)+1)^4) := by
      field_simp
      ring_nf
      nlinarith [sq_nonneg (n:ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3,
        pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4, pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 5,
        pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 6, pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 7]
    rw [Finset.sum_range_succ _ (n+1), Finset.sum_range_succ _ (n+1)]
    push_cast
    simp only [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
    constructor <;> linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_squared_length (m n : ℝ) :
    3*m^2 ≤ 4*(m^2-m*n+n^2) ∧ 3*n^2 ≤ 4*(m^2-m*n+n^2) ∧
      3*(m-n)^2 ≤ 4*(m^2-m*n+n^2) := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (m-2*n), sq_nonneg (2*m-n), sq_nonneg (m+n)]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def squareFace (N u : ℤ) : Fin 8 → ℤ × ℤ
  | 0 => (N, u)
  | 1 => (N-u, N)
  | 2 => (-u, N)
  | 3 => (-N, N-u)
  | 4 => (-N, -u)
  | 5 => (u-N, -N)
  | 6 => (u, -N)
  | 7 => (N, u-N)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_shell_cover (N m n : ℤ) (hN : 0 < N)
    (hm : -N ≤ m ∧ m ≤ N) (hn : -N ≤ n ∧ n ≤ N)
    (boundary : m = N ∨ n = N ∨ m = -N ∨ n = -N) :
    ∃ i : Fin 8, ∃ u : ℤ, 0 ≤ u ∧ u < N ∧ squareFace N u i = (m,n) := by
  have faces : (m = N ∧ 0 ≤ n ∧ n < N) ∨
      (n = N ∧ 0 < m ∧ m ≤ N) ∨
      (n = N ∧ -N < m ∧ m ≤ 0) ∨
      (m = -N ∧ 0 < n ∧ n ≤ N) ∨
      (m = -N ∧ -N < n ∧ n ≤ 0) ∨
      (n = -N ∧ -N ≤ m ∧ m < 0) ∨
      (n = -N ∧ 0 ≤ m ∧ m < N) ∨
      (m = N ∧ -N ≤ n ∧ n < 0) := by omega
  rcases faces with h | h | h | h | h | h | h | h
  · refine ⟨0, n, by omega, by omega, ?_⟩
    change (N, n) = (m,n)
    congr 1
    omega
  · refine ⟨1, N-m, by omega, by omega, ?_⟩
    change (N-(N-m), N) = (m,n)
    congr 1 <;> omega
  · refine ⟨2, -m, by omega, by omega, ?_⟩
    change (-(-m), N) = (m,n)
    congr 1 <;> omega
  · refine ⟨3, N-n, by omega, by omega, ?_⟩
    change (-N, N-(N-n)) = (m,n)
    congr 1 <;> omega
  · refine ⟨4, -n, by omega, by omega, ?_⟩
    change (-N, -(-n)) = (m,n)
    congr 1 <;> omega
  · refine ⟨5, m+N, by omega, by omega, ?_⟩
    change (m+N-N, -N) = (m,n)
    congr 1 <;> omega
  · refine ⟨6, m, by omega, by omega, ?_⟩
    change (m, -N) = (m,n)
    congr 1
    omega
  · refine ⟨7, n+N, by omega, by omega, ?_⟩
    change (N, n+N-N) = (m,n)
    congr 1 <;> omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hexFace (N u : ℤ) : Fin 6 → ℤ × ℤ
  | 0 => (N, u)
  | 1 => (N-u, N)
  | 2 => (-u, N-u)
  | 3 => (-N, -u)
  | 4 => (u-N, -N)
  | 5 => (u, u-N)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_shell_cover (N m n : ℤ) (hN : 0 < N)
    (hm : -N ≤ m ∧ m ≤ N) (hn : -N ≤ n ∧ n ≤ N)
    (hmn : -N ≤ m - n ∧ m - n ≤ N)
    (boundary : m = N ∨ n = N ∨ m = -N ∨ n = -N ∨ m - n = N ∨ m - n = -N) :
    ∃ i : Fin 6, ∃ u : ℤ, 0 ≤ u ∧ u < N ∧ hexFace N u i = (m,n) := by
  have faces : (m = N ∧ 0 ≤ n ∧ n < N) ∨
      (n = N ∧ 0 < m ∧ m ≤ N) ∨
      (m-n = -N ∧ -N < m ∧ m ≤ 0) ∨
      (m = -N ∧ -N < n ∧ n ≤ 0) ∨
      (n = -N ∧ -N ≤ m ∧ m < 0) ∨
      (m-n = N ∧ 0 ≤ m ∧ m < N) := by omega
  rcases faces with h | h | h | h | h | h
  · refine ⟨0, n, by omega, by omega, ?_⟩
    change (N, n) = (m,n)
    congr 1
    omega
  · refine ⟨1, N-m, by omega, by omega, ?_⟩
    change (N-(N-m), N) = (m,n)
    congr 1 <;> omega
  · refine ⟨2, -m, by omega, by omega, ?_⟩
    change (-(-m), N-(-m)) = (m,n)
    congr 1 <;> omega
  · refine ⟨3, -n, by omega, by omega, ?_⟩
    change (-N, -(-n)) = (m,n)
    congr 1 <;> omega
  · refine ⟨4, m+N, by omega, by omega, ?_⟩
    change (m+N-N, -N) = (m,n)
    congr 1 <;> omega
  · refine ⟨5, m, by omega, by omega, ?_⟩
    change (m, m-N) = (m,n)
    congr 1
    omega

end GammaSigmaOrbit

namespace GammaMeasure
open CM


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exists_centered_period (L : PeriodPair) (z : ℂ) :
    ∃ a b : ℝ, ∃ s ∈ L.lattice, |a| ≤ 1/2 ∧ |b| ≤ 1/2 ∧
      z = (a * L.ω₁ + b * L.ω₂) + s := by
  let x := L.basis.repr z 0
  let y := L.basis.repr z 1
  refine ⟨x - round x, y - round y, (round x : ℂ)*L.ω₁ + (round y : ℂ)*L.ω₂,
    PeriodPair.mem_lattice.mpr ⟨_, _, rfl⟩, abs_sub_round x, abs_sub_round y, ?_⟩
  have h := L.basis.sum_repr z
  rw [Fin.sum_univ_two, PeriodPair.basis_zero, PeriodPair.basis_one] at h
  change (x : ℂ)*L.ω₁ + (y : ℂ)*L.ω₂ = z at h
  push_cast
  linear_combination -h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sigmaGaussian (hex : Bool) : ℝ :=
  Real.pi / (2 * latticeSpacing hex * chartOmega hex ^ 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart_eta_conj (hex : Bool) {s : ℂ} (hs : s ∈ (chartPeriods hex).lattice) :
    eta (chartPeriods hex) s = (2 * sigmaGaussian hex : ℝ) * (starRingEnd ℂ) s := by
  cases hex
  · change eta lemniscatic s = _
    rw [cmLem.eta_eq_conj hs, eta_varpi, map_div₀]
    simp [sigmaGaussian, latticeSpacing, chartOmega, lemniscatic]
    field_simp [varpi_ne_zero']
  · change eta equianharmonic s = _
    rw [cmRho.eta_eq_conj hs, eta_omegaRho, map_div₀]
    simp [sigmaGaussian, latticeSpacing, chartOmega, equianharmonic, etaRho, r3]
    field_simp [omegaRho_ne_zero', Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ) < 3)]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart_sigma_translate (hex : Bool) (z : ℂ) {s : ℂ}
    (hs : s ∈ (chartPeriods hex).lattice) :
    ‖sigma (chartPeriods hex) (z+s)‖ * Real.exp (-sigmaGaussian hex * ‖z+s‖^2) =
    ‖sigma (chartPeriods hex) z‖ * Real.exp (-sigmaGaussian hex * ‖z‖^2) := by
  rw [sigma_add _ hs, norm_mul, norm_mul, Complex.norm_exp,
    show ‖sigmaSign (chartPeriods hex) s‖ = 1 by unfold sigmaSign; split <;> simp, one_mul,
    mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, chart_eta_conj hex hs]
  congr 2
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rotated_factor (L : PeriodPair) {c : ℂ} (hc : LSG.CM.IsLatUnit L c) (z : ℂ) :
    HasProd (fun l : L.lattice ↦ weierstrassFactor (c * (z / l))) (sigmaProd L z) := by
  have h := (hasProdLocallyUniformlyOn_sigmaProd L).hasProd (Set.mem_univ z)
  have g := (LSG.CM.latEquiv L hc).symm.hasProd_iff.mpr h
  convert g using 1
  funext l
  change weierstrassFactor _ = weierstrassFactor (z / (c⁻¹ * (l : ℂ)))
  congr 1
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem neg_factor {L : PeriodPair} {c : ℂ} {P : ℂ} {z : ℂ}
    (h : HasProd (fun l : L.lattice ↦ weierstrassFactor (c * (z / l))) P) :
    HasProd (fun l : L.lattice ↦ weierstrassFactor (-(c * (z / l)))) P := by
  simpa [Function.comp_def, div_neg] using (Equiv.neg L.lattice).hasProd_iff.mpr h


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_rotated_product (z : ℂ) :
    HasProd (fun l : lemniscatic.lattice ↦ 1 - (z / (l : ℂ)) ^ 4)
      (sigmaProd lemniscatic z ^ 4) := by
  have h := (hasProdLocallyUniformlyOn_sigmaProd lemniscatic).hasProd (Set.mem_univ z)
  have hn := (Equiv.neg lemniscatic.lattice).hasProd_iff.mpr h
  have hi := rotated_factor _ cmLem.unit z
  have hn' : HasProd (fun l : lemniscatic.lattice ↦ weierstrassFactor (-(z / l)))
      (sigmaProd lemniscatic z) := by simpa [Function.comp_def, div_neg] using hn
  rw [show sigmaProd lemniscatic z ^ 4 = (sigmaProd lemniscatic z ^ 2)^2 by ring]
  simpa only [GammaSigmaOrbit.square_orbit, ← pow_two] using
    (h.mul hn').mul (hi.mul (neg_factor hi))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_rotated_product (z : ℂ) :
    HasProd (fun l : equianharmonic.lattice ↦ 1 - (z / (l : ℂ)) ^ 6)
      (sigmaProd equianharmonic z ^ 6) := by
  have h := (hasProdLocallyUniformlyOn_sigmaProd equianharmonic).hasProd (Set.mem_univ z)
  have hn' : HasProd (fun l : equianharmonic.lattice ↦ weierstrassFactor (-(z / l)))
      (sigmaProd equianharmonic z) := by
    simpa [Function.comp_def, div_neg] using (Equiv.neg equianharmonic.lattice).hasProd_iff.mpr h
  have hr := rotated_factor _ cmRho.unit z
  have hr₂ : LSG.CM.IsLatUnit equianharmonic (rho^2) := by
    refine ⟨pow_ne_zero _ rho_ne_zero, ?_, ?_⟩
    · intro x hx
      simpa [sq, mul_assoc] using cmRho.unit.mul_mem _ (cmRho.unit.mul_mem _ hx)
    · intro x hx
      simpa [sq, mul_assoc] using cmRho.unit.inv_mul_mem _ (cmRho.unit.inv_mul_mem _ hx)
  have h₂ := rotated_factor _ hr₂ z
  have v := ((h.mul hn').mul (hr.mul (neg_factor hr))).mul (h₂.mul (neg_factor h₂))
  have cyc : rho^2+rho+1=0 := by rw [rho_sq]; ring
  convert v using 1
  · funext l
    exact (GammaSigmaOrbit.hex_orbit _ _ cyc).symm
  · ring
end GammaMeasure

namespace GammaMeasure
open CM Finset
open scoped BigOperators

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def latticePoint (L : PeriodPair) (mn : ℤ × ℤ) : L.lattice :=
  ⟨mn.1 * L.ω₁ + mn.2 * L.ω₂, PeriodPair.mem_lattice.mpr ⟨_, _, rfl⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coords {L : PeriodPair} (l : L.lattice) : ℤ × ℤ :=
  (L.latticeBasis.repr l 0, L.latticeBasis.repr l 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coords_spec {L : PeriodPair} (l : L.lattice) : latticePoint L (coords l) = l := by
  apply Subtype.ext
  have h := L.latticeBasis.sum_repr l
  rw [Fin.sum_univ_two] at h
  simpa [latticePoint, coords, zsmul_eq_mul] using congrArg (fun v : L.lattice ↦ (v : ℂ)) h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def radius (hex : Bool) (mn : ℤ × ℤ) : ℕ :=
  max (max mn.1.natAbs mn.2.natAbs) (if hex then (mn.1-mn.2).natAbs else 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem radius_zero {hex : Bool} {L : PeriodPair} {l : L.lattice}
    (h : radius hex (coords l) = 0) : (l : ℂ) = 0 := by
  obtain ⟨hm, hn⟩ : (coords l).1 = 0 ∧ (coords l).2 = 0 := by
    have z : max (coords l).1.natAbs (coords l).2.natAbs ≤ 0 :=
      (le_max_left _ _).trans (Nat.le_of_eq h)
    simpa using z
  rw [← coords_spec l]
  simp [latticePoint, hm, hn]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem face_cover (hex : Bool) (m n : ℤ) {N : ℕ}
    (eqN : radius hex (m, n) = N) (hN : 0 < N) :
    ∃ i : Fin (if hex then 6 else 8), ∃ u : ℕ, u < N ∧
      (if h : hex then GammaSigmaOrbit.hexFace N u (Fin.cast (by simp [h]) i)
        else GammaSigmaOrbit.squareFace N u (Fin.cast (by simp [h]) i)) = (m,n) := by
  have h := congrArg (fun j : ℕ ↦ (j : ℤ)) eqN
  cases hex
  · have eqMax : max |m| |n| = (N : ℤ) := by simpa [radius] using h
    obtain ⟨i,u,hu,hu',he⟩ := GammaSigmaOrbit.square_shell_cover N m n (by omega)
      (by rw [← eqMax]; grind [abs_le]) (by rw [← eqMax]; grind [abs_le])
      (by simp [abs, max_def] at eqMax; split_ifs at eqMax <;> omega)
    exact ⟨i,u.toNat,by omega,by simpa [Int.toNat_of_nonneg hu] using he⟩
  · have eqMax : max |m| (max |n| |m-n|) = (N : ℤ) := by simpa [radius] using h
    obtain ⟨i,u,hu,hu',he⟩ := GammaSigmaOrbit.hex_shell_cover N m n (by omega)
      (by rw [← eqMax]; grind [abs_le]) (by rw [← eqMax]; grind [abs_le])
      (by rw [← eqMax]; grind [abs_le])
      (by simp [abs, max_def] at eqMax; split_ifs at eqMax <;> omega)
    exact ⟨i,u.toNat,by omega,by simpa [Int.toNat_of_nonneg hu] using he⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem shell_card (hex : Bool) (L : PeriodPair) (S : Finset L.lattice)
    {N : ℕ} (hN : 0 < N) :
    (S.filter (fun l ↦ radius hex (coords l) = N)).card ≤ (if hex then 6 else 8) * N := by
  classical
  let face (v : Fin (if hex then 6 else 8) × Fin N) : L.lattice := latticePoint L
    (if h : hex then GammaSigmaOrbit.hexFace N v.2 (Fin.cast (by simp [h]) v.1)
      else GammaSigmaOrbit.squareFace N v.2 (Fin.cast (by simp [h]) v.1))
  have covers : Set.SurjOn face (Finset.univ : Finset (Fin (if hex then 6 else 8) × Fin N))
      (↑(S.filter (fun l ↦ radius hex (coords l) = N))) := by
    intro l hl
    have eqN := (Finset.mem_filter.mp hl).2
    obtain ⟨i,u,hu,he⟩ := face_cover hex (coords l).1 (coords l).2 eqN hN
    refine ⟨(i, ⟨u, hu⟩), Finset.mem_univ _, ?_⟩
    exact (congrArg (latticePoint L) he).trans (coords_spec l)
  simpa using Finset.card_le_card_of_surjOn face covers


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem shells_sum {L : PeriodPair} (hex : Bool) (S : Finset L.lattice)
    (f : L.lattice → ℝ) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hzero : ∀ l : L.lattice, (l : ℂ) = 0 → f l = 0)
    (hbound : ∀ l i, radius hex (coords l) = i+1 → f l ≤ w i) :
    ∑ l ∈ S, f l ≤ ∑ i ∈ range (S.sup fun l ↦ radius hex (coords l)),
      ((if hex then 6 else 8 : ℕ) * (i+1) : ℕ) * w i := by
  classical
  let rad (l : L.lattice) := radius hex (coords l)
  let K := S.sup rad
  have h := sum_fiberwise_of_maps_to (t := range (K+1)) (g := rad)
    (fun l hl ↦ mem_range.mpr (Nat.lt_succ_of_le (le_sup hl))) f
  rw [← h, sum_range_succ', show (∑ l ∈ S with rad l = 0, f l) = 0 from
    sum_eq_zero fun l hl ↦ hzero l (radius_zero (mem_filter.mp hl).2), add_zero]
  apply sum_le_sum
  intro i _
  calc
    _ ≤ ∑ _l ∈ S.filter (fun l ↦ rad l = i+1), w i :=
      sum_le_sum fun l hl ↦ hbound l i (mem_filter.mp hl).2
    _ = ((S.filter (fun l ↦ rad l = i+1)).card : ℝ) * w i := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast shell_card hex L S (Nat.succ_pos i))
      (hw i)
end GammaMeasure

namespace GammaMeasure
open CM Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem length_formula (hex : Bool) (a b : ℝ) :
    ‖(a : ℂ)*(chartPeriods hex).ω₁ + (b : ℂ)*(chartPeriods hex).ω₂‖^2 =
      (chartOmega hex)^2 * (if hex then a^2-a*b+b^2 else a^2+b^2) := by
  cases hex <;> simp [Complex.sq_norm, Complex.normSq_apply, chartPeriods, chartOmega,
    lemniscatic, equianharmonic, rho, r3, Complex.mul_re, Complex.mul_im] <;> ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem radial_lower (hex : Bool) (l : (chartPeriods hex).lattice) (i : ℕ)
    (hi : radius hex (coords l) = i + 1) :
    (chartOmega hex)^2 * ((i : ℝ)+1)^2 ≤ (if hex then 4/3 else 1 : ℝ) * ‖(l : ℂ)‖^2 := by
  let m := (coords l).1
  let n := (coords l).2
  have v : (l : ℂ) = (m:ℂ)*(chartPeriods hex).ω₁ + (n:ℂ)*(chartPeriods hex).ω₂ :=
    (congrArg (fun t : (chartPeriods hex).lattice ↦ (t:ℂ)) (coords_spec l)).symm
  have v' := length_formula hex (m:ℝ) (n:ℝ)
  push_cast at v'
  rw [v, v', mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have e := congrArg (fun j : ℕ ↦ (j:ℝ)) hi
  change ((max (max m.natAbs n.natAbs) (if hex then (m-n).natAbs else 0) : ℕ):ℝ) = _ at e
  cases hex
  · have eqMax : max |(m:ℝ)| |(n:ℝ)| = i+1 := by simpa [Nat.cast_natAbs] using e
    rw [← eqMax]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [max_def]; split <;> rw [sq_abs] <;> nlinarith [sq_nonneg (m:ℝ), sq_nonneg (n:ℝ)]
  · have eqMax : max |(m:ℝ)| (max |(n:ℝ)| |(m:ℝ)-n|) = i+1 := by
      simpa [Nat.cast_natAbs] using e
    rw [← eqMax]
    simp only [↓reduceIte]
    have h := GammaSigmaOrbit.hex_squared_length (m:ℝ) (n:ℝ)
    simp only [max_def]
    split_ifs <;> rw [sq_abs] <;> linarith [h.1, h.2.1, h.2.2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ratio_sq (hex : Bool) (z : ℂ) (l : (chartPeriods hex).lattice) (i : ℕ)
    (hi : radius hex (coords l) = i + 1) :
    ‖z / l‖^2 ≤ (if hex then 4/3 else 1 : ℝ) * (‖z‖ / chartOmega hex)^2 / ((i:ℝ)+1)^2 := by
  have low := radial_lower hex l i hi
  have hw : 0 < chartOmega hex := by linarith [(chart_period_bounds hex).1]
  have hK : 0 < (if hex then 4/3 else 1 : ℝ) := by split <;> norm_num
  have pos : 0 < ‖(l : ℂ)‖^2 := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) low) hK.le
  rw [norm_div, div_pow, div_pow, div_le_div_iff₀ pos (by positivity),
    mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ = ‖z‖^2 * ((chartOmega hex)^2 * ((i:ℝ)+1)^2) := by ring
    _ ≤ ‖z‖^2 * ((if hex then 4/3 else 1 : ℝ) * ‖(l:ℂ)‖^2) :=
      mul_le_mul_of_nonneg_left low (sq_nonneg _)
    _ = _ := by ring
end GammaMeasure

namespace GammaMeasure
open CM Finset GammaSigmaOrbit

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem finite_square (S : Finset lemniscatic.lattice) (z : ℂ) :
    ∑ l ∈ S, ‖z / (l:ℂ)‖^4 ≤ 12 * (‖z‖ / chartOmega false)^4 := by
  let r := ‖z‖ / chartOmega false
  let K := S.sup fun l ↦ radius false (coords l)
  let w (i : ℕ) := r^4 / ((i:ℝ)+1)^4
  have h := shells_sum false S (fun l ↦ ‖z/(l:ℂ)‖^4) w (fun _ ↦ by dsimp [w]; positivity)
    (by intro l hl; simp [hl]) (by
      intro l i hi
      have low := ratio_sq false z l i hi
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at low
      have up := pow_le_pow_left₀ (sq_nonneg _) low 2
      simpa [w, r, div_pow, ← pow_mul] using up)
  apply h.trans
  change (∑ i ∈ range K, ((8 * (i+1) : ℕ) : ℝ) * w i) ≤ 12*r^4
  have cost (i : ℕ) : ((8*(i+1):ℕ):ℝ) * w i = (8*r^4)*(1/((i:ℝ)+1)^3) := by
    dsimp [w]; push_cast; field_simp
  simp_rw [cost]
  rw [← mul_sum]
  have h₃ := (radial_shell_budgets K).1
  rw [sum_range_succ] at h₃
  have hpos : 0 ≤ 1/((K:ℝ)+1)^3 := by positivity
  have hpos' : 0 ≤ 1/(2*((K:ℝ)+1)^2) := by positivity
  nlinarith only [mul_nonneg (show 0 ≤ 8*r^4 by positivity)
    (show 0 ≤ 3/2 - ∑ i ∈ range K, 1/((i:ℝ)+1)^3 by linarith)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem finite_hex (S : Finset equianharmonic.lattice) (z : ℂ) :
    ∑ l ∈ S, ‖z / (l:ℂ)‖^6 ≤ 6 * (64/27 * (5/4) * (‖z‖ / chartOmega true)^6) := by
  let r := ‖z‖ / chartOmega true
  let K := S.sup fun l ↦ radius true (coords l)
  let w (i : ℕ) := (64/27)*r^6 / ((i:ℝ)+1)^6
  have h := shells_sum true S (fun l ↦ ‖z/(l:ℂ)‖^6) w (fun _ ↦ by dsimp [w]; positivity)
    (by intro l hl; simp [hl]) (by
      intro l i hi
      have low := ratio_sq true z l i hi
      have up := pow_le_pow_left₀ (sq_nonneg _) low 3
      change _ ≤ ((4/3:ℝ)*r^2/((i:ℝ)+1)^2)^3 at up
      norm_num [w, div_pow, mul_pow, ← pow_mul] at up ⊢
      exact up)
  apply h.trans
  change (∑ i ∈ range K, ((6 * (i+1) : ℕ) : ℝ) * w i) ≤ 6*(64/27*(5/4)*r^6)
  have cost (i : ℕ) : ((6*(i+1):ℕ):ℝ) * w i = (6*(64/27)*r^6)*(1/((i:ℝ)+1)^5) := by
    dsimp [w]; push_cast; field_simp
  simp_rw [cost]
  rw [← mul_sum]
  have h₅ := (radial_shell_budgets K).2
  rw [sum_range_succ] at h₅
  have hpos : 0 ≤ 1/((K:ℝ)+1)^5 := by positivity
  have hpos' : 0 ≤ 1/(4*((K:ℝ)+1)^4) := by positivity
  nlinarith only [mul_nonneg (show 0 ≤ 6*(64/27:ℝ)*r^6 by positivity)
    (show 0 ≤ 5/4 - ∑ i ∈ range K, 1/((i:ℝ)+1)^5 by linarith)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prod_limit {L : PeriodPair} {z : ℂ} {d : ℕ} {B : ℝ} (hd : 0 < d)
    (hp : HasProd (fun l : L.lattice ↦ 1 - (z / (l:ℂ))^d) (sigmaProd L z ^ d))
    (bound : ∀ S : Finset L.lattice, ∑ l ∈ S, ‖z / (l:ℂ)‖^d ≤ d * B) :
    ‖sigmaProd L z‖ ≤ Real.exp B := by
  have top : ‖sigmaProd L z ^ d‖ ≤ Real.exp ((d:ℝ)*B) :=
    le_of_tendsto' hp.norm fun S ↦ by
      simpa only [norm_prod] using (orbit_product_le S _ d).trans (Real.exp_le_exp.mpr (bound S))
  rw [norm_pow, Real.exp_nat_mul] at top
  exact le_of_not_gt fun bad ↦ (pow_lt_pow_left₀ bad (Real.exp_pos _).le hd.ne').not_ge top

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chart_sigma_centered (hex : Bool) (a b : ℝ) (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) :
    let z := (a : ℂ)*(chartPeriods hex).ω₁ + (b:ℂ)*(chartPeriods hex).ω₂
    ‖sigma (chartPeriods hex) z‖ * Real.exp (-sigmaGaussian hex * ‖z‖^2) ≤ chartOmega hex := by
  intro z
  let r := ‖z‖ / chartOmega hex
  have hw : 0 < chartOmega hex := by linarith [(chart_period_bounds hex).1]
  have form : r^2 = (if hex then a^2-a*b+b^2 else a^2+b^2) := by
    dsimp only [r, z]; rw [div_pow, length_formula, mul_div_cancel_left₀ _ (pow_ne_zero _ hw.ne')]
  have aa := sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2
  have bb := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
  have ab : -(a*b) ≤ 1/4 := by
    have := mul_le_mul ha hb (abs_nonneg b) (by norm_num)
    rw [← abs_mul] at this
    linarith [neg_le_abs (a*b)]
  have localR : r^2 ≤ (if hex then 3/4 else 1/2 : ℝ) := by
    rw [form]; split <;> nlinarith
  have zr : ‖z‖ ≤ chartOmega hex := by
    have h1 : r ≤ 1 := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) zero_le_one
      split at localR <;> linarith
    exact (div_le_one hw).mp h1
  have bound : ‖sigmaProd (chartPeriods hex) z‖ ≤ Real.exp (sigmaGaussian hex * ‖z‖^2) := by
    cases hex
    · apply (prod_limit (by decide : 0 < 4) (square_rotated_product z)
        (B := 3*r^4) (fun S ↦ by
          change _ ≤ 4*(3*(‖z‖/chartOmega false)^4)
          linarith only [finite_square S z])).trans
      apply Real.exp_le_exp.mpr
      convert square_scalar r localR using 1
      dsimp [r, sigmaGaussian, latticeSpacing]; ring
    · apply (prod_limit (by decide : 0 < 6) (hex_rotated_product z)
        (B := 64/27*(5/4)*r^6) (finite_hex · z)).trans
      apply Real.exp_le_exp.mpr
      convert hex_scalar r localR using 1
      dsimp [r, sigmaGaussian, latticeSpacing]; ring
  rw [sigma, norm_mul, mul_assoc]
  apply le_trans _ zr
  apply mul_le_of_le_one_right (norm_nonneg _)
  calc
    _ ≤ Real.exp (sigmaGaussian hex * ‖z‖^2) * Real.exp (-sigmaGaussian hex * ‖z‖^2) :=
      mul_le_mul_of_nonneg_right bound (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, ← add_mul, add_neg_cancel, zero_mul, Real.exp_zero]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart_sigma_global (hex : Bool) (z : ℂ) :
    ‖sigma (chartPeriods hex) z‖ ≤ chartOmega hex * Real.exp (sigmaGaussian hex * ‖z‖^2) := by
  obtain ⟨a,b,s,hs,ha,hb,hz⟩ := exists_centered_period (chartPeriods hex) z
  have h := chart_sigma_centered hex a b ha hb
  rw [hz, ← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, ← neg_mul,
    chart_sigma_translate hex _ hs]
  exact h
end GammaMeasure

namespace GammaMeasure
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart_sigma_on_disk (hex : Bool) (R : ℝ) (_hR : 0 ≤ R) (z : ℂ) (hz : ‖z‖ ≤ R + 1) :
    ‖sigma (chartPeriods hex) z‖ ≤ Real.exp (DiskCell.logSigma hex R) := by
  have hw := (chart_period_bounds hex).2
  rw [div_lt_iff₀ Real.pi_pos] at hw
  have small : chartOmega hex ≤ 8 := by linarith [Real.pi_lt_four]
  have pos : 0 ≤ sigmaGaussian hex := by
    unfold sigmaGaussian
    have := spacing_pos hex
    positivity
  apply (chart_sigma_global hex z).trans
  rw [DiskCell.logSigma, Real.exp_add, Real.exp_log (by norm_num : 0 < (8:ℝ))]
  apply mul_le_mul small _ (Real.exp_pos _).le (by norm_num)
  apply Real.exp_le_exp.mpr
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) pos).trans_eq
  unfold sigmaGaussian
  ring
end GammaMeasure

end
end

-- 来源单元：GammaChartSeparation
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Real Complex Filter NumberField LSG.Weierstrass
open scoped Topology




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure DiskThetaInput (hex : Bool) where
  ratio : ℂ
  den : ℂ
  im_eq : ratio.im = latticeSpacing hex
  identity : ∀ z : ℂ, sigma (chartPeriods hex) z =
    (chartOmega hex/(Real.pi:ℂ))*Complex.exp (((Real.pi/(2*ratio.im*(chartOmega hex)^2):ℝ):ℂ)*z^2)*
      (∑' n : ℤ, jacobiTerm ratio ((Real.pi:ℂ)*z/chartOmega hex) n)/den
  jacobi : Tendsto (fun N : ℕ => (2*Real.exp (-Real.pi*ratio.im/4))*
    ∏ k ∈ Finset.range N, ‖1-(Complex.exp (2*Complex.I*(Real.pi:ℂ)*ratio))^(k+1)‖^3)
    atTop (𝓝 ‖den‖)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart_theta_norm (hex : Bool) :
    ‖chartTheta hex‖ = Real.pi/(latticeSpacing hex*(chartOmega hex)^2) := by
  cases hex
  · simp [chartTheta,latticeSpacing,chartOmega,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos CM.varpi_pos,abs_of_pos Real.pi_pos]
  · have h := CM.omegaRho_pos
    have h3 : 0<Real.sqrt 3 := by positivity
    simp [chartTheta,CM.etaRho,CM.r3,chartOmega,latticeSpacing,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,abs_of_pos h3,abs_of_pos Real.pi_pos]
    ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem DiskThetaInput.period {hex : Bool} (_data : DiskThetaInput hex) :
    2 ≤ chartOmega hex := (chart_period_bounds hex).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem DiskThetaInput.periodUpper {hex : Bool} (_data : DiskThetaInput hex) :
    6 * chartOmega hex / Real.pi < 8 := (chart_period_bounds hex).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart_theta_le_two (hex : Bool) :
    ‖chartTheta hex‖ ≤ 2 := by
  have hp := (chart_period_bounds hex).1
  rw [chart_theta_norm, div_le_iff₀ (mul_pos (spacing_pos hex) (sq_pos_of_pos (by linarith)))]
  have h := mul_le_mul (spacing_bounds hex).1
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hp 2) (by norm_num) (spacing_pos hex).le
  nlinarith [Real.pi_lt_four]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem DiskThetaInput.numer {hex : Bool} (data : DiskThetaInput hex) :
    2 / (1 - Real.exp (-Real.pi * data.ratio.im)) < 3 := by
  rw [data.im_eq]
  exact (theta_product_scalars (spacing_bounds hex).1 (spacing_bounds hex).2).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem DiskThetaInput.denom {hex : Bool} (data : DiskThetaInput hex) :
    1 / 2 < 2 * Real.exp (-Real.pi * data.ratio.im / 4) *
      (1 - 3 * Real.exp (-2 * Real.pi * data.ratio.im) /
        (1 - Real.exp (-2 * Real.pi * data.ratio.im))) := by
  rw [data.im_eq]
  exact (theta_product_scalars (spacing_bounds hex).1 (spacing_bounds hex).2).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem DiskThetaInput.sigma_on_disk {hex : Bool} (data : DiskThetaInput hex)
    (R : ℝ) (_hR : 0 ≤ R) (z : ℂ) (hz : ‖z‖ ≤ R + 1) :
    ‖sigma (chartPeriods hex) z‖ ≤ Real.exp (DiskCell.logSigma hex R) := by
  have ωpos : 0<chartOmega hex := by linarith [data.period]
  have hp : 0<data.ratio.im := data.im_eq ▸ spacing_pos hex
  have bound := sigma_growth_from_theta _ _ _ _ ωpos hp data.identity data.jacobi data.numer
    data.denom data.periodUpper z
  apply bound.trans
  rw [DiskCell.logSigma,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<8),data.im_eq]
  gcongr
  rw [div_mul_eq_mul_div]
  have sp := spacing_pos hex
  gcongr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem physical_chart_pair (hex : Bool) :
    let square := !hex
    let x := if hex then thirdXi else quarterXi
    let y := if hex then Real.Gamma (1/3) else Real.Gamma (1/4)
    chartPair square (x:ℂ) (y:ℂ) = ![chartBeta hex,chartTheta hex] := by
  cases hex
  · have eq₁ := congrArg Complex.ofReal quarter_chart.1
    have eq₂ := congrArg Complex.ofReal quarter_chart.2
    funext j; fin_cases j
    · simpa [chartPair,chartBeta,chartOmega] using eq₁
    · simpa [chartPair,chartTheta] using eq₂
  · have eq₁ := congrArg Complex.ofReal third_chart.1
    have eq₂ := congrArg Complex.ofReal third_chart.2
    funext j; fin_cases j
    · simpa [chartPair,chartBeta,chartOmega] using eq₁
    · simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
        at eq₂
      change 8*(thirdXi:ℂ)^3/9 = CM.etaRho/(CM.omegaRho:ℂ)
      rw [eq₂]; unfold CM.etaRho CM.r3
      ring_nf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem separation_of_cell_margins_direct (hex : Bool) (c : DiskCell) (ok : c.valid = true)
    (margins : c.Margins hex)
    (rs : ∀ n : ℕ, Real.log ((Finset.Icc 1 n).lcm id : ℕ) ≤ (1.03883:ℝ)*n) :
    DiskRowSeparation c.degreeTriple (!hex)
      (if hex then thirdXi else quarterXi) (if hex then Real.Gamma (1/3) else Real.Gamma (1/4))
          := by
  intro F nf p H degree Hmin height
  rw [physical_chart_pair hex]
  let φ : F →+* ℂ := F.subtype
  let Δ := max ‖chartBeta hex-φ (p 0)‖ ‖chartTheta hex-φ (p 1)‖
  change Real.exp (-(c.slope:ℝ)*H) ≤ max ‖φ (p 0)-chartBeta hex‖ ‖φ (p 1)-chartTheta hex‖
  rw [norm_sub_rev (φ (p 0)),norm_sub_rev (φ (p 1))]
  change _ ≤ Δ
  have hpos : 0<chartOmega hex := by linarith [(chart_period_bounds hex).1]
  have βnorm : ‖chartBeta hex‖ = Real.pi/chartOmega hex := by
    simp [chartBeta,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,abs_of_pos hpos]
  have half : 1/2 ≤ ‖chartBeta hex‖ := by
    rw [βnorm,le_div_iff₀ hpos]
    have h := (div_lt_iff₀ Real.pi_pos).mp (chart_period_bounds hex).2
    linarith
  have beta : ‖chartBeta hex‖≤3 := by
    rw [βnorm,div_le_iff₀ hpos]; linarith [Real.pi_lt_four,(chart_period_bounds hex).1]
  by_cases close : Δ < 1/2
  · have dx : ‖chartBeta hex-φ (p 0)‖≤Δ := le_max_left ..
    have dy : ‖chartTheta hex-φ (p 1)‖≤Δ := le_max_right ..
    have nz : p 0 ≠ 0 := by
      intro e
      rw [e,map_zero,sub_zero] at dx
      linarith
    have triangle (v u : ℂ) : ‖v‖ ≤ ‖u‖+‖u-v‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le u (u-v)
    have near : ∀ j, ‖φ (p j)‖≤4 := by
      intro j; fin_cases j
      · change ‖φ (p 0)‖≤4
        exact (triangle (φ (p 0)) (chartBeta hex)).trans (by linarith [dx])
      · change ‖φ (p 1)‖≤4
        exact (triangle (φ (p 1)) (chartTheta hex)).trans
          (by linarith [dy, chart_theta_le_two hex])
    obtain ⟨sign,sgn⟩ : ∃ sign : Bool, CM.equianharmonic.derivWeierstrassP CM.hexNode =
        (if sign then (1:ℂ) else -1)*Complex.I := by
      rcases CM.hex_torsion.2 with h|h
      · exact ⟨true,by simpa using h⟩
      · exact ⟨false,by simpa using h⟩
    apply (chart_separation_at_height c hex sign ok margins φ p nz H Δ Hmin height
      (by exact_mod_cast degree) rs (chart_period_bounds hex).1 (fun _ => sgn) near
      (by linarith) (chart_theta_le_two hex) dx dy
      (chart_sigma_on_disk hex)).le
  · have cs : 0<c.slope := by
      simp [DiskCell.valid] at ok
      grind
    have scale : 1≤(c.slope:ℝ)*H := one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast cs) (by linarith)
    have up := Real.add_one_le_exp ((c.slope:ℝ)*H)
    rw [neg_mul,Real.exp_neg,inv_eq_one_div]
    apply le_trans _ (le_of_not_gt close)
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)

abbrev PrimeEstimate := ∀ n : ℕ, Real.log ((Finset.Icc 1 n).lcm id : ℕ) ≤ (1.03883:ℝ)*n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem separation_of_cell_margins (hex : Bool) (c : DiskCell) (ok : c.valid = true)
    (margins : c.Margins hex) (_data : DiskThetaInput hex)
    (rs : ∀ n : ℕ, Real.log ((Finset.Icc 1 n).lcm id : ℕ) ≤ (1.03883:ℝ)*n) :
    DiskRowSeparation c.degreeTriple (!hex)
      (if hex then thirdXi else quarterXi) (if hex then Real.Gamma (1/3) else Real.Gamma (1/4))
          :=
  separation_of_cell_margins_direct hex c ok margins rs

end GammaMeasure

end
end

-- 来源单元：GammaUniformLaw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
open Real Finset
namespace GammaMeasure.UniformLaw

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale (d : ℕ) : ℕ := max 48 ((d - 1).sqrt + 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def degreeCap (hex : Bool) : ℕ := if hex then 45000000000 else 70000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slopeFactor (hex : Bool) : ℕ := if hex then 16100 else 15200

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scale_bounds (d D : ℕ) (h : 1 ≤ d) (cap : d ≤ D) :
    48 ≤ scale d ∧ scale d ≤ scale D ∧ d ≤ (scale d)^2 ∧
      (scale d)^3 ≤ max (48^3) (scale D + 7) * d := by
  let m := (d - 1).sqrt
  have lo : m^2 < d := by
    have bound : m^2 ≤ d - 1 := Nat.sqrt_le' _
    omega
  have hi : d ≤ (m+1)^2 := by
    have bound : d - 1 < (m+1)^2 := Nat.lt_succ_sqrt' _
    omega
  have mono : scale d ≤ scale D :=
    max_le_max_left _ (Nat.add_le_add_right (Nat.sqrt_le_sqrt (by omega)) 1)
  have small := le_max_left 48 (m + 1)
  have large := le_max_right 48 (m + 1)
  refine ⟨small, mono, hi.trans (Nat.pow_le_pow_left large _), ?_⟩
  by_cases hm : m + 1 ≤ 48
  · rw [show scale d = 48 from max_eq_left hm]
    exact (Nat.le_mul_of_pos_right _ h).trans
      (Nat.mul_le_mul_right d (le_max_left _ _))
  · have eqn : scale d = m+1 := max_eq_right (by omega)
    have md : m ≤ d := by nlinarith only [lo, Nat.le_mul_self m]
    have hmD : m ≤ scale D := by omega
    have cube : (m+1)^3 ≤ (m+7)*d := by
      nlinarith only [lo, md, h, Nat.mul_le_mul_left m lo.le]
    rw [eqn]
    have bound : m+7 ≤ max (48^3) (scale D+7) :=
      (by omega : m+7 ≤ scale D+7).trans (le_max_right _ _)
    exact cube.trans (Nat.mul_le_mul_right d bound)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cell (hex : Bool) (d : ℕ) : DiskCell :=
  let t := scale d
  let M := 36*t+1
  let W := 40*t+1
  let I := diskColumns hex M W
  ⟨d, d, M, W, 54*M, 18, 40, 8*t, slopeFactor hex*t^3, I.card,
    (∑ i ∈ I, diskEnergy hex i.1 i.2).toNat, (∑ i ∈ I, ordinate hex i.2).natAbs⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cardinal (hex : Bool) (t : ℕ) (ht : 48 ≤ t) :
    2 ≤ (diskColumns hex (36*t+1) (40*t+1)).card := by
  have fits : (2*(8*t)+1)^2 + (2*(18*t)+1)^2 ≤ (40*t+1)^2 := by
    nlinarith [Nat.le_mul_self t]
  have inc := strip_disk_lower hex (18*t) (8*t) (40*t+1) fits
  simp only [← Nat.mul_assoc] at inc
  norm_num at inc
  nlinarith [inc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem energy_pos (hex : Bool) (t : ℕ) (ht : 48 ≤ t) :
    0 < ∑ i ∈ diskColumns hex (36*t+1) (40*t+1), diskEnergy hex i.1 i.2 := by
  let I := diskColumns hex (36*t+1) (40*t+1)
  have w : (3 : ℤ) ≤ ((40*t+1 : ℕ) : ℤ) := by omega
  have mem : ((1,0) : ℤ × ℤ) ∈ I := by
    simp only [I, diskColumns, mem_filter, mem_product, mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by simp; omega, by simp; omega⟩⟩, ?_, ?_⟩
    · cases hex <;> decide
    · have w2 : (3:ℤ)^2 ≤ ((40*t+1 : ℕ) : ℤ)^2 := by nlinarith
      have low : diskEnergy hex 1 0 ≤ 12 := by cases hex <;> decide
      exact low.trans (by nlinarith)
  have nonneg (i : ℤ × ℤ) : 0 ≤ diskEnergy hex i.1 i.2 := by
    unfold diskEnergy
    cases hex <;> positivity
  have le := Finset.single_le_sum (f := fun i : ℤ × ℤ => diskEnergy hex i.1 i.2)
    (fun i _ => nonneg i) mem
  exact lt_of_lt_of_le (by cases hex <;> decide : 0 < diskEnergy hex 1 0) le

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid (hex : Bool) (d : ℕ) (hd : 1 ≤ d) (cap : d ≤ degreeCap hex) :
    (cell hex d).valid = true := by
  obtain ⟨ht, bound, _, _⟩ := scale_bounds d (degreeCap hex) hd cap
  have top : scale (degreeCap hex) ≤ 264576 := by
    cases hex <;> simp only [degreeCap, Bool.false_eq_true, ↓reduceIte, scale, max_le_iff]
    all_goals
      constructor
      · norm_num
      · apply Nat.succ_le_of_lt
        rw [Nat.sqrt_lt']
        decide
  have hc := cardinal hex (scale d) ht
  have he := energy_pos hex (scale d) ht
  have hs : 0 < slopeFactor hex*(scale d)^3 := by
    have : 0 < slopeFactor hex := by cases hex <;> decide
    positivity
  simp only [DiskCell.valid, cell, Bool.and_eq_true, beq_iff_eq]
  repeat' apply And.intro
  all_goals try apply decide_eq_true
  all_goals first | exact hs | omega


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure Budgets (hex : Bool) : Prop where
  contraction : ∀ d, 1 ≤ d → d ≤ degreeCap hex →
    let c := cell hex d
    c.cost hex + c.growth hex + log 3 / c.x < c.gain hex
  separation : ∀ d, 1 ≤ d → d ≤ degreeCap hex →
    let c := cell hex d
    c.cost hex + (max (c.hermite hex + log 64) (c.V*log 64) + c.common hex) +
      log 3 / c.x < c.slope / (c.jetScale + 1/1000000 : ℝ)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem margins {hex : Bool} (bud : Budgets hex) {d : ℕ} (lo : 1 ≤ d)
    (hi : d ≤ degreeCap hex) : (cell hex d).Margins hex := by
  let c := cell hex d
  have ok := valid hex d lo hi
  have ⟨dim,ord⟩ := DiskCell.size_bounds_of_valid c ok
  have nc : 2 ≤ (c.I hex).card := cardinal hex _ (le_max_left ..)
  refine ⟨nc, ?_, ?_, bud.contraction d lo hi, bud.separation d lo hi⟩
  · exact (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_three])
  · have n : (2:ℝ) ≤ (c.I hex).card := by exact_mod_cast nc
    rw [Real.le_log_iff_exp_le (by positivity), show (2:ℝ)=1+1 by norm_num, Real.exp_add]
    have bound : Real.exp 1 * Real.exp 1 ≤ 9 := by
      nlinarith [mul_self_le_mul_self (Real.exp_pos 1).le Real.exp_one_lt_three.le]
    nlinarith [sq_nonneg (c.x-10), mul_le_mul_of_nonneg_right n (sq_nonneg c.x)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slopeCap (hex : Bool) : ℕ := slopeFactor hex * max (48^3) (scale (degreeCap hex)+7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pair {hex : Bool} (primes : PrimeEstimate)
    (bud : Budgets hex) : PeriodPairSeparation (degreeCap hex) (!hex)
      (if hex then thirdXi else quarterXi) (if hex then Real.Gamma (1/3) else Real.Gamma (1/4))
      (slopeCap hex) := by
  intro F nf α d H dim cap high height
  have lo := Module.finrank_pos.trans_le dim
  have sep := separation_of_cell_margins_direct hex (cell hex d) (valid hex d lo cap)
    (margins bud lo cap) primes F α H dim high height
  apply le_trans _ sep
  apply Real.exp_le_exp.mpr
  have rate : slopeFactor hex*(scale d)^3 ≤ slopeCap hex*d := by
    rw [slopeCap, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (scale_bounds d _ lo cap).2.2.2
  have rate' : ((cell hex d).slope : ℝ) ≤ (slopeCap hex : ℝ)*d := by exact_mod_cast rate
  change -((slopeCap hex : ℝ)*d*H) ≤ -((cell hex d).slope:ℝ)*H
  nlinarith [mul_le_mul_of_nonneg_right rate' (by linarith : 0 ≤ H)]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scale_at_cap (hex : Bool) :
    scale (degreeCap hex) = if hex then 212133 else 264576 := by
  cases hex <;> simp only [scale, degreeCap, Bool.false_eq_true, ↓reduceIte]
  all_goals
    apply le_antisymm
    · apply max_le (by decide)
      apply Nat.succ_le_of_lt
      rw [Nat.sqrt_lt']
      decide
    · apply le_trans _ (le_max_right ..)
      exact Nat.succ_le_succ ((Nat.le_sqrt').2 (by decide))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slope_at_cap (hex : Bool) :
    slopeCap hex = if hex then 3415454000 else 4021661600 := by
  rw [slopeCap, scale_at_cap]
  cases hex <;> norm_num [slopeFactor]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quarter_effective (primes : PrimeEstimate)
    (diaz : DiazAt quarterXi) (bud : Budgets false)
    (p : ℤ) (q : ℕ) (pos : 0 < q)
    (high : 1000000 ≤ rationalLogHeight p q) :
    exp (-(909688988913294915201 : ℝ) * rationalLogHeight p q) <
      |(p:ℝ)/q - Real.Gamma (1/4)| := by
  have h := pair primes bud
  rw [slope_at_cap] at h
  have sep := separation_from_period_pair_all 70000000000 true quarterXi (Real.Gamma (1/4))
    39049149593 4021661600 (by norm_num) root_height_comparison h
  apply concrete_conversion 70000000000 4021661600 4021701817 4 39049149593 _ _ _ _ _ true
    (by decide) (by norm_num) (by norm_num) high (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) quarter_inputs.1.1 quarter_inputs.1.2
    quarter_inputs.2.le diaz (sep p q pos high)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem third_effective (primes : PrimeEstimate)
    (diaz : DiazAt thirdXi) (bud : Budgets true)
    (p : ℤ) (q : ℕ) (pos : 0 < q)
    (high : 1000000 ≤ rationalLogHeight p q) :
    exp (-(486668488680482058001 : ℝ) * rationalLogHeight p q) <
      |(p:ℝ)/q - Real.Gamma (1/3)| := by
  have h := pair primes bud
  rw [slope_at_cap] at h
  have sep := separation_from_period_pair_all 45000000000 false thirdXi (Real.Gamma (1/3))
    32496560409 3415454000 (by norm_num) root_height_comparison h
  apply concrete_conversion 45000000000 3415454000 3415488155 3 32496560409 _ _ _ _ _ false
    (by decide) (by norm_num) (by norm_num) high (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) third_inputs.1.1 third_inputs.1.2
    third_inputs.2.le diaz (sep p q pos high)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quarter_exponent (primes : PrimeEstimate)
    (diaz : DiazAt quarterXi) (bud : Budgets false) (ε : ℝ) (he : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q:ℝ)^(-((909688988913294915201 : ℝ)+ε)) < |Real.Gamma (1/4)-(a:ℝ)/q| := by
  apply eventual_exponent (H₀ := 1000000) quarter_inputs.2 (by norm_num) _ ε he
  intro a q _ pos high
  rw [abs_sub_comm]
  exact quarter_effective primes diaz bud a q pos high

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem third_exponent (primes : PrimeEstimate)
    (diaz : DiazAt thirdXi) (bud : Budgets true) (ε : ℝ) (he : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q:ℝ)^(-((486668488680482058001 : ℝ)+ε)) < |Real.Gamma (1/3)-(a:ℝ)/q| := by
  apply eventual_exponent (H₀ := 1000000) third_inputs.2 (by norm_num) _ ε he
  intro a q _ pos high
  rw [abs_sub_comm]
  exact third_effective primes diaz bud a q pos high

end GammaMeasure.UniformLaw

end
end

