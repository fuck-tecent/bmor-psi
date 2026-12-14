import Mathlib

/-! Local copy of Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanDyadicTailBudget.Assembly from Goldbach-Proofs/goldbach-proofs at commit 7ba6228076419572c41843f9324be0c75834ab02. Original proof and attributions retained. Only packaging and module names differ. -/

namespace LaplaceMajorModelPackage

open Real Finset MeasureTheory
namespace RamanujanDyadicTailBudget
set_option maxHeartbeats 900000 in
theorem assemble (major : (by
  classical
  exact
    let sigma := fun q : ℕ => ∑ d ∈ q.divisors, (d : ℝ)
    let majorant := fun q : ℕ =>
      if Squarefree q then
        (q : ℝ)^(1/4 : ℝ)*Real.sqrt (sigma q)/(q.totient : ℝ)^2
      else (0 : ℝ)
    Summable (fun k : ℕ => majorant (k+1)))) (column : (by
  classical
  exact
    let c := fun (q N : ℕ) =>
      ∑ d ∈ q.divisors.filter (fun d => d ∣ N),
        (d : ℝ)*(ArithmeticFunction.moebius (q/d) : ℝ)
    ∀ q : ℕ, 0 < q → Squarefree q → ∀ H : ℕ,
      (∑ N ∈ Finset.Icc 1 H, (c q N)^2) ≤ (H : ℝ)*(∑ d ∈ q.divisors, (d : ℝ)))) (product : (by
  classical
  exact
    let C₀ : ℝ := ∏' p : ℕ,
      if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let SS := fun N : ℕ => 2*C₀*∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ)-1)/((p : ℝ)-2)
    let c := fun (q N : ℕ) =>
      ∑ d ∈ q.divisors.filter (fun d => d ∣ N),
        (d : ℝ)*(ArithmeticFunction.moebius (q/d) : ℝ)
    let a := fun (q N : ℕ) =>
      if Squarefree q then c q N/(q.totient : ℝ)^2 else (0 : ℝ)
    ∀ N : ℕ, 2 ≤ N → Even N →
      Summable (fun k : ℕ => a (k+1) N) ∧ (∑' k : ℕ, a (k+1) N) = SS N)) : (by
  classical
  exact
    let C₀ : ℝ := ∏' p : ℕ,
      if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let SS := fun N : ℕ => 2*C₀*∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ)-1)/((p : ℝ)-2)
    let c := fun (q N : ℕ) =>
      ∑ d ∈ q.divisors.filter (fun d => d ∣ N),
        (d : ℝ)*(ArithmeticFunction.moebius (q/d) : ℝ)
    let a := fun (q N : ℕ) =>
      if Squarefree q then c q N/(q.totient : ℝ)^2 else (0 : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∀ X Q : ℕ, 0 < X → 0 < Q →
      Real.sqrt ((∑ N ∈ (Finset.Icc X (2*X)).filter (fun N => Even N),
        (SS N-(∑ q ∈ Finset.Icc 1 Q, a q N))^2)/(X : ℝ)) ≤
          C*(Q : ℝ)^(-1/4 : ℝ)) := by
  classical
  intro C0 SS c a
  let sigma := fun q:ℕ=>∑ d ∈ q.divisors,(d:ℝ)
  let m := fun q:ℕ=> if Squarefree q then (q:ℝ)^(1/4:ℝ)*sqrt (sigma q)/(q.totient:ℝ)^2 else 0
  have hms : Summable (fun k:ℕ=>m (k+1)) := major
  have hm0 (q:ℕ) : 0 ≤ m q := by dsimp only [m];split_ifs <;> positivity
  let K := ∑' k:ℕ,m (k+1)
  have hK : 0 ≤ K := tsum_nonneg fun k=>hm0 _
  refine ⟨2*K+1,by linarith only [hK],?_⟩
  intro X Q hX hQ
  let S := (Icc X (2*X)).filter Even
  let B := fun q:ℕ=> WithLp.toLp 2 (fun n:S=>a q n)
  let A := fun q:ℕ=> WithLp.toLp 2 (fun n:S=>c q n)
  let R := (Q:ℝ)^(-(1/4):ℝ)
  have hR : 0 ≤ R := rpow_nonneg (Nat.cast_nonneg _) _
  have hXr : (0:ℝ) < X := by exact_mod_cast hX
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  let T := 2*sqrt (X:ℝ)*R
  have hT : 0 ≤ T := by dsimp only [T];positivity
  have norm_form (f:ℕ→ℝ) : ‖(WithLp.toLp 2 (fun n:S=>f n) : EuclideanSpace ℝ S)‖=sqrt (∑ n ∈ S,(f n)^2) := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    exact congrArg sqrt (Finset.sum_coe_sort S (fun n=> (f n)^2))
  have hcol (q:ℕ) (hq:Q ≤ q) : ‖B q‖ ≤ T*m q := by
    by_cases h:Squarefree q
    · have hsub : S ⊆ Icc 1 (2*X) := by
        intro n hn;obtain ⟨hn',_⟩:= mem_filter.mp hn
        exact mem_Icc.mpr ⟨le_trans hX (mem_Icc.mp hn').1,(mem_Icc.mp hn').2⟩
      have HH := column q (by omega) h (2*X)
      change (∑ n ∈ Icc 1 (2*X),(c q n)^2) ≤ ((2*X:ℕ):ℝ)*sigma q at HH
      push_cast at HH
      have hn := (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _=>sq_nonneg (c q n))).trans HH
      have hnorm : ‖A q‖ ≤ (2*sqrt (X:ℝ))*sqrt (sigma q) := by
        rw [norm_form]
        apply (sqrt_le_sqrt hn).trans
        rw [sqrt_mul (by positivity),sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
        gcongr
        exact (sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
      have hscale : B q = ((q.totient:ℝ)^2)⁻¹ • A q := by
        ext n; change a q n=((q.totient:ℝ)^2)⁻¹*c q n
        simp [a,h,div_eq_mul_inv,mul_comm]
      have hfac : 1 ≤ R*(q:ℝ)^(1/4:ℝ) := by
        have hh := rpow_le_rpow hQr.le (show (Q:ℝ) ≤ q by exact_mod_cast hq) (by norm_num : (0:ℝ) ≤ 1/4)
        dsimp only [R];rw [rpow_neg hQr.le,←div_eq_inv_mul,one_le_div (rpow_pos_of_pos hQr _)]
        exact hh
      rw [hscale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      dsimp only [T,m];rw [if_pos h]
      calc
        _ ≤ ((q.totient:ℝ)^2)⁻¹*((2*sqrt X)*sqrt (sigma q)) := mul_le_mul_of_nonneg_left hnorm (by positivity)
        _ ≤ (((q.totient:ℝ)^2)⁻¹*((2*sqrt X)*sqrt (sigma q)))*(R*(q:ℝ)^(1/4:ℝ)) :=
          le_mul_of_one_le_right (by positivity) hfac
        _ = _ := by ring
    · have hz : B q=0 := by ext n; change a q n=0;simp [a,h]
      simp [hz,m,h]
  let Z := fun k:ℕ=> B (k+Q+1)
  have hst := (summable_nat_add_iff Q).mpr hms
  have bounds (k:ℕ) : ‖Z k‖ ≤ T*m (k+Q+1) := hcol _ (by omega)
  have hsZ : Summable Z := (hst.mul_left T).of_norm_bounded bounds
  have sumLe : (∑' k:ℕ,m (k+Q+1)) ≤ K := by
    have he := hms.sum_add_tsum_nat_add Q
    exact le_of_le_of_eq (le_add_of_nonneg_left (sum_nonneg (fun n _=>hm0 (n+1)))) he
  have hnZ : ‖∑' k,Z k‖ ≤ T*K := calc
    _ ≤ ∑' k, ‖Z k‖ := norm_tsum_le_tsum_norm hsZ.norm
    _ ≤ ∑' k,T*m (k+Q+1) := hsZ.norm.tsum_le_tsum bounds (hst.mul_left T)
    _ ≤ _ := by rw [tsum_mul_left];exact mul_le_mul_of_nonneg_left sumLe hT
  let E := fun n:ℕ=>SS n-∑ j ∈ Icc 1 Q,a j n
  have hE : (∑' k,Z k)=WithLp.toLp 2 (fun n:S=>E n) := by
    ext n
    let ev : EuclideanSpace ℝ S →L[ℝ] ℝ := (ContinuousLinearMap.proj (R:=ℝ) n).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : S=>ℝ)).toContinuousLinearMap
    have hh := ev.map_tsum hsZ
    change (∑' k,Z k) n = ∑' k,a (k+Q+1) n at hh
    rw [hh]
    have he := (mem_filter.mp n.property).2
    have hxn : X ≤ n.val := (mem_Icc.mp (mem_filter.mp n.property).1).1
    have hn2 : 2 ≤ n.val := by obtain ⟨v,hv⟩:=he;omega
    obtain ⟨hs,hss⟩ := product n.val hn2 he
    change Summable (fun k:ℕ=>a (k+1) n) at hs
    change (∑' k:ℕ,a (k+1) n)=SS n at hss
    have eqn := hs.sum_add_tsum_nat_add Q
    have pre : (∑ j ∈ Icc 1 Q,a j n) = ∑ k ∈ range Q,a (k+1) n := by
      rw [show Icc 1 Q = Ico 1 (Q+1) by ext n;simp only [mem_Icc,mem_Ico];omega,sum_Ico_eq_sum_range]
      simp [add_comm]
    change _=SS n-∑ j ∈ Icc 1 Q,a j n
    rw [pre,←hss,←eqn];ring
  rw [hE,norm_form] at hnZ
  change sqrt ((∑ n ∈ S,(E n)^2)/(X:ℝ)) ≤ _
  rw [sqrt_div (sum_nonneg fun n _=>sq_nonneg _)]
  apply (div_le_iff₀ (sqrt_pos.mpr hXr)).mpr
  exact hnZ.trans (by dsimp only [T,R];nlinarith only [mul_nonneg (sqrt_nonneg (X:ℝ)) hR])
end RamanujanDyadicTailBudget

end LaplaceMajorModelPackage
