import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part000
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part002
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part003
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part004
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part005

-- 来源单元：GammaShiftedSigma
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
open Complex PeriodPair LSG.Weierstrass
open scoped Real
namespace GammaMeasure.CM

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sigma_le_shift (L : PeriodPair) (z : ℂ) {s : ℂ} (hΛ : s ∈ L.lattice)
    (he : 0 ≤ (eta L s * (z + s / 2)).re) : ‖sigma L z‖ ≤ ‖sigma L (z + s)‖ := by
  rw [sigma_add L hΛ,norm_mul,norm_mul,Complex.norm_exp,
    show ‖sigmaSign L s‖ = 1 by unfold sigmaSign; split <;> simp,one_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp he)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_sigma_rows (m n : ℤ) :
    1 < ‖sigma lemniscatic (lemniscatic.ω₁/2 + (m*lemniscatic.ω₁+n*lemniscatic.ω₂))‖ := by
  apply square_sigma_gt_one.trans_le (sigma_le_shift _ _ (PeriodPair.mem_lattice.mpr ⟨m,n,rfl⟩) ?_)
  rw [eta_lem]
  have hK : 0 ≤ (m:ℝ)^2 + m + (n:ℝ)^2 := by exact_mod_cast GammaMeasure.square_shift m n
  have hId : (etaLem m n * (lemniscatic.ω₁/2 + (m*lemniscatic.ω₁+n*lemniscatic.ω₂)/2)).re =
      Real.pi / 2 * ((m:ℝ)^2 + m + (n:ℝ)^2) := by
    simp [etaLem,lemniscatic,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im]
    field_simp [varpi_pos.ne'] ; ring
  rw [hId]
  positivity

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_sigma_rows (m n : ℤ) :
    1 < ‖sigma equianharmonic (hexNode + (m*equianharmonic.ω₁+n*equianharmonic.ω₂))‖ := by
  apply hex_sigma_gt_one.trans_le (sigma_le_shift _ _ (PeriodPair.mem_lattice.mpr ⟨m,n,rfl⟩) ?_)
  rw [eta_rho]
  have hK : 0 ≤ (m:ℝ)^2 - m*n + (n:ℝ)^2 + m := by exact_mod_cast GammaMeasure.hex_shift m n
  have hId : (etaR m n * (hexNode + (m*equianharmonic.ω₁+n*equianharmonic.ω₂)/2)).re =
      Real.pi / Real.sqrt 3 * ((m:ℝ)^2 - m*n + (n:ℝ)^2 + m) := by
    have hη : etaRho = ((2*Real.pi / (Real.sqrt 3*omegaRho):ℝ):ℂ) := by
      simp [etaRho,r3]
    rw [etaR,mul_comm _ etaRho,mul_assoc,hη,Complex.re_ofReal_mul]
    have hpoly : (((m:ℂ)+n*rhoBar) * (hexNode +
        (m*equianharmonic.ω₁+n*equianharmonic.ω₂)/2)).re =
        omegaRho/2*((m:ℝ)^2-m*n+(n:ℝ)^2+m) := by
      simp [hexNode,equianharmonic,rho,rhoBar,r3,Complex.mul_re,Complex.mul_im,
        Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
      ring_nf
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      ring
    rw [hpoly]
    field_simp [omegaRho_pos.ne']
  rw [hId]
  exact mul_nonneg (by positivity) hK

end GammaMeasure.CM

end
end

-- 来源单元：GammaNodeError
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Complex PeriodPair LSG.Weierstrass PowerSeries Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem analytic_node_error (L : PeriodPair) (θ z : ℂ) (hz : z ∉ L.lattice)
    (V x Z : ℂ⟦X⟧) (hv : coeff 0 V = 0)
    (hx : analyticJet L.weierstrassP z = subst V x)
    (hZ : analyticJet (fun w => (zeta L w - θ * w) / I) z = subst V Z)
    {a b i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) (t : ℕ) (W R δ B : ℝ)
    (node : ‖z‖ + 1 ≤ R) (hW : 0 ≤ W) (hd : 0 ≤ δ) (hB : 0 ≤ B)
    (bound : ∀ w : ℂ, ‖w‖≤R → ‖sigma L w‖ ≤ W)
    (mass : ∀ k, jetMass 16 (k+1) V ≤ 1/8) (raw : ℕ → ℂ)
    (error : ∀ l ≤ t, ‖coeff l (x^i*Z^j)-raw l‖ ≤ 4^l*B*δ) :
    let S := analyticJet (sigma L) z ^ (2*a+b)
    ‖coeff t (analyticJet (entireMonomial L θ a b i j) z) -
      ∑ l ∈ range (t+1), coeff t (S*V^l)*raw l‖ ≤ (8/7)*64^t*W^(2*a+b)*B*δ := by
  intro S
  have hs := (differentiable_sigma L).analyticAt z
  have hPow : ∀ n, ‖coeff n S‖ ≤ 16^n*W^(2*a+b) := by
    apply hex_sigma_taylor (f:=(sigma L)^(2*a+b)) (by positivity) ((differentiable_sigma L).pow
        _).diffContOnCl node
    · intro w hw; simpa using pow_le_pow_left₀ (norm_nonneg _) (bound w hw) (2*a+b)
    · intro n; rw [← coeff_analyticJet,analyticJet_pow hs]
  have jets := entire_monomial_jet L θ z hz V x Z hv hx hZ hi hj t
  change coeff t _ = ∑ l ∈ range (t+1), coeff t (S*V^l)*coeff l (x^i*Z^j) at jets
  rw [jets,← sum_sub_distrib]
  simp only [← mul_sub]
  apply hex_leibniz_error t _ _ _ _ _ (by positivity) hB hd _ error
  intro l _
  exact scaled_power_coeff S V _ (by positivity) hPow mass l t

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_node_error (m n : ℤ) (ε : ℂ)
    (hsign : CM.equianharmonic.derivWeierstrassP CM.hexNode = ε * I) (hε : ε ^ 2 = 1)
    {a b i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) (t : ℕ) (A₁ A₂ : ℂ) (W R M δ : ℝ) :
    let L := CM.equianharmonic
    let shift := (m:ℂ)*L.ω₁+(n:ℂ)*L.ω₂
    let z := CM.hexNode+shift
    let β := (Real.pi:ℂ)/CM.omegaRho
    let θ := CM.etaRho/(CM.omegaRho:ℂ)
    let V := analyticJet L.weierstrassP z
    let S := analyticJet (sigma L) z ^ (2*a+b)
    ‖β‖≤4 → ‖θ‖≤4 → ‖A₁‖≤4 → ‖A₂‖≤4 → ‖β-A₁‖≤δ → ‖θ-A₂‖≤δ →
    2*|(n:ℝ)+1/3|≤M → ‖z‖+1≤R → 0≤W → (∀ w : ℂ, ‖w‖≤R → ‖sigma L w‖≤W) →
    ‖coeff t (analyticJet (entireMonomial L θ a b i j) z) -
      ∑ l ∈ range (t+1), coeff t (S*V^l)*hexRawJet n ε A₁ A₂ i j l‖ ≤
      (8/7)*64^t*W^(2*a+b)*(b*(4*(M+4))^b)*δ := by
  intro L shift z β θ V S hβ hθ h₁ h₂ dx dy nr node hW bound
  have hs : shift ∈ L.lattice := mem_lattice.mpr ⟨m,n,rfl⟩
  have hz : z ∉ L.lattice := fun h => CM.hex_node_regular (by simpa [z] using sub_mem h hs)
  have hv : coeff 0 V=0 := by simp [V,z,L.weierstrassP_add_coe CM.hexNode
      ⟨shift,hs⟩,CM.hex_torsion.1,L]
  have hnorm : ‖ε‖≤1 := by
    have := congrArg norm hε
    rw [norm_pow,norm_one] at this
    nlinarith [norm_nonneg ε]
  have hm : 0≤M := (by positivity : 0≤2*|(n:ℝ)+1/3|).trans nr
  apply analytic_node_error L θ z hz V X (hexVertical n ε β θ) hv _ (hex_actual_vertical m n ε
      hsign hε)
    hi hj t W R δ _ node hW ((norm_nonneg _).trans dx) (by positivity) bound
    (actual_hex_displacement shift hs)
  · intro l hl
    exact (hex_raw_error n ε β θ A₁ A₂ M δ hnorm hβ hθ h₁ h₂ dx dy nr i j b l hj).trans_eq (by ring)
  · rw [subst_X (HasSubst.of_constantCoeff_zero' (show constantCoeff V=0 by
      rwa [← coeff_zero_eq_constantCoeff_apply]))]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_node_error (m n : ℤ) {a b i j : ℕ} (hi : i ≤ a) (hj : j ≤ b)
    (t : ℕ) (A₁ A₂ : ℂ) (W R M δ : ℝ) :
    let L := CM.lemniscatic
    let shift := (m:ℂ)*L.ω₁+(n:ℂ)*L.ω₂
    let z := L.ω₁/2+shift
    let β := (Real.pi:ℂ)/LSG.LemniscateIndep.varpi
    let θ := (Real.pi:ℂ)/(LSG.LemniscateIndep.varpi:ℂ)^2
    let V := analyticJet (fun u => -I/4 * L.derivWeierstrassP u) z
    let S := analyticJet (sigma L) z ^ (2*a+b)
    ‖β‖≤4 → ‖θ‖≤4 → ‖A₁‖≤4 → ‖A₂‖≤4 → ‖β-A₁‖≤δ → ‖θ-A₂‖≤δ →
    2*|(n:ℝ)|≤M → ‖z‖+1≤R → 0≤W → (∀ w : ℂ, ‖w‖≤R → ‖sigma L w‖≤W) →
    ‖coeff t (analyticJet (entireMonomial L θ a b i j) z) -
      ∑ l ∈ range (t+1), coeff t (S*V^l)*squareRawJet n A₁ A₂ i j l‖ ≤
      (8/7)*64^t*W^(2*a+b)*((5/4)^a*b*(4*(M+4))^b)*δ := by
  intro L shift z β θ V S hβ hθ h₁ h₂ dx dy nr node hW bound
  have hs : shift ∈ L.lattice := mem_lattice.mpr ⟨m,n,rfl⟩
  have hz : z ∉ L.lattice := fun q => L.ω₁_div_two_notMem_lattice (by simpa [z] using sub_mem q hs)
  have hv : coeff 0 V=0 := by simp [V,z,L.derivWeierstrassP_add_coe (L.ω₁/2)
      ⟨shift,hs⟩,CM.square_torsion.2,L]
  have hm : 0≤M := (by positivity : 0≤2*|(n:ℝ)|).trans nr
  obtain ⟨hx,hZ⟩ := square_actual_vertical m n
  apply analytic_node_error L θ z hz V _ _ hv hx hZ hi hj t W R δ _ node hW
    ((norm_nonneg _).trans dx) (by positivity) bound (fun k =>
      (actual_square_displacement shift hs (k+1)).2)
  intro l hl
  exact square_raw_error n β θ A₁ A₂ M δ hβ hθ h₁ h₂ dx dy nr i j a b l hi hj

end GammaMeasure

end
end

-- 来源单元：GammaAnalyticVector
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Complex PeriodPair LSG.Weierstrass PowerSeries
open scoped ContDiff

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def analyticVector (L : PeriodPair) (θ : ℂ) (a b : ℕ) (z : ℂ) :
    EuclideanSpace ℂ (Fin ((a+1)*(b+1))) :=
  WithLp.toLp 2 (fun i =>
    let k := (finProdFinEquiv : Fin (a+1) × Fin (b+1) ≃ _).symm i
    entireMonomial L θ a b k.1 k.2 z)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem analyticVector_smooth (L : PeriodPair) (θ : ℂ) (a b : ℕ) :
    ContDiff ℂ ∞ (analyticVector L θ a b) := by
  apply (contDiff_piLp 2).mpr
  intro i
  exact (differentiable_entireMonomial L θ a b _ _).contDiff

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem analyticVector_jet (L : PeriodPair) (θ z : ℂ) (a b t : ℕ)
    (i : Fin ((a + 1) * (b + 1))) :
    let k := (finProdFinEquiv : Fin (a+1) × Fin (b+1) ≃ _).symm i
    (((t.factorial:ℂ)⁻¹ • iteratedDeriv t (analyticVector L θ a b) z) :
        EuclideanSpace ℂ (Fin ((a+1)*(b+1)))) i =
      coeff t (analyticJet (entireMonomial L θ a b k.1 k.2) z) := by
  intro k
  rw [coeff_analyticJet]
  exact (normalized_jet_map (EuclideanSpace.proj i) _ (analyticVector_smooth L θ a b) t z).symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem analyticVector_outer (L : PeriodPair) (θ z : ℂ) (a b : ℕ) {R W : ℝ}
    (hz : ‖z‖ ≤ R) (hθ : ‖θ‖ ≤ 2) (hW : 0 ≤ W)
    (outer : ∀ u : ℂ, ‖u‖ ≤ R+1 → ‖sigma L u‖ ≤ W) (i : Fin ((a+1)*(b+1))) :
    ‖analyticVector L θ a b z i‖ ≤ W^(2*a+b)*3^a*(1+2*R)^b := by
  let k := (finProdFinEquiv : Fin (a+1) × Fin (b+1) ≃ _).symm i
  exact outer_monomial_bound L θ z (i := k.1) (j := k.2)
    (Nat.le_of_lt_succ k.1.isLt) (Nat.le_of_lt_succ k.2.isLt) hz hθ hW outer

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node_diagonal (L : PeriodPair) (z : ℂ) (V : ℂ⟦X⟧) (e t : ℕ)
    (h0 : coeff 0 V = 0) (h1 : ‖coeff 1 V‖ = 1) (sigmaLower : 1 ≤ ‖sigma L z‖) :
    1 ≤ ‖coeff t (analyticJet (sigma L) z ^ e * V ^ t)‖ := by
  rw [scaled_jet_diagonal _ _ h0, norm_mul, norm_pow,h1,one_pow,mul_one,
    coeff_zero_eq_constantCoeff_apply,map_pow,← coeff_zero_eq_constantCoeff_apply,
    coeff_analyticJet]
  simpa using one_le_pow₀ sigmaLower (n := e)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_weight_diagonal (m n : ℤ) (e t : ℕ) :
    let L := CM.equianharmonic
    let s := m*L.ω₁+n*L.ω₂
    let z := CM.hexNode+s
    1 ≤ ‖coeff t (analyticJet (sigma L) z^e * analyticJet L.weierstrassP z^t)‖ := by
  intro L s z
  have hs : s ∈ L.lattice := mem_lattice.mpr ⟨m,n,rfl⟩
  apply node_diagonal _ _ _ _ _ _ _ (CM.hex_sigma_rows m n).le
  · simp [z,L.weierstrassP_add_coe CM.hexNode ⟨s,hs⟩,CM.hex_torsion.1,L]
  · simp only [coeff_analyticJet,Nat.factorial_one,Nat.cast_one,div_one,iteratedDeriv_one,
      L.deriv_weierstrassP]
    rw [show z=CM.hexNode+s from rfl, L.derivWeierstrassP_add_coe CM.hexNode ⟨s,hs⟩]
    rcases CM.hex_torsion.2 with h|h <;> simp [L,h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_weight_diagonal (m n : ℤ) (e t : ℕ) :
    let L := CM.lemniscatic
    let s := m*L.ω₁+n*L.ω₂
    let z := L.ω₁/2+s
    let V := analyticJet (fun w => -I/4*L.derivWeierstrassP w) z
    1 ≤ ‖coeff t (analyticJet (sigma L) z^e * V^t)‖ := by
  intro L s z V
  have hs : s ∈ L.lattice := mem_lattice.mpr ⟨m,n,rfl⟩
  have hz : z ∉ L.lattice := fun q => L.ω₁_div_two_notMem_lattice (by simpa [z] using sub_mem q hs)
  have hx : L.weierstrassP z=1 := (L.weierstrassP_add_coe (L.ω₁/2) ⟨s,hs⟩).trans CM.square_torsion.1
  have hy : L.derivWeierstrassP z=0 := (L.derivWeierstrassP_add_coe (L.ω₁/2) ⟨s,hs⟩).trans
      CM.square_torsion.2
  apply node_diagonal _ _ _ _ _ _ _ (CM.square_sigma_rows m n).le
  · simp [V,hy]
  · change ‖coeff 1 (analyticJet _ z)‖=1
    simp only [coeff_analyticJet,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one]
    rw [((hasDerivAt_derivWeierstrassP L hz).const_mul (-I/4)).deriv,hx,CM.square_invariants.1]
    norm_num [norm_mul,norm_div]

end GammaMeasure

end
end

-- 来源单元：GammaChartMatrix
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Complex NumberField Finset PowerSeries LSG.Weierstrass

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chartJet {K : Type*} [Field K] [CharZero K] (hex sign : Bool)
    (row : ℤ) (p : Fin 2 → K) (i j t : ℕ) : K :=
  if hex then hexRawJet row (if sign then 1 else -1) (p 0) (p 1) i j t
  else squareRawJet row (p 0) (p 1) i j t

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chartMatrix {K : Type*} [Field K] [CharZero K] (hex sign : Bool) (a b M T : ℕ)
    (p : Fin 2 → K) : Matrix (Fin ((a+1)*(b+1))) (Fin (T*M)) K :=
  jetMatrixByOrder (a := a) (b := b) (Matrix.of (fun j k =>
    chartJet hex sign ((j.1.val:ℤ)-(M/2:ℕ)) p k.1 k.2 j.2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart_matrix_rank {K : Type*} [Field K] [CharZero K] (φ : K →+* ℂ)
    (hex sign : Bool) {a b M T : ℕ} (p : Fin 2 → K) (hne : p 0 ≠ 0)
    (hm : M ≤ b) (cutoff : 4 * a * b + 3 * b < M * T) :
    (chartMatrix hex sign a b M T p).rank = (a+1)*(b+1) := by
  rw [chartMatrix,jetMatrixByOrder_rank]
  cases hex
  · exact square_raw_rank φ _ (matrix_rows M) _ _ hne hm cutoff
  · apply hex_raw_rank φ _ (matrix_rows M) _ _ _ _ hne hm cutoff
    cases sign <;> norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart_matrix_apply {K : Type*} [Field K] [CharZero K] (hex sign : Bool)
    (a b M T : ℕ) (p : Fin 2 → K) (i : Fin ((a + 1) * (b + 1))) (t : Fin T) (r : Fin M) :
    let k := (finProdFinEquiv : JetBox a b ≃ _).symm i
    chartMatrix hex sign a b M T p i (finProdFinEquiv (t,r)) =
      chartJet hex sign ((r.val:ℤ)-(M/2:ℕ)) p k.1 k.2 t := by
  intro k
  let f : Fin T × Fin M → K := fun j => chartJet hex sign ((j.2.val:ℤ)-(M/2:ℕ)) p k.1 k.2 j.1
  change f (finProdFinEquiv.symm (finProdFinEquiv (t,r))) = f (t,r)
  rw [Equiv.symm_apply_apply]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem centered_row_bound (hex : Bool) {M : ℕ} (odd : M % 2 = 1) (i : Fin M) :
    2*|(((i.val:ℤ)-(M/2:ℕ) : ℤ):ℝ) + (if hex then 1/3 else 0)| ≤ M := by
  have hin := i.isLt
  have Msplit : (M:ℝ)=2*(↑(M/2):ℝ)+1 := by exact_mod_cast (show M=2*(M/2)+1 by omega)
  have il : 0 ≤ (i.val:ℝ) := by positivity
  have iu : (i.val:ℝ)+1 ≤ M := by exact_mod_cast hin
  suffices u : |(((i.val:ℤ)-(M/2:ℕ) : ℤ):ℝ) + (if hex then 1/3 else 0)| ≤ (M:ℝ)/2 by linarith
  apply abs_le.mpr
  simp only [Int.cast_sub,Int.cast_natCast]
  cases hex <;> simp only [Bool.false_eq_true,ite_false,ite_true,add_zero] <;> constructor <;>
      linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem affine_height_reindex {K α β : Type*} [Field K] [NumberField K]
    [Finite α] [Finite β] (e : α ≃ β) (x : β → K) :
    absAffLogHeight (x ∘ e) = absAffLogHeight x := by
  have h : affineLift (x ∘ e) = affineLift x ∘ e.optionCongr := by
    funext k; cases k <;> rfl
  unfold absAffLogHeight relAffLogHeight
  rw [h,Height.logHeight_comp_equiv]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart_matrix_height {K : Type*} [Field K] [NumberField K] (hex sign : Bool)
    (a b M T : ℕ) (odd : M % 2 = 1) (p : Fin 2 → K) (t : Fin T) (r : Fin M)
    (rs : ∀ n : ℕ, Real.log ((Icc 1 n).lcm id : ℕ) ≤ (1.03883:ℝ)*n) :
    absAffLogHeight ((chartMatrix hex sign a b M T p).col (finProdFinEquiv (t,r))) ≤
      t.val*(Real.log 4+1.03883*(1+Real.log b)) + a*(if hex then 0 else Real.log (5/4)) +
      b*(absAffLogHeight p + Real.log (3*((M:ℝ)+4))) := by
  let row := (r.val:ℤ)-(M/2:ℕ)
  let raw (k : JetBox a b) := chartJet hex sign row p k.1 k.2 t
  have eqn : (chartMatrix hex sign a b M T p).col (finProdFinEquiv (t,r)) =
      raw ∘ finProdFinEquiv.symm := funext (fun _ => chart_matrix_apply ..)
  rw [eqn,affine_height_reindex]
  have u := centered_row_bound hex odd r
  cases hex
  · apply square_column_height row p _ _ a b _ rs
    simpa [row] using u
  · simpa [raw,chartJet] using hex_column_height row sign p _ (by simpa [row] using u) a b t rs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart_matrix_arch {K : Type*} [Field K] [CharZero K] (φ : K →+* ℂ)
    (hex sign : Bool) (a b M T : ℕ) (odd : M % 2 = 1) (p : Fin 2 → K)
    (near : ∀ i, ‖φ (p i)‖ ≤ 4) (t : Fin T) (r : Fin M) (k : Fin ((a + 1) * (b + 1))) :
    ‖φ (chartMatrix hex sign a b M T p k (finProdFinEquiv (t,r)))‖ ≤
      4^t.val * ((if hex then 1 else (5/4:ℝ))^a * (4*((M:ℝ)+4))^b) := by
  let u := (finProdFinEquiv : JetBox a b ≃ _).symm k
  let row := (r.val:ℤ)-(M/2:ℕ)
  have rb := centered_row_bound hex odd r
  rw [chart_matrix_apply]; change ‖φ (chartJet hex sign row p u.1 u.2 t)‖ ≤ _
  have B : 1 ≤ ((M:ℝ)+4)*4 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hy := pow_le_pow_right₀ B (Nat.le_of_lt_succ u.2.isLt)
  have hx := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5/4) (Nat.le_of_lt_succ u.1.isLt)
  cases hex
  · simp only [chartJet,Bool.false_eq_true,ite_false,square_raw_map]
    apply (square_raw_arch row _ _ _ 4 (by norm_num) (near 0) (near 1)
      (by simpa [row] using rb) u.1 u.2 t).trans
    rw [mul_comm (4:ℝ) (M+4)]
    gcongr
  · simp only [chartJet,ite_true,one_pow,one_mul,hex_raw_map]
    apply (hex_raw_arch row _ _ _ _ 4 (by norm_num) (by cases sign <;> simp) (near 0) (near 1)
      (by simpa [row] using rb) u.1 u.2 t).trans
    rw [mul_comm (4:ℝ) (M+4)]
    gcongr



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart_matrix_disk_entry {K : Type*} [Field K] [CharZero K] (hex sign : Bool)
    {a b M W T : ℕ} [NeZero M] [NeZero T] (odd : M % 2 = 1) (p : Fin 2 → K)
    {i : ℤ × ℤ} (hi : i ∈ diskColumns hex M W) {l : ℕ} (hl : l < T)
    (k : Fin ((a + 1) * (b + 1))) :
    let u := (finProdFinEquiv : JetBox a b ≃ _).symm k
    chartMatrix hex sign a b M T p k (diskJetIndex M T i l) =
      chartJet hex sign i.2 p u.1 u.2 l := by
  have limits := mem_Icc.mp (mem_product.mp (mem_filter.mp hi).1).2
  have pos : 0 ≤ i.2+(M/2:ℕ) := by omega
  have lt : (i.2+(M/2:ℕ)).toNat < M := by omega
  rw [diskJetIndex,chart_matrix_apply]
  dsimp only [Fin.ofNat]
  rw [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt lt,Int.toNat_of_nonneg pos]
  simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chartPeriods (hex : Bool) : PeriodPair := if hex then CM.equianharmonic else CM.lemniscatic

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chartOmega (hex : Bool) : ℝ := if hex then CM.omegaRho else CM.varpi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chartTheta (hex : Bool) : ℂ :=
  if hex then CM.etaRho/(CM.omegaRho:ℂ) else (Real.pi:ℂ)/(CM.varpi:ℂ)^2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chartBeta (hex : Bool) : ℂ := (Real.pi:ℂ)/(chartOmega hex:ℂ)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chartWeight (hex : Bool) (a b : ℕ) (z : ℂ) (t l : ℕ) : ℂ :=
  let L := chartPeriods hex
  let V := if hex then analyticJet L.weierstrassP z
           else analyticJet (fun w => -I/4 * L.derivWeierstrassP w) z
  coeff t (analyticJet (sigma L) z ^ (2*a+b) * V^l)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart_diagonal (hex : Bool) {a b M W : ℕ} {s : ℤ × ℤ}
    (hs : s ∈ diskColumns hex M W) (t : ℕ) :
    1 ≤ ‖chartWeight hex a b (columnNode hex (chartOmega hex) s) t t‖ := by
  obtain ⟨m,hm⟩ := column_translate_exists hex hs
  rcases s with ⟨j,n⟩
  cases hex
  · simp only [Bool.false_eq_true,ite_false,sub_zero] at hm
    subst j
    simp only [chartOmega,Bool.false_eq_true,ite_false,square_column_translate]
    exact square_weight_diagonal m n _ t
  · simp only [ite_true] at hm
    subst j
    simp only [chartOmega,ite_true,hex_column_translate]
    exact hex_weight_diagonal m n _ t



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart_matrix_node_error {K : Type*} [Field K] [CharZero K] (φ : K →+* ℂ)
    (hex sign : Bool) {a b M W T : ℕ} [NeZero M] [NeZero T] (odd : M % 2 = 1)
    (p : Fin 2 → K) {s : ℤ × ℤ} (hs : s ∈ diskColumns hex M W) {t : ℕ} (ht : t < T)
    (k : Fin ((a + 1) * (b + 1))) (B R δ : ℝ)
    (sgn : hex = true → CM.equianharmonic.derivWeierstrassP CM.hexNode =
      (if sign then (1 : ℂ) else -1) * I)
    (par : ∀ i, ‖φ (p i)‖ ≤ 4) (hβ : ‖chartBeta hex‖ ≤ 4) (hθ : ‖chartTheta hex‖ ≤ 4)
    (dx : ‖chartBeta hex - φ (p 0)‖ ≤ δ) (dy : ‖chartTheta hex - φ (p 1)‖ ≤ δ)
    (node : ‖columnNode hex (chartOmega hex) s‖ + 1 ≤ R) (hB : 0 ≤ B)
    (bound : ∀ w : ℂ, ‖w‖≤R → ‖sigma (chartPeriods hex) w‖≤B) :
    let z := columnNode hex (chartOmega hex) s
    let F := analyticVector (chartPeriods hex) (chartTheta hex) a b
    ‖(((t.factorial:ℂ)⁻¹ • iteratedDeriv t F z) : EuclideanSpace ℂ _) k -
      ∑ l ∈ range (t+1), chartWeight hex a b z t l *
        φ (chartMatrix hex sign a b M T p k (diskJetIndex M T s l))‖ ≤
      (8/7)*64^t*B^(2*a+b)*((if hex then 1 else (5/4:ℝ))^a*b*(4*(M+4:ℝ))^b)*δ := by
  dsimp only
  rw [analyticVector_jet]
  let u := (finProdFinEquiv : JetBox a b ≃ _).symm k
  have xi := Nat.le_of_lt_succ u.1.isLt
  have yi := Nat.le_of_lt_succ u.2.isLt
  have sumEq :
      (∑ l ∈ range (t+1), chartWeight hex a b (columnNode hex (chartOmega hex) s) t l *
        φ (chartMatrix hex sign a b M T p k (diskJetIndex M T s l))) =
      ∑ l ∈ range (t+1), chartWeight hex a b (columnNode hex (chartOmega hex) s) t l *
        φ (chartJet hex sign s.2 p u.1 u.2 l) := by
    apply sum_congr rfl
    intro l hl
    rw [chart_matrix_disk_entry hex sign odd p hs ((Nat.le_of_lt_succ (mem_range.mp
        hl)).trans_lt ht)]
  rw [sumEq]
  obtain ⟨m,hm⟩ := column_translate_exists hex hs
  rcases s with ⟨j,n⟩
  have limits := mem_Icc.mp (mem_product.mp (mem_filter.mp hs).1).2
  let row : Fin M := ⟨(n+(M/2:ℕ)).toNat, by dsimp at limits; omega⟩
  have er : (row.val:ℤ)-(M/2:ℕ)=n := by dsimp [row] at *; omega
  have nr := centered_row_bound hex odd row
  rw [er] at nr
  cases hex
  · simp only [Bool.false_eq_true,ite_false,sub_zero] at hm
    subst j
    simp only [chartOmega,Bool.false_eq_true,ite_false,square_column_translate,chartJet,
      square_raw_map] at node ⊢
    exact square_node_error m n xi yi t _ _ _ _ _ _ hβ hθ (par 0) (par 1) dx dy
      (by simpa using nr) node hB bound
  · simp only [ite_true] at hm
    subst j
    have mapped : φ (if sign then (1:K) else -1) = (if sign then (1:ℂ) else -1) := by
      cases sign <;> simp
    simp only [chartOmega,ite_true,hex_column_translate,chartJet,hex_raw_map,mapped,
      one_pow,one_mul] at node ⊢
    apply hex_node_error m n (if sign then 1 else -1) (sgn rfl)
      (by cases sign <;> norm_num) xi yi t _ _ B R (M:ℝ) δ hβ hθ (par 0) (par 1) dx dy
      (by simpa using nr) node hB bound

end GammaMeasure

end
end

-- 来源单元：GammaDiskDifferences
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def latticeSquare (hex : Bool) (v : ℤ × ℤ) : ℤ :=
  v.1^2 + v.2^2 - (if hex then v.1*v.2 else 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def translateIndex (hex : Bool) (i : ℤ × ℤ) : ℤ × ℤ :=
  ((i.1+(if hex then i.2 else 0))/2,i.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem translateIndex_recovers (hex : Bool) {M W : ℕ} {i : ℤ × ℤ}
    (hi : i ∈ diskColumns hex M W) :
    i.1 = 2*(translateIndex hex i).1 - (if hex then i.2 else 0)+1 := by
  obtain ⟨m,hm⟩ := column_translate_exists hex hi
  simp only [translateIndex]
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem translateIndex_injective (hex : Bool) {M W : ℕ} :
    Set.InjOn (translateIndex hex) (diskColumns hex M W : Set (ℤ × ℤ)) := by
  intro i hi j hj e
  have ex := congrArg Prod.fst e
  have ey := congrArg Prod.snd e
  change i.2 = j.2 at ey
  have a := translateIndex_recovers hex hi
  have b := translateIndex_recovers hex hj
  exact Prod.ext (by rw [a,b,ex,ey]) ey

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem difference_injection (hex : Bool) {M W : ℕ} (s : ℤ × ℤ) :
    Set.InjOn (fun i => translateIndex hex i-translateIndex hex s)
      (diskColumns hex M W : Set (ℤ × ℤ)) := by
  intro _ hi _ hj h
  exact translateIndex_injective hex hi hj (sub_left_inj.mp h)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem difference_norm (hex : Bool) {M W : ℕ} {s i : ℤ × ℤ}
    (hs : s ∈ diskColumns hex M W) (hi : i ∈ diskColumns hex M W) (ω : ℝ) :
    ‖columnNode hex ω i-columnNode hex ω s‖^2 =
      ω^2*(latticeSquare hex (translateIndex hex i-translateIndex hex s):ℝ) := by
  have ei := translateIndex_recovers hex hi
  have es := translateIndex_recovers hex hs
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  cases hex <;> simp only [Bool.false_eq_true,ite_false,ite_true,sub_zero] at ei es <;>
    simp only [latticeSquare,Prod.fst_sub,Prod.snd_sub,Int.cast_sub,Int.cast_add,Int.cast_mul,
      Int.cast_pow,columnNode,ordinate,nodeScale,ite_true,Bool.false_eq_true,ite_false,
      Int.cast_one,Int.cast_ofNat,sub_zero]
  · rw [ei,es]
    push_cast
    change _ = ω^2*((_ - _)^2 + ((i.2:ℝ)-s.2)^2)
    ring
  · rw [ei,es]
    push_cast
    change _ = ω^2*((_ - _)^2 + ((i.2:ℝ)-s.2)^2 - (_ - _)*((i.2:ℝ)-s.2))
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def shortLatticeVectors (hex : Bool) : Finset (ℤ × ℤ) :=
  ((Icc (-16) 16) ×ˢ (Icc (-16) 16)).filter (fun v =>
    1 ≤ latticeSquare hex v ∧ latticeSquare hex v ≤ 64)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem short_vector_complete (hex : Bool) (v : ℤ × ℤ) :
    v ∈ shortLatticeVectors hex ↔ v ≠ 0 ∧ latticeSquare hex v ≤ 64 := by
  have lower (ne : v ≠ 0) : 1 ≤ latticeSquare hex v := by
    apply lattice_step
    by_contra! h
    exact ne (Prod.ext h.1 h.2)
  have twice : v.1^2+v.2^2 ≤ 2*latticeSquare hex v := by
    cases hex <;> simp [latticeSquare] <;> nlinarith [sq_nonneg (v.1-v.2),sq_nonneg
        v.1,sq_nonneg v.2]
  simp only [shortLatticeVectors,mem_filter,mem_product,mem_Icc]
  constructor
  · rintro ⟨_,h⟩
    exact ⟨fun e => by subst v; cases hex <;> norm_num [latticeSquare] at h, h.2⟩
  · rintro ⟨ne,le⟩
    refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,lower ne,le⟩ <;>
      nlinarith [sq_nonneg v.1,sq_nonneg v.2,sq_nonneg (v.1-8),sq_nonneg (v.1+8),
        sq_nonneg (v.2-8),sq_nonneg (v.2+8)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def latticeSpacing (hex : Bool) : ℝ := if hex then Real.sqrt 3/2 else 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem spacing_pos (hex : Bool) : 0 < latticeSpacing hex := by cases hex <;> simp [latticeSpacing]




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem difference_count_radius (hex : Bool) (I : Finset (ℤ × ℤ)) {R : ℝ}
    (hr : 0 < R) (nonzero : (0 : ℤ × ℤ) ∉ I)
    (radius : ∀ i ∈ I, (latticeSquare hex i : ℝ) ≤ R ^ 2) :
    (I.card:ℝ)+1 ≤ Real.pi/latticeSpacing hex*(R+9/10)^2 := by
  let offset := fun j : ℤ => if hex then (j:ℝ)/2 else 0
  have small : latticeSpacing hex ≤ 1 := by
    cases hex
    · norm_num [latticeSpacing]
    · simp only [latticeSpacing,ite_true]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  have count := lattice_disk_count (insert 0 I) offset hr (spacing_pos hex) small (by
    intro i hi
    have bound : (latticeSquare hex i:ℝ) ≤ R^2 := by
      rcases mem_insert.mp hi with h|h
      · subst i; cases hex <;> simpa [latticeSquare] using sq_nonneg R
      · exact radius i h
    apply le_trans _ bound
    cases hex
    · simp [latticeSquare,latticeSpacing,offset]
    · simp [latticeSquare,latticeSpacing,offset]
      nlinarith only [show Real.sqrt 3 ^2 * (i.2:ℝ)^2 = 3*(i.2:ℝ)^2 by
        rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]])
  simpa [nonzero] using count
end GammaMeasure

end
end

-- 来源单元：GammaChartScalars
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Real

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gamma_chord (x y a b : ℝ) (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1) :
    Gamma (a * x + b * y) ≤ a * Gamma x + b * Gamma y :=
  convexOn_Gamma.2 (x := x) (y := y) hx hy ha hb hs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gamma_lower_chord {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    1 ≤ (1 + x * (1 - x)) * x * Gamma x := by
  have h := gamma_chord (x + 1) (x + 1 + 1) x (1 - x)
    (by linarith) (by linarith) hx.le (by linarith) (by ring)
  rw [show x * (x + 1) + (1 - x) * (x + 1 + 1) = 2 by ring,
    show Gamma 2 = 1 by simp,
    Gamma_add_one (by linarith : x + 1 ≠ 0), Gamma_add_one hx.ne'] at h
  linarith only [h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gamma_upper_chord {x : ℝ} (hx : 0 < x) (hu : x ≤ 1 / 2) :
    x * Gamma x ≤ 1 - 2 * x + x * sqrt π := by
  have h := gamma_chord 1 (1 / 2 + 1) (1 - 2 * x) (2 * x)
    (by norm_num) (by norm_num) (by linarith) (by linarith) (by ring)
  rw [show (1 - 2 * x) * 1 + 2 * x * (1 / 2 + 1) = x + 1 by ring,
    Gamma_add_one hx.ne', Gamma_one, Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Gamma_one_half_eq] at h
  linarith only [h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart_period_bounds (hex : Bool) :
    2 ≤ chartOmega hex ∧ 6 * chartOmega hex / π < 8 := by
  have sp := Real.sq_sqrt Real.pi_pos.le
  have s2 := Real.sq_sqrt (show 0 ≤ 2 * π by positivity)
  have upper : sqrt π < 9 / 5 := by nlinarith [pi_lt_d4, sqrt_nonneg π]
  cases hex
  · change 2 ≤ Gamma (1 / 4) ^ 2 / (2 * sqrt (2 * π)) ∧ _
    change _ ∧ 6 * (Gamma (1 / 4) ^ 2 / (2 * sqrt (2 * π))) / π < 8
    have lo := gamma_lower_chord (x := 1 / 4) (by norm_num) (by norm_num)
    have hi := gamma_upper_chord (x := 1 / 4) (by norm_num) (by norm_num)
    have g1 : (33 / 10 : ℝ) ≤ Gamma (1 / 4) := by linarith
    have g2 : Gamma (1 / 4) ≤ 4 := by linarith
    have z1 : 2 < sqrt (2 * π) := by nlinarith [sqrt_nonneg (2 * π), pi_gt_three]
    have z2 : sqrt (2 * π) < 13 / 5 := by nlinarith [pi_lt_d4]
    constructor
    · apply (le_div_iff₀ (by positivity)).2
      nlinarith [pow_le_pow_left₀ (by norm_num) g1 2]
    · rw [div_lt_iff₀ pi_pos, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ (Gamma_pos_of_pos (by norm_num)).le g2 2,
        mul_lt_mul_of_pos_left z1 pi_pos, pi_gt_three]
  · change 2 ≤ Gamma (1 / 3) ^ 3 / (2 * π) ∧ _
    change _ ∧ 6 * (Gamma (1 / 3) ^ 3 / (2 * π)) / π < 8
    have lo := gamma_lower_chord (x := 1 / 3) (by norm_num) (by norm_num)
    have hi := gamma_upper_chord (x := 1 / 3) (by norm_num) (by norm_num)
    have g1 : (12 / 5 : ℝ) ≤ Gamma (1 / 3) := by linarith
    have g2 : Gamma (1 / 3) ≤ 14 / 5 := by linarith
    constructor
    · apply (le_div_iff₀ (by positivity)).2
      nlinarith [pow_le_pow_left₀ (by norm_num) g1 3, pi_lt_d4]
    · rw [div_lt_iff₀ pi_pos, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ (Gamma_pos_of_pos (by norm_num)).le g2 3,
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) pi_gt_three.le 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem spacing_bounds (hex : Bool) :
    3 / 4 ≤ latticeSpacing hex ∧ latticeSpacing hex ≤ 1 := by
  cases hex <;> simp only [latticeSpacing, Bool.false_eq_true, ↓reduceIte]
  · norm_num
  · constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), sqrt_nonneg 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem theta_product_scalars {s : ℝ} (hs : 3 / 4 ≤ s) (hu : s ≤ 1) :
    2 / (1 - exp (-π * s)) < 3 ∧
      1 / 2 < 2 * exp (-π * s / 4) * (1 - 3 * exp (-2 * π * s) /
        (1 - exp (-2 * π * s))) := by
  have hp : 2 < π * s := by nlinarith [mul_le_mul_of_nonneg_left hs pi_pos.le, pi_gt_three]
  have hm : exp (-π * s) < 1 / 3 := by
    rw [neg_mul, exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (π * s)]
  have hq : exp (-2 * π * s) < 1 / 16 := by
    rw [show -2 * π * s = -(2 * π * s) by ring, exp_neg,
      inv_lt_comm₀ (exp_pos _) (by norm_num)]
    have h4 : 16 < exp 4 := by
      calc
        (16 : ℝ) = 2 ^ 4 := by norm_num
        _ < exp 1 ^ 4 := pow_lt_pow_left₀ exp_one_gt_two (by norm_num) (by norm_num)
        _ = exp 4 := by simp
    nlinarith [exp_lt_exp.mpr (show 4 < 2 * π * s by linarith)]
  have hw : 1 / 3 < exp (-π * s / 4) := by
    rw [show -π * s / 4 = -(π * s / 4) by ring, exp_neg]
    apply (lt_inv_comm₀ (by norm_num) (exp_pos _)).2
    have h := exp_lt_exp.mpr (show π * s / 4 < 1 by
      nlinarith [mul_le_mul_of_nonneg_left hu pi_pos.le, pi_lt_four])
    norm_num
    exact h.trans exp_one_lt_three
  have frac : 3 * exp (-2 * π * s) / (1 - exp (-2 * π * s)) < 1 / 5 :=
    (div_lt_iff₀ (by linarith)).2 (by linarith)
  constructor
  · exact (div_lt_iff₀ (by linarith)).2 (by linarith)
  · nlinarith [mul_lt_mul_of_pos_left (show (4 : ℝ) / 5 <
      1 - 3 * exp (-2 * π * s) / (1 - exp (-2 * π * s)) by linarith only [frac])
      (exp_pos (-π * s / 4))]

end GammaMeasure

end
end

-- 来源单元：GammaUniformTiles
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure.UniformLaw
open Complex Finset Real

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rowOffset (hex : Bool) : ℝ := if hex then latticeSpacing hex / 3 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem off_bounds (hex : Bool) :
    0 ≤ rowOffset hex ∧ rowOffset hex ≤ latticeSpacing hex/3 := by
  have := spacing_pos hex
  cases hex <;> simp only [rowOffset, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tile_components (hex : Bool) (s n : ℤ) :
    (columnNode hex 1 (s,n)).re = s/2 ∧
    (columnNode hex 1 (s,n)).im = latticeSpacing hex*n + rowOffset hex := by
  constructor <;> cases hex <;> simp [columnNode,nodeScale,ordinate,latticeSpacing,rowOffset] <;>
    ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def inTile (hex : Bool) (i : ℤ × ℤ) (z : ℂ) : Prop :=
  |z.re - (columnNode hex 1 i).re| ≤ 1/2 ∧
    |z.im - (columnNode hex 1 i).im| ≤ latticeSpacing hex/2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def padding (hex : Bool) : ℝ := Real.sqrt (1 + latticeSpacing hex^2)/2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tile_distance {hex : Bool} {i : ℤ × ℤ} {z : ℂ} (h : inTile hex i z) :
    ‖z-columnNode hex 1 i‖ ≤ padding hex := by
  have v := spacing_pos hex
  obtain ⟨hx,hy⟩ := h
  have x2 := sq_le_sq.mpr (hx.trans_eq (abs_of_pos (by norm_num)).symm)
  have y2 := sq_le_sq.mpr (hy.trans_eq (abs_of_pos (by positivity)).symm)
  have eqn := Complex.sq_norm (z-columnNode hex 1 i)
  rw [Complex.normSq_apply] at eqn
  simp only [sub_re, sub_im] at eqn
  dsimp [padding]
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + latticeSpacing hex^2),
    sqrt_nonneg (1 + latticeSpacing hex^2)]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem inside_tiles (hex : Bool) (k W : ℕ) {z : ℂ}
    (disk : ‖z‖ ≤ (W : ℝ) / 2 - padding hex)
    (strip : |z.im| ≤ (k : ℝ) * latticeSpacing hex) :
    ∃ i ∈ diskColumns hex (2 * k + 1) W, inTile hex i z := by
  let v := latticeSpacing hex
  let off := rowOffset hex
  let n := round ((z.im-off)/v)
  let parity : ℤ := (1 - (if hex then n else 0)) % 2
  let j := round (z.re - (parity:ℝ)/2)
  let s := 2*j + parity
  have vp : 0 < v := spacing_pos hex
  have ⟨op,ou⟩ : 0 ≤ off ∧ off ≤ v/3 := off_bounds _
  have yn : |z.im-(v*n+off)| ≤ v/2 := by
    have rr := abs_sub_round ((z.im-off)/v)
    have ident : z.im-(v*n+off) = (((z.im-off)/v)-n)*v := by field_simp; ring
    rw [ident,abs_mul,abs_of_pos vp]
    linarith [mul_le_mul_of_nonneg_right rr vp.le]
  have xn : |z.re - (s:ℝ)/2| ≤ 1/2 := by
    have rr := abs_sub_round (z.re - (parity:ℝ)/2)
    convert rr using 2
    dsimp [s]; push_cast; ring
  have tile : inTile hex (s,n) z := by
    simpa only [inTile, (tile_components hex s n).1,(tile_components hex s n).2] using
      And.intro xn yn
  have node : ‖columnNode hex 1 (s,n)‖ ≤ (W:ℝ)/2 := by
    have tr := norm_sub_le z (z-columnNode hex 1 (s,n))
    rw [sub_sub_cancel] at tr
    linarith [tile_distance tile]
  have horizontal : -(W:ℤ) ≤ s ∧ s ≤ W := by
    have side := (Complex.abs_re_le_norm (columnNode hex 1 (s,n))).trans node
    rw [(tile_components hex s n).1, abs_le] at side
    constructor
    · exact_mod_cast (by linarith : -(W:ℝ) ≤ (s:ℝ))
    · exact_mod_cast (by linarith : (s:ℝ) ≤ W)
  have vertical : -(k:ℤ) ≤ n ∧ n ≤ k := by
    obtain ⟨yl,yu⟩ := abs_le.mp yn
    obtain ⟨sl,su⟩ := abs_le.mp strip
    have lo : -(k:ℝ)-1 < n := by
      apply lt_of_mul_lt_mul_left (a := v)
      · dsimp [v] at *
        nlinarith
      · positivity
    have hi : (n:ℝ) < (k:ℝ)+1 := by
      apply lt_of_mul_lt_mul_left (a := v)
      · dsimp [v] at *
        nlinarith
      · positivity
    have l : -(k:ℤ)-1 < n := by exact_mod_cast lo
    have u : n < (k:ℤ)+1 := by exact_mod_cast hi
    omega
  refine ⟨(s,n),?_,tile⟩
  simp only [diskColumns,mem_filter,mem_product,mem_Icc,show (2*k+1)/2 = k by omega]
  refine ⟨⟨horizontal,vertical⟩,?_,?_⟩
  · dsimp [s,parity]; omega
  · have en := column_node_norm_sq hex 1 (s,n)
    simp only [one_pow,one_mul] at en
    have upper := pow_le_pow_left₀ (norm_nonneg _) node 2
    exact_mod_cast (by nlinarith : (diskEnergy hex s n:ℝ) ≤ 9*(W:ℝ)^2)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tiles_inside (hex : Bool) (k W : ℕ) {i : ℤ × ℤ}
    (mem : i ∈ diskColumns hex (2 * k + 1) W) {z : ℂ} (tile : inTile hex i z) :
    ‖z‖ ≤ (W:ℝ)/2 + padding hex ∧
      |z.im| ≤ (k : ℝ) * latticeSpacing hex + latticeSpacing hex/2 + rowOffset hex := by
  constructor
  · have node := column_node_in_disk hex zero_le_one mem
    have tr := norm_add_le (z-columnNode hex 1 i) (columnNode hex 1 i)
    rw [sub_add_cancel] at tr
    linarith [tile_distance tile]
  · obtain ⟨_,rows⟩ := mem_product.mp (mem_filter.mp mem).1
    have yr := mem_Icc.mp rows
    rw [show (2*k+1)/2=k by omega] at yr
    have rn : |(i.2:ℝ)| ≤ k := by exact_mod_cast (abs_le.mpr yr : |i.2| ≤ (k:ℤ))
    have v := spacing_pos hex
    have o := (off_bounds hex).1
    have tr := abs_add_le (z.im - (columnNode hex 1 i).im) ((columnNode hex 1 i).im)
    rw [sub_add_cancel] at tr
    have c := (tile_components hex i.1 i.2).2
    have loc := tile.2
    have b := abs_add_le (latticeSpacing hex*i.2) (rowOffset hex)
    rw [abs_mul, abs_of_pos v, abs_of_nonneg o] at b
    rw [c] at tr loc
    linarith [mul_le_mul_of_nonneg_left rn v.le]

end GammaMeasure.UniformLaw

end
end

-- 来源单元：GammaUniformArea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure.UniformLaw
open Finset Real Set MeasureTheory
open scoped Interval

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def clipArea (R h : ℝ) :=
  let u := arcsin (h/R)
  R^2*(2*u + sin (2*u))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def region (R h : ℝ) : Set (ℝ × ℝ) :=
  regionBetween (fun y => -chord R y) (chord R) (Set.Icc (-h) h)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem region_area {R h : ℝ} (rp : 0 < R) (hp : 0 ≤ h) (cap : h ≤ R) :
    (volume.prod volume) (region R h) = ENNReal.ofReal (clipArea R h) := by
  have c : Continuous (chord R) := by unfold chord; fun_prop
  have id : ((chord R) - fun y => -chord R y) = fun y => 2*chord R y := by
    ext y; simp; ring
  rw [region, volume_regionBetween_eq_integral (μ := volume) (f := fun y => -chord R y)
    c.neg.continuousOn.integrableOn_Icc
    c.continuousOn.integrableOn_Icc measurableSet_Icc (fun y _ => by
      have := sqrt_nonneg (R^2-y^2); dsimp [chord]; linarith)]
  congr 1
  rw [id, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -h ≤ h)]
  exact (chord_integrals rp hp cap).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rect (hex : Bool) (i : ℤ × ℤ) : Set (ℝ × ℝ) :=
  let w := columnNode hex 1 i
  Set.Icc (w.im-latticeSpacing hex/2) (w.im+latticeSpacing hex/2) ×ˢ
    Set.Icc (w.re-1/2) (w.re+1/2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rect_area (hex : Bool) (i : ℤ × ℤ) :
    (volume.prod volume) (rect hex i) = ENNReal.ofReal (latticeSpacing hex) := by
  rw [rect, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  norm_num [show ∀ a b : ℝ, a+b/2-(a-b/2)=b from fun _ _ => by ring]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clipped_count_lower (hex : Bool) (k W : ℕ) {R h : ℝ}
    (rp : 0 < R) (hp : 0 ≤ h) (cap : h ≤ R)
    (radius : R ≤ (W : ℝ) / 2 - padding hex) (rows : h ≤ (k : ℝ) * latticeSpacing hex) :
    clipArea R h ≤ (diskColumns hex (2*k+1) W).card * latticeSpacing hex := by
  let I := diskColumns hex (2*k+1) W
  have incl : region R h ⊆ ⋃ i ∈ I, rect hex i := by
    rintro ⟨y,x⟩ ⟨⟨lo,hi⟩,xl,xh⟩
    let z : ℂ := ⟨x,y⟩
    have yc : |y| ≤ R := (abs_le.mpr ⟨lo,hi⟩).trans cap
    have sq : 0 ≤ R^2-y^2 := by
      have := sq_le_sq.mpr (yc.trans_eq (abs_of_pos rp).symm)
      linarith
    have xc : |x| ≤ chord R y := abs_le.mpr ⟨xl.le,xh.le⟩
    have xs := sq_le_sq.mpr (xc.trans_eq (abs_of_nonneg (sqrt_nonneg _)).symm)
    have norm : ‖z‖ ≤ R := by
      have eqn := Complex.sq_norm z
      change ‖z‖^2=x*x+y*y at eqn
      change x^2 ≤ (sqrt (R^2-y^2))^2 at xs
      nlinarith [Real.sq_sqrt sq]
    obtain ⟨i,mem,hz⟩ := inside_tiles hex k W (z := z) (norm.trans radius)
      ((abs_le.mpr ⟨lo,hi⟩).trans rows)
    refine mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨mem, ?_⟩⟩
    have ⟨a,b⟩ := abs_le.mp hz.1
    have ⟨c,d⟩ := abs_le.mp hz.2
    change (_ ≤ y ∧ y ≤ _) ∧ (_ ≤ x ∧ x ≤ _)
    change _ ≤ x - _ at a
    change x - _ ≤ _ at b
    change _ ≤ y - _ at c
    change y - _ ≤ _ at d
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have bound := (measure_mono (μ := volume.prod volume) incl).trans
    (measure_biUnion_finset_le I (rect hex))
  simp only [rect_area, Finset.sum_const, nsmul_eq_mul, region_area rp hp cap] at bound
  have := spacing_pos hex
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity :
    0 ≤ (I.card:ℝ)*latticeSpacing hex)).1
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact bound


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rectOpen (hex : Bool) (i : ℤ × ℤ) : Set (ℝ × ℝ) :=
  let w := columnNode hex 1 i
  Ioo (w.im-latticeSpacing hex/2) (w.im+latticeSpacing hex/2) ×ˢ
    Ioo (w.re-1/2) (w.re+1/2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rectOpen_area (hex : Bool) (i : ℤ × ℤ) :
    (volume.prod volume) (rectOpen hex i) = ENNReal.ofReal (latticeSpacing hex) := by
  rw [rectOpen, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  norm_num [show ∀ a b : ℝ, a+b/2-(a-b/2)=b from fun _ _ => by ring]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interior_disjoint (hex : Bool) (k W : ℕ) :
    Set.PairwiseDisjoint (diskColumns hex (2*k+1) W : Set (ℤ × ℤ)) (rectOpen hex) := by
  intro i hi j hj ne
  apply Set.disjoint_left.mpr
  rintro ⟨y,x⟩ ⟨⟨yi,iy⟩,xi,ix⟩ ⟨⟨yj,jy⟩,xj,jx⟩
  have parI := (Finset.mem_filter.mp hi).2.1
  have parJ := (Finset.mem_filter.mp hj).2.1
  obtain ⟨xi',yi'⟩ := tile_components hex i.1 i.2
  obtain ⟨xj',yj'⟩ := tile_components hex j.1 j.2
  change (columnNode hex 1 i).im - _ < y at yi
  change y < (columnNode hex 1 i).im + _ at iy
  change (columnNode hex 1 j).im - _ < y at yj
  change y < (columnNode hex 1 j).im + _ at jy
  rw [yi'] at yi iy
  rw [yj'] at yj jy
  have v := spacing_pos hex
  have low : (i.2:ℝ) < (j.2:ℝ)+1 := by
    apply lt_of_mul_lt_mul_left (a := latticeSpacing hex) <;> nlinarith
  have high : (j.2:ℝ) < (i.2:ℝ)+1 := by
    apply lt_of_mul_lt_mul_left (a := latticeSpacing hex) <;> nlinarith
  have low' : i.2 < j.2+1 := by exact_mod_cast low
  have high' : j.2 < i.2+1 := by exact_mod_cast high
  have eqy : i.2=j.2 := by omega
  change (columnNode hex 1 i).re - _ < x at xi
  change x < (columnNode hex 1 i).re + _ at ix
  change (columnNode hex 1 j).re - _ < x at xj
  change x < (columnNode hex 1 j).re + _ at jx
  rw [xi'] at xi ix
  rw [xj'] at xj jx
  have lx : i.1 < j.1 + 2 := by exact_mod_cast (by linarith : (i.1:ℝ) < (j.1:ℝ)+2)
  have ux : j.1 < i.1 + 2 := by exact_mod_cast (by linarith : (j.1:ℝ) < (i.1:ℝ)+2)
  rw [eqy] at parI
  exact ne (Prod.ext (by omega) eqy)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem open_tiles_subset (hex : Bool) (k W : ℕ) {R h : ℝ}
    (radius : (W : ℝ) / 2 + padding hex < R)
    (rows : (k : ℝ) * latticeSpacing hex + latticeSpacing hex / 2 + rowOffset hex ≤ h) :
    (⋃ i ∈ diskColumns hex (2*k+1) W, rectOpen hex i) ⊆ region R h := by
  rintro ⟨y,x⟩ mem
  obtain ⟨i,mem⟩ := mem_iUnion.mp mem
  obtain ⟨ok,⟨⟨yl,yh⟩,xl,xh⟩⟩ := mem_iUnion.mp mem
  let z : ℂ := ⟨x,y⟩
  have tile : inTile hex i z := by
    change (columnNode hex 1 i).im - _ < y at yl
    change y < (columnNode hex 1 i).im + _ at yh
    change (columnNode hex 1 i).re - _ < x at xl
    change x < (columnNode hex 1 i).re + _ at xh
    change |x-_| ≤ _ ∧ |y-_| ≤ _
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨disk,strip⟩ := tiles_inside hex k W ok tile
  have norm := disk.trans_lt radius
  have sq := pow_lt_pow_left₀ norm (norm_nonneg z) (by decide : 2 ≠ 0)
  have eqn := Complex.sq_norm z
  change ‖z‖^2=x*x+y*y at eqn
  have xx : x^2 < R^2-y^2 := by linarith only [sq,eqn]
  have side : |x| < chord R y := (Real.lt_sqrt (abs_nonneg x)).2 (by simpa using xx)
  exact ⟨abs_le.mp (strip.trans rows),abs_lt.mp side⟩



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clipped_count_upper (hex : Bool) (k W : ℕ) {R h : ℝ}
    (rp : 0 < R) (hp : 0 ≤ h) (cap : h ≤ R)
    (radius : (W : ℝ) / 2 + padding hex < R)
    (rows : (k : ℝ) * latticeSpacing hex + latticeSpacing hex / 2 + rowOffset hex ≤ h) :
    (diskColumns hex (2*k+1) W).card * latticeSpacing hex ≤ clipArea R h := by
  let I := diskColumns hex (2*k+1) W
  have incl := open_tiles_subset hex k W radius rows
  have comparison := measure_mono (μ := volume.prod volume) incl
  rw [measure_biUnion_finset (interior_disjoint hex k W)
    (fun i _ => measurableSet_Ioo.prod measurableSet_Ioo),region_area rp hp cap] at comparison
  simp only [rectOpen_area, Finset.sum_const, nsmul_eq_mul] at comparison
  have normed := ENNReal.toReal_mono ENNReal.ofReal_ne_top comparison
  have ar : 0 ≤ clipArea R h := by
    rw [clipArea, ← (chord_integrals rp hp cap).1]
    apply intervalIntegral.integral_nonneg (by linarith)
    intro x _
    exact mul_nonneg (by norm_num) (sqrt_nonneg _)
  simpa [ENNReal.toReal_mul, (spacing_pos hex).le, ar] using normed


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def weight (p : ℝ × ℝ) := p.1^2+p.2^2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem weight_box_integrable {a b c d : ℝ} :
    IntegrableOn weight (Set.Icc a b ×ˢ Set.Icc c d) (volume.prod volume) := by
  apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  unfold weight
  fun_prop

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem weighted_box (y x v : ℝ) (vp : 0 < v) :
    ∫ p in Ioo (y-v/2) (y+v/2) ×ˢ Ioo (x-1/2) (x+1/2),
      weight p ∂volume.prod volume = v*(y^2+x^2+(1+v^2)/12) := by
  have integ : IntegrableOn weight
      (Ioo (y-v/2) (y+v/2) ×ˢ Ioo (x-1/2) (x+1/2)) (volume.prod volume) :=
    weight_box_integrable.mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [setIntegral_prod _ integ]
  have inner (w : ℝ) : (∫ u in Ioo (x-1/2) (x+1/2), weight (w,u)) = w^2 + x^2 + 1/12 := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : x-1/2 ≤ x+1/2)]
    change (∫ u in x-1/2..x+1/2, w^2+u^2) = _
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((show Continuous (fun z : ℝ => z^2) by fun_prop).intervalIntegrable ..),
      intervalIntegral.integral_const,integral_pow]
    simp only [smul_eq_mul, Nat.reduceAdd, Nat.cast_ofNat]
    ring
  simp_rw [inner]
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : y-v/2 ≤ y+v/2)]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    intervalIntegrable_const, intervalIntegral.integral_add
      ((show Continuous (fun z : ℝ => z^2) by fun_prop).intervalIntegrable ..)
      intervalIntegrable_const,
    integral_pow, intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul, Nat.reduceAdd, Nat.cast_ofNat]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem region_integrable {R h : ℝ} (rp : 0 ≤ R) :
    IntegrableOn weight (region R h) (volume.prod volume) := by
  apply (weight_box_integrable (a := -h) (b := h) (c := -R) (d := R)).mono_set
  rintro ⟨y,x⟩ ⟨hy,xl,xu⟩
  have ch : chord R y ≤ R := sqrt_le_iff.mpr ⟨rp, by linarith [sq_nonneg y]⟩
  exact ⟨hy, by dsimp at xl xu ch ⊢; exact ⟨by linarith,by linarith⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def clipMoment (R h : ℝ) :=
  let u := arcsin (h/R)
  R^4*(u + sin (2*u)/3 - sin (4*u)/12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem region_moment {R h : ℝ} (rp : 0 < R) (hp : 0 ≤ h) (cap : h ≤ R) :
    (∫ p in region R h, weight p ∂volume.prod volume) = clipMoment R h := by
  classical
  have ct : Continuous (chord R) := by unfold chord; fun_prop
  have meas : MeasurableSet (region R h) :=
    measurableSet_regionBetween ct.neg.measurable ct.measurable measurableSet_Icc
  rw [← integral_indicator meas,
    integral_prod _ ((integrable_indicator_iff meas).2 (region_integrable rp.le))]
  have slice (y : ℝ) :
      (∫ x : ℝ, (region R h).indicator weight (y,x)) =
        (Set.Icc (-h) h).indicator (chordEnergy R) y := by
    by_cases hy : y ∈ Set.Icc (-h) h
    · rw [Set.indicator_of_mem hy]
      let w := chord R y
      have pos : 0 ≤ w := sqrt_nonneg _
      have eqn : (fun x : ℝ => (region R h).indicator weight (y,x)) =
          (Ioo (-w) w).indicator (fun x => y^2+x^2) := by
        funext x
        by_cases hx : x ∈ Ioo (-w) w
        · exact (Set.indicator_of_mem (show (y,x) ∈ region R h from ⟨hy,hx⟩) _).trans
            (Set.indicator_of_mem hx (fun x : ℝ => y^2+x^2)).symm
        · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (by
            exact fun m => hx m.2 : (y,x) ∉ region R h)]
      rw [eqn,integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : -w ≤ w), intervalIntegral.integral_add
          intervalIntegrable_const
          ((show Continuous (fun z : ℝ => z^2) by fun_prop).intervalIntegrable ..),
        intervalIntegral.integral_const,integral_pow]
      change _ = 2*w^3/3+2*y^2*w
      simp only [smul_eq_mul, Nat.reduceAdd, Nat.cast_ofNat]
      ring
    · rw [Set.indicator_of_notMem hy]
      have eqn (x : ℝ) : (region R h).indicator weight (y,x) = 0 :=
        Set.indicator_of_notMem (fun (m : (y,x) ∈ region R h) => hy m.1) _
      simp_rw [eqn]
      simp
  simp_rw [slice]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -h ≤ h)]
  exact (chord_integrals rp hp cap).2



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clipped_node_energy_upper (hex : Bool) (k W : ℕ) {R h : ℝ}
    (rp : 0 < R) (hp : 0 ≤ h) (cap : h ≤ R)
    (radius : (W : ℝ) / 2 + padding hex < R)
    (rows : (k : ℝ) * latticeSpacing hex + latticeSpacing hex / 2 + rowOffset hex ≤ h) :
    let I := diskColumns hex (2*k+1) W
    latticeSpacing hex * ((∑ i ∈ I, ‖columnNode hex 1 i‖^2) +
      I.card*((1+latticeSpacing hex^2)/12)) ≤ clipMoment R h := by
  intro I
  have incl := open_tiles_subset hex k W radius rows
  have reg := region_integrable (h := h) rp.le
  have cmp := setIntegral_mono_set reg (Filter.Eventually.of_forall
    (fun p => (by dsimp [weight]; positivity : 0 ≤ weight p))) incl.eventuallySubset
  change (∫ z in ⋃ i ∈ I, rectOpen hex i, weight z ∂volume.prod volume) ≤ _ at cmp
  rw [region_moment rp hp cap, integral_biUnion_finset I (s := rectOpen hex)
    (fun i _ => measurableSet_Ioo.prod measurableSet_Ioo) (interior_disjoint hex k W)
    (fun i _ => weight_box_integrable.mono_set (Set.prod_mono Ioo_subset_Icc_self
      Ioo_subset_Icc_self))] at cmp
  change (∑ i ∈ I, ∫ p in rectOpen hex i, weight p ∂volume.prod volume) ≤ _ at cmp
  have each (i : ℤ × ℤ) : (∫ p in rectOpen hex i, weight p ∂volume.prod volume) =
      latticeSpacing hex * (‖columnNode hex 1 i‖^2 + (1+latticeSpacing hex^2)/12) := by
    rw [rectOpen,weighted_box _ _ _ (spacing_pos hex),Complex.sq_norm]
    simp only [Complex.normSq_apply]
    ring
  simpa only [each, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] using cmp

end GammaMeasure.UniformLaw

end
end

-- 来源单元：GammaDiskOrder
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Finset Real

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lengthOrder (hex : Bool) (I : Finset (ℤ × ℤ)) : Fin I.card ≃ I :=
  let e : Fin I.card ≃ I := (I.equivFin).symm
  (Tuple.sort (fun j => latticeSquare hex (e j))).trans e

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthOrder_mono (hex : Bool) (I : Finset (ℤ × ℤ)) :
    Monotone (fun j => latticeSquare hex (lengthOrder hex I j)) := by
  exact Tuple.monotone_sort (fun j : Fin I.card => latticeSquare hex ((I.equivFin.symm j):ℤ × ℤ))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthOrder_count (hex : Bool) (I : Finset (ℤ × ℤ)) (j : Fin I.card) (a : ℤ) :
    j.val < (I.filter (fun i => latticeSquare hex i ≤ a)).card ↔
      latticeSquare hex (lengthOrder hex I j) ≤ a := by
  let e := lengthOrder hex I
  have count : (univ.filter (fun k : Fin I.card => latticeSquare hex (e k) ≤ a)).card =
      (I.filter (fun i => latticeSquare hex i ≤ a)).card := by
    apply Finset.card_bij (fun x _ => (e x).val)
    · intro x hx; exact mem_filter.mpr ⟨(e x).property,(mem_filter.mp hx).2⟩
    · intro i _ j _ he; exact e.injective (Subtype.ext he)
    · intro y hy
      obtain ⟨mem,le⟩ := mem_filter.mp hy
      refine ⟨e.symm ⟨y,mem⟩,?_,?_⟩ <;> simp [le]
  rw [←count]
  exact Tuple.lt_card_le_iff_apply_le_of_monotone (lengthOrder_mono hex I)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def orderedRadius (hex : Bool) (I : Finset (ℤ × ℤ)) (j : Fin I.card) : ℝ :=
  sqrt (latticeSquare hex (lengthOrder hex I j):ℝ)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ordered_radius_lower (hex : Bool) (I : Finset (ℤ × ℤ)) (hI : (0 : ℤ × ℤ) ∉ I)
    (j : Fin I.card) :
    sqrt (((j.val:ℝ)+2)/(π/latticeSpacing hex)) - 9/10 ≤ orderedRadius hex I j := by
  let v := lengthOrder hex I j
  have nz : (v:ℤ × ℤ) ≠ 0 := fun eq => hI (eq ▸ v.property)
  have pos : 1 ≤ latticeSquare hex v := by
    apply lattice_step
    by_contra! h
    exact nz (Prod.ext h.1 h.2)
  have rp : 0 < orderedRadius hex I j := Real.sqrt_pos.mpr (by exact_mod_cast (by omega :
      0<latticeSquare hex v))
  let A := I.filter (fun u => latticeSquare hex u ≤ latticeSquare hex v)
  have idx : j.val < A.card := (lengthOrder_count hex I j _).mpr le_rfl
  have sq := Real.sq_sqrt (by exact_mod_cast (by omega : 0 ≤ latticeSquare hex v) :
      (0:ℝ)≤latticeSquare hex v)
  have count := difference_count_radius hex A rp (fun h => hI (mem_filter.mp h).1) (by
    intro i hi
    change _ ≤ sqrt (latticeSquare hex v:ℝ)^2
    rw [sq]
    exact_mod_cast (mem_filter.mp hi).2)
  have bound : (j.val:ℝ)+2 ≤ π/latticeSpacing hex*(orderedRadius hex I j+9/10)^2 := by
    have d : (j.val:ℝ)+1 ≤ A.card := by exact_mod_cast idx
    linarith
  apply sub_le_iff_le_add.mpr
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (div_pos Real.pi_pos (spacing_pos hex))]
  linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ordered_short_prefix (hex : Bool) (I : Finset (ℤ × ℤ)) (hI : (0 : ℤ × ℤ) ∉ I)
    (j : Fin I.card) :
    let S := shortLatticeVectors hex
    if h : j.val < S.card then
      orderedRadius hex S ⟨j.val,h⟩ ≤ orderedRadius hex I j
    else 8 < orderedRadius hex I j := by
  intro S
  let b := latticeSquare hex (lengthOrder hex I j)
  have idx : j.val < (I.filter (fun u => latticeSquare hex u ≤ b)).card :=
    (lengthOrder_count hex I j b).mpr le_rfl
  have cnt (le : b≤64) : j.val < (S.filter (fun u => latticeSquare hex u ≤ b)).card := by
    apply idx.trans_le
    apply Finset.card_le_card
    intro u hu
    obtain ⟨mem,ub⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨(short_vector_complete hex u).mpr ⟨fun eq => hI (eq ▸ mem),
      ub.trans le⟩,ub⟩
  split
  · rename_i h
    apply Real.sqrt_le_sqrt
    apply Int.cast_le.mpr
    by_cases le : b≤64
    · exact (lengthOrder_count hex S ⟨j.val,h⟩ b).mp (cnt le)
    · exact ((short_vector_complete hex _).mp (lengthOrder hex S ⟨j.val,h⟩).property).2.trans
        (by omega)
  · rename_i h
    have neg : ¬ b≤64 := fun le => h ((cnt le).trans_le (Finset.card_filter_le ..))
    have high : (64:ℝ)<(b:ℝ) := by exact_mod_cast (by omega : 64<b)
    change 8 < sqrt (b:ℝ)
    exact Real.lt_sqrt_of_sq_lt (by linarith)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tailRadius (hex : Bool) (x : ℝ) : ℝ :=
  max 8 (sqrt ((x+1)/(π/latticeSpacing hex))-9/10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailRadius_monotone (hex : Bool) : Monotone (tailRadius hex) := by
  intro x y h
  unfold tailRadius
  gcongr
  exact div_pos Real.pi_pos (spacing_pos hex) |>.le

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ordered_tail (hex : Bool) (I : Finset (ℤ × ℤ)) (hI : (0 : ℤ × ℤ) ∉ I)
    (j : Fin I.card) (beyond : (shortLatticeVectors hex).card ≤ j.val) :
    tailRadius hex ((j.val:ℝ)+1) ≤ orderedRadius hex I j := by
  have short := ordered_short_prefix hex I hI j
  simp only [Nat.not_lt.mpr beyond,↓reduceDIte] at short
  apply max_le short.le
  simpa only [add_assoc,one_add_one_eq_two] using ordered_radius_lower hex I hI j





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem forward_lattice_tail (hex : Bool) (I : Finset (ℤ × ℤ)) (hI : (0 : ℤ × ℤ) ∉ I)
    (cut n : ℕ) (start : (shortLatticeVectors hex).card ≤ cut) (stop : cut + n ≤ I.card)
    (F : ℝ → ℝ) (mono : MonotoneOn F (Set.Ici 8)) :
    (∫ x : ℝ in (cut:ℝ)..((cut:ℝ)+n), F (tailRadius hex x)) ≤
      ∑ i : Fin n, F (orderedRadius hex I ⟨cut+i.val,by omega⟩) := by
  have floor (x : ℝ) : 8 ≤ tailRadius hex x := by
    unfold tailRadius
    exact le_max_left _ _
  have h : Monotone (fun x => F (tailRadius hex x)) := by
    intro x y le
    exact mono (floor x) (floor y) (tailRadius_monotone hex le)
  have b := MonotoneOn.integral_le_sum (a := n) (x₀ := (cut:ℝ))
    (h.monotoneOn (s := Set.Icc (cut:ℝ) ((cut:ℝ)+n)))
  apply b.trans
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_le_sum
  intro i _
  let j : Fin I.card := ⟨cut+i.val,by omega⟩
  have order := ordered_tail hex I hI j (by dsimp [j]; omega)
  have arg : (cut:ℝ) + ((i.val+1:ℕ):ℝ) = j.val+1 := by simp [j]; ring
  change F (tailRadius hex _) ≤ F (orderedRadius hex I j)
  rw [arg]
  exact mono (floor _) ((floor _).trans order) order
end GammaMeasure

end
end

-- 来源单元：GammaTailIntegral
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Real Set
open scoped Interval

inductive TailMoment | logarithm | reciprocal | reciprocalSquare

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def TailMoment.weight (mode : TailMoment) (u : ℝ) : ℝ := match mode with
  | .logarithm => log u
  | .reciprocal => 1/u
  | .reciprocalSquare => 1/u^2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def TailMoment.primitive (mode : TailMoment) (c u : ℝ) : ℝ := match mode with
  | .logarithm => u^2*(log u/2-1/4)+c*u*(log u-1)
  | .reciprocal => u+c*log u
  | .reciprocalSquare => log u-c/u

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weighted_primitive (mode : TailMoment) {u : ℝ} (hu : 0 < u) (c : ℝ) :
    HasDerivAt (mode.primitive c) ((u+c)*mode.weight u) u := by
  have x := hasDerivAt_id u
  have logx := Real.hasDerivAt_log hu.ne'
  have con (z : ℝ) := hasDerivAt_const u z
  cases mode
  · convert ((x.pow 2).mul ((logx.div_const 2).sub (con (1/4)))).add
      (((con c).mul x).mul (logx.sub (con 1))) using 1
    · rfl
    change (u+c)*log u = _
    dsimp
    field_simp
    ring
  · convert x.add ((con c).mul logx) using 1
    · rfl
    change (u+c)*(1/u) = _
    field_simp
    ring
  · convert logx.sub ((con c).div x hu.ne') using 1
    · rfl
    change (u+c)*(1/u^2) = _
    dsimp
    field_simp
    ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def inverseRadius (A c x : ℝ) : ℝ := sqrt ((x+1)/A) - c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem inverse_radius_deriv {A x : ℝ} (hA : 0 < A) (hx : 0 < x + 1) (c : ℝ) :
    HasDerivAt (inverseRadius A c) ((2*A*(inverseRadius A c x+c))⁻¹) x := by
  have pos := div_pos hx hA
  convert ((((hasDerivAt_id x).add_const 1).div_const A).sqrt pos.ne').sub_const c using 1
  · rfl
  simp only [mul_comm, inverseRadius, div_eq_mul_inv, sub_add_cancel, mul_inv_rev, mul_one,
      id_eq]
  exact mul_assoc ..

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem radial_integral (mode : TailMoment) {A c a b : ℝ} (hA : 0 < A) (hc : 0 ≤ c)
    (hab : a ≤ b) (ha : 0 < inverseRadius A c a) :
    let u := inverseRadius A c
    (∫ x in a..b, mode.weight (u x)) = 2*A*(mode.primitive c (u b)-mode.primitive c (u a)) := by
  intro u
  have mono : Monotone u := by
    intro x y h
    dsimp [u,inverseRadius]; gcongr
  have positive (x : ℝ) (hx : x ∈ uIcc a b) : 0<u x := ha.trans_le (mono ((uIcc_of_le hab ▸ hx).1))
  have der (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun y => 2*A*mode.primitive c (u y)) (mode.weight (u x)) x := by
    have hux := positive x hx
    have pos : 0<x+1 := by
      have hs : 0 < sqrt ((x+1)/A) := by change 0 < sqrt ((x+1)/A)-c at hux; linarith
      exact (div_pos_iff_of_pos_right hA).mp (Real.sqrt_pos.mp hs)
    have nonzero : u x+c ≠ 0 := by linarith
    convert (((weighted_primitive mode hux c).comp x (inverse_radius_deriv hA pos c)).const_mul
        (2*A)) using 1
    · rfl
    change _ = 2*A*((u x+c)*mode.weight (u x)*(2*A*(u x+c))⁻¹)
    field_simp
  have continuity : ContinuousOn (fun x => mode.weight (u x)) (uIcc a b) := by
    have cu : Continuous u := by change Continuous (fun x : ℝ => sqrt ((x+1)/A)-c); fun_prop
    cases mode
    · exact cu.continuousOn.log (fun x hx => (positive x hx).ne')
    · exact continuousOn_const.div cu.continuousOn (fun x hx => (positive x hx).ne')
    · exact continuousOn_const.div (cu.pow 2).continuousOn (fun x hx =>
      pow_ne_zero 2 (positive x hx).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der continuity.intervalIntegrable]
  ring



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clipped_tail_integral (mode : TailMoment) (hex : Bool) {a b : ℝ} (hab : a ≤ b) :
    let A := π/latticeSpacing hex
    let c : ℝ := 9/10
    let mid := min (max (A*(8+c)^2-1) a) b
    let u := inverseRadius A c
    (∫ x in a..b, mode.weight (tailRadius hex x)) =
      (mid-a)*mode.weight 8 +
        if mid=b then 0 else 2*A*(mode.primitive c (u b)-mode.primitive c (u mid)) := by
  intro A c mid u
  have ha : 0<A := div_pos Real.pi_pos (spacing_pos hex)
  have hc : 0≤c := by norm_num [c]
  let cross := A*(8+c)^2-1
  have lo : a ≤ mid := le_min (le_max_right _ _) hab
  have hi : mid≤b := min_le_right _ _
  have base (x : ℝ) (hx : x≤cross) : tailRadius hex x = 8 := by
    apply max_eq_left
    apply sub_le_iff_le_add.mpr
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,(div_le_iff₀ ha).mpr ?_⟩
    change x≤A*(8+c)^2-1 at hx
    change x+1≤(8+c)^2*A
    linarith
  have high (x : ℝ) (hx : cross≤x) : 8≤u x := by
    apply le_sub_iff_add_le.mpr
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ ha).mpr
    change A*(8+c)^2-1≤x at hx
    linarith
  have continuousW : ContinuousOn (fun x => mode.weight (tailRadius hex x)) Set.univ := by
    have h : Continuous (tailRadius hex) := by unfold tailRadius; fun_prop
    have pos (x : ℝ) : 0 < tailRadius hex x := lt_of_lt_of_le (by norm_num : (0:ℝ)<8)
        (le_max_left _ _)
    cases mode
    · exact h.continuousOn.log (fun x _ => (pos x).ne')
    · exact continuousOn_const.div h.continuousOn (fun x _ => (pos x).ne')
    · exact continuousOn_const.div (h.pow 2).continuousOn (fun x _ => pow_ne_zero 2 (pos x).ne')
  have continuousF := continuousOn_univ.mp continuousW
  rw [← intervalIntegral.integral_add_adjacent_intervals (continuousF.intervalIntegrable a mid)
    (continuousF.intervalIntegrable mid b)]
  congr 1
  · by_cases e : a=mid
    · rw [←e]; simp
    · have xle : mid ≤ cross := by
        apply (min_le_left ..).trans
        apply max_le le_rfl
        by_contra! hx
        exact e (by change a=min (max cross a) b; rw [max_eq_right hx.le,min_eq_left hab])
      rw [intervalIntegral.integral_congr (g := fun _ => mode.weight 8)
        (fun x hx => by rw [base x (((Set.uIcc_of_le lo ▸ hx).2).trans xle)])]
      simp
  · split
    · next e => rw [e]; simp
    · next e =>
        have eqn : mid = max cross a := min_eq_left (by
          by_contra! gt
          exact e (min_eq_right gt.le))
        have hmid : cross ≤ mid := eqn ▸ le_max_left _ _
        rw [intervalIntegral.integral_congr (g := fun x => mode.weight (u x)) (fun x hx => by
          change mode.weight (max 8 (u x)) = _
          rw [max_eq_right (high x (hmid.trans ((Set.uIcc_of_le hi ▸ hx).1)))])]
        exact radial_integral mode ha hc hi (lt_of_lt_of_le (by norm_num) (high mid hmid))
end GammaMeasure

end
end

-- 来源单元：GammaNeighborSums
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Finset Real Set
open scoped Interval

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def TailMoment.sign (mode : TailMoment) : ℝ := match mode with
  | .logarithm => 1
  | _ => -1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signed_weight_mono (mode : TailMoment) :
    MonotoneOn (fun x => mode.sign*mode.weight x) (Ici 1) := by
  intro x hx y _ h
  have pos : 0<x := lt_of_lt_of_le zero_lt_one hx
  cases mode
  · simpa [TailMoment.sign,TailMoment.weight] using Real.log_le_log pos h
  · simpa [TailMoment.sign,TailMoment.weight] using neg_le_neg (one_div_le_one_div_of_le pos h)
  · simpa [TailMoment.sign,TailMoment.weight] using
      neg_le_neg (one_div_le_one_div_of_le (sq_pos_of_pos pos) (pow_le_pow_left₀ pos.le h 2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ordered_radius_one (hex : Bool) (I : Finset (ℤ × ℤ)) (hI : (0 : ℤ × ℤ) ∉ I)
    (j : Fin I.card) : 1 ≤ orderedRadius hex I j := by
  let v := lengthOrder hex I j
  have ne : (v:ℤ × ℤ) ≠ 0 := fun eq => hI (eq ▸ v.property)
  have lo : 1 ≤ latticeSquare hex v := by
    apply lattice_step
    by_contra! h
    exact ne (Prod.ext h.1 h.2)
  apply Real.le_sqrt_of_sq_le
  norm_num
  exact_mod_cast lo




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem neighbor_sum_estimate (hex : Bool) (I : Finset (ℤ × ℤ))
    (hI : (0 : ℤ × ℤ) ∉ I) (mode : TailMoment) :
    let S := shortLatticeVectors hex
    let cut := min I.card S.card
    (∑ j : Fin cut, mode.sign*mode.weight
      (orderedRadius hex S ⟨j.val,j.isLt.trans_le (min_le_right ..)⟩)) +
      mode.sign*(∫ x in (cut:ℝ)..(I.card:ℝ), mode.weight (tailRadius hex x)) ≤
      ∑ j : Fin I.card, mode.sign*mode.weight (orderedRadius hex I j) := by
  intro S cut
  let n := I.card-cut
  have hc : cut ≤ I.card := min_le_left ..
  have hS : cut ≤ S.card := min_le_right ..
  have len : cut+n=I.card := by dsimp [n]; omega
  let F := fun x => mode.sign*mode.weight x
  let g (j : Fin (cut+n)) := F (orderedRadius hex I (j.cast len))
  have splitSum : (∑ j : Fin I.card, F (orderedRadius hex I j)) = ∑ j, g j := by
    apply Fintype.sum_equiv (finCongr len.symm)
    intro j; rfl
  change _ ≤ ∑ j : Fin I.card, F (orderedRadius hex I j)
  rw [splitSum,Fin.sum_univ_add]
  apply add_le_add
  · apply sum_le_sum
    intro j _
    let i : Fin I.card := ⟨j,j.isLt.trans_le hc⟩
    have bounds := ordered_short_prefix hex I hI i
    have small : i.val < (shortLatticeVectors hex).card := j.isLt.trans_le hS
    simp only [small,↓reduceDIte] at bounds
    have nonzero : (0:ℤ × ℤ) ∉ S := fun h => ((short_vector_complete hex 0).mp h).1 rfl
    exact signed_weight_mono mode (ordered_radius_one hex S nonzero _) (ordered_radius_one hex I
        hI _) bounds
  · by_cases e : n=0
    · have stop : cut=I.card := by omega
      simp [e,stop]
    · have large : S.card ≤ cut := by dsimp [n,cut] at *; omega
      have z := forward_lattice_tail hex I hI cut n large len.le F
        ((signed_weight_mono mode).mono (Ici_subset_Ici.mpr (by norm_num)))
      rw [show (cut:ℝ)+n = (I.card:ℝ) by exact_mod_cast len] at z
      change (∫ x in (cut:ℝ)..(I.card:ℝ), mode.sign * mode.weight (tailRadius hex x)) ≤ _ at z
      rw [intervalIntegral.integral_const_mul] at z
      apply z.trans_eq
      apply sum_congr rfl
      intro j _
      apply congrArg F
      apply congrArg (orderedRadius hex I)
      apply Fin.ext
      simp [Fin.natAdd]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nodeDifferences (hex : Bool) (M W : ℕ) (s : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  ((diskColumns hex M W).erase s).image (fun i => translateIndex hex i-translateIndex hex s)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node_differences_card (hex : Bool) {M W : ℕ} {s : ℤ × ℤ}
    (hs : s ∈ diskColumns hex M W) :
    (nodeDifferences hex M W s).card = (diskColumns hex M W).card-1 := by
  rw [nodeDifferences,card_image_of_injOn,card_erase_of_mem hs]
  exact (difference_injection hex s).mono (Finset.erase_subset ..)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node_differences_nonzero (hex : Bool) {M W : ℕ} {s : ℤ × ℤ}
    (hs : s ∈ diskColumns hex M W) : (0:ℤ × ℤ) ∉ nodeDifferences hex M W s := by
  intro h
  obtain ⟨i,hi,e⟩ := mem_image.mp h
  obtain ⟨ne,mem⟩ := mem_erase.mp hi
  exact ne (translateIndex_injective hex mem hs (sub_eq_zero.mp e))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ordered_node_sum (hex : Bool) {M W : ℕ} {s : ℤ × ℤ} (hs : s ∈ diskColumns hex M W)
    (ω : ℝ) (hω : 0 < ω) (F : ℝ → ℝ) :
    let I := nodeDifferences hex M W s
    (∑ i ∈ (diskColumns hex M W).erase s, F (‖columnNode hex ω s-columnNode hex ω i‖/ω)) =
      ∑ j : Fin I.card, F (orderedRadius hex I j) := by
  intro I
  let e := lengthOrder hex I
  have sorting : (∑ j : Fin I.card, F (orderedRadius hex I j)) =
      ∑ v : I, F (sqrt (latticeSquare hex v:ℝ)) := Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [sorting]
  rw [I.sum_coe_sort (fun v : ℤ × ℤ => F (sqrt (latticeSquare hex v:ℝ)))]
  apply Finset.sum_bij (fun i _ => translateIndex hex i-translateIndex hex s)
  · intro i hi; exact mem_image_of_mem _ hi
  · intro i hi j hj eqn
    exact difference_injection hex s (mem_erase.mp hi).2 (mem_erase.mp hj).2 eqn
  · intro j hj
    obtain ⟨a,ha,e⟩ := Finset.mem_image.mp hj
    exact ⟨a,ha,e⟩
  · intro i hi
    congr 1
    have eqn := difference_norm hex hs (mem_erase.mp hi).2 ω
    rw [norm_sub_rev]
    apply (div_eq_iff hω.ne').mpr
    have nz : 0 ≤ (latticeSquare hex (translateIndex hex i-translateIndex hex s):ℝ) := by
      by_contra! neg
      linarith [mul_neg_of_pos_of_neg (sq_pos_of_pos hω) neg,sq_nonneg (‖columnNode hex ω
          i-columnNode hex ω s‖)]
    nlinarith [Real.sq_sqrt nz, mul_nonneg (Real.sqrt_nonneg
      (latticeSquare hex (translateIndex hex i-translateIndex hex s):ℝ)) hω.le,
      norm_nonneg (columnNode hex ω i-columnNode hex ω s),
      mul_le_mul_of_nonneg_right (Real.sq_sqrt nz).le (sq_nonneg ω),
      mul_le_mul_of_nonneg_right (Real.sq_sqrt nz).ge (sq_nonneg ω)]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def certificateNeighborSum (mode : TailMoment) (hex : Bool) (n : ℕ) : ℝ :=
  let S := shortLatticeVectors hex
  let cut := min n S.card
  let A := π/latticeSpacing hex
  let c : ℝ := 9/10
  let mid := min (max (A*(8+c)^2-1) (cut:ℝ)) (n:ℝ)
  let u := inverseRadius A c
  (∑ j : Fin cut, mode.weight (orderedRadius hex S ⟨j.val,j.isLt.trans_le (min_le_right ..)⟩)) +
    ((mid-cut)*mode.weight 8 + if mid=(n:ℝ) then 0
      else 2*A*(mode.primitive c (u n)-mode.primitive c (u mid)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disk_neighbor_certificate (mode : TailMoment) (hex : Bool) {M W : ℕ}
    {s : ℤ × ℤ} (hs : s ∈ diskColumns hex M W) {ω : ℝ} (hω : 0 < ω) :
    mode.sign*certificateNeighborSum mode hex ((diskColumns hex M W).card-1) ≤
      ∑ i ∈ (diskColumns hex M W).erase s,
        mode.sign*mode.weight (‖columnNode hex ω s-columnNode hex ω i‖/ω) := by
  let I := nodeDifferences hex M W s
  rw [ordered_node_sum hex hs ω hω (fun r => mode.sign*mode.weight r)]
  rw [← node_differences_card hex hs]
  have bound := neighbor_sum_estimate hex I (node_differences_nonzero hex hs) mode
  let cut := min I.card (shortLatticeVectors hex).card
  have le : (cut:ℝ) ≤ (I.card:ℝ) := by exact_mod_cast (min_le_left I.card (shortLatticeVectors
      hex).card)
  dsimp only at bound
  rw [clipped_tail_integral mode hex le,← mul_sum,← mul_add] at bound
  exact bound



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem physical_neighbor_bounds (hex : Bool) {M W : ℕ} {s : ℤ × ℤ}
    (hs : s ∈ diskColumns hex M W) {ω : ℝ} (hω : 2 ≤ ω) :
    let I := diskColumns hex M W
    let n := I.card-1
    let d := fun i => ‖columnNode hex ω s-columnNode hex ω i‖
    (n:ℝ)*log ω+certificateNeighborSum .logarithm hex n ≤ ∑ i ∈ I.erase s, log (d i) ∧
    (∑ i ∈ I.erase s, (d i)⁻¹) ≤ certificateNeighborSum .reciprocal hex n/2 ∧
    (∑ i ∈ I.erase s, ((d i)⁻¹)^2) ≤ certificateNeighborSum .reciprocalSquare hex n/4 := by
  intro I n d
  have pos : 0<ω := by linarith
  have distpos (i : ℤ × ℤ) (hi : i∈I.erase s) : 0<d i :=
    pos.trans_le (column_separation hex hs (mem_erase.mp hi).2 (mem_erase.mp hi).1.symm)
  have L := disk_neighbor_certificate .logarithm hex hs pos
  have S := disk_neighbor_certificate .reciprocal hex hs pos
  have T := disk_neighbor_certificate .reciprocalSquare hex hs pos
  change _*certificateNeighborSum _ hex n ≤ ∑ i ∈ I.erase s, _*TailMoment.weight _ (d i/ω) at L S T
  simp only [TailMoment.sign, TailMoment.weight, one_mul, neg_one_mul, sum_neg_distrib,
      neg_le_neg_iff] at L S T
  have rewriteL : (∑ i ∈ I.erase s, log (d i/ω)) = (∑ i ∈ I.erase s, log (d i))-(n:ℝ)*log ω := by
    calc
      _ = ∑ i ∈ I.erase s, (log (d i)-log ω) := sum_congr rfl (fun i hi =>
        Real.log_div (distpos i hi).ne' pos.ne')
      _ = _ := by rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem hs]
  have R : (∑ i ∈ I.erase s, 1/(d i/ω)) = ω*∑ i ∈ I.erase s, (d i)⁻¹ := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; simp [div_eq_mul_inv,mul_comm]
  have R2 : (∑ i ∈ I.erase s, 1/(d i/ω)^2) = ω^2*∑ i ∈ I.erase s, ((d i)⁻¹)^2 := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; simp [div_eq_mul_inv,mul_comm,mul_pow]
  rw [rewriteL] at L
  rw [R] at S
  rw [R2] at T
  refine ⟨by linarith,?_,?_⟩
  · have nonneg : 0 ≤ ∑ i ∈ I.erase s, (d i)⁻¹ :=
      sum_nonneg (fun i hi => inv_nonneg.mpr (distpos i hi).le)
    nlinarith [mul_le_mul_of_nonneg_right hω nonneg]
  · have nonneg : 0 ≤ ∑ i ∈ I.erase s, ((d i)⁻¹)^2 := sum_nonneg (fun i _ => sq_nonneg _)
    have scale : 4≤ω^2 := by nlinarith [sq_nonneg (ω-2)]
    nlinarith [mul_le_mul_of_nonneg_right scale nonneg]
end GammaMeasure

end
end

-- 来源单元：GammaUniformTails
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure.UniformLaw
open Real Finset MeasureTheory Set
open scoped Interval

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem density_bounds (hex : Bool) : 3 < π/latticeSpacing hex ∧
    π/latticeSpacing hex < 4 := by
  have hp := spacing_pos hex
  have lo : (4/5:ℝ) ≤ latticeSpacing hex := by
    cases hex <;> simp only [latticeSpacing, Bool.false_eq_true, ↓reduceIte]
    · norm_num
    · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  constructor
  · rw [lt_div_iff₀ hp]; linarith [(spacing_bounds hex).2, Real.pi_gt_three]
  · rw [div_lt_iff₀ hp]; linarith [Real.pi_lt_d4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem shell_small (hex : Bool) : (shortLatticeVectors hex).card ≤ 400 := by
  let S := shortLatticeVectors hex
  have nz : (0 : ℤ × ℤ) ∉ S := fun h => ((short_vector_complete hex _).1 h).1 rfl
  have pack := difference_count_radius hex S (R := 8) (by norm_num) nz (by
    intro i hi
    exact_mod_cast (by simpa using ((short_vector_complete hex _).1 hi).2 :
      latticeSquare hex i ≤ (8:ℤ)^2))
  have : (S.card:ℝ) ≤ 400 := by linarith [(density_bounds hex).2]
  exact_mod_cast this

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cut (hex : Bool) (n : ℕ) := min n (shortLatticeVectors hex).card

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sum_integral (mode : TailMoment) (hex : Bool) (n : ℕ) :
    certificateNeighborSum mode hex n =
    (∑ j : Fin (cut hex n), mode.weight (orderedRadius hex (shortLatticeVectors hex)
      ⟨j.val, j.isLt.trans_le (min_le_right ..)⟩)) +
    ∫ x in ((cut hex n : ℕ):ℝ)..(n:ℝ), mode.weight (tailRadius hex x) := by
  rw [clipped_tail_integral mode hex (by exact_mod_cast (min_le_left n _ :
    cut hex n ≤ n))]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem integral_cap {f : ℝ → ℝ} {a b B : ℝ} (h : a ≤ b) (cont : Continuous f)
    (bound : ∀ x, f x ≤ B) : (∫ x in a..b, f x) ≤ (b-a)*B := by
  simpa using intervalIntegral.integral_mono_on (μ := volume) h (cont.intervalIntegrable a b)
    (intervalIntegrable_const (c := B)) (fun x _ => bound x)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem reciprocal_sums (hex : Bool) (n : ℕ) :
    certificateNeighborSum .reciprocal hex n ≤ n/8 + 400 ∧
    certificateNeighborSum .reciprocalSquare hex n ≤ n/64 + 400 := by
  let S := shortLatticeVectors hex
  let k := cut hex n
  have kn : (k:ℝ) ≤ n := by exact_mod_cast (min_le_left .. : k ≤ n)
  have ks : (k:ℝ) ≤ 400 := by
    exact_mod_cast ((min_le_right .. : k ≤ S.card).trans (shell_small hex))
  have nz : (0:ℤ×ℤ) ∉ S := fun h => ((short_vector_complete hex _).1 h).1 rfl
  have pos (x : ℝ) : 0 < tailRadius hex x := lt_of_lt_of_le (by norm_num : (0:ℝ)<8)
    (le_max_left ..)
  have eight (x : ℝ) : 8 ≤ tailRadius hex x := le_max_left ..
  have ct : Continuous (tailRadius hex) := by unfold tailRadius; fun_prop
  have prefix_bound (f : ℝ → ℝ) (bound : ∀ r ≥ 1, f r ≤ 1) :
      (∑ j : Fin k, f (orderedRadius hex S ⟨j.val,j.isLt.trans_le (min_le_right ..)⟩)) ≤ k := by
    exact (sum_le_sum (fun j _ => bound _ (ordered_radius_one hex S nz _))).trans_eq (by simp)
  constructor
  · rw [sum_integral]
    have a := prefix_bound (fun r => 1/r) (fun r h => (div_le_one (by linarith)).2 h)
    have b := integral_cap kn (continuous_const.div ct (fun x => (pos x).ne'))
      (fun x => one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8) (eight x))
    change _ + _ ≤ _
    apply (add_le_add a b).trans
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · rw [sum_integral]
    have a := prefix_bound (fun r => 1/r^2)
      (fun r h => (div_le_one (by positivity)).2 (by nlinarith))
    have b := integral_cap kn
      (continuous_const.div (ct.pow 2) (fun x => (sq_pos_of_pos (pos x)).ne'))
      (fun x => one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8^2)
        (pow_le_pow_left₀ (by norm_num) (eight x) 2))
    apply (add_le_add a b).trans
    linarith [Nat.cast_nonneg (α := ℝ) k]




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem logarithmic_sum (hex : Bool) (n : ℕ) (hn : 400 ≤ n) :
    let c := π / latticeSpacing hex
    (n:ℝ)/2 * log (n/c) + n*(log (9/10) - 1/2) - 900 ≤
      certificateNeighborSum .logarithm hex n := by
  intro c
  obtain ⟨cl,cu⟩ : 3 < c ∧ c < 4 := density_bounds hex
  have cp : 0 < c := by linarith
  let S := shortLatticeVectors hex
  let k := cut hex n
  have ks : (k:ℝ) ≤ 400 := by
    exact_mod_cast ((min_le_right .. : k ≤ S.card).trans (shell_small hex))
  have nd : (400:ℝ) ≤ n := by exact_mod_cast hn
  have nz : (0:ℤ×ℤ) ∉ S := fun h => ((short_vector_complete hex _).1 h).1 rfl
  have pref : 0 ≤ ∑ j : Fin k, log (orderedRadius hex S ⟨j.val,
      j.isLt.trans_le (min_le_right ..)⟩) :=
    sum_nonneg (fun _ _ => log_nonneg (ordered_radius_one hex S nz _))
  let f (x : ℝ) := log (tailRadius hex x)
  let b (x : ℝ) := log (x/c)/2 + log (9/10)
  let B (x : ℝ) := x*(b x-1/2)
  have ct : Continuous f := by
    apply Continuous.log (by unfold tailRadius; fun_prop)
    exact fun x => (lt_of_lt_of_le (by norm_num : (0:ℝ)<8) (le_max_left ..)).ne'
  have fpos (x : ℝ) : 0 ≤ f x := log_nonneg
    (le_trans (by norm_num : (1:ℝ) ≤ 8) (le_max_left ..))
  have span : 0 ≤ ∫ x in (k:ℝ)..400, f x :=
    intervalIntegral.integral_nonneg ks (fun x _ => fpos x)
  have dom (x : ℝ) (hx : 400 ≤ x) : b x ≤ f x := by
    have xpos : 0 < x/c := div_pos (by linarith) cp
    have nine : 9 ≤ sqrt (x/c) := le_sqrt_of_sq_le ((le_div_iff₀ cp).2 (by linarith))
    have inc : sqrt (x/c) ≤ sqrt ((x+1)/c) := by gcongr; linarith
    have radius : (9/10)*sqrt (x/c) ≤ tailRadius hex x :=
      (by linarith : (9/10)*sqrt (x/c) ≤ sqrt ((x+1)/c) - 9/10).trans (le_max_right ..)
    have cmp := log_le_log (mul_pos (by norm_num) (sqrt_pos.mpr xpos)) radius
    rw [log_mul (by norm_num) (sqrt_pos.mpr xpos).ne',log_sqrt xpos.le] at cmp
    dsimp [b,f]; linarith
  have bcont : ContinuousOn b (uIcc 400 (n:ℝ)) := by
    apply ContinuousOn.add _ continuousOn_const
    apply ContinuousOn.div_const
    apply ContinuousOn.log (by fun_prop)
    intro x hx
    have := (uIcc_of_le nd ▸ hx).1
    exact (div_pos (by linarith) cp).ne'
  have deriv (x : ℝ) (hx : x ∈ uIcc 400 (n:ℝ)) : HasDerivAt B (b x) x := by
    have := (uIcc_of_le nd ▸ hx).1
    have xp : 0 < x := by linarith
    have der := (((((hasDerivAt_id x).div_const c).log (div_pos xp cp).ne').div_const 2
      ).add_const (log (9/10))).sub_const (1/2)
    convert (hasDerivAt_id x).mul der using 1
    · rfl
    change b x = 1*(b x-1/2) + x*((1/c/(x/c))/2)
    field_simp
    ring
  have integral := intervalIntegral.integral_mono_on (μ := volume) nd bcont.intervalIntegrable
    (ct.intervalIntegrable _ _) (fun x hx => dom x hx.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv bcont.intervalIntegrable] at integral
  have upper : log (400/c) ≤ 8 * log 2 := by
    rw [show (8:ℝ) * log 2 = log (2^8) by rw [log_pow]; norm_num]
    apply log_le_log (div_pos (by norm_num) cp)
    apply (div_le_iff₀ cp).2
    linarith
  have fixed : B 400 ≤ 900 := by
    dsimp [B,b]
    linarith [Real.log_two_lt_d9, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9/10)]
  rw [sum_integral]
  change _ ≤ _ + ∫ x in (k:ℝ)..n, f x
  rw [← intervalIntegral.integral_add_adjacent_intervals (ct.intervalIntegrable (k:ℝ) 400)
    (ct.intervalIntegrable 400 n)]
  change _ ≤ (∑ j : Fin k, log (orderedRadius hex S _)) + _
  dsimp only [B,b] at integral
  dsimp only [B,b] at fixed
  linarith

end GammaMeasure.UniformLaw

end
end

-- 来源单元：GammaUniformGeometry
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure.UniformLaw
open Real Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def innerClip (hex : Bool) := 20 + (1/2 - padding hex)/48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def outerClip (hex : Bool) := 20 + (51/100 + padding hex)/48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def innerHeight (hex : Bool) := 18*latticeSpacing hex
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def outerHeight (hex : Bool) :=
  innerHeight hex + (latticeSpacing hex/2 + rowOffset hex)/48

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem area_scale (R h : ℝ) {t : ℝ} (ht : 0 < t) :
    clipArea (t*R) (t*h) = t^2 * clipArea R h := by
  unfold clipArea
  rw [mul_div_mul_left _ _ ht.ne']
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem moment_scale (R h : ℝ) {t : ℝ} (ht : 0 < t) :
    clipMoment (t*R) (t*h) = t^4 * clipMoment R h := by
  unfold clipMoment
  rw [mul_div_mul_left _ _ ht.ne']
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clip_bounds (hex : Bool) :
    1/2 ≤ padding hex ∧ padding hex ≤ 1 ∧
    0 < innerClip hex ∧ 0 < outerClip hex ∧
    0 ≤ innerHeight hex ∧ innerHeight hex ≤ innerClip hex ∧
    0 ≤ outerHeight hex ∧ outerHeight hex ≤ outerClip hex := by
  have v := spacing_pos hex
  have vu := (spacing_bounds hex).2
  have off : 0 ≤ rowOffset hex ∧ rowOffset hex ≤ latticeSpacing hex/3 := by
    cases hex <;> simp only [rowOffset, Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith
  have sq := Real.sq_sqrt (by positivity : 0 ≤ 1 + latticeSpacing hex^2)
  have pos := sqrt_nonneg (1+latticeSpacing hex^2)
  have bound := pow_le_pow_left₀ v.le vu 2
  unfold padding innerClip outerClip outerHeight innerHeight
  unfold padding
  constructor
  · nlinarith [sq_nonneg (latticeSpacing hex)]
  constructor
  · nlinarith
  repeat' apply And.intro
  all_goals nlinarith [off.1,off.2,sq_nonneg (latticeSpacing hex)]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scaled_geometry (hex : Bool) (t : ℕ) (floor : 48 ≤ t) :
    let I := diskColumns hex (36*t+1) (40*t+1)
    let v := latticeSpacing hex
    let A₀ := clipArea (innerClip hex) (innerHeight hex)
    let A₁ := clipArea (outerClip hex) (outerHeight hex)
    let I₁ := clipMoment (outerClip hex) (outerHeight hex)
    (t:ℝ)^2*A₀ ≤ I.card*v ∧ I.card*v ≤ (t:ℝ)^2*A₁ ∧
      v * (∑ i ∈ I, ‖columnNode hex 1 i‖^2) ≤ (t:ℝ)^4*I₁ := by
  intro I v A₀ A₁ I₁
  obtain ⟨pb,pu,rp,sp,hp,hr,op,os⟩ := clip_bounds hex
  have tp : (48:ℝ) ≤ t := by exact_mod_cast floor
  have pos : (0:ℝ) < t := by linarith
  have vp := spacing_pos hex
  have off : 0 ≤ rowOffset hex := by
    unfold rowOffset
    split <;> positivity
  have radiusL : (t:ℝ)*innerClip hex ≤ ((40*t+1:ℕ):ℝ)/2-padding hex := by
    unfold innerClip
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr tp) (sub_nonneg.mpr pb)]
  have radiusU : ((40*t+1:ℕ):ℝ)/2+padding hex < (t:ℝ)*outerClip hex := by
    unfold outerClip
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr tp) (by linarith : 0 ≤ 51/100+padding hex)]
  have rowL : (t:ℝ)*innerHeight hex ≤ ((18*t:ℕ):ℝ)*latticeSpacing hex := by
    unfold innerHeight; push_cast; linarith only
  have rowU : ((18*t:ℕ):ℝ)*latticeSpacing hex+latticeSpacing hex/2+rowOffset hex ≤
      (t:ℝ)*outerHeight hex := by
    unfold outerHeight innerHeight
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr tp)
      (by linarith : 0 ≤ latticeSpacing hex/2+rowOffset hex)]
  have low := clipped_count_lower hex (18*t) (40*t+1) (mul_pos pos rp)
    (mul_nonneg pos.le hp) (mul_le_mul_of_nonneg_left hr pos.le) radiusL rowL
  have high := clipped_count_upper hex (18*t) (40*t+1) (mul_pos pos sp)
    (mul_nonneg pos.le op) (mul_le_mul_of_nonneg_left os pos.le) radiusU rowU
  have energy := clipped_node_energy_upper hex (18*t) (40*t+1) (mul_pos pos sp)
    (mul_nonneg pos.le op) (mul_le_mul_of_nonneg_left os pos.le) radiusU rowU
  rw [area_scale _ _ pos] at low high
  rw [moment_scale _ _ pos] at energy
  have indices : 2*(18*t)+1 = 36*t+1 := by omega
  rw [indices] at low high energy
  refine ⟨low,high,?_⟩
  apply le_trans _ energy
  apply mul_le_mul_of_nonneg_left _ vp.le
  apply le_add_of_nonneg_right
  positivity

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem inner_area_positive (hex : Bool) : 0 < clipArea (innerClip hex) (innerHeight hex) := by
  obtain ⟨_,_,r,_,_,_,_,_⟩ := clip_bounds hex
  have h : 0 < innerHeight hex := mul_pos (by norm_num) (spacing_pos hex)
  have u := arcsin_pos.mpr (div_pos h r)
  have upper := arcsin_le_pi_div_two (innerHeight hex / innerClip hex)
  have s := sin_nonneg_of_mem_Icc (show 2*arcsin (innerHeight hex / innerClip hex) ∈
    Set.Icc 0 π from ⟨by linarith,by linarith⟩)
  exact mul_pos (sq_pos_of_pos r) (by linarith)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scaled_mean_square (hex : Bool) (t : ℕ) (floor : 48 ≤ t) :
    let I := diskColumns hex (36*t+1) (40*t+1)
    diskMu2 I (columnNode hex 1) ≤ (t:ℝ)^2 *
      (clipMoment (outerClip hex) (outerHeight hex) /
        clipArea (innerClip hex) (innerHeight hex)) := by
  intro I
  have area := inner_area_positive hex
  obtain ⟨lo,_,energy⟩ := scaled_geometry hex t floor
  have tp : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
  have vp := spacing_pos hex
  have nc : (0:ℝ) < I.card := by
    change (t:ℝ)^2*_ ≤ (I.card:ℝ)*_ at lo
    have := (mul_pos (sq_pos_of_pos tp) area).trans_le lo
    exact (mul_pos_iff_of_pos_right vp).1 this
  have eqn (i : ℤ × ℤ) : ‖columnNode hex 1 i‖^2 ≥ 0 := sq_nonneg _
  have nn := Finset.sum_nonneg (s := I) (fun i _ => eqn i)
  unfold diskMu2
  apply (div_le_iff₀ nc).2
  rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ area]
  change (t:ℝ)^2*_ ≤ (I.card:ℝ)*_ at lo
  have scale := mul_le_mul_of_nonneg_left lo nn
  have outside := mul_le_mul_of_nonneg_right energy (Nat.cast_nonneg (α := ℝ) I.card)
  apply le_of_mul_le_mul_left (a := (t:ℝ)^2) _ (sq_pos_of_pos tp)
  nlinarith only [scale,outside]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem physical_moments (hex : Bool) (t : ℕ) (floor : 48 ≤ t) {ω : ℝ} (hp : 0 ≤ ω) :
    let I := diskColumns hex (36*t+1) (40*t+1)
    diskMu1 I (columnNode hex ω) ≤ (if hex then ω * sqrt 3 / 3 else 0) ∧
    diskMu2 I (columnNode hex ω) ≤ (ω*(t:ℝ))^2 *
      (clipMoment (outerClip hex) (outerHeight hex) /
        clipArea (innerClip hex) (innerHeight hex)) := by
  intro I
  refine ⟨disk_centroid_uniform hex hp _ _, ?_⟩
  have scaled := mul_le_mul_of_nonneg_left (scaled_mean_square hex t floor) (sq_nonneg ω)
  rw [column_second_moment] at scaled ⊢
  simpa only [one_pow, one_mul, mul_div_assoc, mul_pow, mul_assoc] using scaled


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem physical_neighbours (hex : Bool) (t : ℕ) (floor : 48 ≤ t) :
    let n := (diskColumns hex (36*t+1) (40*t+1)).card - 1
    let c := π/latticeSpacing hex
    (n:ℝ)/2 * log (n/c) + n*(log (9/10) - 1/2) - 900 ≤
      certificateNeighborSum .logarithm hex n ∧
    certificateNeighborSum .reciprocal hex n ≤ n/8 + 400 ∧
      certificateNeighborSum .reciprocalSquare hex n ≤ n/64 + 400 := by
  intro n c
  have fits : (2*0+1)^2 + (2*(18*t)+1)^2 ≤ (40*t+1)^2 := by nlinarith
  have count := strip_disk_lower hex (18*t) 0 (40*t+1) fits
  simp only [Nat.mul_zero, zero_add, Nat.mul_one, ← Nat.mul_assoc] at count
  norm_num at count
  have enough : 400 ≤ n := by dsimp [n]; omega
  exact ⟨logarithmic_sum hex n enough, reciprocal_sums hex n⟩

end GammaMeasure.UniformLaw

end
end

-- 来源单元：GammaUniformSlacks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure.UniformLaw
open Scalar Real

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def angle (hex outer : Bool) (ratio : Value) :=
  match hex, outer with
  | false, false => arcsine ratio 1.120215250 1.120215262
  | false, true => arcsine ratio 1.118350542 1.118350555
  | true, false => arcsine ratio 0.893953347 0.893953360
  | true, true => arcsine ratio 0.893426356 0.893426369

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def areaMoment (hex outer : Bool) (radius height : Value) : Value × Value :=
  let u := angle hex outer (height/radius)
  let s := sine (2*u)
  (radius^(2:ℕ) * (2*u+s), radius^(4:ℕ) * (u+s/3-sine (4*u)/12))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def spacing (hex : Bool) : Value := if hex then root 3 / 2 else 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def epsilon : Value := 1 / 48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tMax (hex : Bool) : Value := if hex then 212133 else 264576

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def geometry (hex : Bool) : Value × Value × Value :=
  let v := spacing hex
  let offset := if hex then v/3 else 0
  let pad := root (1+v^(2:ℕ))/2
  let ri := 20+(1/2-pad)*epsilon
  let ro := 20+(51/100+pad)*epsilon
  let ai := (areaMoment hex false ri (18*v)).1
  let outer := areaMoment hex true ro (18*v+(v/2+offset)*epsilon)
  (ai/v, outer.1/v, root (outer.2/ai))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry_spec (hex : Bool) :
    (geometry hex).1.val = clipArea (innerClip hex) (innerHeight hex)/latticeSpacing hex ∧
    (geometry hex).2.1.val = clipArea (outerClip hex) (outerHeight hex)/latticeSpacing hex ∧
    (geometry hex).2.2.val = sqrt (clipMoment (outerClip hex) (outerHeight hex) /
      clipArea (innerClip hex) (innerHeight hex)) := by
  have ang (outer : Bool) (x : Value) : (angle hex outer x).val = arcsin x.val := by
    cases hex <;> cases outer <;> rfl
  have sn (x : Value) : (sine x).val = sin x.val := by rfl
  have sq (x : Value) : (root x).val = sqrt x.val := by rfl
  cases hex <;>
    norm_num [geometry, areaMoment, spacing, epsilon, clipArea, clipMoment, innerClip,
      outerClip, innerHeight, outerHeight, padding, rowOffset, latticeSpacing, ang, sn, sq,
      div_eq_mul_inv]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def interpolation (hex : Bool) (nodes : Value × Value × Value) : Value × Value :=
  let v := spacing hex
  let e := epsilon
  let e2 := e^(2:ℕ)
  let N0 := nodes.1
  let N1 := nodes.2.1
  let rms := nodes.2.2
  let n0 := N0-e2
  let centroid := if hex then root 3 * e / 3 else 0
  let i1 := 20+3*e/2
  let R := 20+e/2
  let V (r : Value) := r^(2:ℕ) + 2*r*centroid + rms^(2:ℕ)
  let vs : Value := 1/320
  let gain := N0*(logarithm (80/root (V i1)) - vs*centroid -
    vs^(2:ℕ)*rms^(2:ℕ)/(2*(1-vs*R)))
  let c := piBox/v
  let X (r : Value) :=
    let per := logarithm ((1+e2/n0)*c*V r/n0)/2 + 1/2 - logarithm (9/10)
    N1*maximum per 0 + e2*(900+logarithm (6*(r+R)*tMax hex))
  let invs := (N1/8+400*e2)/2 + (N1/64+400*e2)/4
  (gain, maximum (X i1) (X (4*i1)-gain) + invs)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scalarMargins (hex : Bool) : Value × Value :=
  let e := epsilon
  let e2 := e^(2:ℕ)
  let H : Value := 1000000
  let t := tMax hex
  let x0 := H*8*48
  let x1 := H*8*t
  let a := (18/10)/54+1/x0
  let z := 4*a*54+3*54/x0+1/x0
  let b := 54*(36+e)
  let bmax := b*t
  let K := (36+e)*t+4
  let lx := if hex then 0 else logarithm (5/4)
  let rho := logarithm 4+a*lx+b*logarithm (4*K)/(8*H)
  let col := a*lx+b/8+b*logarithm (3*K)/(8*H)
  let ell := logarithm 4+rat (103883/100000)*(1+logarithm bmax)
  let q : Value := 5/4
  let cost := (1+q)*col+(z+q)*ell+q*rho*e2 +
    (1+q)*(1+e2)*logarithm ((a*x1+1)*(bmax+1))/(2*x0) + logarithm 3*e2/x0
  let sigma (r : Value) := logarithm 8*e2 + piBox*(r+e/2)^(2:ℕ)/(2*spacing hex)
  let i1 := 20+3*e/2
  let coeff := 2*a+b/(8*H)
  let growth := coeff*sigma (4*i1)+a*logarithm 3*e2 +
    b/(8*H)*logarithm (1+12*4*i1*t)*e2
  let common := coeff*sigma i1+a*lx*e2+(logarithm (8/7)+logarithm bmax)*e2/x0 +
    b*logarithm (4*K)/(8*H)*e2
  let geom := geometry hex
  let gg := interpolation hex geom
  let err := maximum (gg.2+(logarithm (2*geom.2.1*t^(2:ℕ)*x1*x1)/x0+logarithm 64)*e2)
    (z*logarithm 64*e2) + common
  (gg.1-cost-growth,(if hex then 16100 else 15200) - (8+e/H)*(cost+err))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower_of_check (a : Value) (r : ℚ) (h : a.ok && decide (r < a.lo)) : (r:ℝ) < a.val := by
  obtain ⟨ok,lower⟩ := Bool.and_eq_true_iff.mp h
  exact (by exact_mod_cast of_decide_eq_true lower : (r:ℝ) < a.lo).trans_le (a.sound ok).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_scalar_contraction : (15.87:ℝ) < (scalarMargins false).1.val := by
  exact_mod_cast lower_of_check (scalarMargins false).1 15.87 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_scalar_separation : (78.64:ℝ) < (scalarMargins false).2.val := by
  exact_mod_cast lower_of_check (scalarMargins false).2 78.64 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_scalar_contraction : (5.51:ℝ) < (scalarMargins true).1.val := by
  exact_mod_cast lower_of_check (scalarMargins true).1 5.51 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_scalar_separation : (99.99:ℝ) < (scalarMargins true).2.val := by
  exact_mod_cast lower_of_check (scalarMargins true).2 99.99 (by decide +kernel)

end GammaMeasure.UniformLaw

end
end

-- 来源单元：GammaPhysicalDeterminant
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Finset NumberField LSG.Weierstrass

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entryHeight (hex : Bool) (a b M t : ℕ) (H : ℝ) : ℝ :=
  t*(Real.log 4+1.03883*(1+Real.log b)) + a*(if hex then 0 else Real.log (5/4)) +
    b*(H+Real.log (3*((M:ℝ)+4)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entryNorm (hex : Bool) (a b M t : ℕ) : ℝ :=
  4^t*((if hex then 1 else (5/4:ℝ))^a*(4*((M:ℝ)+4))^b)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entryError (hex : Bool) (a b M t : ℕ) (B : ℝ) : ℝ :=
  (8/7)*64^t*B^(2*a+b)*((if hex then 1 else (5/4:ℝ))^a*b*(4*((M:ℝ)+4))^b)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart_disk_determinant {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) (hex sign : Bool) (p : Fin 2 → K) (hne : p 0 ≠ 0)
    {a b M W T t₀ : ℕ} [NeZero M] [NeZero T]
    (odd : M % 2 = 1) (size : 3 ≤ M) (width : M ≤ W) (vb : M ≤ b)
    (cutoff : 4 * a * b + 3 * b < M * T) (cap : M * t₀ < (a + 1) * (b + 1)) (ord : t₀ ≤ T)
    (H d Φ₀ Φ ρ R₀ R₁ B₀ B₁ Δ E₀ E₁ M₁ : ℝ)
    (height : absAffLogHeight p ≤ H) (degree : (Module.finrank ℚ K : ℝ) ≤ d)
    (posΦ : 0 ≤ Φ₀) (posρ : 0 ≤ ρ) (posE₀ : 0 ≤ E₀) (posE₁ : 0 ≤ E₁) (posM : 0 < M₁)
    (rs : ∀ n : ℕ, Real.log ((Icc 1 n).lcm id : ℕ) ≤ (1.03883:ℝ)*n)
    (hω : 2 ≤ chartOmega hex) (nNodes : 2≤(diskColumns hex M W).card)
    (inner : chartOmega hex*W/2+1 ≤ R₀) (outer : R₀<R₁)
    (sgn : hex = true → CM.equianharmonic.derivWeierstrassP CM.hexNode =
      (if sign then (1:ℂ) else -1)*Complex.I)
    (near : ∀ k, ‖φ (p k)‖ ≤ 4) (beta : ‖chartBeta hex‖ ≤ 4) (theta : ‖chartTheta hex‖ ≤ 2)
    (dx : ‖chartBeta hex-φ (p 0)‖≤Δ) (dy : ‖chartTheta hex-φ (p 1)‖≤Δ)
    (pB₀ : 0≤B₀) (pB₁ : 0≤B₁)
    (sigma₀ : ∀ z : ℂ, ‖z‖≤R₀ → ‖sigma (chartPeriods hex) z‖≤B₀)
    (sigma₁ : ∀ z : ℂ, ‖z‖≤R₁+1 → ‖sigma (chartPeriods hex) z‖≤B₁)
    (earlyH : ∀ t<t₀, entryHeight hex a b M t H ≤ Φ₀)
    (lateH : ∀ t<T, entryHeight hex a b M t H ≤ Φ)
    (earlyN : ∀ t<t₀, entryNorm hex a b M t ≤ Real.exp ρ)
    (errors : ∀ t<T, entryError hex a b M t B₀ ≤ if t<t₀ then E₀ else E₁)
    (global : B₁^(2*a+b)*3^a*(1+2*R₁)^b ≤ M₁) :
    let I := diskColumns hex M W
    let ω := chartOmega hex
    let nodes := columnNode hex ω
    let r := ω*W/2
    let n := I.card-1
    let L := (a+1)*(b+1)
    let q := ((M*t₀:ℕ):ℝ)/((L:ℝ)-(M*t₀:ℕ))
    let logs := (n:ℝ)*Real.log ω+certificateNeighborSum .logarithm hex n
    Real.exp (-(d*(Φ+q*Φ₀)+q*ρ+(1+q)*(d+1)/2*Real.log L)) ≤
      Real.exp (-diskGain I nodes r R₀ R₁*t₀)*M₁+
        Δ*(diskG0 I nodes r R₀ R₁ logs (certificateNeighborSum .reciprocal hex n)
             (certificateNeighborSum .reciprocalSquare hex n) t₀*E₀+E₁) := by
  intro I ω nodes r n L q logs
  let A := chartMatrix hex sign a b M T p
  have rank := chart_matrix_rank φ hex sign p hne vb cutoff
  have bound (t : Fin T) (j : Fin M) : absAffLogHeight (A.col (finProdFinEquiv (t,j))) ≤
      entryHeight hex a b M t.val H := by
    apply (chart_matrix_height hex sign _ _ _ _ odd p t j rs).trans
    unfold entryHeight
    gcongr
  have idxEarly (t : Fin T) (j : Fin M) (le : (finProdFinEquiv (t,j)).val < M*t₀) : t.val<t₀ := by
    change j.val+M*t.val < M*t₀ at le
    by_contra! h
    linarith [Nat.mul_le_mul_left M h]
  have inside (s : ℤ × ℤ) (hs : s ∈ I) : ‖nodes s‖≤r :=
    column_node_in_disk (ω := ω) hex (by dsimp [ω]; linarith) hs
  have dpos := (norm_nonneg _).trans dx
  apply disk_determinant_from_raw_matrix φ A rank cap ord d Φ₀ Φ ρ degree posΦ posρ _ _ _
    I nodes r R₀ R₁ logs _ _ M₁ Δ E₀ E₁ nNodes (by dsimp [r,ω]; positivity)
    inner outer dpos posE₀ posE₁ posM inside _ _ _ _
    (analyticVector (chartPeriods hex) (chartTheta hex) a b) (analyticVector_smooth ..) _
    (diskJetIndex M T) (fun s => chartWeight hex a b (nodes s)) _ _ _ _
  · rintro i early
    obtain ⟨⟨t,j⟩,rfl⟩ := finProdFinEquiv.surjective i
    exact (bound t j).trans (earlyH t (idxEarly t j early))
  · rintro i _
    obtain ⟨⟨t,j⟩,rfl⟩ := finProdFinEquiv.surjective i
    exact (bound t j).trans (lateH t t.isLt)
  · rintro i early k
    obtain ⟨⟨t,j⟩,rfl⟩ := finProdFinEquiv.surjective i
    exact (chart_matrix_arch φ hex sign _ _ _ _ odd p near t j k).trans (earlyN t (idxEarly t j
        early))
  · intro s hs i hi
    exact hω.trans (column_separation hex hs (mem_erase.mp hi).2 (mem_erase.mp hi).1.symm)
  · intro s hs; exact (physical_neighbor_bounds hex hs hω).1
  · intro s hs; exact (physical_neighbor_bounds hex hs hω).2.1
  · intro s hs; exact (physical_neighbor_bounds hex hs hω).2.2
  · intro z hz k; exact (analyticVector_outer _ _ _ _ _ hz.le theta pB₁ sigma₁ k).trans global
  · intro s _ l hl; exact index_before_cut ord s hl
  · exact fun i h => disk_supplies_later_pivots hex odd size width i h
  · intro s hs t _; exact chart_diagonal hex hs t
  · intro s hs t ht k
    apply (chart_matrix_node_error φ hex sign odd p hs ht k B₀ R₀ Δ sgn near beta
      (by linarith) dx dy ((add_le_add_left (inside s hs) 1).trans inner) pB₀ sigma₀).trans
    exact (mul_le_mul_of_nonneg_right (errors t ht) dpos).trans_eq (mul_comm ..)
end GammaMeasure

end
end

-- 来源单元：GammaEntryBudgets
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Real

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def xFactor (hex : Bool) : ℝ := if hex then 1 else 5/4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem xFactor_one (hex : Bool) : 1 ≤ xFactor hex := by cases hex <;> norm_num [xFactor]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def heightRate (hex : Bool) (M b : ℕ) (τ A x z : ℝ) :=
  z*(log 4+1.03883*(1+log b))+A*log (xFactor hex)+b/τ+b*log (3*((M:ℝ)+4))/x

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized_entry_height (hex : Bool) {M b a k : ℕ} {τ A H x t z : ℝ}
    (hx : 0 < x) (hxt : x ≤ t) (hτ : 0 < τ) (hH : τ * H ≤ t) (hb : 1 ≤ b)
    (hk : (k : ℝ) ≤ t * z) (ha : (a : ℝ) ≤ A * t) :
    entryHeight hex a b M k H ≤ t*heightRate hex M b τ A x z := by
  have mx : 1≤3*((M:ℝ)+4) := by linarith [Nat.cast_nonneg (α:=ℝ) M]
  have lx : (if hex then 0 else log (5/4)) = log (xFactor hex) := by cases hex <;> simp [xFactor]
  unfold entryHeight heightRate
  rw [lx]
  apply row_column_cost hx hxt hτ hH le_rfl (by positivity) hk ha _ (log_nonneg (xFactor_one
      hex)) (log_nonneg mx)
  have : 0≤log (b:ℝ) := log_nonneg (by exact_mod_cast hb)
  linarith [log_nonneg (by norm_num : (1:ℝ)≤4)]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fixed_cost_le {t x C : ℝ} (hx : 0 < x) (hxt : x ≤ t) (hc : 0 ≤ C) : C ≤ t*(C/x) := by
  rw [← mul_div_assoc, le_div_iff₀ hx]
  linarith [mul_le_mul_of_nonneg_right hxt hc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def initialRate (hex : Bool) (M b : ℕ) (A x : ℝ) :=
  log 4+A*log (xFactor hex)+b*log (4*((M:ℝ)+4))/x

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized_entry_norm (hex : Bool) {M b a k : ℕ} {A x t : ℝ}
    (hx : 0 < x) (hxt : x ≤ t) (hk : (k : ℝ) ≤ t) (ha : (a : ℝ) ≤ A * t) :
    entryNorm hex a b M k ≤ exp (t*initialRate hex M b A x) := by
  have xf := (zero_lt_one.trans_le (xFactor_one hex))
  have K : 1 ≤ 4*((M:ℝ)+4) := by linarith [Nat.cast_nonneg (α:=ℝ) M]
  have Kpos := zero_lt_one.trans_le K
  change 4^k*(xFactor hex^a*(4*((M:ℝ)+4))^b) ≤ _
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
  unfold initialRate
  have j := fixed_cost_le hx hxt (mul_nonneg (Nat.cast_nonneg b) (log_nonneg K))
  nlinarith only [j,mul_le_mul_of_nonneg_right ha (log_nonneg (xFactor_one hex)),
    mul_le_mul_of_nonneg_right hk (log_nonneg (by norm_num : (1:ℝ)≤4))]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sigmaRate (b : ℕ) (A x V : ℝ) := (2*A+b/x)*V

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized_sigma_cost {a b : ℕ} {A x t V : ℝ} (hx : 0 < x) (hxt : x ≤ t)
    (ha : (a : ℝ) ≤ A * t) (hV : 0 ≤ V) : ((2 * a + b : ℕ) : ℝ) * V ≤ t * sigmaRate b A x V := by
  have h := fixed_cost_le hx hxt (Nat.cast_nonneg b)
  unfold sigmaRate
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right ha hV,mul_le_mul_of_nonneg_right h hV]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def outerRate (b : ℕ) (A x R V : ℝ) := sigmaRate b A x V+A*log 3+b*log (1+2*R)/x

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized_outer_bound {a b : ℕ} {A x t R V : ℝ} (hx : 0 < x) (hxt : x ≤ t)
    (ha : (a : ℝ) ≤ A * t) (hR : 0 ≤ R) (hV : 0 ≤ V) :
    (exp V)^(2*a+b)*3^a*(1+2*R)^b ≤ exp (t*outerRate b A x R V) := by
  have Rpos : 0<1+2*R := by linarith
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_exp]
  unfold outerRate
  have c := fixed_cost_le hx hxt (mul_nonneg (Nat.cast_nonneg b) (log_nonneg (by linarith :
      1≤1+2*R)))
  nlinarith only [c,normalized_sigma_cost (b:=b) hx hxt ha hV,
    mul_le_mul_of_nonneg_right ha (log_nonneg (by norm_num : (1:ℝ)≤3))]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def commonErrorRate (hex : Bool) (M b : ℕ) (A x V : ℝ) :=
  sigmaRate b A x V + A*log (xFactor hex) +
    (log (8/7)+log b+b*log (4*((M:ℝ)+4)))/x

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized_entry_error (hex : Bool) {M b a k : ℕ} {A x t V z : ℝ}
    (hx : 0 < x) (hxt : x ≤ t) (ha : (a : ℝ) ≤ A * t) (hV : 0 ≤ V) (hb : 1 ≤ b)
    (hk : (k : ℝ) ≤ t * z) :
    entryError hex a b M k (exp V) ≤ exp (t*(z*log 64+commonErrorRate hex M b A x V)) := by
  have B : 1 ≤ 4*((M:ℝ)+4) := by linarith [Nat.cast_nonneg (α:=ℝ) M]
  have Bpos := zero_lt_one.trans_le B
  have bpos : 0<(b:ℝ) := by exact_mod_cast hb
  have xf := zero_lt_one.trans_le (xFactor_one hex)
  change 8/7*64^k*exp V^(2*a+b)*(xFactor hex^a*(b:ℝ)*(4*((M:ℝ)+4))^b) ≤ _
  rw [← log_le_iff_le_exp (by positivity)]
  repeat rw [log_mul (by positivity) (by positivity)]
  simp only [log_pow,log_exp]
  unfold commonErrorRate
  have f := fixed_cost_le hx hxt (add_nonneg (add_nonneg
    (log_nonneg (by norm_num : (1:ℝ)≤8/7)) (log_nonneg (by exact_mod_cast hb : (1:ℝ)≤ b)))
    (mul_nonneg (Nat.cast_nonneg b) (log_nonneg B)))
  nlinarith only [f,normalized_sigma_cost (b:=b) hx hxt ha hV,
    mul_le_mul_of_nonneg_right ha (log_nonneg (xFactor_one hex)),
    mul_le_mul_of_nonneg_right hk (log_nonneg (by norm_num : (1:ℝ)≤64))]
end GammaMeasure

end
end

