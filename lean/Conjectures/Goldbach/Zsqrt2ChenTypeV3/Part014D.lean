import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part014C
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part014A

section
namespace RootTwoDot.HinzTypeIIBlock
open HinzVaughan HinzDivisorMoment HinzTypeIICoefficient GoldenTypeI
open HinzBilinearIdeal
open scoped Classical BigOperators

noncomputable def rep {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr : 1<r) (j : Ideal GI) : GI :=
  if h : j≠⊥ then (positive_balanced_ideal_generator htr hnm hr j h).choose else 0

theorem rep_spec {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr : 1<r) {j : Ideal GI} (hj : j≠⊥) :
    let a:=rep htr hnm hr j
    prin a=j ∧ 0<σ r a ∧ 0<σ s a ∧
      σ r a ≤ Real.sqrt 6 * Real.sqrt (normI j) ∧ σ s a ≤ Real.sqrt 6 * Real.sqrt (normI j) := by
  simpa only [rep,dite_eq_left hj,prin] using
    (positive_balanced_ideal_generator htr hnm hr j hj).choose_spec

private theorem rep_coord_lower {M N x y : ℝ} (hM : 0 < M)
    (hlo : M / 2 ≤ N) (hN : N = x * y) (hx : 0 < x)
    (hy : y ≤ Real.sqrt 6 * Real.sqrt N) :
    Real.sqrt M / Real.sqrt 12 ≤ x := by
  have hp : 0 < N := (half_pos hM).trans_le hlo
  have h : N ≤ x * (Real.sqrt 6 * Real.sqrt N) :=
    hN.trans_le (mul_le_mul_of_nonneg_left hy hx.le)
  have hh : Real.sqrt N ≤ x * Real.sqrt 6 := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hp)
    rwa [Real.mul_self_sqrt hp.le, mul_assoc]
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
  rw [Real.sq_sqrt hp.le, mul_pow, Real.sq_sqrt (by norm_num)] at hs
  rw [div_le_iff₀ (by positivity), Real.sqrt_le_left (by positivity), mul_pow,
    Real.sq_sqrt (by norm_num)]
  linarith

theorem rep_band {r s M : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr : 1<r) (hM : 0<M)
    {j : Ideal GI} (hj : j≠⊥) (hlo : M/2≤normI j) (hhi : normI j≤M) :
    let a := rep htr hnm hr j
    Real.sqrt M / Real.sqrt 12 ≤ σ r a ∧ σ r a ≤ Real.sqrt 6 * Real.sqrt M ∧
      Real.sqrt M / Real.sqrt 12 ≤ σ s a ∧ σ s a ≤ Real.sqrt 6 * Real.sqrt M := by
  let a := rep htr hnm hr j
  obtain ⟨hpr,hrp,hsp,hrb,hsb⟩ := rep_spec htr hnm hr hj
  change prin a=j at hpr
  have hprod : normI j=σ r a*σ s a := hpr ▸ norm_prin htr hnm hrp.le hsp.le
  have hs := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhi) (Real.sqrt_nonneg 6)
  exact ⟨rep_coord_lower hM hlo hprod hrp hsb, hrb.trans hs,
    rep_coord_lower hM hlo (hprod.trans (mul_comm _ _)) hsp hrb, hsb.trans hs⟩

noncomputable def aCoeff (a : GI) : ℂ := lambdaI (prin a)
noncomputable def bCoeff (U : ℝ) (b : GI) : ℂ := betaCoeff U (prin b)

theorem a_energy {r s M : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr : 1<r) (hM : 1≤M)
    (A : Support r s) (hrep : Set.InjOn prin A.S) (hm : ∀ a∈A.S,normI (prin a)≤M) :
    (∑ a∈A.S, ‖aCoeff a‖^2) ≤ (3*M+1)*(Real.log M)^2 := by
  have hh := HinzDivisorEnergy.lambdaI_energy htr hnm hr hM (A.S.image prin) (by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    have hn : a≠0 := by rintro rfl; have h := (A.inside 0 ha).1; simp [HinzBilinearAux.emb] at h
    exact ⟨prin_ne hn,hm a ha⟩)
  rw [Finset.sum_image hrep] at hh
  simpa only [aCoeff,Complex.norm_real,Real.norm_eq_abs] using hh

theorem b_energy {r s U : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr : 1<r) (hU : 1≤U)
    (B : Support r s) (hB : 1≤B.X*B.Y) :
    (∑ b∈B.S, ‖bCoeff U b‖^2) ≤
    2*(B.X*B.Y)*(8*(3+1/Real.log 2)*(1+Real.log (B.X*B.Y)))^3 := by
  have h := beta_energy htr hnm hr B.hx B.hy hB hU B.S (by
    intro z hz; obtain ⟨a,b,c,d⟩ := B.inside z hz
    have h0 : z≠0 := by rintro rfl; simp [HinzBilinearAux.emb] at a
    exact ⟨h0,a.le,c,b.le,d⟩)
  simpa only [bCoeff,Complex.norm_real,Real.norm_eq_abs] using h



theorem weighed_typeII_block {ι : Type*} [Fintype ι] (F : Family ι)
    {r s M U : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr : 1<r)
    (hM : 1≤M) (hU : 1≤U) (A B : Support r s) (hrep : Set.InjOn prin A.S)
    (hm : ∀ a∈A.S,normI (prin a)≤M) (hB : 1≤B.X*B.Y)
    (N : ℕ) [NeZero N] (hN : let V := (A.X*B.X)*(A.Y*B.Y); 2*V*Real.log V+4 ≤ (N:ℝ))
    (P : ℝ) (hP : 0<P) (hband : ∀ i,P≤absNorm F i) :
    (∑ p : Index F, (phi F p.1)⁻¹ * (⨆ z : ℝ×ℝ,
       ‖hypSum F A B aCoeff (bCoeff U) p z‖)) ≤
    (2+Real.log N)^2 * (Real.sqrt (sieveK F A*((3*M+1)*(Real.log M)^2)) *
      Real.sqrt (sieveK F B*(2*(B.X*B.Y)*(8*(3+1/Real.log 2)*(1+Real.log (B.X*B.Y)))^3))) / P := by
  apply (dyadic_ideal_bilinear_max F htr hnm hr A B aCoeff (bCoeff U) N hN P hP hband).trans
  have hk (T : Support r s) : 0≤sieveK F T := by unfold sieveK; positivity
  have h1 := a_energy htr hnm hr hM A hrep hm
  have h2 := b_energy htr hnm hr hU B hB
  unfold result
  gcongr <;> exact hk _
end RootTwoDot.HinzTypeIIBlock

end
