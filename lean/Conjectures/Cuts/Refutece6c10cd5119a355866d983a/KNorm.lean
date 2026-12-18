import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.KDisc

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors
open InfinitePlace
open scoped Real

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
abbrev O := 𝓞 M
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def inc := algebraMap O M
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma inc_inj : Function.Injective inc := IsFractionRing.injective _ _
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma int_inc (x : O) : IsIntegral ℤ (inc x) := x.2

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem discCast (V : Fin 6 → O) :
    (algebraMap ℤ ℚ) (Algebra.discr ℤ V)=Algebra.discr ℚ (fun i => inc (V i)) := by
  rw [Algebra.discr_def,Algebra.discr_def,RingHom.map_det,RingHom.mapMatrix_apply]
  congr 1
  ext i j
  rw [Matrix.map_apply,Algebra.traceMatrix_apply,Algebra.traceMatrix_apply,
    Algebra.traceForm_apply,Algebra.traceForm_apply,←map_mul]
  exact (Algebra.trace_localization ℤ (Rₘ:=ℚ) (Sₘ:=M) ℤ⁰ _).symm

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem discDvd (V : Fin 6 → O) : discr M ∣ Algebra.discr ℤ V := by
  classical
  let b : Basis (Fin 6) ℤ O := (RingOfIntegers.basis M).reindex (Fintype.equivOfCardEq (by
    rw [←Module.finrank_eq_card_basis (RingOfIntegers.basis M),RingOfIntegers.rank,dim,Fintype.card_fin]))
  have e := Algebra.discr_of_matrix_vecMul (⇑b) (b.toMatrix V)
  rw [Basis.toMatrix_map_vecMul,discr_eq_discr] at e
  exact ⟨_,e.trans (mul_comm ..)⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem discLe : |(discr M:ℝ)| ≤ 177147 := by
  let V : Fin 6 → O := fun i => ⟨B i,integersB i⟩
  have e : (fun i => inc (V i))=B := rfl
  have z := discCast V
  rw [e] at z
  have u := discrB
  rw [←z,algebraMap_int_eq,Int.coe_castRingHom] at u
  change |(↑(Algebra.discr ℤ V):ℚ)| = 177147 at u
  have h : |Algebra.discr ℤ V| = 177147 := by exact_mod_cast u
  have v : (Algebra.discr ℤ V) ≠ 0 := by intro t;rw [t] at h;norm_num at h
  have l := Int.natAbs_le_of_dvd_ne_zero (discDvd V) v
  have j : |discr M| ≤ |Algebra.discr ℤ V| := by
    simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr l)
  rw [h] at j
  exact_mod_cast j

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem minkowski :
    (4 / π) ^ nrComplexPlaces M *
      ((finrank ℚ M).factorial / (finrank ℚ M) ^ (finrank ℚ M) * √|(discr M:ℝ)|) < (16:ℝ) := by
  rw [places,dim]
  have u : (4:ℝ)/π≤4/3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_three.le
  have v : √|(discr M:ℝ)|≤421 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,discLe.trans (by norm_num)⟩
  calc
    _ ≤ ((4:ℝ)/3)^3 * (↑(Nat.factorial 6) / (6:ℝ)^6 * 421) := by
      push_cast
      gcongr
    _ < _ := by norm_num [Nat.factorial]
end Next672.K6
end

end

section

noncomputable section
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors
open Polynomial
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def rot : M →ₐ[ℚ] M :=
  AdjoinRoot.liftAlgHom poly (Algebra.ofId ℚ M) (ζ*ρ) (by
    rw [eval_poly,mul_pow,ρ6,show ζ^6=1 by rw [show 6=3*2 from rfl,pow_mul,ζ3,one_pow]]
    ring)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
@[simp] theorem rotρ : rot ρ=ζ*ρ := AdjoinRoot.liftAlgHom_root ..
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
@[simp] theorem rotζ : rot ζ=ζ := by
  unfold ζ w
  rw [map_div₀,map_sub,map_one,map_ofNat,map_pow,rotρ,mul_pow,ζ3,one_mul]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
@[simp] theorem rotθ : rot θ=ζ^2*θ := by
  unfold θ;rw [map_neg,map_pow,rotρ,mul_pow];ring

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem nm_map (σ : M →ₐ[ℚ] M) (x : M) :
    Algebra.norm ℚ (σ x)= Algebra.norm ℚ x :=
  Algebra.norm_eq_of_algEquiv (AlgEquiv.ofBijective σ σ.bijective) x

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem orbit (x : M) : Algebra.norm ℚ (x*rot x*rot (rot x))=(Algebra.norm ℚ x)^3 := by
  rw [map_mul,map_mul,nm_map,nm_map,nm_map];ring

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem cycle (x b : M) :
    (x-b)*(ζ^2*x-b)*(ζ*x-b)=x^3-b^3 := by
  rw [show ζ^2= -1-ζ by linear_combination ζ2]
  linear_combination -(x-b)*x^2 * ζ2

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma rotrot : rot (rot θ)=ζ*θ := by
  rw [rotθ,map_mul,map_pow,rotζ,rotθ,show ζ^2*(ζ^2*θ)=ζ^3*(ζ*θ) by ring,ζ3,one_mul]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma orbit_p : p₀*rot p₀*rot (rot p₀)=2 := by
  unfold p₀
  rw [map_sub,map_one,map_sub,map_one,rotrot,rotθ,cycle,θ3]
  ring

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma orbit_f : f*rot f*rot (rot f)=1 := by
  unfold f
  rw [map_sub,map_ofNat,map_sub,map_ofNat,map_pow,map_pow,rotrot,rotθ,
    mul_pow,mul_pow,show (ζ^2)^2=ζ by rw [show (ζ^2)^2=ζ^3*ζ by ring,ζ3,one_mul]]
  rw [mul_right_comm,cycle,show (θ^2)^3=(θ^3)^2 by ring,θ3]
  ring

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem np₀ : Algebra.norm ℚ p₀=4 := by
  have h := orbit p₀
  rw [orbit_p,show (2:M)=algebraMap ℚ M 2 by norm_num,Algebra.norm_algebraMap,dim] at h
  exact (Odd.strictMono_pow (by decide : Odd 3)).injective (h.symm.trans (by norm_num : (2:ℚ)^6=4^3))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem nf₁ : Algebra.norm ℚ f=1 := by
  have h := orbit f
  rw [orbit_f,map_one] at h
  exact (Odd.strictMono_pow (by decide : Odd 3)).injective (h.symm.trans (one_pow 3).symm)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem nπ₂ : Algebra.norm ℚ π₂=Algebra.norm ℚ π₁ := by
  rw [←barπ₁,nm_map]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem nπ₁ : |Algebra.norm ℚ π₁|=4 := by
  have e := congrArg (Algebra.norm ℚ) two
  rw [map_mul,map_mul,map_mul,nπ₂,np₀,nf₁,show (2:M)=algebraMap ℚ M 2 by norm_num,
    Algebra.norm_algebraMap,dim] at e
  apply (pow_left_inj₀ (abs_nonneg _) (by norm_num : (0:ℚ)≤4) (by decide : 2≠0)).mp
  rw [sq_abs];linarith

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def L : O := ⟨ρ,intρ⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def Z : O := ⟨ζ,intζ⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def G : O := ⟨θ,intθ⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def p : O := ⟨p₀,intp₀⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def q : O := ⟨π₁,intπ₁⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def r : O := ⟨π₂,intπ₂⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def E : O := ⟨ε,intε⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def F : O := ⟨f,intf⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
@[simp] theorem iL : inc L=ρ := rfl
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
@[simp] theorem iZ : inc Z=ζ := rfl
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
@[simp] theorem iG : inc G=θ := rfl
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
@[simp] theorem ip : inc p=p₀ := rfl
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
@[simp] theorem iq : inc q=π₁ := rfl
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
@[simp] theorem ir : inc r=π₂ := rfl
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
@[simp] theorem iE : inc E=ε := rfl
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
@[simp] theorem iF : inc F=f := rfl
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def sp (x : O) := Ideal.span ({x} : Set O)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem nsp (x : O) {n : ℕ} (e : |Algebra.norm ℚ (inc x)|=(n:ℚ)) :
    Ideal.absNorm (sp x) = n := by
  have h : Algebra.norm ℚ (inc x) = ↑(Algebra.norm ℤ x) :=
    Algebra.norm_localization ℤ (Rₘ:=ℚ) (Sₘ:=M) ℤ⁰ x
  rw [h] at e
  rw [sp,Ideal.absNorm_span_singleton]
  have : |Algebra.norm ℤ x| = (n:ℤ) := by exact_mod_cast e
  apply Int.ofNat_inj.mp
  rwa [Int.natCast_natAbs]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem nL : Ideal.absNorm (sp L)=3 := nsp _ (by rw [iL,pol_norm];rfl)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem np : Ideal.absNorm (sp p)=4 := nsp _ (by rw [ip,np₀];norm_num)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem nq : Ideal.absNorm (sp q)=4 := nsp _ (by rw [iq,nπ₁];rfl)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem nr : Ideal.absNorm (sp r)=4 := nsp _ (by rw [ir,nπ₂,nπ₁];rfl)

end Next672.K6
end

end
