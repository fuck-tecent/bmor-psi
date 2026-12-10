import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ReflectedKernel
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ArchimedeanKernel
open scoped Classical Topology
open Complex Finset
open GouMainAnalytic GouReciprocalKernel
namespace GouEulerKernel
noncomputable section

def eulerFactor (q p:ℕ) (z:ℂ) : ℂ :=
  if p.Prime ∧ ¬p∣q then 1-(p:ℂ)^(-z) else 1

def F (q p:ℕ) (z:ℂ) : ℂ :=
  if p.Prime ∧ ¬p∣q then (1-2/(p:ℂ)+(p:ℂ)^(-1-z))/(1-1/(p:ℂ))^2 else 1

def FP (q:ℕ) (z:ℂ) : ℂ := ∏' p:ℕ,F q p z

def D (q:ℕ) (z:ℂ) : ℂ :=
  riemannZeta z*finiteEuler q (1-z)*FP q z/(finiteEuler q 1)^2

theorem eulerFactor_ne (q p:ℕ) {z:ℂ} (hz:1<z.re) : eulerFactor q p z≠0 := by
  unfold eulerFactor
  split_ifs with hp
  · exact GouEulerStrip.small_pow_ne_one p hp.1.two_le (-z) (by rw [Complex.neg_re]; linarith)
  · exact one_ne_zero

theorem euler_product (q:ℕ) (hq:q≠0) {z:ℂ} (hz:1<z.re) :
    HasProd (fun p:ℕ=>eulerFactor q p z) (Z q z)⁻¹ := by
  have hn : riemannZeta z≠0 := riemannZeta_ne_zero_of_one_le_re hz.le
  have hp : HasProd (fun p:Nat.Primes=>1-(p:ℂ)^(-z)) (riemannZeta z)⁻¹ := by
    simpa using (riemannZeta_eulerProduct_hasProd hz).inv₀ hn
  have hall : HasProd (fun p:ℕ=>if p.Prime then 1-(p:ℂ)^(-z) else 1) (riemannZeta z)⁻¹ := by
    convert ((hasProd_subtype_iff_mulIndicator (s:={p:ℕ|p.Prime}) (f:=fun p:ℕ=>1-(p:ℂ)^(-z))).mp hp) using 1
    funext p
    simp only [Set.mulIndicator_apply,Set.mem_setOf_eq]
  have hh:=hall.congr_cofinite₀ (s:=q.primeFactors) (g:=fun p=>eulerFactor q p z)
    (by
      intro p hp
      rw [if_pos (Nat.prime_of_mem_primeFactors hp)]
      exact GouEulerStrip.small_pow_ne_one p (Nat.prime_of_mem_primeFactors hp).two_le (-z) (by rw [Complex.neg_re]; linarith))
    (by
      intro p hp
      unfold eulerFactor
      by_cases hpp:p.Prime
      · have hnd:¬p∣q:=by intro hd; exact hp (Nat.mem_primeFactors.mpr ⟨hpp,hd,hq⟩)
        simp [hpp,hnd]
      · simp [hpp])
  have hprod1 : ∏ p ∈ q.primeFactors,eulerFactor q p z=1 := by
    apply Finset.prod_eq_one
    intro p hp
    simp [eulerFactor,Nat.dvd_of_mem_primeFactors hp]
  have hprod2 : (∏ p ∈ q.primeFactors,if p.Prime then 1-(p:ℂ)^(-z) else 1)=finiteEuler q z := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [if_pos (Nat.prime_of_mem_primeFactors hp)]
  rw [hprod1,hprod2] at hh
  simpa only [Z,mul_inv_rev,one_div,mul_comm] using hh

theorem factor_eq (q p:ℕ) (s t:ℂ) :
    GouEulerStrip.factor q p (1-t) (1-s) s t=eulerFactor q p (s+t)*F q p (s+t-1) := by
  unfold GouEulerStrip.factor eulerFactor F
  split_ifs with hp
  · have h1 : -(1-t)-t=(-1:ℂ):=by ring
    have h2 : -(1-s)-s=(-1:ℂ):=by ring
    have h3 : -s-t= -(s+t):=by ring
    have h4 : -1-(s+t-1)= -(s+t):=by ring
    rw [h1,h2,h3,h4,Complex.cpow_neg_one]
    ring
  · simp

theorem A_multipliable (q:ℕ) (s t:ℂ) (hst:1<(s+t).re) :
    Multipliable (fun p:ℕ=>GouEulerStrip.factor q p (1-t) (1-s) s t) := by
  have hn : Summable (fun p:ℕ=>‖GouEulerStrip.factor q p (1-t) (1-s) s t-1‖) :=
    ((Real.summable_nat_rpow.mpr (by norm_num : (-3/2:ℝ)< -1)).mul_left 64).of_nonneg_of_le
      (fun p=>norm_nonneg _) (fun p=>GouEulerStrip.factor_bound q p (1-t) (1-s) s t
        (by rw [show 1-t+t=(1:ℂ) by ring]; norm_num)
        (by rw [show 1-s+s=(1:ℂ) by ring]; norm_num) (by linarith))
  simpa using multipliable_one_add_of_summable hn

theorem A_eq (q:ℕ) (hq:q≠0) (s t:ℂ) (hst:1<(s+t).re) :
    Z q (s+t)*GouEulerStrip.A q (1-t) (1-s) s t=FP q (s+t-1) := by
  have he:=euler_product q hq hst
  have hZ : Z q (s+t)≠0 := mul_ne_zero (riemannZeta_ne_zero_of_one_le_re hst.le)
    (finiteEuler_ne (by linarith))
  have ha:HasProd (fun p:ℕ=>GouEulerStrip.factor q p (1-t) (1-s) s t)
      (GouEulerStrip.A q (1-t) (1-s) s t):=(A_multipliable q s t hst).hasProd
  have hf:=ha.div₀ he (inv_ne_zero hZ)
  have heq : (fun p:ℕ=>GouEulerStrip.factor q p (1-t) (1-s) s t/eulerFactor q p (s+t))=
      fun p:ℕ=>F q p (s+t-1) := by
    funext p
    rw [factor_eq]
    field_simp [eulerFactor_ne q p hst]
  rw [heq] at hf
  unfold FP
  rw [hf.tprod_eq,div_inv_eq_mul]
  ring


theorem kernel_eq (q:ℕ) (hq:q≠0) (s t:ℂ) (hst:1<(s+t).re) :
    GouReflectedKernel.kernel q s t=
      riemannZeta (1-(s+t-1))*finiteEuler q (1-(s+t-1))*FP q (s+t-1)/(finiteEuler q 1)^2 := by
  unfold GouReflectedKernel.kernel
  rw [show Z q (2-s-t)*Z q (s+t)*GouEulerStrip.A q (1-t) (1-s) s t=
    Z q (2-s-t)*(Z q (s+t)*GouEulerStrip.A q (1-t) (1-s) s t) by ring,A_eq q hq s t hst]
  rw [show 2-s-t=1-(s+t-1) by ring]
  rfl

theorem kernel_eq_Xi_D (q:ℕ) (hq:q≠0) (s t:ℂ) (hst:1<(s+t).re) (hst2:(s+t).re<2) :
    GouReflectedKernel.kernel q s t=GouArchimedeanKernel.Xi (s+t-1)*D q (s+t-1) := by
  let z:=s+t-1
  have hz:0<z.re:=by dsimp [z]; simp only [Complex.add_re] at hst; linarith
  have hn:∀n:ℕ,z≠-n:=by
    intro n he
    have hh:=congrArg Complex.re he
    simp only [Complex.neg_re,Complex.natCast_re] at hh
    have hn: (0:ℝ)≤n:=Nat.cast_nonneg n
    linarith
  have h1:z≠1:=by
    intro he
    have hh:=congrArg Complex.re he
    dsimp [z] at hh
    simp only [Complex.add_re] at hst2
    linarith
  rw [kernel_eq q hq s t hst]
  change riemannZeta (1-z)*finiteEuler q (1-z)*FP q z/(finiteEuler q 1)^2=_
  rw [riemannZeta_one_sub hn h1]
  unfold GouArchimedeanKernel.Xi D
  rw [Complex.Gammaℂ_def]
  dsimp [z]
  ring

end
end GouEulerKernel
