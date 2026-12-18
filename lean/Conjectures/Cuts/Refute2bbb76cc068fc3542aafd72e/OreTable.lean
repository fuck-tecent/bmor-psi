import Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e.WeylWitness
import Mathlib.Algebra.MvPolynomial.PDeriv

-- Adapted from Daniil Kiselev, A proper self-embedding of the second Weyl algebra, DOI 10.5281/zenodo.24897505, CC BY 4.0.

namespace RankTwo.OreTable
open AlgebraicAnalysis AlgebraicAnalysis.Weyl AlgebraicAnalysis.Weyl.Universal
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1500000 in
abbrev Poly := MvPolynomial (Fin 2) ℂ
set_option maxHeartbeats 1500000 in
abbrev Op := Module.End ℂ Poly
set_option maxHeartbeats 1500000 in
def x : Poly := MvPolynomial.X 0
set_option maxHeartbeats 1500000 in
def q : Poly := MvPolynomial.X 1
set_option maxHeartbeats 1500000 in
def mulOp (a : Poly) : Op where
  toFun f := a*f
  map_add' f g := mul_add _ _ _
  map_smul' c f := by simp
set_option maxHeartbeats 1500000 in
def px : Op := (pderiv (0 : Fin 2)).toLinearMap
set_option maxHeartbeats 1500000 in
def pq : Op := (pderiv (1 : Fin 2)).toLinearMap

set_option maxHeartbeats 1500000 in
private theorem mixed (f : Poly) : pderiv 0 (pderiv 1 f) = pderiv 1 (pderiv 0 f) := by
  apply MvPolynomial.ext
  intro m
  simp only [coeff_pderiv,Finsupp.add_apply,Finsupp.single_apply]
  norm_num [add_right_comm]
  ring

set_option maxHeartbeats 1500000 in
def polynomialFrame : Frame Op where
  x := mulOp x
  q := mulOp q
  p := px
  z := pq
  xq := by apply LinearMap.ext; intro f; change x*(q*f)=q*(x*f); ring
  pz := by apply LinearMap.ext; exact mixed
  pq := by
    apply LinearMap.ext; intro f
    change pderiv 0 (q*f) = q * pderiv 0 f
    simp [pderiv_mul,q]
  zx := by
    apply LinearMap.ext; intro f
    change pderiv 1 (x*f) = x * pderiv 1 f
    simp [pderiv_mul,x]
  px := by
    apply LinearMap.ext; intro f
    change pderiv 0 (x*f) = x * pderiv 0 f + f
    simp [pderiv_mul,x,add_comm]
  zq := by
    apply LinearMap.ext; intro f
    change pderiv 1 (q*f) = q * pderiv 1 f + f
    simp [pderiv_mul,q,add_comm]

set_option maxHeartbeats 1500000 in
private def generators : Fin 2 ⊕ Fin 2 → Op
  | .inl i => ![polynomialFrame.x,polynomialFrame.q] i
  | .inr i => ![polynomialFrame.p,polynomialFrame.z] i

set_option maxHeartbeats 1500000 in
def rep : W →ₐ[ℂ] Op := freeWeylLift _ generators (by
  intro i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp [generators,ringCommutator,Matrix.J,polynomialFrame.xq.eq,polynomialFrame.pz.eq,
      polynomialFrame.pq.eq,polynomialFrame.zx.eq,polynomialFrame.px,polynomialFrame.zq])

set_option maxHeartbeats 1500000 in
theorem faithful : Function.Injective rep := by
  haveI := AlgebraicAnalysis.Weyl.Simplicity.isSimpleRing_weylAlg ℂ 2
  exact rep.toRingHom.injective

set_option maxHeartbeats 1500000 in
@[simp] theorem rep_x : rep posX = mulOp x := by rw [rep,freeWeylLift_generator]; rfl
set_option maxHeartbeats 1500000 in
@[simp] theorem rep_q : rep posQ = mulOp q := by rw [rep,freeWeylLift_generator]; rfl
set_option maxHeartbeats 1500000 in
@[simp] theorem rep_p : rep momP = px := by rw [rep,freeWeylLift_generator]; rfl
set_option maxHeartbeats 1500000 in
@[simp] theorem rep_z : rep momZ = pq := by rw [rep,freeWeylLift_generator]; rfl

set_option maxHeartbeats 1500000 in
def delta (f : Poly) := 3*x^2*pderiv 0 f + (2-6*x*q)*pderiv 1 f
set_option maxHeartbeats 1500000 in
def beta (f : Poly) := delta f - 9*q^2*f

set_option maxHeartbeats 1500000 in
theorem beta_mul (a f : Poly) : beta (a*f) = delta a*f+a*beta f := by
  simp only [beta,delta,pderiv_mul]; ring

set_option maxHeartbeats 1500000 in
theorem beta_add (f g : Poly) : beta (f+g) = beta f+beta g := by
  simp only [beta,delta,map_add]; ring

set_option maxHeartbeats 1500000 in
def y : Poly := 2-3*x*q
set_option maxHeartbeats 1500000 in
def r : Poly := x*y
set_option maxHeartbeats 1500000 in
def cp (ts : Terms) : Poly := (ts.map fun (i,j,c) => (c : Poly)*x^i*q^j).sum

set_option maxHeartbeats 1500000 in
theorem pow_mul_apply (a f : Poly) (n : Nat) : (mulOp a ^ n) f = a^n*f := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',Module.End.mul_apply,ih,pow_succ']; change a*(a^n*f)=_; ring

set_option maxHeartbeats 1500000 in
theorem coefficient (ts : Terms) (f : Poly) :
    rep (coeffValue source ts) f = cp ts*f := by
  induction ts with
  | nil => simp [coeffValue,cp]
  | cons head ts ih =>
    obtain ⟨i,j,c⟩ := head
    simp only [coeffValue,List.map_cons,List.sum_cons,map_add,map_zsmul,map_mul,map_pow,
      LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply]
    change _ + rep (coeffValue source ts) f = _
    rw [ih]
    change c • (rep posX ^ i) ((rep posQ ^ j) f) + _ = _
    rw [rep_x,rep_q]
    simp [cp,Module.End.mul_apply,pow_mul_apply,zsmul_eq_mul]; ring

set_option maxHeartbeats 1500000 in
theorem beta_value_rep (f : Poly) : rep (betaVal source) f = beta f := by
  simp only [betaVal,map_add,map_mul,LinearMap.add_apply,Module.End.mul_apply,coefficient]
  rw [show source.p = momP from rfl,show source.z = momZ from rfl,rep_p,rep_z]
  change cp _ * pderiv 0 f + cp _ * pderiv 1 f + cp _ * f = _
  norm_num [cp,beta,delta]; ring

set_option maxHeartbeats 1500000 in
theorem table_cons (c : Terms) (cs : List Terms) (f : Poly) :
    rep (operatorValue source (c::cs)) f =
      cp c*f + rep (operatorValue source cs) (beta f) := by
  simp only [operatorValue,map_add,map_mul,LinearMap.add_apply,Module.End.mul_apply,
    coefficient,beta_value_rep]

end
end RankTwo.OreTable
