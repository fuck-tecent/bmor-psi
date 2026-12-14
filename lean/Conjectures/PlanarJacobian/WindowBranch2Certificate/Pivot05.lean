import Conjectures.PlanarJacobian.WindowBranch2Certificate.PivotRoot

namespace WindowScalar
open Arithmetic

private def a21 : Coeffs := [-12]
private def b21 : Coeffs := [-0x221a91c0259]
private def t21 : Coeffs := [0]
private theorem cert21 : add (product b21 a21) (product t21 branchPolynomial) =
    0x1993ed501c2c :: List.replicate 35 0 := by decide +kernel
theorem step21 {K : Type*} [CommRing K] (u p4y8 rhs : K) (root : ev u branchPolynomial = 0)
    (row : -(ev u a21 * p4y8) + rhs = 0) :
    ((0x1993ed501c2c : Int) : K) * p4y8 = ev u b21 * rhs :=
  applyPivot _ _ _ _ _ (unitOfCertificate u a21 b21 t21 branchPolynomial _ _ cert21 root) row

private def a22 : Coeffs := [-15]
private def b22 : Coeffs := [-0x886a4700964]
private def t22 : Coeffs := [0]
private theorem cert22 : add (product b22 a22) (product t22 branchPolynomial) =
    0x7fe3a2908cdc :: List.replicate 35 0 := by decide +kernel
theorem step22 {K : Type*} [CommRing K] (u p5y10 rhs : K) (root : ev u branchPolynomial = 0)
    (row : -(ev u a22 * p5y10) + rhs = 0) :
    ((0x7fe3a2908cdc : Int) : K) * p5y10 = ev u b22 * rhs :=
  applyPivot _ _ _ _ _ (unitOfCertificate u a22 b22 t22 branchPolynomial _ _ cert22 root) row

private def a23 : Coeffs := [-18]
private def b23 : Coeffs := [-0x443523804b2]
private def t23 : Coeffs := [0]
private theorem cert23 : add (product b23 a23) (product t23 branchPolynomial) =
    0x4cbbc7f05484 :: List.replicate 35 0 := by decide +kernel
theorem step23 {K : Type*} [CommRing K] (u p6y12 rhs : K) (root : ev u branchPolynomial = 0)
    (row : -(ev u a23 * p6y12) + rhs = 0) :
    ((0x4cbbc7f05484 : Int) : K) * p6y12 = ev u b23 * rhs :=
  applyPivot _ _ _ _ _ (unitOfCertificate u a23 b23 t23 branchPolynomial _ _ cert23 root) row

private def a24 : Coeffs := [-21]
private def b24 : Coeffs := [-0x886a4700964]
private def t24 : Coeffs := [0]
private theorem cert24 : add (product b24 a24) (product t24 branchPolynomial) =
    0xb30b7d30c534 :: List.replicate 35 0 := by decide +kernel
theorem step24 {K : Type*} [CommRing K] (u p7y14 rhs : K) (root : ev u branchPolynomial = 0)
    (row : -(ev u a24 * p7y14) + rhs = 0) :
    ((0xb30b7d30c534 : Int) : K) * p7y14 = ev u b24 * rhs :=
  applyPivot _ _ _ _ _ (unitOfCertificate u a24 b24 t24 branchPolynomial _ _ cert24 root) row

private def a25 : Coeffs := [1]
private def b25 : Coeffs := [0x886a4700964]
private def t25 : Coeffs := [0]
private theorem cert25 : add (product b25 a25) (product t25 branchPolynomial) =
    0x886a4700964 :: List.replicate 35 0 := by decide +kernel
theorem step25 {K : Type*} [CommRing K] (u q1y1 rhs : K) (root : ev u branchPolynomial = 0)
    (row : -(ev u a25 * q1y1) + rhs = 0) :
    ((0x886a4700964 : Int) : K) * q1y1 = ev u b25 * rhs :=
  applyPivot _ _ _ _ _ (unitOfCertificate u a25 b25 t25 branchPolynomial _ _ cert25 root) row

end WindowScalar
