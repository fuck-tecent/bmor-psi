import Conjectures.PlanarJacobian.WindowBranch2Certificate.PivotRoot

namespace WindowScalar
open Arithmetic

private def a01 : Coeffs := [-1]
private def b01 : Coeffs := [-0x886a4700964]
private def t01 : Coeffs := [0]
private theorem cert01 : add (product b01 a01) (product t01 branchPolynomial) =
    0x886a4700964 :: List.replicate 35 0 := by decide +kernel
theorem step01 {K : Type*} [CommRing K] (u p1y1 rhs : K) (root : ev u branchPolynomial = 0)
    (row : -(ev u a01 * p1y1) + rhs = 0) :
    ((0x886a4700964 : Int) : K) * p1y1 = ev u b01 * rhs :=
  applyPivot _ _ _ _ _ (unitOfCertificate u a01 b01 t01 branchPolynomial _ _ cert01 root) row

private def a02 : Coeffs := [-4]
private def b02 : Coeffs := [-0x221a91c0259]
private def t02 : Coeffs := [0]
private theorem cert02 : add (product b02 a02) (product t02 branchPolynomial) =
    0x886a4700964 :: List.replicate 35 0 := by decide +kernel
theorem step02 {K : Type*} [CommRing K] (u p2y3 rhs : K) (root : ev u branchPolynomial = 0)
    (row : -(ev u a02 * p2y3) + rhs = 0) :
    ((0x886a4700964 : Int) : K) * p2y3 = ev u b02 * rhs :=
  applyPivot _ _ _ _ _ (unitOfCertificate u a02 b02 t02 branchPolynomial _ _ cert02 root) row

private def a03 : Coeffs := [-7]
private def b03 : Coeffs := [-0x886a4700964]
private def t03 : Coeffs := [0]
private theorem cert03 : add (product b03 a03) (product t03 branchPolynomial) =
    0x3bae7f1041bc :: List.replicate 35 0 := by decide +kernel
theorem step03 {K : Type*} [CommRing K] (u p3y5 rhs : K) (root : ev u branchPolynomial = 0)
    (row : -(ev u a03 * p3y5) + rhs = 0) :
    ((0x3bae7f1041bc : Int) : K) * p3y5 = ev u b03 * rhs :=
  applyPivot _ _ _ _ _ (unitOfCertificate u a03 b03 t03 branchPolynomial _ _ cert03 root) row

private def a04 : Coeffs := [-10]
private def b04 : Coeffs := [-0x443523804b2]
private def t04 : Coeffs := [0]
private theorem cert04 : add (product b04 a04) (product t04 branchPolynomial) =
    0x2aa136302ef4 :: List.replicate 35 0 := by decide +kernel
theorem step04 {K : Type*} [CommRing K] (u p4y7 rhs : K) (root : ev u branchPolynomial = 0)
    (row : -(ev u a04 * p4y7) + rhs = 0) :
    ((0x2aa136302ef4 : Int) : K) * p4y7 = ev u b04 * rhs :=
  applyPivot _ _ _ _ _ (unitOfCertificate u a04 b04 t04 branchPolynomial _ _ cert04 root) row

private def a05 : Coeffs := [-13]
private def b05 : Coeffs := [-0xa7e543b1f4]
private def t05 : Coeffs := [0]
private theorem cert05 : add (product b05 a05) (product t05 branchPolynomial) =
    0x886a4700964 :: List.replicate 35 0 := by decide +kernel
theorem step05 {K : Type*} [CommRing K] (u p5y9 rhs : K) (root : ev u branchPolynomial = 0)
    (row : -(ev u a05 * p5y9) + rhs = 0) :
    ((0x886a4700964 : Int) : K) * p5y9 = ev u b05 * rhs :=
  applyPivot _ _ _ _ _ (unitOfCertificate u a05 b05 t05 branchPolynomial _ _ cert05 root) row

end WindowScalar
