import Conjectures.PlanarJacobian.WindowBranch2Certificate.PivotRoot

namespace WindowScalar
open Arithmetic

private def a36 : Coeffs := [2]
private def b36 : Coeffs := [0x443523804b2]
private def t36 : Coeffs := [0]
private theorem cert36 : add (product b36 a36) (product t36 branchPolynomial) =
    0x886a4700964 :: List.replicate 35 0 := by decide +kernel
theorem step36 {K : Type*} [CommRing K] (u q1y2 rhs : K) (root : ev u branchPolynomial = 0)
    (row : -(ev u a36 * q1y2) + rhs = 0) :
    ((0x886a4700964 : Int) : K) * q1y2 = ev u b36 * rhs :=
  applyPivot _ _ _ _ _ (unitOfCertificate u a36 b36 t36 branchPolynomial _ _ cert36 root) row

private def a37 : Coeffs := [4]
private def b37 : Coeffs := [0x221a91c0259]
private def t37 : Coeffs := [0]
private theorem cert37 : add (product b37 a37) (product t37 branchPolynomial) =
    0x886a4700964 :: List.replicate 35 0 := by decide +kernel
theorem step37 {K : Type*} [CommRing K] (u q2y4 rhs : K) (root : ev u branchPolynomial = 0)
    (row : -(ev u a37 * q2y4) + rhs = 0) :
    ((0x886a4700964 : Int) : K) * q2y4 = ev u b37 * rhs :=
  applyPivot _ _ _ _ _ (unitOfCertificate u a37 b37 t37 branchPolynomial _ _ cert37 root) row

private def a38 : Coeffs := [6]
private def b38 : Coeffs := [0x443523804b2]
private def t38 : Coeffs := [0]
private theorem cert38 : add (product b38 a38) (product t38 branchPolynomial) =
    0x1993ed501c2c :: List.replicate 35 0 := by decide +kernel
theorem step38 {K : Type*} [CommRing K] (u q3y6 rhs : K) (root : ev u branchPolynomial = 0)
    (row : -(ev u a38 * q3y6) + rhs = 0) :
    ((0x1993ed501c2c : Int) : K) * q3y6 = ev u b38 * rhs :=
  applyPivot _ _ _ _ _ (unitOfCertificate u a38 b38 t38 branchPolynomial _ _ cert38 root) row

private def a39 : Coeffs := [8]
private def b39 : Coeffs := [0x221a91c0259]
private def t39 : Coeffs := [0]
private theorem cert39 : add (product b39 a39) (product t39 branchPolynomial) =
    0x110d48e012c8 :: List.replicate 35 0 := by decide +kernel
theorem step39 {K : Type*} [CommRing K] (u q4y8 rhs : K) (root : ev u branchPolynomial = 0)
    (row : -(ev u a39 * q4y8) + rhs = 0) :
    ((0x110d48e012c8 : Int) : K) * q4y8 = ev u b39 * rhs :=
  applyPivot _ _ _ _ _ (unitOfCertificate u a39 b39 t39 branchPolynomial _ _ cert39 root) row

private def a40 : Coeffs := [10]
private def b40 : Coeffs := [0x443523804b2]
private def t40 : Coeffs := [0]
private theorem cert40 : add (product b40 a40) (product t40 branchPolynomial) =
    0x2aa136302ef4 :: List.replicate 35 0 := by decide +kernel
theorem step40 {K : Type*} [CommRing K] (u q5y10 rhs : K) (root : ev u branchPolynomial = 0)
    (row : -(ev u a40 * q5y10) + rhs = 0) :
    ((0x2aa136302ef4 : Int) : K) * q5y10 = ev u b40 * rhs :=
  applyPivot _ _ _ _ _ (unitOfCertificate u a40 b40 t40 branchPolynomial _ _ cert40 root) row

private def a41 : Coeffs := [12]
private def b41 : Coeffs := [0x221a91c0259]
private def t41 : Coeffs := [0]
private theorem cert41 : add (product b41 a41) (product t41 branchPolynomial) =
    0x1993ed501c2c :: List.replicate 35 0 := by decide +kernel
theorem step41 {K : Type*} [CommRing K] (u q6y12 rhs : K) (root : ev u branchPolynomial = 0)
    (row : -(ev u a41 * q6y12) + rhs = 0) :
    ((0x1993ed501c2c : Int) : K) * q6y12 = ev u b41 * rhs :=
  applyPivot _ _ _ _ _ (unitOfCertificate u a41 b41 t41 branchPolynomial _ _ cert41 root) row

end WindowScalar
