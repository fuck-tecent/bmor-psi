import Conjectures.PlanarJacobian.WindowBranch2Certificate.PivotRoot

namespace WindowScalar
open Arithmetic

private def a42 : Coeffs := [14]
private def b42 : Coeffs := [0x443523804b2]
private def t42 : Coeffs := [0]
private theorem cert42 : add (product b42 a42) (product t42 branchPolynomial) =
    0x3bae7f1041bc :: List.replicate 35 0 := by decide +kernel
theorem step42 {K : Type*} [CommRing K] (u q7y14 rhs : K) (root : ev u branchPolynomial = 0)
    (row : -(ev u a42 * q7y14) + rhs = 0) :
    ((0x3bae7f1041bc : Int) : K) * q7y14 = ev u b42 * rhs :=
  applyPivot _ _ _ _ _ (unitOfCertificate u a42 b42 t42 branchPolynomial _ _ cert42 root) row

private def a43 : Coeffs := [16]
private def b43 : Coeffs := [0x221a91c0259]
private def t43 : Coeffs := [0]
private theorem cert43 : add (product b43 a43) (product t43 branchPolynomial) =
    0x221a91c02590 :: List.replicate 35 0 := by decide +kernel
theorem step43 {K : Type*} [CommRing K] (u q8y16 rhs : K) (root : ev u branchPolynomial = 0)
    (row : -(ev u a43 * q8y16) + rhs = 0) :
    ((0x221a91c02590 : Int) : K) * q8y16 = ev u b43 * rhs :=
  applyPivot _ _ _ _ _ (unitOfCertificate u a43 b43 t43 branchPolynomial _ _ cert43 root) row

private def a44 : Coeffs := [18]
private def b44 : Coeffs := [0x443523804b2]
private def t44 : Coeffs := [0]
private theorem cert44 : add (product b44 a44) (product t44 branchPolynomial) =
    0x4cbbc7f05484 :: List.replicate 35 0 := by decide +kernel
theorem step44 {K : Type*} [CommRing K] (u q9y18 rhs : K) (root : ev u branchPolynomial = 0)
    (row : -(ev u a44 * q9y18) + rhs = 0) :
    ((0x4cbbc7f05484 : Int) : K) * q9y18 = ev u b44 * rhs :=
  applyPivot _ _ _ _ _ (unitOfCertificate u a44 b44 t44 branchPolynomial _ _ cert44 root) row

private def a45 : Coeffs := [20]
private def b45 : Coeffs := [0x221a91c0259]
private def t45 : Coeffs := [0]
private theorem cert45 : add (product b45 a45) (product t45 branchPolynomial) =
    0x2aa136302ef4 :: List.replicate 35 0 := by decide +kernel
theorem step45 {K : Type*} [CommRing K] (u q10y20 rhs : K) (root : ev u branchPolynomial = 0)
    (row : -(ev u a45 * q10y20) + rhs = 0) :
    ((0x2aa136302ef4 : Int) : K) * q10y20 = ev u b45 * rhs :=
  applyPivot _ _ _ _ _ (unitOfCertificate u a45 b45 t45 branchPolynomial _ _ cert45 root) row

private def a46 : Coeffs := [22]
private def b46 : Coeffs := [0x443523804b2]
private def t46 : Coeffs := [0]
private theorem cert46 : add (product b46 a46) (product t46 branchPolynomial) =
    0x5dc910d0674c :: List.replicate 35 0 := by decide +kernel
theorem step46 {K : Type*} [CommRing K] (u q11y22 rhs : K) (root : ev u branchPolynomial = 0)
    (row : -(ev u a46 * q11y22) + rhs = 0) :
    ((0x5dc910d0674c : Int) : K) * q11y22 = ev u b46 * rhs :=
  applyPivot _ _ _ _ _ (unitOfCertificate u a46 b46 t46 branchPolynomial _ _ cert46 root) row

private def a47 : Coeffs := [24]
private def b47 : Coeffs := [0x221a91c0259]
private def t47 : Coeffs := [0]
private theorem cert47 : add (product b47 a47) (product t47 branchPolynomial) =
    0x3327daa03858 :: List.replicate 35 0 := by decide +kernel
theorem step47 {K : Type*} [CommRing K] (u q12y24 rhs : K) (root : ev u branchPolynomial = 0)
    (row : -(ev u a47 * q12y24) + rhs = 0) :
    ((0x3327daa03858 : Int) : K) * q12y24 = ev u b47 * rhs :=
  applyPivot _ _ _ _ _ (unitOfCertificate u a47 b47 t47 branchPolynomial _ _ cert47 root) row

end WindowScalar
