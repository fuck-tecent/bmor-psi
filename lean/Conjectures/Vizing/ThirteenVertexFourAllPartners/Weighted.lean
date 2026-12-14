import Conjectures.Vizing.ThirteenVertexFourAllPartners.Swar

section

open Finset

namespace Vizing13

private def L := Nat.land
private def O := Nat.lor
private def X := Nat.xor

private def pushes4_r1 (k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a1 a2 a4 a8 : ℕ) : ℕ → ℕ
  | 1 => (L (O nr0 k1) (L (O nr1 (O k1 (O a2 (O a4 a8)))) (L (O nr2 k2) (L (O nr3 (O k2 (O a2 (O a4 a8)))) (L nr4 (L (O nr5 (O a2 (O a4 a8))) (L (O nr6 k3) (L (O nr7 (O k3 (O a2 (O a4 a8)))) (L nr8 (L (O nr9 (O a2 (O a4 a8))) (L nr10 (L (O nr11 (O a2 (O a4 a8))) (L nr12 (L (O nr13 (O a2 (O a4 a8))) (O nr14 k4)))))))))))))))
  | 2 => (L nr0 (L (O nr1 k2) (L (O nr2 (O a1 (O a4 a8))) (L (O nr3 (O k2 (O a4 a8))) (L nr4 (L (O nr5 k3) (L (O nr6 (O a1 (O a4 a8))) (L (O nr7 (O k3 (O a4 a8))) (L nr8 (L nr9 (L (O nr10 (O a1 (O a4 a8))) (L (O nr11 (O a4 a8)) (L nr12 (L (O nr13 k4) (O nr14 (O a1 (O a4 a8)))))))))))))))))
  | 4 => (L nr0 (L nr1 (L nr2 (L (O nr3 k3) (L (O nr4 (O a1 (O a2 a8))) (L (O nr5 (O a2 a8)) (L (O nr6 (O a1 a8)) (L (O nr7 (O k3 a8)) (L nr8 (L nr9 (L nr10 (L (O nr11 k4) (L (O nr12 (O a1 (O a2 a8))) (L (O nr13 (O a2 a8)) (O nr14 (O a1 a8))))))))))))))))
  | 8 => (L nr0 (L nr1 (L nr2 (L nr3 (L nr4 (L nr5 (L nr6 (L (O nr7 k4) (L (O nr8 (O a1 (O a2 a4))) (L (O nr9 (O a2 a4)) (L (O nr10 (O a1 a4)) (L (O nr11 a4) (L (O nr12 (O a1 a2)) (L (O nr13 a2) (O nr14 a1)))))))))))))))
  | _ => 0
private def pass4_r1 (fullT k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a1 a2 a4 a8 : ℕ) : ℕ :=
  let u1 := L a1 (pushes4_r1 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a1 a2 a4 a8 1)
  let u2 := L a2 (pushes4_r1 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a1 a2 a4 a8 2)
  let u4 := L a4 (pushes4_r1 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a1 a2 a4 a8 4)
  let u8 := L a8 (pushes4_r1 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a1 a2 a4 a8 8)
  L (O u1 (O u2 (O u4 u8))) (L (O (X fullT u1) (pushes4_r1 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 u1 u2 u4 u8 1)) (L (O (X fullT u2) (pushes4_r1 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 u1 u2 u4 u8 2)) (L (O (X fullT u4) (pushes4_r1 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 u1 u2 u4 u8 4)) (O (X fullT u8) (pushes4_r1 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 u1 u2 u4 u8 8)))))
private def pushes4_r2 (_k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a3 a5 a6 a9 a10 a12 : ℕ) : ℕ → ℕ
  | 3 => (L (O nr0 k2) (L (O nr1 (O k2 (O a6 (O a10 a12)))) (L (O nr2 (O k2 (O a5 (O a9 a12)))) (L (O nr3 (O k2 (O a5 (O a6 (O a9 (O a10 a12)))))) (L (O nr4 k3) (L (O nr5 (O k3 (O a6 (O a10 a12)))) (L (O nr6 (O k3 (O a5 (O a9 a12)))) (L (O nr7 (O k3 (O a5 (O a6 (O a9 (O a10 a12)))))) (L nr8 (L (O nr9 (O a6 (O a10 a12))) (L (O nr10 (O a5 (O a9 a12))) (L (O nr11 (O a5 (O a6 (O a9 (O a10 a12))))) (L (O nr12 k4) (L (O nr13 (O k4 (O a6 (O a10 a12)))) (O nr14 (O k4 (O a5 (O a9 a12))))))))))))))))))
  | 5 => (L nr0 (L (O nr1 (O a6 (O a10 a12))) (L (O nr2 k3) (L (O nr3 (O k3 (O a6 (O a10 a12)))) (L (O nr4 (O a3 (O a9 a10))) (L (O nr5 (O a3 (O a6 (O a9 (O a10 a12))))) (L (O nr6 (O k3 a9)) (L (O nr7 (O k3 (O a6 (O a9 (O a10 a12))))) (L nr8 (L (O nr9 (O a6 (O a10 a12))) (L (O nr10 k4) (L (O nr11 (O k4 (O a6 (O a10 a12)))) (L (O nr12 (O a3 (O a9 a10))) (L (O nr13 (O a3 (O a6 (O a9 (O a10 a12))))) (O nr14 (O k4 a9))))))))))))))))
  | 6 => (L nr0 (L (O nr1 k3) (L (O nr2 (O a5 (O a9 a12))) (L (O nr3 (O k3 a12)) (L (O nr4 (O a3 (O a9 a10))) (L (O nr5 (O k3 a10)) (L (O nr6 (O a3 (O a5 (O a9 (O a10 a12))))) (L (O nr7 (O k3 (O a10 a12))) (L nr8 (L (O nr9 k4) (L (O nr10 (O a5 (O a9 a12))) (L (O nr11 (O k4 a12)) (L (O nr12 (O a3 (O a9 a10))) (L (O nr13 (O k4 a10)) (O nr14 (O a3 (O a5 (O a9 (O a10 a12)))))))))))))))))))
  | 9 => (L nr0 (L (O nr1 (O a6 (O a10 a12))) (L nr2 (L (O nr3 (O a6 (O a10 a12))) (L nr4 (L (O nr5 (O a6 (O a10 a12))) (L (O nr6 k4) (L (O nr7 (O k4 (O a6 (O a10 a12)))) (L (O nr8 (O a3 (O a5 a6))) (L (O nr9 (O a3 (O a5 (O a6 (O a10 a12))))) (L (O nr10 a5) (L (O nr11 (O a5 (O a6 (O a10 a12)))) (L (O nr12 a3) (L (O nr13 (O a3 (O a6 (O a10 a12)))) (O nr14 k4)))))))))))))))
  | 10 => (L nr0 (L nr1 (L (O nr2 (O a5 (O a9 a12))) (L (O nr3 a12) (L nr4 (L (O nr5 k4) (L (O nr6 (O a5 (O a9 a12))) (L (O nr7 (O k4 a12)) (L (O nr8 (O a3 (O a5 a6))) (L (O nr9 a6) (L (O nr10 (O a3 (O a5 (O a6 (O a9 a12))))) (L (O nr11 (O a6 a12)) (L (O nr12 a3) (L (O nr13 k4) (O nr14 (O a3 (O a5 (O a9 a12))))))))))))))))))
  | 12 => (L nr0 (L nr1 (L nr2 (L (O nr3 k4) (L (O nr4 (O a3 (O a9 a10))) (L (O nr5 a10) (L (O nr6 a9) (L (O nr7 k4) (L (O nr8 (O a3 (O a5 a6))) (L (O nr9 a6) (L (O nr10 a5) (L (O nr11 k4) (L (O nr12 (O a3 (O a5 (O a6 (O a9 a10))))) (L (O nr13 (O a6 a10)) (O nr14 (O a5 a9))))))))))))))))
  | _ => 0
private def pass4_r2 (fullT _k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a3 a5 a6 a9 a10 a12 : ℕ) : ℕ :=
  let u3 := L a3 (pushes4_r2 _k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a3 a5 a6 a9 a10 a12 3)
  let u5 := L a5 (pushes4_r2 _k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a3 a5 a6 a9 a10 a12 5)
  let u6 := L a6 (pushes4_r2 _k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a3 a5 a6 a9 a10 a12 6)
  let u9 := L a9 (pushes4_r2 _k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a3 a5 a6 a9 a10 a12 9)
  let u10 := L a10 (pushes4_r2 _k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a3 a5 a6 a9 a10 a12 10)
  let u12 := L a12 (pushes4_r2 _k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a3 a5 a6 a9 a10 a12 12)
  L (O u3 (O u5 (O u6 (O u9 (O u10 u12))))) (L (O (X fullT u3) (pushes4_r2 _k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 u3 u5 u6 u9 u10 u12 3)) (L (O (X fullT u5) (pushes4_r2 _k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 u3 u5 u6 u9 u10 u12 5)) (L (O (X fullT u6) (pushes4_r2 _k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 u3 u5 u6 u9 u10 u12 6)) (L (O (X fullT u9) (pushes4_r2 _k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 u3 u5 u6 u9 u10 u12 9)) (L (O (X fullT u10) (pushes4_r2 _k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 u3 u5 u6 u9 u10 u12 10)) (O (X fullT u12) (pushes4_r2 _k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 u3 u5 u6 u9 u10 u12 12)))))))
private def pushes4_r3 (_k1 _k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a7 a11 a13 a14 : ℕ) : ℕ → ℕ
  | 7 => (L (O nr0 k3) (L (O nr1 (O k3 a14)) (L (O nr2 (O k3 a13)) (L (O nr3 (O k3 (O a13 a14))) (L (O nr4 (O k3 a11)) (L (O nr5 (O k3 (O a11 a14))) (L (O nr6 (O k3 (O a11 a13))) (L (O nr7 (O k3 (O a11 (O a13 a14)))) (L (O nr8 k4) (L (O nr9 (O k4 a14)) (L (O nr10 (O k4 a13)) (L (O nr11 (O k4 (O a13 a14))) (L (O nr12 (O k4 a11)) (L (O nr13 (O k4 (O a11 a14))) (O nr14 (O k4 (O a11 a13)))))))))))))))))
  | 11 => (L nr0 (L (O nr1 a14) (L (O nr2 a13) (L (O nr3 (O a13 a14)) (L (O nr4 k4) (L (O nr5 (O k4 a14)) (L (O nr6 (O k4 a13)) (L (O nr7 (O k4 (O a13 a14))) (L (O nr8 a7) (L (O nr9 (O a7 a14)) (L (O nr10 (O a7 a13)) (L (O nr11 (O a7 (O a13 a14))) (L (O nr12 k4) (L (O nr13 (O k4 a14)) (O nr14 (O k4 a13))))))))))))))))
  | 13 => (L nr0 (L (O nr1 a14) (L (O nr2 k4) (L (O nr3 (O k4 a14)) (L (O nr4 a11) (L (O nr5 (O a11 a14)) (L (O nr6 k4) (L (O nr7 (O k4 a14)) (L (O nr8 a7) (L (O nr9 (O a7 a14)) (L (O nr10 k4) (L (O nr11 (O k4 a14)) (L (O nr12 (O a7 a11)) (L (O nr13 (O a7 (O a11 a14))) (O nr14 k4)))))))))))))))
  | 14 => (L nr0 (L (O nr1 k4) (L (O nr2 a13) (L (O nr3 k4) (L (O nr4 a11) (L (O nr5 k4) (L (O nr6 (O a11 a13)) (L (O nr7 k4) (L (O nr8 a7) (L (O nr9 k4) (L (O nr10 (O a7 a13)) (L (O nr11 k4) (L (O nr12 (O a7 a11)) (L (O nr13 k4) (O nr14 (O a7 (O a11 a13)))))))))))))))))
  | _ => 0
private def pass4_r3 (fullT _k1 _k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a7 a11 a13 a14 : ℕ) : ℕ :=
  let u7 := L a7 (pushes4_r3 _k1 _k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a7 a11 a13 a14 7)
  let u11 := L a11 (pushes4_r3 _k1 _k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a7 a11 a13 a14 11)
  let u13 := L a13 (pushes4_r3 _k1 _k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a7 a11 a13 a14 13)
  let u14 := L a14 (pushes4_r3 _k1 _k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a7 a11 a13 a14 14)
  L (O u7 (O u11 (O u13 u14))) (L (O (X fullT u7) (pushes4_r3 _k1 _k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 u7 u11 u13 u14 7)) (L (O (X fullT u11) (pushes4_r3 _k1 _k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 u7 u11 u13 u14 11)) (L (O (X fullT u13) (pushes4_r3 _k1 _k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 u7 u11 u13 u14 13)) (O (X fullT u14) (pushes4_r3 _k1 _k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 u7 u11 u13 u14 14)))))

private def checkStateW4Core (G S fullG fullT p0 p1 p2 p3 p4 : ℕ) (swarC : Array ℕ)
    (guardMask guardLimit : ℕ) : Bool :=
  let c1m := L p1 (X fullT p0)
  let u1 := O p0 c1m
  let c2m := L p2 (X fullT u1)
  let u2 := O u1 c2m
  let c3m := L p3 (X fullT u2)
  let u3 := O u2 c3m
  let c4m := L p4 (X fullT u3)
  let u4 := O u3 c4m
  let b0 := O c1m c3m
  let b1 := O c2m c3m
  let b2 := c4m
  let acc := swarAccum32 G fullG swarC b0 b1 b2 S
  (u4 == fullT) && (L (Nat.sub guardLimit acc) guardMask == guardMask)

private def checkStateW4 (G S fullG fullT k1 k2 k3 k4 : ℕ) (W : Matrix) (swarC : Array ℕ)
    (guardMask guardLimit : ℕ) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : ℕ) (rawFit : ℕ → ℕ) : Bool :=
  let ge3 := O k3 k4
  let ge2 := O k2 ge3
  let nr0 := X fullT (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 0)
  let nr1 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 1) ge2)
  let nr2 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 2) ge2)
  let nr3 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 3) ge3)
  let nr4 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 4) ge3)
  let nr5 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 5) ge3)
  let nr6 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 6) ge3)
  let nr7 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 7) k4)
  let nr8 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 8) k4)
  let nr9 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 9) k4)
  let nr10 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 10) k4)
  let nr11 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 11) k4)
  let nr12 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 12) k4)
  let nr13 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 13) k4)
  let nr14 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 14) k4)
  let p0 := L (rawFit 0) (L nr0 (L nr1 (L nr2 (L nr3 (L nr4 (L nr5 (L nr6 (L nr7 (L nr8 (L nr9 (L nr10 (L nr11 (L nr12 (L nr13 nr14))))))))))))))
  let p1 := pass4_r1 fullT k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14
    (rawFit 1) (L (rawFit 2) ge2) (L (rawFit 4) ge3) (L (rawFit 8) k4)
  let p2 := pass4_r2 fullT k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14
    (L (rawFit 3) ge2) (L (rawFit 5) ge3) (L (rawFit 6) ge3) (L (rawFit 9) k4) (L (rawFit 10) k4) (L (rawFit 12) k4)
  let p3 := pass4_r3 fullT k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14
    (L (rawFit 7) ge3) (L (rawFit 11) k4) (L (rawFit 13) k4) (L (rawFit 14) k4)
  let p4 := k4
  checkStateW4Core G S fullG fullT p0 p1 p2 p3 p4 swarC guardMask guardLimit

def monoAllW4 (fullT : ℕ) (W : Matrix) : Bool :=
  (List.range 15).all fun A =>
    (List.range 4).all fun k =>
      let B := A ||| (1 <<< k)
      !(decide (B < 15)) || (monoPairW fullT W A B == fullT)

def checkTopFullW4 (k1 k2 k3 : ℕ) (W : Matrix) : Bool :=
  (List.range 13).all fun x =>
    (L (W 1 x) k1 == k1) && (L (W 3 x) k2 == k2) && (L (W 7 x) k3 == k3)

def weightedBatch4 (G S : ℕ) (rows : List (List ℕ)) (W : Matrix)
    (k1 k2 k3 k4 : ℕ) (swarC : Array ℕ) (swarM : ℕ) : Bool :=
  let fullG := ones G
  let fullT := ones (G * S)
  let gm := guardMask32 G
  let nArr : Array (Array ℕ) := Array.ofFn (n := 13) fun i =>
    Array.ofFn (n := 13) fun j => repG G S (rowsBit rows i.val j.val)
  let N (i j : ℕ) : ℕ := (nArr.getD i #[]).getD j 0
  let u12 := O k1 k2
  let u123 := O u12 k3
  let uAll := O u123 k4
  let partOk := (L k1 k2 == 0) && (L u12 k3 == 0) && (L u123 k4 == 0) && (uAll == fullT)
  let b0K := O k1 k3
  let b1K := O k2 k3
  let b2K := k4
  let sumK := swarAccum32 G fullG swarC b0K b1K b2K S
  let sumOk := (sumK == Nat.shiftLeft swarM 2)
  let chk := checkStateW4 G S fullG fullT k1 k2 k3 k4 W swarC gm
  (rows.length == G) &&
  checkStaticSWAR G S swarC swarM &&
  partOk && sumOk &&
  monoAllW4 fullT W &&
  checkTopFullW4 k1 k2 k3 W &&
  chk gm 0 0 0 0 0 0 0 0 0 0 0 0 0 (fun _ => fullT) &&
  allL1 (fun i => chk (Nat.add gm swarM)
    (N i 0) (N i 1) (N i 2) (N i 3) (N i 4) (N i 5) (N i 6)
    (N i 7) (N i 8) (N i 9) (N i 10) (N i 11) (N i 12) (fun C => W C i)) 13 &&
  allL2 (fun i j => chk (Nat.add gm (Nat.shiftLeft swarM 1))
    (O (N i 0) (N j 0)) (O (N i 1) (N j 1)) (O (N i 2) (N j 2))
    (O (N i 3) (N j 3)) (O (N i 4) (N j 4)) (O (N i 5) (N j 5))
    (O (N i 6) (N j 6)) (O (N i 7) (N j 7)) (O (N i 8) (N j 8))
    (O (N i 9) (N j 9)) (O (N i 10) (N j 10)) (O (N i 11) (N j 11))
    (O (N i 12) (N j 12)) (fun C => L (W C i) (W C j))) 13 &&
  allL3 (fun i j k =>
    let c (x : ℕ) := O (O (N i x) (N j x)) (N k x)
    chk (Nat.add gm (Nat.add swarM (Nat.shiftLeft swarM 1)))
      (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)
      (c 7) (c 8) (c 9) (c 10) (c 11) (c 12)
      (fun C => L (L (W C i) (W C j)) (W C k))) 13

noncomputable section

private theorem pushes4_r1_bit {h k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a1 a2 a4 a8 C B : ℕ}
    (hC : C ∈ [1,2,4,8]) (hB : B < 15)
    (hp : (pushes4_r1 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a1 a2 a4 a8 C).testBit h = true)
    (hnr : (match B with | 0 => nr0 | 1 => nr1 | 2 => nr2 | 3 => nr3 | 4 => nr4 | 5 => nr5 | 6 => nr6 | 7 => nr7 | 8 => nr8 | 9 => nr9 | 10 => nr10 | 11 => nr11 | 12 => nr12 | 13 => nr13 | 14 => nr14 | _ => 0).testBit h ≠ true) :
    ((match B ||| C with | 1 => k1 | 3 => k2 | 7 => k3 | 15 => k4 | _ => 0).testBit h = true) ∨
    ∃ D ∈ [1,2,4,8], maskImprove5 B C D = true ∧ (match D with | 1 => a1 | 2 => a2 | 4 => a4 | 8 => a8 | _ => 0).testBit h = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl
  · dsimp only [pushes4_r1] at hp
    rcases (by simpa only [L, natLand_bit] using hp) with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14⟩
    interval_cases B
    · have h1 := (natLor_bit.mp hb0).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb1).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1 | d2
        · exact Or.inr ⟨2, by decide, by decide, d0⟩
        · exact Or.inr ⟨4, by decide, by decide, d1⟩
        · exact Or.inr ⟨8, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb2).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb3).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1 | d2
        · exact Or.inr ⟨2, by decide, by decide, d0⟩
        · exact Or.inr ⟨4, by decide, by decide, d1⟩
        · exact Or.inr ⟨8, by decide, by decide, d2⟩
    · exact absurd hb4 hnr
    · have h1 := (natLor_bit.mp hb5).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨2, by decide, by decide, d0⟩
      · exact Or.inr ⟨4, by decide, by decide, d1⟩
      · exact Or.inr ⟨8, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb6).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb7).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1 | d2
        · exact Or.inr ⟨2, by decide, by decide, d0⟩
        · exact Or.inr ⟨4, by decide, by decide, d1⟩
        · exact Or.inr ⟨8, by decide, by decide, d2⟩
    · exact absurd hb8 hnr
    · have h1 := (natLor_bit.mp hb9).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨2, by decide, by decide, d0⟩
      · exact Or.inr ⟨4, by decide, by decide, d1⟩
      · exact Or.inr ⟨8, by decide, by decide, d2⟩
    · exact absurd hb10 hnr
    · have h1 := (natLor_bit.mp hb11).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨2, by decide, by decide, d0⟩
      · exact Or.inr ⟨4, by decide, by decide, d1⟩
      · exact Or.inr ⟨8, by decide, by decide, d2⟩
    · exact absurd hb12 hnr
    · have h1 := (natLor_bit.mp hb13).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨2, by decide, by decide, d0⟩
      · exact Or.inr ⟨4, by decide, by decide, d1⟩
      · exact Or.inr ⟨8, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb14).resolve_left hnr
      exact Or.inl h1
  · dsimp only [pushes4_r1] at hp
    rcases (by simpa only [L, natLand_bit] using hp) with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14⟩
    interval_cases B
    · exact absurd hb0 hnr
    · have h1 := (natLor_bit.mp hb1).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb2).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨1, by decide, by decide, d0⟩
      · exact Or.inr ⟨4, by decide, by decide, d1⟩
      · exact Or.inr ⟨8, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb3).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1
        · exact Or.inr ⟨4, by decide, by decide, d0⟩
        · exact Or.inr ⟨8, by decide, by decide, d1⟩
    · exact absurd hb4 hnr
    · have h1 := (natLor_bit.mp hb5).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb6).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨1, by decide, by decide, d0⟩
      · exact Or.inr ⟨4, by decide, by decide, d1⟩
      · exact Or.inr ⟨8, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb7).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1
        · exact Or.inr ⟨4, by decide, by decide, d0⟩
        · exact Or.inr ⟨8, by decide, by decide, d1⟩
    · exact absurd hb8 hnr
    · exact absurd hb9 hnr
    · have h1 := (natLor_bit.mp hb10).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨1, by decide, by decide, d0⟩
      · exact Or.inr ⟨4, by decide, by decide, d1⟩
      · exact Or.inr ⟨8, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb11).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1
      · exact Or.inr ⟨4, by decide, by decide, d0⟩
      · exact Or.inr ⟨8, by decide, by decide, d1⟩
    · exact absurd hb12 hnr
    · have h1 := (natLor_bit.mp hb13).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb14).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨1, by decide, by decide, d0⟩
      · exact Or.inr ⟨4, by decide, by decide, d1⟩
      · exact Or.inr ⟨8, by decide, by decide, d2⟩
  · dsimp only [pushes4_r1] at hp
    rcases (by simpa only [L, natLand_bit] using hp) with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14⟩
    interval_cases B
    · exact absurd hb0 hnr
    · exact absurd hb1 hnr
    · exact absurd hb2 hnr
    · have h1 := (natLor_bit.mp hb3).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb4).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨1, by decide, by decide, d0⟩
      · exact Or.inr ⟨2, by decide, by decide, d1⟩
      · exact Or.inr ⟨8, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb5).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1
      · exact Or.inr ⟨2, by decide, by decide, d0⟩
      · exact Or.inr ⟨8, by decide, by decide, d1⟩
    · have h1 := (natLor_bit.mp hb6).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1
      · exact Or.inr ⟨1, by decide, by decide, d0⟩
      · exact Or.inr ⟨8, by decide, by decide, d1⟩
    · have h1 := (natLor_bit.mp hb7).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · exact Or.inr ⟨8, by decide, by decide, hd⟩
    · exact absurd hb8 hnr
    · exact absurd hb9 hnr
    · exact absurd hb10 hnr
    · have h1 := (natLor_bit.mp hb11).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb12).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨1, by decide, by decide, d0⟩
      · exact Or.inr ⟨2, by decide, by decide, d1⟩
      · exact Or.inr ⟨8, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb13).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1
      · exact Or.inr ⟨2, by decide, by decide, d0⟩
      · exact Or.inr ⟨8, by decide, by decide, d1⟩
    · have h1 := (natLor_bit.mp hb14).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1
      · exact Or.inr ⟨1, by decide, by decide, d0⟩
      · exact Or.inr ⟨8, by decide, by decide, d1⟩
  · dsimp only [pushes4_r1] at hp
    rcases (by simpa only [L, natLand_bit] using hp) with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14⟩
    interval_cases B
    · exact absurd hb0 hnr
    · exact absurd hb1 hnr
    · exact absurd hb2 hnr
    · exact absurd hb3 hnr
    · exact absurd hb4 hnr
    · exact absurd hb5 hnr
    · exact absurd hb6 hnr
    · have h1 := (natLor_bit.mp hb7).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb8).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨1, by decide, by decide, d0⟩
      · exact Or.inr ⟨2, by decide, by decide, d1⟩
      · exact Or.inr ⟨4, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb9).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1
      · exact Or.inr ⟨2, by decide, by decide, d0⟩
      · exact Or.inr ⟨4, by decide, by decide, d1⟩
    · have h1 := (natLor_bit.mp hb10).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1
      · exact Or.inr ⟨1, by decide, by decide, d0⟩
      · exact Or.inr ⟨4, by decide, by decide, d1⟩
    · have h1 := (natLor_bit.mp hb11).resolve_left hnr
      exact Or.inr ⟨4, by decide, by decide, h1⟩
    · have h1 := (natLor_bit.mp hb12).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1
      · exact Or.inr ⟨1, by decide, by decide, d0⟩
      · exact Or.inr ⟨2, by decide, by decide, d1⟩
    · have h1 := (natLor_bit.mp hb13).resolve_left hnr
      exact Or.inr ⟨2, by decide, by decide, h1⟩
    · have h1 := (natLor_bit.mp hb14).resolve_left hnr
      exact Or.inr ⟨1, by decide, by decide, h1⟩
private theorem pushes4_r2_bit {h k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a3 a5 a6 a9 a10 a12 C B : ℕ}
    (hC : C ∈ [3,5,6,9,10,12]) (hB : B < 15)
    (hp : (pushes4_r2 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a3 a5 a6 a9 a10 a12 C).testBit h = true)
    (hnr : (match B with | 0 => nr0 | 1 => nr1 | 2 => nr2 | 3 => nr3 | 4 => nr4 | 5 => nr5 | 6 => nr6 | 7 => nr7 | 8 => nr8 | 9 => nr9 | 10 => nr10 | 11 => nr11 | 12 => nr12 | 13 => nr13 | 14 => nr14 | _ => 0).testBit h ≠ true) :
    ((match B ||| C with | 1 => k1 | 3 => k2 | 7 => k3 | 15 => k4 | _ => 0).testBit h = true) ∨
    ∃ D ∈ [3,5,6,9,10,12], maskImprove5 B C D = true ∧ (match D with | 3 => a3 | 5 => a5 | 6 => a6 | 9 => a9 | 10 => a10 | 12 => a12 | _ => 0).testBit h = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [pushes4_r2] at hp
    rcases (by simpa only [L, natLand_bit] using hp) with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14⟩
    interval_cases B
    · have h1 := (natLor_bit.mp hb0).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb1).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1 | d2
        · exact Or.inr ⟨6, by decide, by decide, d0⟩
        · exact Or.inr ⟨10, by decide, by decide, d1⟩
        · exact Or.inr ⟨12, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb2).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1 | d2
        · exact Or.inr ⟨5, by decide, by decide, d0⟩
        · exact Or.inr ⟨9, by decide, by decide, d1⟩
        · exact Or.inr ⟨12, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb3).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1 | d2 | d3 | d4
        · exact Or.inr ⟨5, by decide, by decide, d0⟩
        · exact Or.inr ⟨6, by decide, by decide, d1⟩
        · exact Or.inr ⟨9, by decide, by decide, d2⟩
        · exact Or.inr ⟨10, by decide, by decide, d3⟩
        · exact Or.inr ⟨12, by decide, by decide, d4⟩
    · have h1 := (natLor_bit.mp hb4).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb5).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1 | d2
        · exact Or.inr ⟨6, by decide, by decide, d0⟩
        · exact Or.inr ⟨10, by decide, by decide, d1⟩
        · exact Or.inr ⟨12, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb6).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1 | d2
        · exact Or.inr ⟨5, by decide, by decide, d0⟩
        · exact Or.inr ⟨9, by decide, by decide, d1⟩
        · exact Or.inr ⟨12, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb7).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1 | d2 | d3 | d4
        · exact Or.inr ⟨5, by decide, by decide, d0⟩
        · exact Or.inr ⟨6, by decide, by decide, d1⟩
        · exact Or.inr ⟨9, by decide, by decide, d2⟩
        · exact Or.inr ⟨10, by decide, by decide, d3⟩
        · exact Or.inr ⟨12, by decide, by decide, d4⟩
    · exact absurd hb8 hnr
    · have h1 := (natLor_bit.mp hb9).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨6, by decide, by decide, d0⟩
      · exact Or.inr ⟨10, by decide, by decide, d1⟩
      · exact Or.inr ⟨12, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb10).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨5, by decide, by decide, d0⟩
      · exact Or.inr ⟨9, by decide, by decide, d1⟩
      · exact Or.inr ⟨12, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb11).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2 | d3 | d4
      · exact Or.inr ⟨5, by decide, by decide, d0⟩
      · exact Or.inr ⟨6, by decide, by decide, d1⟩
      · exact Or.inr ⟨9, by decide, by decide, d2⟩
      · exact Or.inr ⟨10, by decide, by decide, d3⟩
      · exact Or.inr ⟨12, by decide, by decide, d4⟩
    · have h1 := (natLor_bit.mp hb12).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb13).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1 | d2
        · exact Or.inr ⟨6, by decide, by decide, d0⟩
        · exact Or.inr ⟨10, by decide, by decide, d1⟩
        · exact Or.inr ⟨12, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb14).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1 | d2
        · exact Or.inr ⟨5, by decide, by decide, d0⟩
        · exact Or.inr ⟨9, by decide, by decide, d1⟩
        · exact Or.inr ⟨12, by decide, by decide, d2⟩
  · dsimp only [pushes4_r2] at hp
    rcases (by simpa only [L, natLand_bit] using hp) with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14⟩
    interval_cases B
    · exact absurd hb0 hnr
    · have h1 := (natLor_bit.mp hb1).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨6, by decide, by decide, d0⟩
      · exact Or.inr ⟨10, by decide, by decide, d1⟩
      · exact Or.inr ⟨12, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb2).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb3).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1 | d2
        · exact Or.inr ⟨6, by decide, by decide, d0⟩
        · exact Or.inr ⟨10, by decide, by decide, d1⟩
        · exact Or.inr ⟨12, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb4).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨3, by decide, by decide, d0⟩
      · exact Or.inr ⟨9, by decide, by decide, d1⟩
      · exact Or.inr ⟨10, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb5).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2 | d3 | d4
      · exact Or.inr ⟨3, by decide, by decide, d0⟩
      · exact Or.inr ⟨6, by decide, by decide, d1⟩
      · exact Or.inr ⟨9, by decide, by decide, d2⟩
      · exact Or.inr ⟨10, by decide, by decide, d3⟩
      · exact Or.inr ⟨12, by decide, by decide, d4⟩
    · have h1 := (natLor_bit.mp hb6).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · exact Or.inr ⟨9, by decide, by decide, hd⟩
    · have h1 := (natLor_bit.mp hb7).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1 | d2 | d3
        · exact Or.inr ⟨6, by decide, by decide, d0⟩
        · exact Or.inr ⟨9, by decide, by decide, d1⟩
        · exact Or.inr ⟨10, by decide, by decide, d2⟩
        · exact Or.inr ⟨12, by decide, by decide, d3⟩
    · exact absurd hb8 hnr
    · have h1 := (natLor_bit.mp hb9).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨6, by decide, by decide, d0⟩
      · exact Or.inr ⟨10, by decide, by decide, d1⟩
      · exact Or.inr ⟨12, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb10).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb11).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1 | d2
        · exact Or.inr ⟨6, by decide, by decide, d0⟩
        · exact Or.inr ⟨10, by decide, by decide, d1⟩
        · exact Or.inr ⟨12, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb12).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨3, by decide, by decide, d0⟩
      · exact Or.inr ⟨9, by decide, by decide, d1⟩
      · exact Or.inr ⟨10, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb13).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2 | d3 | d4
      · exact Or.inr ⟨3, by decide, by decide, d0⟩
      · exact Or.inr ⟨6, by decide, by decide, d1⟩
      · exact Or.inr ⟨9, by decide, by decide, d2⟩
      · exact Or.inr ⟨10, by decide, by decide, d3⟩
      · exact Or.inr ⟨12, by decide, by decide, d4⟩
    · have h1 := (natLor_bit.mp hb14).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · exact Or.inr ⟨9, by decide, by decide, hd⟩
  · dsimp only [pushes4_r2] at hp
    rcases (by simpa only [L, natLand_bit] using hp) with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14⟩
    interval_cases B
    · exact absurd hb0 hnr
    · have h1 := (natLor_bit.mp hb1).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb2).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨5, by decide, by decide, d0⟩
      · exact Or.inr ⟨9, by decide, by decide, d1⟩
      · exact Or.inr ⟨12, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb3).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · exact Or.inr ⟨12, by decide, by decide, hd⟩
    · have h1 := (natLor_bit.mp hb4).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨3, by decide, by decide, d0⟩
      · exact Or.inr ⟨9, by decide, by decide, d1⟩
      · exact Or.inr ⟨10, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb5).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · exact Or.inr ⟨10, by decide, by decide, hd⟩
    · have h1 := (natLor_bit.mp hb6).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2 | d3 | d4
      · exact Or.inr ⟨3, by decide, by decide, d0⟩
      · exact Or.inr ⟨5, by decide, by decide, d1⟩
      · exact Or.inr ⟨9, by decide, by decide, d2⟩
      · exact Or.inr ⟨10, by decide, by decide, d3⟩
      · exact Or.inr ⟨12, by decide, by decide, d4⟩
    · have h1 := (natLor_bit.mp hb7).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1
        · exact Or.inr ⟨10, by decide, by decide, d0⟩
        · exact Or.inr ⟨12, by decide, by decide, d1⟩
    · exact absurd hb8 hnr
    · have h1 := (natLor_bit.mp hb9).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb10).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨5, by decide, by decide, d0⟩
      · exact Or.inr ⟨9, by decide, by decide, d1⟩
      · exact Or.inr ⟨12, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb11).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · exact Or.inr ⟨12, by decide, by decide, hd⟩
    · have h1 := (natLor_bit.mp hb12).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨3, by decide, by decide, d0⟩
      · exact Or.inr ⟨9, by decide, by decide, d1⟩
      · exact Or.inr ⟨10, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb13).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · exact Or.inr ⟨10, by decide, by decide, hd⟩
    · have h1 := (natLor_bit.mp hb14).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2 | d3 | d4
      · exact Or.inr ⟨3, by decide, by decide, d0⟩
      · exact Or.inr ⟨5, by decide, by decide, d1⟩
      · exact Or.inr ⟨9, by decide, by decide, d2⟩
      · exact Or.inr ⟨10, by decide, by decide, d3⟩
      · exact Or.inr ⟨12, by decide, by decide, d4⟩
  · dsimp only [pushes4_r2] at hp
    rcases (by simpa only [L, natLand_bit] using hp) with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14⟩
    interval_cases B
    · exact absurd hb0 hnr
    · have h1 := (natLor_bit.mp hb1).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨6, by decide, by decide, d0⟩
      · exact Or.inr ⟨10, by decide, by decide, d1⟩
      · exact Or.inr ⟨12, by decide, by decide, d2⟩
    · exact absurd hb2 hnr
    · have h1 := (natLor_bit.mp hb3).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨6, by decide, by decide, d0⟩
      · exact Or.inr ⟨10, by decide, by decide, d1⟩
      · exact Or.inr ⟨12, by decide, by decide, d2⟩
    · exact absurd hb4 hnr
    · have h1 := (natLor_bit.mp hb5).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨6, by decide, by decide, d0⟩
      · exact Or.inr ⟨10, by decide, by decide, d1⟩
      · exact Or.inr ⟨12, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb6).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb7).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1 | d2
        · exact Or.inr ⟨6, by decide, by decide, d0⟩
        · exact Or.inr ⟨10, by decide, by decide, d1⟩
        · exact Or.inr ⟨12, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb8).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨3, by decide, by decide, d0⟩
      · exact Or.inr ⟨5, by decide, by decide, d1⟩
      · exact Or.inr ⟨6, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb9).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2 | d3 | d4
      · exact Or.inr ⟨3, by decide, by decide, d0⟩
      · exact Or.inr ⟨5, by decide, by decide, d1⟩
      · exact Or.inr ⟨6, by decide, by decide, d2⟩
      · exact Or.inr ⟨10, by decide, by decide, d3⟩
      · exact Or.inr ⟨12, by decide, by decide, d4⟩
    · have h1 := (natLor_bit.mp hb10).resolve_left hnr
      exact Or.inr ⟨5, by decide, by decide, h1⟩
    · have h1 := (natLor_bit.mp hb11).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2 | d3
      · exact Or.inr ⟨5, by decide, by decide, d0⟩
      · exact Or.inr ⟨6, by decide, by decide, d1⟩
      · exact Or.inr ⟨10, by decide, by decide, d2⟩
      · exact Or.inr ⟨12, by decide, by decide, d3⟩
    · have h1 := (natLor_bit.mp hb12).resolve_left hnr
      exact Or.inr ⟨3, by decide, by decide, h1⟩
    · have h1 := (natLor_bit.mp hb13).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2 | d3
      · exact Or.inr ⟨3, by decide, by decide, d0⟩
      · exact Or.inr ⟨6, by decide, by decide, d1⟩
      · exact Or.inr ⟨10, by decide, by decide, d2⟩
      · exact Or.inr ⟨12, by decide, by decide, d3⟩
    · have h1 := (natLor_bit.mp hb14).resolve_left hnr
      exact Or.inl h1
  · dsimp only [pushes4_r2] at hp
    rcases (by simpa only [L, natLand_bit] using hp) with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14⟩
    interval_cases B
    · exact absurd hb0 hnr
    · exact absurd hb1 hnr
    · have h1 := (natLor_bit.mp hb2).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨5, by decide, by decide, d0⟩
      · exact Or.inr ⟨9, by decide, by decide, d1⟩
      · exact Or.inr ⟨12, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb3).resolve_left hnr
      exact Or.inr ⟨12, by decide, by decide, h1⟩
    · exact absurd hb4 hnr
    · have h1 := (natLor_bit.mp hb5).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb6).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨5, by decide, by decide, d0⟩
      · exact Or.inr ⟨9, by decide, by decide, d1⟩
      · exact Or.inr ⟨12, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb7).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · exact Or.inr ⟨12, by decide, by decide, hd⟩
    · have h1 := (natLor_bit.mp hb8).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨3, by decide, by decide, d0⟩
      · exact Or.inr ⟨5, by decide, by decide, d1⟩
      · exact Or.inr ⟨6, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb9).resolve_left hnr
      exact Or.inr ⟨6, by decide, by decide, h1⟩
    · have h1 := (natLor_bit.mp hb10).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2 | d3 | d4
      · exact Or.inr ⟨3, by decide, by decide, d0⟩
      · exact Or.inr ⟨5, by decide, by decide, d1⟩
      · exact Or.inr ⟨6, by decide, by decide, d2⟩
      · exact Or.inr ⟨9, by decide, by decide, d3⟩
      · exact Or.inr ⟨12, by decide, by decide, d4⟩
    · have h1 := (natLor_bit.mp hb11).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1
      · exact Or.inr ⟨6, by decide, by decide, d0⟩
      · exact Or.inr ⟨12, by decide, by decide, d1⟩
    · have h1 := (natLor_bit.mp hb12).resolve_left hnr
      exact Or.inr ⟨3, by decide, by decide, h1⟩
    · have h1 := (natLor_bit.mp hb13).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb14).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2 | d3
      · exact Or.inr ⟨3, by decide, by decide, d0⟩
      · exact Or.inr ⟨5, by decide, by decide, d1⟩
      · exact Or.inr ⟨9, by decide, by decide, d2⟩
      · exact Or.inr ⟨12, by decide, by decide, d3⟩
  · dsimp only [pushes4_r2] at hp
    rcases (by simpa only [L, natLand_bit] using hp) with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14⟩
    interval_cases B
    · exact absurd hb0 hnr
    · exact absurd hb1 hnr
    · exact absurd hb2 hnr
    · have h1 := (natLor_bit.mp hb3).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb4).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨3, by decide, by decide, d0⟩
      · exact Or.inr ⟨9, by decide, by decide, d1⟩
      · exact Or.inr ⟨10, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb5).resolve_left hnr
      exact Or.inr ⟨10, by decide, by decide, h1⟩
    · have h1 := (natLor_bit.mp hb6).resolve_left hnr
      exact Or.inr ⟨9, by decide, by decide, h1⟩
    · have h1 := (natLor_bit.mp hb7).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb8).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨3, by decide, by decide, d0⟩
      · exact Or.inr ⟨5, by decide, by decide, d1⟩
      · exact Or.inr ⟨6, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb9).resolve_left hnr
      exact Or.inr ⟨6, by decide, by decide, h1⟩
    · have h1 := (natLor_bit.mp hb10).resolve_left hnr
      exact Or.inr ⟨5, by decide, by decide, h1⟩
    · have h1 := (natLor_bit.mp hb11).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb12).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2 | d3 | d4
      · exact Or.inr ⟨3, by decide, by decide, d0⟩
      · exact Or.inr ⟨5, by decide, by decide, d1⟩
      · exact Or.inr ⟨6, by decide, by decide, d2⟩
      · exact Or.inr ⟨9, by decide, by decide, d3⟩
      · exact Or.inr ⟨10, by decide, by decide, d4⟩
    · have h1 := (natLor_bit.mp hb13).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1
      · exact Or.inr ⟨6, by decide, by decide, d0⟩
      · exact Or.inr ⟨10, by decide, by decide, d1⟩
    · have h1 := (natLor_bit.mp hb14).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1
      · exact Or.inr ⟨5, by decide, by decide, d0⟩
      · exact Or.inr ⟨9, by decide, by decide, d1⟩
private theorem pushes4_r3_bit {h k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a7 a11 a13 a14 C B : ℕ}
    (hC : C ∈ [7,11,13,14]) (hB : B < 15)
    (hp : (pushes4_r3 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a7 a11 a13 a14 C).testBit h = true)
    (hnr : (match B with | 0 => nr0 | 1 => nr1 | 2 => nr2 | 3 => nr3 | 4 => nr4 | 5 => nr5 | 6 => nr6 | 7 => nr7 | 8 => nr8 | 9 => nr9 | 10 => nr10 | 11 => nr11 | 12 => nr12 | 13 => nr13 | 14 => nr14 | _ => 0).testBit h ≠ true) :
    ((match B ||| C with | 1 => k1 | 3 => k2 | 7 => k3 | 15 => k4 | _ => 0).testBit h = true) ∨
    ∃ D ∈ [7,11,13,14], maskImprove5 B C D = true ∧ (match D with | 7 => a7 | 11 => a11 | 13 => a13 | 14 => a14 | _ => 0).testBit h = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl
  · dsimp only [pushes4_r3] at hp
    rcases (by simpa only [L, natLand_bit] using hp) with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14⟩
    interval_cases B
    · have h1 := (natLor_bit.mp hb0).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb1).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · exact Or.inr ⟨14, by decide, by decide, hd⟩
    · have h1 := (natLor_bit.mp hb2).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · exact Or.inr ⟨13, by decide, by decide, hd⟩
    · have h1 := (natLor_bit.mp hb3).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1
        · exact Or.inr ⟨13, by decide, by decide, d0⟩
        · exact Or.inr ⟨14, by decide, by decide, d1⟩
    · have h1 := (natLor_bit.mp hb4).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · exact Or.inr ⟨11, by decide, by decide, hd⟩
    · have h1 := (natLor_bit.mp hb5).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1
        · exact Or.inr ⟨11, by decide, by decide, d0⟩
        · exact Or.inr ⟨14, by decide, by decide, d1⟩
    · have h1 := (natLor_bit.mp hb6).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1
        · exact Or.inr ⟨11, by decide, by decide, d0⟩
        · exact Or.inr ⟨13, by decide, by decide, d1⟩
    · have h1 := (natLor_bit.mp hb7).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1 | d2
        · exact Or.inr ⟨11, by decide, by decide, d0⟩
        · exact Or.inr ⟨13, by decide, by decide, d1⟩
        · exact Or.inr ⟨14, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb8).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb9).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · exact Or.inr ⟨14, by decide, by decide, hd⟩
    · have h1 := (natLor_bit.mp hb10).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · exact Or.inr ⟨13, by decide, by decide, hd⟩
    · have h1 := (natLor_bit.mp hb11).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1
        · exact Or.inr ⟨13, by decide, by decide, d0⟩
        · exact Or.inr ⟨14, by decide, by decide, d1⟩
    · have h1 := (natLor_bit.mp hb12).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · exact Or.inr ⟨11, by decide, by decide, hd⟩
    · have h1 := (natLor_bit.mp hb13).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1
        · exact Or.inr ⟨11, by decide, by decide, d0⟩
        · exact Or.inr ⟨14, by decide, by decide, d1⟩
    · have h1 := (natLor_bit.mp hb14).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1
        · exact Or.inr ⟨11, by decide, by decide, d0⟩
        · exact Or.inr ⟨13, by decide, by decide, d1⟩
  · dsimp only [pushes4_r3] at hp
    rcases (by simpa only [L, natLand_bit] using hp) with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14⟩
    interval_cases B
    · exact absurd hb0 hnr
    · have h1 := (natLor_bit.mp hb1).resolve_left hnr
      exact Or.inr ⟨14, by decide, by decide, h1⟩
    · have h1 := (natLor_bit.mp hb2).resolve_left hnr
      exact Or.inr ⟨13, by decide, by decide, h1⟩
    · have h1 := (natLor_bit.mp hb3).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1
      · exact Or.inr ⟨13, by decide, by decide, d0⟩
      · exact Or.inr ⟨14, by decide, by decide, d1⟩
    · have h1 := (natLor_bit.mp hb4).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb5).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · exact Or.inr ⟨14, by decide, by decide, hd⟩
    · have h1 := (natLor_bit.mp hb6).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · exact Or.inr ⟨13, by decide, by decide, hd⟩
    · have h1 := (natLor_bit.mp hb7).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · rcases (by simpa only [O, natLor_bit] using hd) with d0 | d1
        · exact Or.inr ⟨13, by decide, by decide, d0⟩
        · exact Or.inr ⟨14, by decide, by decide, d1⟩
    · have h1 := (natLor_bit.mp hb8).resolve_left hnr
      exact Or.inr ⟨7, by decide, by decide, h1⟩
    · have h1 := (natLor_bit.mp hb9).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1
      · exact Or.inr ⟨7, by decide, by decide, d0⟩
      · exact Or.inr ⟨14, by decide, by decide, d1⟩
    · have h1 := (natLor_bit.mp hb10).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1
      · exact Or.inr ⟨7, by decide, by decide, d0⟩
      · exact Or.inr ⟨13, by decide, by decide, d1⟩
    · have h1 := (natLor_bit.mp hb11).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨7, by decide, by decide, d0⟩
      · exact Or.inr ⟨13, by decide, by decide, d1⟩
      · exact Or.inr ⟨14, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb12).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb13).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · exact Or.inr ⟨14, by decide, by decide, hd⟩
    · have h1 := (natLor_bit.mp hb14).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · exact Or.inr ⟨13, by decide, by decide, hd⟩
  · dsimp only [pushes4_r3] at hp
    rcases (by simpa only [L, natLand_bit] using hp) with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14⟩
    interval_cases B
    · exact absurd hb0 hnr
    · have h1 := (natLor_bit.mp hb1).resolve_left hnr
      exact Or.inr ⟨14, by decide, by decide, h1⟩
    · have h1 := (natLor_bit.mp hb2).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb3).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · exact Or.inr ⟨14, by decide, by decide, hd⟩
    · have h1 := (natLor_bit.mp hb4).resolve_left hnr
      exact Or.inr ⟨11, by decide, by decide, h1⟩
    · have h1 := (natLor_bit.mp hb5).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1
      · exact Or.inr ⟨11, by decide, by decide, d0⟩
      · exact Or.inr ⟨14, by decide, by decide, d1⟩
    · have h1 := (natLor_bit.mp hb6).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb7).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · exact Or.inr ⟨14, by decide, by decide, hd⟩
    · have h1 := (natLor_bit.mp hb8).resolve_left hnr
      exact Or.inr ⟨7, by decide, by decide, h1⟩
    · have h1 := (natLor_bit.mp hb9).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1
      · exact Or.inr ⟨7, by decide, by decide, d0⟩
      · exact Or.inr ⟨14, by decide, by decide, d1⟩
    · have h1 := (natLor_bit.mp hb10).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb11).resolve_left hnr
      rcases natLor_bit.mp h1 with heq | hd
      · exact Or.inl heq
      · exact Or.inr ⟨14, by decide, by decide, hd⟩
    · have h1 := (natLor_bit.mp hb12).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1
      · exact Or.inr ⟨7, by decide, by decide, d0⟩
      · exact Or.inr ⟨11, by decide, by decide, d1⟩
    · have h1 := (natLor_bit.mp hb13).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨7, by decide, by decide, d0⟩
      · exact Or.inr ⟨11, by decide, by decide, d1⟩
      · exact Or.inr ⟨14, by decide, by decide, d2⟩
    · have h1 := (natLor_bit.mp hb14).resolve_left hnr
      exact Or.inl h1
  · dsimp only [pushes4_r3] at hp
    rcases (by simpa only [L, natLand_bit] using hp) with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14⟩
    interval_cases B
    · exact absurd hb0 hnr
    · have h1 := (natLor_bit.mp hb1).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb2).resolve_left hnr
      exact Or.inr ⟨13, by decide, by decide, h1⟩
    · have h1 := (natLor_bit.mp hb3).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb4).resolve_left hnr
      exact Or.inr ⟨11, by decide, by decide, h1⟩
    · have h1 := (natLor_bit.mp hb5).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb6).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1
      · exact Or.inr ⟨11, by decide, by decide, d0⟩
      · exact Or.inr ⟨13, by decide, by decide, d1⟩
    · have h1 := (natLor_bit.mp hb7).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb8).resolve_left hnr
      exact Or.inr ⟨7, by decide, by decide, h1⟩
    · have h1 := (natLor_bit.mp hb9).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb10).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1
      · exact Or.inr ⟨7, by decide, by decide, d0⟩
      · exact Or.inr ⟨13, by decide, by decide, d1⟩
    · have h1 := (natLor_bit.mp hb11).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb12).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1
      · exact Or.inr ⟨7, by decide, by decide, d0⟩
      · exact Or.inr ⟨11, by decide, by decide, d1⟩
    · have h1 := (natLor_bit.mp hb13).resolve_left hnr
      exact Or.inl h1
    · have h1 := (natLor_bit.mp hb14).resolve_left hnr
      rcases (by simpa only [O, natLor_bit] using h1) with d0 | d1 | d2
      · exact Or.inr ⟨7, by decide, by decide, d0⟩
      · exact Or.inr ⟨11, by decide, by decide, d1⟩
      · exact Or.inr ⟨13, by decide, by decide, d2⟩

private theorem monoAllW4_sub {fullT h A B : ℕ} {W : Matrix}
    (hf : fullT.testBit h = true) (hm : monoAllW4 fullT W = true)
    (hA : A < 15) (hB : B < 15) (hsub : ∀ i, A.testBit i = true → B.testBit i = true) :
    ∀ x : V, (W A x.val).testBit h = true → (W B x.val).testBit h = true := by
  have hstep : ∀ A' k, A' < 15 → k < 4 → (A' ||| (1 <<< k)) < 15 →
      ∀ x : V, (W A' x.val).testBit h = true → (W (A' ||| (1 <<< k)) x.val).testBit h = true := by
    intro A' k hA' hk hlt
    unfold monoAllW4 at hm
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hm
    have h1 := (hm A' hA' k hk).resolve_left (not_not.mpr hlt)
    exact monoPairW_bit hf (by rw [h1]; exact hf)
  have hshl1 : ∀ k i, (1 <<< k).testBit i = decide (k = i) := fun k i => by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  have hb_step : ∀ (A' k : ℕ), A' < 15 → k < 4 → (∀ i, A'.testBit i = true → B.testBit i = true) →
      let A'' := if B.testBit k then A' ||| (1 <<< k) else A'
      A'' < 15 ∧ (∀ i, A''.testBit i = true → B.testBit i = true) ∧
      (∀ i < k + 1, A''.testBit i = B.testBit i ∨ i < k ∧ A'.testBit i ≠ B.testBit i) ∧
      (∀ x : V, (W A' x.val).testBit h = true → (W A'' x.val).testBit h = true) := by
    intro A' k hA' hk hle
    by_cases hBk : B.testBit k = true
    · have hsub'' : ∀ i, (A' ||| (1 <<< k)).testBit i = true → B.testBit i = true := by
        intro i hi
        rw [Nat.testBit_or, Bool.or_eq_true] at hi
        rcases hi with h1 | h2
        · exact hle i h1
        · rw [hshl1] at h2; have : k = i := of_decide_eq_true h2; subst this; exact hBk
      have hle_nat : A' ||| (1 <<< k) ≤ B := by
        have hand : (A' ||| (1 <<< k)) &&& B = A' ||| (1 <<< k) := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_and]
          cases h1 : (A' ||| (1 <<< k)).testBit i
          · simp
          · simp [hsub'' i h1]
        rw [← hand]; exact Nat.and_le_right
      have hlt'' : A' ||| (1 <<< k) < 15 := hle_nat.trans_lt hB
      refine ⟨by simpa [hBk] using hlt'', by simpa [hBk] using hsub'', ?_, ?_⟩
      · intro i hi
        simp only [hBk, ite_true]
        by_cases hik : i = k
        · subst hik; left; rw [Nat.testBit_or, hshl1]; simp [hBk]
        · by_cases heq : A'.testBit i = B.testBit i
          · left; rw [Nat.testBit_or, hshl1, decide_eq_false (Ne.symm hik), Bool.or_false, heq]
          · right; exact ⟨by omega, heq⟩
      · intro x hx; simpa [hBk] using hstep A' k hA' hk hlt'' x hx
    · have hBkf : B.testBit k = false := Bool.eq_false_iff.mpr hBk
      refine ⟨by simpa [hBkf] using hA', by simpa [hBkf] using hle, ?_, fun x hx => by simpa [hBkf] using hx⟩
      intro i hi
      simp only [hBkf, Bool.false_eq_true, ite_false]
      by_cases hik : i = k
      · subst hik; left
        cases h1 : A'.testBit i
        · exact hBkf.symm
        · exact absurd (hle i h1) hBk
      · by_cases heq : A'.testBit i = B.testBit i
        · exact Or.inl heq
        · exact Or.inr ⟨by omega, heq⟩
  have s0 := hb_step A 0 hA (by decide) hsub
  set A1 := if B.testBit 0 then A ||| (1 <<< 0) else A
  have s1 := hb_step A1 1 s0.1 (by decide) s0.2.1
  set A2 := if B.testBit 1 then A1 ||| (1 <<< 1) else A1
  have s2 := hb_step A2 2 s1.1 (by decide) s1.2.1
  set A3 := if B.testBit 2 then A2 ||| (1 <<< 2) else A2
  have s3 := hb_step A3 3 s2.1 (by decide) s2.2.1
  set A4 := if B.testBit 3 then A3 ||| (1 <<< 3) else A3
  have hA4 : A4 = B := by
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 4
    · have h0 : A1.testBit 0 = B.testBit 0 := (s0.2.2.1 0 (by decide)).resolve_right (by omega)
      have h1 : ∀ j < 2, A2.testBit j = B.testBit j := fun j hj => by
        rcases s1.2.2.1 j hj with h | ⟨h, hne⟩
        · exact h
        · have hj0 : j = 0 := by omega
          subst hj0; exact absurd h0 hne
      have h2 : ∀ j < 3, A3.testBit j = B.testBit j := fun j hj => by
        rcases s2.2.2.1 j hj with h | ⟨h, hne⟩
        · exact h
        · exact absurd (h1 j h) hne
      rcases s3.2.2.1 i hi with h | ⟨h, hne⟩
      · exact h
      · exact absurd (h2 i h) hne
    · have hp : 16 ≤ 2 ^ i := calc 16 = 2 ^ 4 := rfl
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (by have := s3.1; omega), Nat.testBit_lt_two_pow (by omega)]
  intro x hx
  rw [← hA4]
  exact s3.2.2.2 x (s2.2.2.2 x (s1.2.2.2 x (s0.2.2.2 x hx)))

private theorem xor_full_bit {full x h : ℕ} (hf : full.testBit h = true) :
    (X full x).testBit h = true ↔ x.testBit h ≠ true := by
  simp only [X, natXor_tb, hf]
  cases x.testBit h <;> simp

private theorem bitSet5_or {a b : ℕ} : bitSet 5 (a ||| b) = bitSet 5 a ∪ bitSet 5 b := by
  ext i; simp [mem_bitSet, Nat.testBit_or]

private theorem maskFor5_lt (B : Finset (Fin 5)) : maskFor B < 32 := maskFor_lt B

private theorem card_bitSet5_mem {C r : ℕ}
    (h : (r = 1 ∧ C ∈ [1,2,4,8]) ∨ (r = 2 ∧ C ∈ [3,5,6,9,10,12]) ∨ (r = 3 ∧ C ∈ [7,11,13,14])) :
    (bitSet 5 C).card = r ∧ C < 15 := by
  rcases h with ⟨rfl, hC⟩ | ⟨rfl, hC⟩ | ⟨rfl, hC⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl <;> decide

private theorem pass4_ok_r1 {fullT h k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a1 a2 a4 a8 : ℕ}
    (hf : fullT.testBit h = true)
    (hp : (pass4_r1 fullT k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a1 a2 a4 a8).testBit h = true) :
    ∃ U : Finset ℕ, U.Nonempty ∧
      (∀ C ∈ U, C ∈ [1,2,4,8] ∧ (match C with | 1 => a1 | 2 => a2 | 4 => a4 | 8 => a8 | _ => 0).testBit h = true) ∧
      (∀ C ∈ U, ∀ B < 15,
        (match B with | 0 => nr0 | 1 => nr1 | 2 => nr2 | 3 => nr3 | 4 => nr4 | 5 => nr5 | 6 => nr6 | 7 => nr7 | 8 => nr8 | 9 => nr9 | 10 => nr10 | 11 => nr11 | 12 => nr12 | 13 => nr13 | 14 => nr14 | _ => 0).testBit h ≠ true →
        ((match B ||| C with | 1 => k1 | 3 => k2 | 7 => k3 | 15 => k4 | _ => 0).testBit h = true) ∨
        ∃ D ∈ U, maskImprove5 B C D = true) := by
  unfold pass4_r1 at hp
  dsimp only at hp
  set u1 := L a1 (pushes4_r1 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a1 a2 a4 a8 1)
  set u2 := L a2 (pushes4_r1 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a1 a2 a4 a8 2)
  set u4 := L a4 (pushes4_r1 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a1 a2 a4 a8 4)
  set u8 := L a8 (pushes4_r1 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a1 a2 a4 a8 8)
  rcases (by simpa only [L, natLand_bit] using hp) with ⟨hne, h1, h2, h4, h8⟩
  let uVal : ℕ → ℕ | 1 => u1 | 2 => u2 | 4 => u4 | 8 => u8 | _ => 0
  let U : Finset ℕ := ([1, 2, 4, 8].toFinset).filter fun C => (uVal C).testBit h = true
  have hmemU : ∀ C, C ∈ U ↔ C ∈ [1, 2, 4, 8] ∧ (uVal C).testBit h = true := fun C => by simp [U]
  refine ⟨U, ?_, ?_, ?_⟩
  · rcases (by simpa only [O, natLor_bit] using hne) with hu | hu | hu | hu
    · exact ⟨1, (hmemU 1).mpr ⟨by decide, hu⟩⟩
    · exact ⟨2, (hmemU 2).mpr ⟨by decide, hu⟩⟩
    · exact ⟨4, (hmemU 4).mpr ⟨by decide, hu⟩⟩
    · exact ⟨8, (hmemU 8).mpr ⟨by decide, hu⟩⟩
  · intro C hC
    obtain ⟨hCin, huC⟩ := (hmemU C).mp hC
    refine ⟨hCin, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
    rcases hCin with rfl | rfl | rfl | rfl <;> exact (natLand_bit.mp huC).1
  · intro C hC B hB hnr
    obtain ⟨hCin, huC⟩ := (hmemU C).mp hC
    have hpush : (pushes4_r1 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 u1 u2 u4 u8 C).testBit h = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
      rcases hCin with rfl | rfl | rfl | rfl
      · exact (natLor_bit.mp h1).resolve_left (by rw [xor_full_bit hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h2).resolve_left (by rw [xor_full_bit hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h4).resolve_left (by rw [xor_full_bit hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h8).resolve_left (by rw [xor_full_bit hf]; exact not_not.mpr huC)
    rcases pushes4_r1_bit hCin hB hpush hnr with hfull | ⟨D, hDin, himp, huD⟩
    · exact Or.inl hfull
    · exact Or.inr ⟨D, (hmemU D).mpr ⟨hDin, huD⟩, himp⟩

private theorem pass4_ok_r2 {fullT h k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a3 a5 a6 a9 a10 a12 : ℕ}
    (hf : fullT.testBit h = true)
    (hp : (pass4_r2 fullT k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a3 a5 a6 a9 a10 a12).testBit h = true) :
    ∃ U : Finset ℕ, U.Nonempty ∧
      (∀ C ∈ U, C ∈ [3,5,6,9,10,12] ∧ (match C with | 3 => a3 | 5 => a5 | 6 => a6 | 9 => a9 | 10 => a10 | 12 => a12 | _ => 0).testBit h = true) ∧
      (∀ C ∈ U, ∀ B < 15,
        (match B with | 0 => nr0 | 1 => nr1 | 2 => nr2 | 3 => nr3 | 4 => nr4 | 5 => nr5 | 6 => nr6 | 7 => nr7 | 8 => nr8 | 9 => nr9 | 10 => nr10 | 11 => nr11 | 12 => nr12 | 13 => nr13 | 14 => nr14 | _ => 0).testBit h ≠ true →
        ((match B ||| C with | 1 => k1 | 3 => k2 | 7 => k3 | 15 => k4 | _ => 0).testBit h = true) ∨
        ∃ D ∈ U, maskImprove5 B C D = true) := by
  unfold pass4_r2 at hp
  dsimp only at hp
  set u3 := L a3 (pushes4_r2 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a3 a5 a6 a9 a10 a12 3)
  set u5 := L a5 (pushes4_r2 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a3 a5 a6 a9 a10 a12 5)
  set u6 := L a6 (pushes4_r2 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a3 a5 a6 a9 a10 a12 6)
  set u9 := L a9 (pushes4_r2 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a3 a5 a6 a9 a10 a12 9)
  set u10 := L a10 (pushes4_r2 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a3 a5 a6 a9 a10 a12 10)
  set u12 := L a12 (pushes4_r2 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a3 a5 a6 a9 a10 a12 12)
  rcases (by simpa only [L, natLand_bit] using hp) with ⟨hne, h3, h5, h6, h9, h10, h12⟩
  let uVal : ℕ → ℕ | 3 => u3 | 5 => u5 | 6 => u6 | 9 => u9 | 10 => u10 | 12 => u12 | _ => 0
  let U : Finset ℕ := ([3, 5, 6, 9, 10, 12].toFinset).filter fun C => (uVal C).testBit h = true
  have hmemU : ∀ C, C ∈ U ↔ C ∈ [3, 5, 6, 9, 10, 12] ∧ (uVal C).testBit h = true := fun C => by simp [U]
  refine ⟨U, ?_, ?_, ?_⟩
  · rcases (by simpa only [O, natLor_bit] using hne) with hu | hu | hu | hu | hu | hu
    · exact ⟨3, (hmemU 3).mpr ⟨by decide, hu⟩⟩
    · exact ⟨5, (hmemU 5).mpr ⟨by decide, hu⟩⟩
    · exact ⟨6, (hmemU 6).mpr ⟨by decide, hu⟩⟩
    · exact ⟨9, (hmemU 9).mpr ⟨by decide, hu⟩⟩
    · exact ⟨10, (hmemU 10).mpr ⟨by decide, hu⟩⟩
    · exact ⟨12, (hmemU 12).mpr ⟨by decide, hu⟩⟩
  · intro C hC
    obtain ⟨hCin, huC⟩ := (hmemU C).mp hC
    refine ⟨hCin, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
    rcases hCin with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (natLand_bit.mp huC).1
  · intro C hC B hB hnr
    obtain ⟨hCin, huC⟩ := (hmemU C).mp hC
    have hpush : (pushes4_r2 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 u3 u5 u6 u9 u10 u12 C).testBit h = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
      rcases hCin with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (natLor_bit.mp h3).resolve_left (by rw [xor_full_bit hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h5).resolve_left (by rw [xor_full_bit hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h6).resolve_left (by rw [xor_full_bit hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h9).resolve_left (by rw [xor_full_bit hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h10).resolve_left (by rw [xor_full_bit hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h12).resolve_left (by rw [xor_full_bit hf]; exact not_not.mpr huC)
    rcases pushes4_r2_bit hCin hB hpush hnr with hfull | ⟨D, hDin, himp, huD⟩
    · exact Or.inl hfull
    · exact Or.inr ⟨D, (hmemU D).mpr ⟨hDin, huD⟩, himp⟩

private theorem pass4_ok_r3 {fullT h k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a7 a11 a13 a14 : ℕ}
    (hf : fullT.testBit h = true)
    (hp : (pass4_r3 fullT k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a7 a11 a13 a14).testBit h = true) :
    ∃ U : Finset ℕ, U.Nonempty ∧
      (∀ C ∈ U, C ∈ [7,11,13,14] ∧ (match C with | 7 => a7 | 11 => a11 | 13 => a13 | 14 => a14 | _ => 0).testBit h = true) ∧
      (∀ C ∈ U, ∀ B < 15,
        (match B with | 0 => nr0 | 1 => nr1 | 2 => nr2 | 3 => nr3 | 4 => nr4 | 5 => nr5 | 6 => nr6 | 7 => nr7 | 8 => nr8 | 9 => nr9 | 10 => nr10 | 11 => nr11 | 12 => nr12 | 13 => nr13 | 14 => nr14 | _ => 0).testBit h ≠ true →
        ((match B ||| C with | 1 => k1 | 3 => k2 | 7 => k3 | 15 => k4 | _ => 0).testBit h = true) ∨
        ∃ D ∈ U, maskImprove5 B C D = true) := by
  unfold pass4_r3 at hp
  dsimp only at hp
  set u7 := L a7 (pushes4_r3 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a7 a11 a13 a14 7)
  set u11 := L a11 (pushes4_r3 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a7 a11 a13 a14 11)
  set u13 := L a13 (pushes4_r3 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a7 a11 a13 a14 13)
  set u14 := L a14 (pushes4_r3 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 a7 a11 a13 a14 14)
  rcases (by simpa only [L, natLand_bit] using hp) with ⟨hne, h7, h11, h13, h14⟩
  let uVal : ℕ → ℕ | 7 => u7 | 11 => u11 | 13 => u13 | 14 => u14 | _ => 0
  let U : Finset ℕ := ([7, 11, 13, 14].toFinset).filter fun C => (uVal C).testBit h = true
  have hmemU : ∀ C, C ∈ U ↔ C ∈ [7, 11, 13, 14] ∧ (uVal C).testBit h = true := fun C => by simp [U]
  refine ⟨U, ?_, ?_, ?_⟩
  · rcases (by simpa only [O, natLor_bit] using hne) with hu | hu | hu | hu
    · exact ⟨7, (hmemU 7).mpr ⟨by decide, hu⟩⟩
    · exact ⟨11, (hmemU 11).mpr ⟨by decide, hu⟩⟩
    · exact ⟨13, (hmemU 13).mpr ⟨by decide, hu⟩⟩
    · exact ⟨14, (hmemU 14).mpr ⟨by decide, hu⟩⟩
  · intro C hC
    obtain ⟨hCin, huC⟩ := (hmemU C).mp hC
    refine ⟨hCin, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
    rcases hCin with rfl | rfl | rfl | rfl <;> exact (natLand_bit.mp huC).1
  · intro C hC B hB hnr
    obtain ⟨hCin, huC⟩ := (hmemU C).mp hC
    have hpush : (pushes4_r3 k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 u7 u11 u13 u14 C).testBit h = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
      rcases hCin with rfl | rfl | rfl | rfl
      · exact (natLor_bit.mp h7).resolve_left (by rw [xor_full_bit hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h11).resolve_left (by rw [xor_full_bit hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h13).resolve_left (by rw [xor_full_bit hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h14).resolve_left (by rw [xor_full_bit hf]; exact not_not.mpr huC)
    rcases pushes4_r3_bit hCin hB hpush hnr with hfull | ⟨D, hDin, himp, huD⟩
    · exact Or.inl hfull
    · exact Or.inr ⟨D, (hmemU D).mpr ⟨hDin, huD⟩, himp⟩

private theorem checkStateW4Core_spec {G S g p0 p1 p2 p3 p4 limit : ℕ} {swarC : Array ℕ}
    (hG : G ≤ 128) (hg : g < G)
    (hCsum : ∀ g' < G, (∑ s : Fin S, lane32 (swarC.getD s.val 0) g' * 7) < 2 ^ 31)
    (hlim_lt : ∀ g' < G, lane32 limit g' < 2 ^ 31)
    (hcore : checkStateW4Core G S (ones G) (ones (G * S)) p0 p1 p2 p3 p4 swarC (guardMask32 G) (Nat.add (guardMask32 G) limit) = true) :
    ∃ cost : Fin S → ℕ,
      (∀ s : Fin S,
        let h := s.val * G + g
        (cost s = 0 ∧ p0.testBit h = true) ∨
        (cost s = 1 ∧ p1.testBit h = true) ∨
        (cost s = 2 ∧ p2.testBit h = true) ∨
        (cost s = 3 ∧ p3.testBit h = true) ∨
        (cost s = 4 ∧ p4.testBit h = true)) ∧
      (∑ s : Fin S, lane32 (swarC.getD s.val 0) g * cost s ≤ lane32 limit g) := by
  let fullT := ones (G * S)
  let c1m := L p1 (X fullT p0)
  let u1 := O p0 c1m
  let c2m := L p2 (X fullT u1)
  let u2 := O u1 c2m
  let c3m := L p3 (X fullT u2)
  let u3 := O u2 c3m
  let c4m := L p4 (X fullT u3)
  let u4 := O u3 c4m
  let b0 := O c1m c3m
  let b1 := O c2m c3m
  let b2 := c4m
  let acc := swarAccum32 G (ones G) swarC b0 b1 b2 S
  have hcore' : (u4 == fullT) && (L (Nat.sub (Nat.add (guardMask32 G) limit) acc) (guardMask32 G) == guardMask32 G) = true := hcore
  simp only [Bool.and_eq_true, beq_iff_eq] at hcore'
  rcases hcore' with ⟨hu4, hguard⟩
  let cost (s : Fin S) : ℕ :=
    (b0.testBit (s.val * G + g)).toNat + 2 * (b1.testBit (s.val * G + g)).toNat + 4 * (b2.testBit (s.val * G + g)).toNat
  refine ⟨cost, ?_, ?_⟩
  · intro s
    have hf : fullT.testBit (s.val * G + g) = true := by
      rw [ones_bit, Nat.mul_comm G S]
      have : s.val * G + g < (s.val + 1) * G := by rw [Nat.succ_mul]; omega
      exact this.trans_le (Nat.mul_le_mul_right G s.isLt)
    have hu4b : u4.testBit (s.val * G + g) = true := by rw [hu4]; exact hf
    simp only [cost, b0, b1, b2, c1m, c2m, c3m, c4m, u1, u2, u3, u4, L, O, X, natLand_tb, natLor_tb, natXor_tb, hf] at hu4b ⊢
    cases hp0 : p0.testBit (s.val * G + g) <;> cases hp1 : p1.testBit (s.val * G + g) <;>
      cases hp2 : p2.testBit (s.val * G + g) <;> cases hp3 : p3.testBit (s.val * G + g) <;>
      cases hp4 : p4.testBit (s.val * G + g) <;> simp_all
  · have hacc_lane := lane32_swarAccum32 hG swarC b0 b1 b2
      (fun g' hg' => (hCsum g' hg').trans (by decide : 2 ^ 31 < 2 ^ 32))
    have hacc_lt : ∀ g' < G, lane32 acc g' < 2 ^ 31 := fun g' hg' => by
      rw [hacc_lane g' hg']
      have hle : (∑ s : Fin S, lane32 (swarC.getD s.val 0) g' *
          ((b0.testBit (s.val * G + g')).toNat + 2 * (b1.testBit (s.val * G + g')).toNat + 4 * (b2.testBit (s.val * G + g')).toNat)) ≤
          ∑ s : Fin S, lane32 (swarC.getD s.val 0) g' * 7 := by
        apply Finset.sum_le_sum; intro s _
        apply Nat.mul_le_mul_left
        cases b0.testBit (s.val * G + g') <;> cases b1.testBit (s.val * G + g') <;> cases b2.testBit (s.val * G + g') <;> decide
      exact hle.trans_lt (hCsum g' hg')
    have hle_swar := swar_sub_guard hlim_lt hacc_lt (of_decide_eq_true hguard) g hg
    rw [hacc_lane g hg] at hle_swar
    exact hle_swar

private theorem bitSet5_sub_k {C k : ℕ} (hC : C < 2 ^ k) :
    bitSet 5 C ⊆ bitSet 5 (2 ^ k - 1) := by
  intro i hi
  rw [mem_bitSet] at hi ⊢
  have hik : i.val < k := by
    by_contra hge
    have hlt : C < 2 ^ i.val := hC.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    rw [Nat.testBit_lt_two_pow hlt] at hi; exact Bool.noConfusion hi
  have : 2 ^ k - 1 = ones k := by rw [ones, Nat.shiftLeft_eq, one_mul]
  rw [this, ones_bit]; exact hik

private theorem match_k4_eq {m h k1 k2 k3 k4 : ℕ}
    (hm : (match m with | 1 => k1 | 3 => k2 | 7 => k3 | 15 => k4 | _ => 0).testBit h = true) :
    (m = 1 ∧ k1.testBit h = true) ∨ (m = 3 ∧ k2.testBit h = true) ∨
    (m = 7 ∧ k3.testBit h = true) ∨ (m = 15 ∧ k4.testBit h = true) := by
  split at hm
  · exact Or.inl ⟨rfl, hm⟩
  · exact Or.inr (Or.inl ⟨rfl, hm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, hm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, hm⟩))
  · simp at hm

set_option maxHeartbeats 800000 in
theorem weightedBatch4_transfer {G S g : ℕ} {rows : List (List ℕ)} {W : Matrix}
    {k1 k2 k3 k4 swarM : ℕ} {swarC : Array ℕ} {H : SimpleGraph V}
    (hpass : weightedBatch4 G S rows W k1 k2 k3 k4 swarC swarM = true)
    (hg : g < G)
    (hH : EncodesRows H (fun i => (rows[g]?.getD [])[i]?.getD 0)) : Transfer H := by
  unfold weightedBatch4 at hpass
  dsimp only at hpass
  set fullG := ones G
  set fullT := ones (G * S)
  set gm := guardMask32 G
  set nArr : Array (Array ℕ) := Array.ofFn (n := 13) fun i =>
    Array.ofFn (n := 13) fun j => repG G S (rowsBit rows i.val j.val)
  let N (i j : ℕ) : ℕ := (nArr.getD i #[]).getD j 0
  simp only [Bool.and_eq_true, beq_iff_eq] at hpass
  rcases hpass with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrowLen, hstatic⟩, ⟨⟨⟨h12, h123⟩, h1234⟩, huAll⟩⟩, hsumK⟩, hmono⟩, _htop⟩, hchk0⟩, hchk1⟩, hchk2⟩, hchk3⟩
  obtain ⟨hG128, hstat⟩ := checkStaticSWAR_true hstatic
  have hMpos : 0 < lane32 swarM g := (hstat g hg).1
  have hCsum : ∀ g' < G, (∑ s : Fin S, lane32 (swarC.getD s.val 0) g' * 7) < 2 ^ 31 := fun g' hg' => (hstat g' hg').2.2
  have hN_eq : ∀ i < 13, ∀ j < 13, N i j = repG G S (rowsBit rows i j) := by
    intro i hi j hj
    simp [N, nArr, Array.getD, hi, hj]
  have hfull_bit : ∀ s : Fin S, fullT.testBit (s.val * G + g) = true := fun s => by
    rw [ones_bit, Nat.mul_comm G S]
    have : s.val * G + g < (s.val + 1) * G := by rw [Nat.succ_mul]; omega
    exact this.trans_le (Nat.mul_le_mul_right G s.isLt)
  have hN_bit : ∀ (s : Fin S) (x y : V), (N x.val y.val).testBit (s.val * G + g) = true ↔ Cvr H x y := by
    intro s x y
    rw [hN_eq x.val x.isLt y.val y.isLt]
    have hlt : rowsBit rows x.val y.val < 2 ^ G := by rw [← hrowLen]; exact rowsBit_lt rows x.val y.val
    rw [repG_testBit hlt s.isLt hg, rowsBit_testBit rows x.val y.val g (hrowLen ▸ hg)]
    have hg_row : (rows[g]?.getD []) = rows[g]'(hrowLen ▸ hg) := by simp [List.getElem?_eq_getElem (hrowLen ▸ hg)]
    rw [← hg_row]
    exact hH x y
  have hk_excl : ∀ s : Fin S,
      let h := s.val * G + g
      (k1.testBit h = true ∧ k2.testBit h = false ∧ k3.testBit h = false ∧ k4.testBit h = false) ∨
      (k1.testBit h = false ∧ k2.testBit h = true ∧ k3.testBit h = false ∧ k4.testBit h = false) ∨
      (k1.testBit h = false ∧ k2.testBit h = false ∧ k3.testBit h = true ∧ k4.testBit h = false) ∨
      (k1.testBit h = false ∧ k2.testBit h = false ∧ k3.testBit h = false ∧ k4.testBit h = true) := by
    intro s
    set h := s.val * G + g
    have hall : (O (O (O k1 k2) k3) k4).testBit h = true := huAll ▸ hfull_bit s
    have hd12 : (L k1 k2).testBit h = false := by rw [h12]; exact Nat.zero_testBit h
    have hd123 : (L (O k1 k2) k3).testBit h = false := by rw [h123]; exact Nat.zero_testBit h
    have hd1234 : (L (O (O k1 k2) k3) k4).testBit h = false := by rw [h1234]; exact Nat.zero_testBit h
    simp only [L, O, natLand_tb, natLor_tb] at hall hd12 hd123 hd1234
    cases hk1 : k1.testBit h <;> cases hk2 : k2.testBit h <;> cases hk3 : k3.testBit h <;> cases hk4 : k4.testBit h <;> simp_all
  let ks (s : Fin S) : ℕ :=
    let h := s.val * G + g
    if k1.testBit h then 1 else if k2.testBit h then 2 else if k3.testBit h then 3 else 4
  let kMask (s : Fin S) : ℕ := 2 ^ (ks s) - 1
  let Kset (s : Fin S) : Finset (Fin 5) := bitSet 5 (kMask s)
  have hKcard : ∀ s : Fin S, (Kset s).card = ks s := fun s => by
    rcases hk_excl s with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ <;>
      simp only [Kset, kMask, ks, h1, h2, h3, ite_true, Bool.false_eq_true, ite_false] <;> decide
  have hsumK_eq : ∑ s : Fin S, lane32 (swarC.getD s.val 0) g * (Kset s).card = 4 * lane32 swarM g := by
    have hacc := lane32_swarAccum32 hG128 swarC (O k1 k3) (O k2 k3) k4
      (fun g' hg' => (hCsum g' hg').trans (by decide : 2 ^ 31 < 2 ^ 32)) g hg
    have hshl := lane32_shl2_of_lt (G := G) (a := swarM) (fun g' hg' => by have := (hstat g' hg').2.1; omega) g hg
    rw [hsumK] at hacc
    rw [hshl] at hacc
    rw [Nat.mul_comm 4, hacc]
    apply Finset.sum_congr rfl
    intro s _
    rw [hKcard s]
    congr 1
    simp only [O, natLor_tb]
    rcases hk_excl s with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
      simp [ks, h1, h2, h3, h4]
  let supply (s : Fin S) (B : Finset (Fin 5)) : Finset V :=
    if Kset s ⊆ B then univ else univ.filter fun x => (W (maskFor (B ∩ Kset s)) x.val).testBit (s.val * G + g) = true
  have hsupply_mono : ∀ s : Fin S, Monotone (supply s) := by
    intro s B1 B2 h12
    simp only [supply]
    by_cases h2 : Kset s ⊆ B2
    · rw [ite_eq_left h2]; exact subset_univ _
    · have h1 : ¬ Kset s ⊆ B1 := fun h => h2 (h.trans h12)
      rw [ite_eq_right h1, ite_eq_right h2]
      have hsubI : B1 ∩ Kset s ⊆ B2 ∩ Kset s := Finset.inter_subset_inter_right h12
      have hltK : ∀ X : Finset (Fin 5), X ⊆ Kset s → ¬ Kset s ⊆ X → maskFor X < 15 := by
        intro X hXK hne
        have hlt_kM : maskFor X < kMask s := by
          have hle_kM : maskFor X ≤ kMask s := by
            have hbit : ∀ i, (maskFor X).testBit i = true → (kMask s).testBit i = true := by
              intro i hi
              by_cases hi5 : i < 5
              · have hm : (⟨i, hi5⟩ : Fin 5) ∈ X := by
                  have := mem_bitSet (n := 5) (m := maskFor X) (i := ⟨i, hi5⟩)
                  rw [bitSet_maskFor] at this; exact this.mpr hi
                exact mem_bitSet.mp (hXK hm)
              · exfalso
                have := Nat.testBit_lt_two_pow ((maskFor5_lt X).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ i)))
                rw [this] at hi; exact Bool.noConfusion hi
            have hand : maskFor X &&& kMask s = maskFor X := by
              apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
              cases h0 : (maskFor X).testBit i
              · simp
              · simp [hbit i h0]
            rw [← hand]; exact Nat.and_le_right
          have hne_m : maskFor X ≠ kMask s := fun heq => hne ((show X = Kset s by rw [← bitSet_maskFor X, heq]) ▸ Subset.rfl)
          omega
        have hkM_le : kMask s ≤ 15 := by
          rcases hk_excl s with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ <;>
            simp only [kMask, ks, h1, h2, h3, ite_true, Bool.false_eq_true, ite_false] <;> decide
        omega
      have hA : maskFor (B1 ∩ Kset s) < 15 := hltK _ Finset.inter_subset_right (fun h => h1 (h.trans Finset.inter_subset_left))
      have hB : maskFor (B2 ∩ Kset s) < 15 := hltK _ Finset.inter_subset_right (fun h => h2 (h.trans Finset.inter_subset_left))
      have hsub_tb : ∀ i, (maskFor (B1 ∩ Kset s)).testBit i = true → (maskFor (B2 ∩ Kset s)).testBit i = true := by
        intro i hi
        by_cases hi5 : i < 5
        · have hm : (⟨i, hi5⟩ : Fin 5) ∈ B1 ∩ Kset s := by
            have := mem_bitSet (n := 5) (m := maskFor (B1 ∩ Kset s)) (i := ⟨i, hi5⟩)
            rw [bitSet_maskFor] at this; exact this.mpr hi
          have hm2 := hsubI hm
          have := mem_bitSet (n := 5) (m := maskFor (B2 ∩ Kset s)) (i := ⟨i, hi5⟩)
          rw [bitSet_maskFor] at this; exact this.mp hm2
        · exfalso
          have := Nat.testBit_lt_two_pow ((maskFor5_lt (B1 ∩ Kset s)).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ i)))
          rw [this] at hi; exact Bool.noConfusion hi
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact monoAllW4_sub (hfull_bit s) hmono hA hB hsub_tb x hx
  let ge3 := O k3 k4
  let ge2 := O k2 ge3
  have hkM_cases : ∀ s : Fin S,
      let h := s.val * G + g
      (k1.testBit h = true ∧ k2.testBit h = false ∧ k3.testBit h = false ∧ k4.testBit h = false ∧ ks s = 1 ∧ kMask s = 1 ∧ Kset s = bitSet 5 1) ∨
      (k1.testBit h = false ∧ k2.testBit h = true ∧ k3.testBit h = false ∧ k4.testBit h = false ∧ ks s = 2 ∧ kMask s = 3 ∧ Kset s = bitSet 5 3) ∨
      (k1.testBit h = false ∧ k2.testBit h = false ∧ k3.testBit h = true ∧ k4.testBit h = false ∧ ks s = 3 ∧ kMask s = 7 ∧ Kset s = bitSet 5 7) ∨
      (k1.testBit h = false ∧ k2.testBit h = false ∧ k3.testBit h = false ∧ k4.testBit h = true ∧ ks s = 4 ∧ kMask s = 15 ∧ Kset s = bitSet 5 15) := by
    intro s
    rcases hk_excl s with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · left; refine ⟨h1, h2, h3, h4, ?_, ?_, ?_⟩ <;> simp only [Kset, kMask, ks, h1, ite_true] <;> rfl
    · right; left; refine ⟨h1, h2, h3, h4, ?_, ?_, ?_⟩ <;> simp only [Kset, kMask, ks, h1, h2, ite_true, Bool.false_eq_true, ite_false] <;> rfl
    · right; right; left; refine ⟨h1, h2, h3, h4, ?_, ?_, ?_⟩ <;> simp only [Kset, kMask, ks, h1, h2, h3, ite_true, Bool.false_eq_true, ite_false] <;> rfl
    · right; right; right; refine ⟨h1, h2, h3, h4, ?_, ?_, ?_⟩ <;> simp only [Kset, kMask, ks, h1, h2, h3, Bool.false_eq_true, ite_false] <;> rfl
  have hguard_b : ∀ (s : Fin S) (b : ℕ), b < kMask s →
      (b = 0 → True) ∧
      ((b = 1 ∨ b = 2) → ge2.testBit (s.val * G + g) = true) ∧
      ((3 ≤ b ∧ b ≤ 6) → ge3.testBit (s.val * G + g) = true) ∧
      ((7 ≤ b ∧ b ≤ 14) → k4.testBit (s.val * G + g) = true) := by
    intro s b hb
    simp only [ge2, ge3, O, natLor_tb]
    rcases hkM_cases s with ⟨h1, h2, h3, h4, _, hm, _⟩ | ⟨h1, h2, h3, h4, _, hm, _⟩ | ⟨h1, h2, h3, h4, _, hm, _⟩ | ⟨h1, h2, h3, h4, _, hm, _⟩ <;>
      rw [hm] at hb
    · exact ⟨fun _ => trivial, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    · exact ⟨fun _ => trivial, fun _ => by simp only [h2, Bool.true_or], fun _ => by omega, fun _ => by omega⟩
    · exact ⟨fun _ => trivial, fun _ => by simp only [h3, Bool.true_or, Bool.or_true], fun _ => by simp only [h3, Bool.true_or], fun _ => by omega⟩
    · exact ⟨fun _ => trivial, fun _ => by simp only [h4, Bool.or_true], fun _ => by simp only [h4, Bool.or_true], fun _ => h4⟩
  have hunion_K : ∀ (s : Fin S) (B : Finset (Fin 5)) (C : ℕ),
      (match maskFor B ||| C with | 1 => k1 | 3 => k2 | 7 => k3 | 15 => k4 | _ => 0).testBit (s.val * G + g) = true →
      B ∪ bitSet 5 C = Kset s := by
    intro s B C hm
    have heq : maskFor B ||| C = kMask s := by
      rcases match_k4_eq hm with ⟨heq', ht⟩ | ⟨heq', ht⟩ | ⟨heq', ht⟩ | ⟨heq', ht⟩
      · rcases hkM_cases s with ⟨_, _, _, _, _, hkm, _⟩ | ⟨h1, _, _, _, _, _, _⟩ | ⟨h1, _, _, _, _, _, _⟩ | ⟨h1, _, _, _, _, _, _⟩
        · rw [hkm, heq']
        · rw [h1] at ht; exact Bool.noConfusion ht
        · rw [h1] at ht; exact Bool.noConfusion ht
        · rw [h1] at ht; exact Bool.noConfusion ht
      · rcases hkM_cases s with ⟨_, h2, _, _, _, _, _⟩ | ⟨_, _, _, _, _, hkm, _⟩ | ⟨_, h2, _, _, _, _, _⟩ | ⟨_, h2, _, _, _, _, _⟩
        · rw [h2] at ht; exact Bool.noConfusion ht
        · rw [hkm, heq']
        · rw [h2] at ht; exact Bool.noConfusion ht
        · rw [h2] at ht; exact Bool.noConfusion ht
      · rcases hkM_cases s with ⟨_, _, h3, _, _, _, _⟩ | ⟨_, _, h3, _, _, _, _⟩ | ⟨_, _, _, _, _, hkm, _⟩ | ⟨_, _, h3, _, _, _, _⟩
        · rw [h3] at ht; exact Bool.noConfusion ht
        · rw [h3] at ht; exact Bool.noConfusion ht
        · rw [hkm, heq']
        · rw [h3] at ht; exact Bool.noConfusion ht
      · rcases hkM_cases s with ⟨_, _, _, h4, _, _, _⟩ | ⟨_, _, _, h4, _, _, _⟩ | ⟨_, _, _, h4, _, _, _⟩ | ⟨_, _, _, _, _, hkm, _⟩
        · rw [h4] at ht; exact Bool.noConfusion ht
        · rw [h4] at ht; exact Bool.noConfusion ht
        · rw [h4] at ht; exact Bool.noConfusion ht
        · rw [hkm, heq']
    rw [← bitSet_maskFor B, ← bitSet5_or, heq]
  have hC_sub_K : ∀ (s : Fin S) (C : ℕ),
      ((C = 1) ∨ ((C = 2 ∨ C = 3) ∧ ge2.testBit (s.val * G + g) = true) ∨
       ((C = 4 ∨ C = 5 ∨ C = 6 ∨ C = 7) ∧ ge3.testBit (s.val * G + g) = true) ∨
       ((C = 8 ∨ C = 9 ∨ C = 10 ∨ C = 11 ∨ C = 12 ∨ C = 13 ∨ C = 14) ∧ k4.testBit (s.val * G + g) = true)) →
      bitSet 5 C ⊆ Kset s := by
    intro s C hcK
    simp only [ge2, ge3, O, natLor_tb] at hcK
    have hlt : C < 2 ^ (ks s) := by
      rcases hkM_cases s with ⟨_, h2, h3, h4, hks, _, _⟩ | ⟨_, h2, h3, h4, hks, _, _⟩ | ⟨_, h2, h3, h4, hks, _, _⟩ | ⟨_, h2, h3, h4, hks, _, _⟩ <;>
        rw [hks] <;>
        simp only [h2, h3, h4, Bool.true_or, Bool.or_true, Bool.false_or, Bool.false_eq_true, and_false, and_true, or_false] at hcK <;>
        omega
    exact bitSet5_sub_k hlt
  -- Unified state check lemma
  have hstate : ∀ (St : Finset V) (card : ℕ) (limit : ℕ) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : ℕ) (rawFit : ℕ → ℕ),
      (∀ g' < G, lane32 limit g' = lane32 swarM g' * card) →
      card ≤ 3 →
      (∀ s : Fin S, ∀ x : V,
        (match x.val with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 | 7 => c7 | 8 => c8 | 9 => c9 | 10 => c10 | 11 => c11 | _ => c12).testBit (s.val * G + g) = true ↔
        ∃ y ∈ St, Cvr H y x) →
      (∀ s : Fin S, ∀ C < 15, (rawFit C).testBit (s.val * G + g) = true ↔ ∀ y ∈ St, (W C y.val).testBit (s.val * G + g) = true) →
      checkStateW4 G S fullG fullT k1 k2 k3 k4 W swarC gm (Nat.add gm limit) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 rawFit = true →
      ∃ (opt : Fin S → Finset (Finset (Fin 5))) (cost : Fin S → ℕ),
        (∀ s, (opt s).Nonempty) ∧
        (∀ s C, C ∈ opt s → C ⊆ Kset s ∧ St ⊆ supply s C ∧ C.card = cost s) ∧
        (∀ s B C, B ⊆ Kset s → C ∈ opt s → uncovered H St ⊆ supply s B → B ∪ C ≠ Kset s → ∃ D ∈ opt s, Improves B C D) ∧
        (∑ s : Fin S, lane32 (swarC.getD s.val 0) g * cost s ≤ lane32 swarM g * card) := by
    clear hchk0 hchk1 hchk2 hchk3 hsumK hmono _htop h12 h123 h1234 huAll hN_eq hN_bit
    intro St card limit c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 rawFit hlim hcard hc hfit hchk
    let nr0 := X fullT (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 0)
    let nr1 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 1) ge2)
    let nr2 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 2) ge2)
    let nr3 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 3) ge3)
    let nr4 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 4) ge3)
    let nr5 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 5) ge3)
    let nr6 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 6) ge3)
    let nr7 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 7) k4)
    let nr8 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 8) k4)
    let nr9 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 9) k4)
    let nr10 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 10) k4)
    let nr11 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 11) k4)
    let nr12 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 12) k4)
    let nr13 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 13) k4)
    let nr14 := X fullT (L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 14) k4)
    let p0 := L (rawFit 0) (L nr0 (L nr1 (L nr2 (L nr3 (L nr4 (L nr5 (L nr6 (L nr7 (L nr8 (L nr9 (L nr10 (L nr11 (L nr12 (L nr13 nr14))))))))))))))
    let p1 := pass4_r1 fullT k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14
      (rawFit 1) (L (rawFit 2) ge2) (L (rawFit 4) ge3) (L (rawFit 8) k4)
    let p2 := pass4_r2 fullT k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14
      (L (rawFit 3) ge2) (L (rawFit 5) ge3) (L (rawFit 6) ge3) (L (rawFit 9) k4) (L (rawFit 10) k4) (L (rawFit 12) k4)
    let p3 := pass4_r3 fullT k1 k2 k3 k4 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14
      (L (rawFit 7) ge3) (L (rawFit 11) k4) (L (rawFit 13) k4) (L (rawFit 14) k4)
    have hcore : checkStateW4Core G S (ones G) (ones (G * S)) p0 p1 p2 p3 k4 swarC (guardMask32 G) (Nat.add (guardMask32 G) limit) = true := hchk
    have hlim_lt : ∀ g' < G, lane32 limit g' < 2 ^ 31 := fun g' hg' => by rw [hlim g' hg']; have h1 := (hstat g' hg').2.1; exact (Nat.mul_le_mul_left _ hcard).trans_lt (by omega)
    obtain ⟨cost, hcost_p, hcost_sum⟩ := checkStateW4Core_spec hG128 hg hCsum hlim_lt hcore
    have hnr_false : ∀ (s : Fin S) (B : Finset (Fin 5)), B ⊆ Kset s → B ≠ Kset s → uncovered H St ⊆ supply s B →
        maskFor B < 15 ∧
        (match maskFor B with | 0 => nr0 | 1 => nr1 | 2 => nr2 | 3 => nr3 | 4 => nr4 | 5 => nr5 | 6 => nr6 | 7 => nr7 | 8 => nr8 | 9 => nr9 | 10 => nr10 | 11 => nr11 | 12 => nr12 | 13 => nr13 | 14 => nr14 | _ => 0).testBit (s.val * G + g) ≠ true := by
      intro s B hBK hBne hunc
      let h := s.val * G + g
      have hlt_kM : maskFor B < kMask s := by
        have hle : maskFor B ≤ kMask s := by
          have hand : maskFor B &&& kMask s = maskFor B := by
            apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
            cases h0 : (maskFor B).testBit i
            · exact Bool.false_and _
            · have hi5 : i < 5 := by
                by_contra hge
                have := Nat.testBit_lt_two_pow ((maskFor5_lt B).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ i)))
                rw [this] at h0; exact Bool.noConfusion h0
              have hm : (⟨i, hi5⟩ : Fin 5) ∈ B := by
                have := mem_bitSet (n := 5) (m := maskFor B) (i := ⟨i, hi5⟩)
                rw [bitSet_maskFor] at this; exact this.mpr h0
              simp only [mem_bitSet.mp (hBK hm), Bool.and_true]
          rw [← hand]; exact Nat.and_le_right
        have hne_m : maskFor B ≠ kMask s := fun heq => hBne (by rw [← bitSet_maskFor B, heq])
        omega
      have hkM_le : kMask s ≤ 15 := by
        rcases hk_excl s with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ <;>
          simp only [kMask, ks, h1, h2, h3, ite_true, Bool.false_eq_true, ite_false] <;> decide
      have hBlt15 : maskFor B < 15 := hlt_kM.trans_le hkM_le
      refine ⟨hBlt15, ?_⟩
      have hsup : (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W (maskFor B)).testBit h = true := by
        have hvx : ∀ x : V,
            (match x.val with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 | 7 => c7 | 8 => c8 | 9 => c9 | 10 => c10 | 11 => c11 | _ => c12).testBit h = true ∨
            (W (maskFor B) x.val).testBit h = true := by
          intro x
          by_cases hx : ∃ y ∈ St, Cvr H y x
          · exact Or.inl ((hc s x).mpr hx)
          · right
            have hxu : x ∈ uncovered H St := by
              simp only [uncovered, mem_filter, mem_univ, true_and]
              intro y hy hcv; exact hx ⟨y, hy, hcv⟩
            have hxs := hunc hxu
            have hnotK : ¬ Kset s ⊆ B := fun hsub => hBne (Finset.Subset.antisymm hBK hsub)
            simp only [supply, ite_eq_right hnotK, Finset.inter_eq_left.mpr hBK, mem_filter, mem_univ, true_and] at hxs
            exact hxs
        rw [sup13W_bit]
        exact ⟨hvx 0, hvx 1, hvx 2, hvx 3, hvx 4, hvx 5, hvx 6, hvx 7, hvx 8, hvx 9, hvx 10, hvx 11, hvx 12⟩
      have hgb := hguard_b s (maskFor B) hlt_kM
      have hf := hfull_bit s
      set b := maskFor B
      interval_cases b
      · change nr0.testBit _ ≠ true; dsimp only [nr0]; rw [ne_eq, xor_full_bit hf]; exact not_not.mpr hsup
      · change nr1.testBit _ ≠ true; dsimp only [nr1]; rw [ne_eq, xor_full_bit hf, not_not, L, natLand_bit]; exact ⟨hsup, hgb.2.1 (Or.inl rfl)⟩
      · change nr2.testBit _ ≠ true; dsimp only [nr2]; rw [ne_eq, xor_full_bit hf, not_not, L, natLand_bit]; exact ⟨hsup, hgb.2.1 (Or.inr rfl)⟩
      · change nr3.testBit _ ≠ true; dsimp only [nr3]; rw [ne_eq, xor_full_bit hf, not_not, L, natLand_bit]; exact ⟨hsup, hgb.2.2.1 (by decide)⟩
      · change nr4.testBit _ ≠ true; dsimp only [nr4]; rw [ne_eq, xor_full_bit hf, not_not, L, natLand_bit]; exact ⟨hsup, hgb.2.2.1 (by decide)⟩
      · change nr5.testBit _ ≠ true; dsimp only [nr5]; rw [ne_eq, xor_full_bit hf, not_not, L, natLand_bit]; exact ⟨hsup, hgb.2.2.1 (by decide)⟩
      · change nr6.testBit _ ≠ true; dsimp only [nr6]; rw [ne_eq, xor_full_bit hf, not_not, L, natLand_bit]; exact ⟨hsup, hgb.2.2.1 (by decide)⟩
      · change nr7.testBit _ ≠ true; dsimp only [nr7]; rw [ne_eq, xor_full_bit hf, not_not, L, natLand_bit]; exact ⟨hsup, hgb.2.2.2 (by decide)⟩
      · change nr8.testBit _ ≠ true; dsimp only [nr8]; rw [ne_eq, xor_full_bit hf, not_not, L, natLand_bit]; exact ⟨hsup, hgb.2.2.2 (by decide)⟩
      · change nr9.testBit _ ≠ true; dsimp only [nr9]; rw [ne_eq, xor_full_bit hf, not_not, L, natLand_bit]; exact ⟨hsup, hgb.2.2.2 (by decide)⟩
      · change nr10.testBit _ ≠ true; dsimp only [nr10]; rw [ne_eq, xor_full_bit hf, not_not, L, natLand_bit]; exact ⟨hsup, hgb.2.2.2 (by decide)⟩
      · change nr11.testBit _ ≠ true; dsimp only [nr11]; rw [ne_eq, xor_full_bit hf, not_not, L, natLand_bit]; exact ⟨hsup, hgb.2.2.2 (by decide)⟩
      · change nr12.testBit _ ≠ true; dsimp only [nr12]; rw [ne_eq, xor_full_bit hf, not_not, L, natLand_bit]; exact ⟨hsup, hgb.2.2.2 (by decide)⟩
      · change nr13.testBit _ ≠ true; dsimp only [nr13]; rw [ne_eq, xor_full_bit hf, not_not, L, natLand_bit]; exact ⟨hsup, hgb.2.2.2 (by decide)⟩
      · change nr14.testBit _ ≠ true; dsimp only [nr14]; rw [ne_eq, xor_full_bit hf, not_not, L, natLand_bit]; exact ⟨hsup, hgb.2.2.2 (by decide)⟩
    have hSt_sup : ∀ (s : Fin S) (C : ℕ), C < 15 → bitSet 5 C ⊆ Kset s → (rawFit C).testBit (s.val * G + g) = true →
        St ⊆ supply s (bitSet 5 C) := by
      intro s C hC15 hCK hrf
      simp only [supply]
      by_cases hK : Kset s ⊆ bitSet 5 C
      · rw [ite_eq_left hK]; exact subset_univ _
      · rw [ite_eq_right hK, Finset.inter_eq_left.mpr hCK, maskFor_bitSet (by omega : C < 2 ^ 5)]
        intro y hy
        simp only [mem_filter, mem_univ, true_and]
        exact (hfit s C hC15).mp hrf y hy
    have hslot : ∀ s : Fin S,
        ∃ opt : Finset (Finset (Fin 5)), opt.Nonempty ∧
          (∀ C ∈ opt, C ⊆ Kset s ∧ St ⊆ supply s C ∧ C.card = cost s) ∧
          (∀ B C, B ⊆ Kset s → C ∈ opt → uncovered H St ⊆ supply s B → B ∪ C ≠ Kset s → ∃ D ∈ opt, Improves B C D) := by
      intro s
      set h := s.val * G + g
      have hf := hfull_bit s
      rcases hcost_p s with ⟨hcv, hp0⟩ | ⟨hcv, hp1⟩ | ⟨hcv, hp2⟩ | ⟨hcv, hp3⟩ | ⟨hcv, hk4t⟩
      · rcases (by simpa only [p0, L, natLand_bit] using hp0) with ⟨hrf0, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14⟩
        refine ⟨{∅}, singleton_nonempty _, ?_, ?_⟩
        · intro C hC
          rw [mem_singleton.mp hC]
          refine ⟨empty_subset _, ?_, by simp [hcv]⟩
          have h0eq : (∅ : Finset (Fin 5)) = bitSet 5 0 := by decide
          rw [h0eq]; exact hSt_sup s 0 (by decide) (by rw [← h0eq]; exact empty_subset _) hrf0
        · intro B C hBK hC hunc hne
          rw [mem_singleton.mp hC, union_empty] at hne
          obtain ⟨hB15, hnrB⟩ := hnr_false s B hBK hne hunc
          set b := maskFor B
          interval_cases b <;> contradiction
      · obtain ⟨U, hUne, hUa, hUex⟩ := pass4_ok_r1 hf hp1
        refine ⟨U.image (bitSet 5), hUne.image _, ?_, ?_⟩
        · intro C' hC'
          obtain ⟨C, hCU, rfl⟩ := mem_image.mp hC'
          obtain ⟨hCin, haC⟩ := hUa C hCU
          obtain ⟨hcardC, hC15⟩ := card_bitSet5_mem (Or.inl ⟨rfl, hCin⟩)
          have hCK_rf : bitSet 5 C ⊆ Kset s ∧ (rawFit C).testBit h = true := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
            rcases hCin with rfl | rfl | rfl | rfl
            · exact ⟨hC_sub_K s 1 (Or.inl rfl), haC⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 2 (Or.inr (Or.inl ⟨Or.inl rfl, g'⟩)), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 4 (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, g'⟩))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 8 (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, g'⟩))), r⟩
          exact ⟨hCK_rf.1, hSt_sup s C hC15 hCK_rf.1 hCK_rf.2, by rw [hcardC, hcv]⟩
        · intro B C' hBK hC' hunc hne
          obtain ⟨C, hCU, rfl⟩ := mem_image.mp hC'
          obtain ⟨hCin, haC⟩ := hUa C hCU
          have hCK : bitSet 5 C ⊆ Kset s := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
            rcases hCin with rfl | rfl | rfl | rfl
            · exact hC_sub_K s 1 (Or.inl rfl)
            · exact hC_sub_K s 2 (Or.inr (Or.inl ⟨Or.inl rfl, (natLand_bit.mp haC).2⟩))
            · exact hC_sub_K s 4 (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, (natLand_bit.mp haC).2⟩)))
            · exact hC_sub_K s 8 (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, (natLand_bit.mp haC).2⟩)))
          have hBne : B ≠ Kset s := fun heq => hne (by rw [heq, Finset.union_eq_left.mpr hCK])
          obtain ⟨hB15, hnrB⟩ := hnr_false s B hBK hBne hunc
          rcases hUex C hCU (maskFor B) hB15 hnrB with hfull | ⟨D, hDU, himp⟩
          · exact absurd (hunion_K s B C hfull) hne
          · exact ⟨bitSet 5 D, mem_image_of_mem _ hDU, by simpa only [bitSet_maskFor] using maskImprove5_iff himp⟩
      · obtain ⟨U, hUne, hUa, hUex⟩ := pass4_ok_r2 hf hp2
        refine ⟨U.image (bitSet 5), hUne.image _, ?_, ?_⟩
        · intro C' hC'
          obtain ⟨C, hCU, rfl⟩ := mem_image.mp hC'
          obtain ⟨hCin, haC⟩ := hUa C hCU
          obtain ⟨hcardC, hC15⟩ := card_bitSet5_mem (Or.inr (Or.inl ⟨rfl, hCin⟩))
          have hCK_rf : bitSet 5 C ⊆ Kset s ∧ (rawFit C).testBit h = true := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
            rcases hCin with rfl | rfl | rfl | rfl | rfl | rfl
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 3 (Or.inr (Or.inl ⟨Or.inr rfl, g'⟩)), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 5 (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), g'⟩))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 6 (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), g'⟩))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 9 (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), g'⟩))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 10 (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inl rfl)), g'⟩))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 12 (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), g'⟩))), r⟩
          exact ⟨hCK_rf.1, hSt_sup s C hC15 hCK_rf.1 hCK_rf.2, by rw [hcardC, hcv]⟩
        · intro B C' hBK hC' hunc hne
          obtain ⟨C, hCU, rfl⟩ := mem_image.mp hC'
          obtain ⟨hCin, haC⟩ := hUa C hCU
          have hCK : bitSet 5 C ⊆ Kset s := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
            rcases hCin with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hC_sub_K s 3 (Or.inr (Or.inl ⟨Or.inr rfl, (natLand_bit.mp haC).2⟩))
            · exact hC_sub_K s 5 (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), (natLand_bit.mp haC).2⟩)))
            · exact hC_sub_K s 6 (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), (natLand_bit.mp haC).2⟩)))
            · exact hC_sub_K s 9 (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), (natLand_bit.mp haC).2⟩)))
            · exact hC_sub_K s 10 (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inl rfl)), (natLand_bit.mp haC).2⟩)))
            · exact hC_sub_K s 12 (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), (natLand_bit.mp haC).2⟩)))
          have hBne : B ≠ Kset s := fun heq => hne (by rw [heq, Finset.union_eq_left.mpr hCK])
          obtain ⟨hB15, hnrB⟩ := hnr_false s B hBK hBne hunc
          rcases hUex C hCU (maskFor B) hB15 hnrB with hfull | ⟨D, hDU, himp⟩
          · exact absurd (hunion_K s B C hfull) hne
          · exact ⟨bitSet 5 D, mem_image_of_mem _ hDU, by simpa only [bitSet_maskFor] using maskImprove5_iff himp⟩
      · obtain ⟨U, hUne, hUa, hUex⟩ := pass4_ok_r3 hf hp3
        refine ⟨U.image (bitSet 5), hUne.image _, ?_, ?_⟩
        · intro C' hC'
          obtain ⟨C, hCU, rfl⟩ := mem_image.mp hC'
          obtain ⟨hCin, haC⟩ := hUa C hCU
          obtain ⟨hcardC, hC15⟩ := card_bitSet5_mem (Or.inr (Or.inr ⟨rfl, hCin⟩))
          have hCK_rf : bitSet 5 C ⊆ Kset s ∧ (rawFit C).testBit h = true := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
            rcases hCin with rfl | rfl | rfl | rfl
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 7 (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr rfl)), g'⟩))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 11 (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), g'⟩))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 13 (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), g'⟩))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 14 (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), g'⟩))), r⟩
          exact ⟨hCK_rf.1, hSt_sup s C hC15 hCK_rf.1 hCK_rf.2, by rw [hcardC, hcv]⟩
        · intro B C' hBK hC' hunc hne
          obtain ⟨C, hCU, rfl⟩ := mem_image.mp hC'
          obtain ⟨hCin, haC⟩ := hUa C hCU
          have hCK : bitSet 5 C ⊆ Kset s := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
            rcases hCin with rfl | rfl | rfl | rfl
            · exact hC_sub_K s 7 (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr rfl)), (natLand_bit.mp haC).2⟩)))
            · exact hC_sub_K s 11 (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), (natLand_bit.mp haC).2⟩)))
            · exact hC_sub_K s 13 (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), (natLand_bit.mp haC).2⟩)))
            · exact hC_sub_K s 14 (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), (natLand_bit.mp haC).2⟩)))
          have hBne : B ≠ Kset s := fun heq => hne (by rw [heq, Finset.union_eq_left.mpr hCK])
          obtain ⟨hB15, hnrB⟩ := hnr_false s B hBK hBne hunc
          rcases hUex C hCU (maskFor B) hB15 hnrB with hfull | ⟨D, hDU, himp⟩
          · exact absurd (hunion_K s B C hfull) hne
          · exact ⟨bitSet 5 D, mem_image_of_mem _ hDU, by simpa only [bitSet_maskFor] using maskImprove5_iff himp⟩
      · have hks4 : ks s = 4 := by
          rcases hkM_cases s with ⟨_, _, _, h4, _, _, _⟩ | ⟨_, _, _, h4, _, _, _⟩ | ⟨_, _, _, h4, _, _, _⟩ | ⟨_, _, _, _, hks, _, _⟩
          · rw [h4] at hk4t; exact Bool.noConfusion hk4t
          · rw [h4] at hk4t; exact Bool.noConfusion hk4t
          · rw [h4] at hk4t; exact Bool.noConfusion hk4t
          · exact hks
        refine ⟨{Kset s}, singleton_nonempty _, ?_, ?_⟩
        · intro C hC
          rw [mem_singleton.mp hC]
          exact ⟨Subset.rfl, by simp only [supply, Subset.rfl, ite_true]; exact subset_univ _, by rw [hKcard s, hks4, hcv]⟩
        · intro B C hBK hC _ hne
          rw [mem_singleton.mp hC, Finset.union_eq_right.mpr hBK] at hne
          exact absurd rfl hne
    choose opt hne hopt hex using hslot
    exact ⟨opt, cost, hne, hopt, hex, by rw [← hlim g hg]; exact hcost_sum⟩
  -- Build options for every S : Finset V
  have hall_states : ∀ St : Finset V,
      ∃ (opt : Fin S → Finset (Finset (Fin 5))) (cost : Fin S → ℕ),
        (∀ s, (opt s).Nonempty) ∧
        (∀ s C, C ∈ opt s → C ⊆ Kset s ∧ St ⊆ supply s C ∧ C.card = cost s) ∧
        (∀ s B C, B ⊆ Kset s → C ∈ opt s → uncovered H St ⊆ supply s B → B ∪ C ≠ Kset s → ∃ D ∈ opt s, Improves B C D) ∧
        (∑ s : Fin S, lane32 (swarC.getD s.val 0) g * cost s ≤ lane32 swarM g * St.card) := by
    intro St
    by_cases h0 : St.card = 0
    · have hSt : St = ∅ := card_eq_zero.mp h0
      subst hSt
      have hchk0' : checkStateW4 G S fullG fullT k1 k2 k3 k4 W swarC gm (Nat.add gm 0) 0 0 0 0 0 0 0 0 0 0 0 0 0 (fun _ => fullT) = true := by
        simpa [Nat.add_zero] using hchk0
      exact hstate ∅ 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (fun _ => fullT)
        (fun g' _ => by simp [lane32]) (by decide)
        (fun s x => by constructor <;> intro hx; fin_cases x <;> simp at hx; rcases hx with ⟨y, hy, _⟩; exact absurd hy (notMem_empty y))
        (fun s C _ => by simp [hfull_bit s]) hchk0'
    · by_cases h1 : St.card = 1
      · obtain ⟨i, rfl⟩ := card_eq_one.mp h1
        have hchk1i := allL1_true hchk1 i.val i.isLt
        exact hstate {i} 1 swarM (N i.val 0) (N i.val 1) (N i.val 2) (N i.val 3) (N i.val 4) (N i.val 5) (N i.val 6)
          (N i.val 7) (N i.val 8) (N i.val 9) (N i.val 10) (N i.val 11) (N i.val 12) (fun C => W C i.val)
          (fun g' _ => by simp) (by decide)
          (fun s x => by
            have hxN : (match x.val with | 0 => N i.val 0 | 1 => N i.val 1 | 2 => N i.val 2 | 3 => N i.val 3 | 4 => N i.val 4 | 5 => N i.val 5 | 6 => N i.val 6 | 7 => N i.val 7 | 8 => N i.val 8 | 9 => N i.val 9 | 10 => N i.val 10 | 11 => N i.val 11 | _ => N i.val 12) = N i.val x.val := by fin_cases x <;> rfl
            rw [hxN, hN_bit s i x]; simp)
          (fun s C _ => by simp) hchk1i
      · by_cases h2 : St.card = 2
        · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
          obtain ⟨i, j, hij, hpair⟩ : ∃ i j : V, i.val < j.val ∧ ({a, b} : Finset V) = {i, j} := by
            by_cases hlt : a.val < b.val
            · exact ⟨a, b, hlt, rfl⟩
            · have hne : a.val ≠ b.val := fun h => hab (Fin.ext h); exact ⟨b, a, by omega, pair_comm a b⟩
          rw [hpair]
          have hchk2ij := allL2_true hchk2 i.val j.val hij j.isLt
          have hcard2 : ({i, j} : Finset V).card = 2 := by rw [← hpair]; exact card_pair hab
          rw [hcard2]
          exact hstate {i, j} 2 (Nat.shiftLeft swarM 1)
            (O (N i.val 0) (N j.val 0)) (O (N i.val 1) (N j.val 1)) (O (N i.val 2) (N j.val 2))
            (O (N i.val 3) (N j.val 3)) (O (N i.val 4) (N j.val 4)) (O (N i.val 5) (N j.val 5))
            (O (N i.val 6) (N j.val 6)) (O (N i.val 7) (N j.val 7)) (O (N i.val 8) (N j.val 8))
            (O (N i.val 9) (N j.val 9)) (O (N i.val 10) (N j.val 10)) (O (N i.val 11) (N j.val 11))
            (O (N i.val 12) (N j.val 12)) (fun C => L (W C i.val) (W C j.val))
            (fun g' hg' => lane32_shl1_of_lt (fun k hk => by have := (hstat k hk).2.1; omega) g' hg') (by decide)
            (fun s x => by
              have hxN : (match x.val with | 0 => O (N i.val 0) (N j.val 0) | 1 => O (N i.val 1) (N j.val 1) | 2 => O (N i.val 2) (N j.val 2) | 3 => O (N i.val 3) (N j.val 3) | 4 => O (N i.val 4) (N j.val 4) | 5 => O (N i.val 5) (N j.val 5) | 6 => O (N i.val 6) (N j.val 6) | 7 => O (N i.val 7) (N j.val 7) | 8 => O (N i.val 8) (N j.val 8) | 9 => O (N i.val 9) (N j.val 9) | 10 => O (N i.val 10) (N j.val 10) | 11 => O (N i.val 11) (N j.val 11) | _ => O (N i.val 12) (N j.val 12)) = O (N i.val x.val) (N j.val x.val) := by fin_cases x <;> rfl
              rw [hxN, O, natLor_bit, hN_bit s i x, hN_bit s j x]; simp)
            (fun s C _ => by simp [L]) hchk2ij
        · by_cases h3 : St.card = 3
          · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp h3
            have hsort : ∃ i j k : V, i.val < j.val ∧ j.val < k.val ∧ ({a, b, c} : Finset V) = {i, j, k} := by
              have hne_ab : a.val ≠ b.val := fun h => hab (Fin.ext h)
              have hne_ac : a.val ≠ c.val := fun h => hac (Fin.ext h)
              have hne_bc : b.val ≠ c.val := fun h => hbc (Fin.ext h)
              by_cases h1 : a.val < b.val
              · by_cases h2 : b.val < c.val
                · exact ⟨a, b, c, h1, h2, rfl⟩
                · by_cases h3 : a.val < c.val
                  · exact ⟨a, c, b, h3, by omega, by ext x; simp; tauto⟩
                  · exact ⟨c, a, b, by omega, h1, by ext x; simp; tauto⟩
              · by_cases h2 : a.val < c.val
                · exact ⟨b, a, c, by omega, h2, by ext x; simp; tauto⟩
                · by_cases h3 : b.val < c.val
                  · exact ⟨b, c, a, h3, by omega, by ext x; simp; tauto⟩
                  · exact ⟨c, b, a, by omega, by omega, by ext x; simp; tauto⟩
            obtain ⟨i, j, k, hij, hjk, htri⟩ := hsort
            rw [htri]
            have hcard3 : ({i, j, k} : Finset V).card = 3 := by rw [← htri]; exact h3
            rw [hcard3]
            have hchk3ijk := allL3_true hchk3 i.val j.val k.val hij hjk k.isLt
            exact hstate {i, j, k} 3 (Nat.add swarM (Nat.shiftLeft swarM 1))
              (O (O (N i.val 0) (N j.val 0)) (N k.val 0)) (O (O (N i.val 1) (N j.val 1)) (N k.val 1))
              (O (O (N i.val 2) (N j.val 2)) (N k.val 2)) (O (O (N i.val 3) (N j.val 3)) (N k.val 3))
              (O (O (N i.val 4) (N j.val 4)) (N k.val 4)) (O (O (N i.val 5) (N j.val 5)) (N k.val 5))
              (O (O (N i.val 6) (N j.val 6)) (N k.val 6)) (O (O (N i.val 7) (N j.val 7)) (N k.val 7))
              (O (O (N i.val 8) (N j.val 8)) (N k.val 8)) (O (O (N i.val 9) (N j.val 9)) (N k.val 9))
              (O (O (N i.val 10) (N j.val 10)) (N k.val 10)) (O (O (N i.val 11) (N j.val 11)) (N k.val 11))
              (O (O (N i.val 12) (N j.val 12)) (N k.val 12))
              (fun C => L (L (W C i.val) (W C j.val)) (W C k.val))
              (fun g' hg' => by
                have hs1 := lane32_shl1_of_lt (G := G) (a := swarM) (fun m hm => by have := (hstat m hm).2.1; omega)
                change lane32 (_ + _) g' = _
                rw [lane32_add_of_lt (a := swarM) (b := Nat.shiftLeft swarM 1) (fun m hm => by rw [hs1 m hm]; have := (hstat m hm).2.1; omega) g' hg', hs1 g' hg']
                omega)
              (by decide)
              (fun s x => by
                have hxN : (match x.val with | 0 => O (O (N i.val 0) (N j.val 0)) (N k.val 0) | 1 => O (O (N i.val 1) (N j.val 1)) (N k.val 1) | 2 => O (O (N i.val 2) (N j.val 2)) (N k.val 2) | 3 => O (O (N i.val 3) (N j.val 3)) (N k.val 3) | 4 => O (O (N i.val 4) (N j.val 4)) (N k.val 4) | 5 => O (O (N i.val 5) (N j.val 5)) (N k.val 5) | 6 => O (O (N i.val 6) (N j.val 6)) (N k.val 6) | 7 => O (O (N i.val 7) (N j.val 7)) (N k.val 7) | 8 => O (O (N i.val 8) (N j.val 8)) (N k.val 8) | 9 => O (O (N i.val 9) (N j.val 9)) (N k.val 9) | 10 => O (O (N i.val 10) (N j.val 10)) (N k.val 10) | 11 => O (O (N i.val 11) (N j.val 11)) (N k.val 11) | _ => O (O (N i.val 12) (N j.val 12)) (N k.val 12)) = O (O (N i.val x.val) (N j.val x.val)) (N k.val x.val) := by fin_cases x <;> rfl
                rw [hxN, O, natLor_bit, natLor_bit, hN_bit s i x, hN_bit s j x, hN_bit s k x]; simp [or_assoc])
              (fun s C _ => by simp [L, and_assoc]) hchk3ijk
          · have hge4 : 4 ≤ St.card := by omega
            refine ⟨fun s => {Kset s}, fun s => (Kset s).card, fun s => singleton_nonempty _, ?_, ?_, ?_⟩
            · intro s C hC; rw [mem_singleton.mp hC]; exact ⟨Subset.rfl, by simp only [supply, Subset.rfl, ite_true]; exact subset_univ _, rfl⟩
            · intro s B C hBK hC _ hne; rw [mem_singleton.mp hC, Finset.union_eq_right.mpr hBK] at hne; exact absurd rfl hne
            · rw [hsumK_eq, Nat.mul_comm 4]; exact Nat.mul_le_mul_left _ hge4
  choose opt cost hne hopt hex hbud using hall_states
  let grp (s : Fin S) : PaletteGroup 5 H :=
    { K := Kset s
      options := fun St => opt St s
      supply := supply s
      nonempty := fun St => hne St s
      within := fun St C hC => (hopt St s C hC).1
      state_supply := fun St C hC => (hopt St s C hC).2.1
      mono := hsupply_mono s
      exchange := fun St B C hBK hC hunc hne' => hex St s B C hBK hC hunc hne' }
  apply palette_transfer (ι := Σ s : Fin S, Fin (lane32 (swarC.getD s.val 0) g))
    (fun j => grp j.1) (lane32 swarM g) hMpos
  · simp only [grp, Fintype.sum_sigma, sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; exact hsumK_eq
  · intro St C hC
    have hcard_eq : ∀ j : (Σ s : Fin S, Fin (lane32 (swarC.getD s.val 0) g)), (C j).card = cost St j.1 :=
      fun j => (hopt St j.1 (C j) (hC j)).2.2
    simp only [hcard_eq, Fintype.sum_sigma, sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact hbud St

end

end Vizing13

end
