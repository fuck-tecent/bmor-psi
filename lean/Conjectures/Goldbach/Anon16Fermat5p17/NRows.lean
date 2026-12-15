import Conjectures.Goldbach.Anon16Fermat5p17.A011

namespace Fermat517.NormCert

/- The unrolled digit evaluation and signed Newton identities below use the
kernel's Nat arithmetic. The interpretation is proved in NTrace and NProof. -/

def digs (m d : Nat) : Nat → List Int
  | 0 => []
  | n+1 => (((d % (2*m+1) : Nat):Int)-m) :: digs m (d/(2*m+1)) n

def digits (m d : Nat) : List Int := digs m d 17

def pack (nB m d0 : Nat) : Nat :=
  let r :=  (Nat.add (Nat.mul 2 m) 1)
  let d1 :=  (Nat.div d0 r)
  let d2 :=  (Nat.div d1 r)
  let d3 :=  (Nat.div d2 r)
  let d4 :=  (Nat.div d3 r)
  let d5 :=  (Nat.div d4 r)
  let d6 :=  (Nat.div d5 r)
  let d7 :=  (Nat.div d6 r)
  let d8 :=  (Nat.div d7 r)
  let d9 :=  (Nat.div d8 r)
  let d10 :=  (Nat.div d9 r)
  let d11 :=  (Nat.div d10 r)
  let d12 :=  (Nat.div d11 r)
  let d13 :=  (Nat.div d12 r)
  let d14 :=  (Nat.div d13 r)
  let d15 :=  (Nat.div d14 r)
  let d16 :=  (Nat.div d15 r)
 (Nat.add (Nat.mod d0 r) (Nat.mul nB (Nat.add (Nat.mod d1 r) (Nat.mul nB (Nat.add (Nat.mod d2 r) (Nat.mul nB (Nat.add (Nat.mod d3 r) (Nat.mul nB (Nat.add (Nat.mod d4 r) (Nat.mul nB (Nat.add (Nat.mod d5 r) (Nat.mul nB (Nat.add (Nat.mod d6 r) (Nat.mul nB (Nat.add (Nat.mod d7 r) (Nat.mul nB (Nat.add (Nat.mod d8 r) (Nat.mul nB (Nat.add (Nat.mod d9 r) (Nat.mul nB (Nat.add (Nat.mod d10 r) (Nat.mul nB (Nat.add (Nat.mod d11 r) (Nat.mul nB (Nat.add (Nat.mod d12 r) (Nat.mul nB (Nat.add (Nat.mod d13 r) (Nat.mul nB (Nat.add (Nat.mod d14 r) (Nat.mul nB (Nat.add (Nat.mod d15 r) (Nat.mul nB (Nat.mod d16 r)))))))))))))))))))))))))))))))))
def numx (m d : Nat) := (pack nB m d + nM - m*nC) % nM
def ntPos (v : Nat) :=  (Nat.mul 17 (Nat.mod (Nat.add (Nat.add v (Nat.mul 2 (Nat.div (Nat.add v (Nat.div nM 2)) nM))) (Nat.div nB 2)) nB))
def powM (p : Nat) : Nat → Nat
 | 0 => 1
 | n+1 => Nat.mod (Nat.mul (powM p n) p) nM

def ntr (v i : Nat) := ntPos (powM v i)

def eqs (q t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 : Nat) : Bool :=
  let u1 :=  t1
  let v1 :=  nt
  let a1 :=  (Nat.div (Nat.sub (Nat.add v1 (Nat.mul 1 nt)) u1) 1)
  let u2 :=  (Nat.add t2 (Nat.add (Nat.mul a1 t1) (Nat.mul nt nt)))
  let v2 :=  (Nat.add nt (Nat.add (Nat.mul a1 nt) (Nat.mul nt t1)))
  let a2 :=  (Nat.div (Nat.sub (Nat.add v2 (Nat.mul 2 nt)) u2) 2)
  let u3 :=  (Nat.add t3 (Nat.add (Nat.add (Nat.mul a1 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a2 t1) (Nat.mul nt nt))))
  let v3 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a2 nt) (Nat.mul nt t1))))
  let a3 :=  (Nat.div (Nat.sub (Nat.add v3 (Nat.mul 3 nt)) u3) 3)
  let u4 :=  (Nat.add t4 (Nat.add (Nat.add (Nat.mul a1 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a3 t1) (Nat.mul nt nt)))))
  let v4 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a3 nt) (Nat.mul nt t1)))))
  let a4 :=  (Nat.div (Nat.sub (Nat.add v4 (Nat.mul 4 nt)) u4) 4)
  let u5 :=  (Nat.add t5 (Nat.add (Nat.add (Nat.mul a1 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a4 t1) (Nat.mul nt nt))))))
  let v5 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a4 nt) (Nat.mul nt t1))))))
  let a5 :=  (Nat.div (Nat.sub (Nat.add v5 (Nat.mul 5 nt)) u5) 5)
  let u6 :=  (Nat.add t6 (Nat.add (Nat.add (Nat.mul a1 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a5 t1) (Nat.mul nt nt)))))))
  let v6 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a5 nt) (Nat.mul nt t1)))))))
  let a6 :=  (Nat.div (Nat.sub (Nat.add v6 (Nat.mul 6 nt)) u6) 6)
  let u7 :=  (Nat.add t7 (Nat.add (Nat.add (Nat.mul a1 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a6 t1) (Nat.mul nt nt))))))))
  let v7 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a6 nt) (Nat.mul nt t1))))))))
  let a7 :=  (Nat.div (Nat.sub (Nat.add v7 (Nat.mul 7 nt)) u7) 7)
  let u8 :=  (Nat.add t8 (Nat.add (Nat.add (Nat.mul a1 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a7 t1) (Nat.mul nt nt)))))))))
  let v8 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a7 nt) (Nat.mul nt t1)))))))))
  let a8 :=  (Nat.div (Nat.sub (Nat.add v8 (Nat.mul 8 nt)) u8) 8)
  let u9 :=  (Nat.add t9 (Nat.add (Nat.add (Nat.mul a1 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a8 t1) (Nat.mul nt nt))))))))))
  let v9 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a8 nt) (Nat.mul nt t1))))))))))
  let a9 :=  (Nat.div (Nat.sub (Nat.add v9 (Nat.mul 9 nt)) u9) 9)
  let u10 :=  (Nat.add t10 (Nat.add (Nat.add (Nat.mul a1 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a9 t1) (Nat.mul nt nt)))))))))))
  let v10 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a9 nt) (Nat.mul nt t1)))))))))))
  let a10 :=  (Nat.div (Nat.sub (Nat.add v10 (Nat.mul 10 nt)) u10) 10)
  let u11 :=  (Nat.add t11 (Nat.add (Nat.add (Nat.mul a1 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a10 t1) (Nat.mul nt nt))))))))))))
  let v11 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a10 nt) (Nat.mul nt t1))))))))))))
  let a11 :=  (Nat.div (Nat.sub (Nat.add v11 (Nat.mul 11 nt)) u11) 11)
  let u12 :=  (Nat.add t12 (Nat.add (Nat.add (Nat.mul a1 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a11 t1) (Nat.mul nt nt)))))))))))))
  let v12 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a11 nt) (Nat.mul nt t1)))))))))))))
  let a12 :=  (Nat.div (Nat.sub (Nat.add v12 (Nat.mul 12 nt)) u12) 12)
  let u13 :=  (Nat.add t13 (Nat.add (Nat.add (Nat.mul a1 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a12 t1) (Nat.mul nt nt))))))))))))))
  let v13 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a12 nt) (Nat.mul nt t1))))))))))))))
  let a13 :=  (Nat.div (Nat.sub (Nat.add v13 (Nat.mul 13 nt)) u13) 13)
  let u14 :=  (Nat.add t14 (Nat.add (Nat.add (Nat.mul a1 t13) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a12 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a13 t1) (Nat.mul nt nt)))))))))))))))
  let v14 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t13)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a12 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a13 nt) (Nat.mul nt t1)))))))))))))))
  let a14 :=  (Nat.div (Nat.sub (Nat.add v14 (Nat.mul 14 nt)) u14) 14)
  let u15 :=  (Nat.add t15 (Nat.add (Nat.add (Nat.mul a1 t14) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t13) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a12 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a13 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a14 t1) (Nat.mul nt nt))))))))))))))))
  let v15 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t14)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t13)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a12 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a13 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a14 nt) (Nat.mul nt t1))))))))))))))))
  let a15 :=  (Nat.div (Nat.sub (Nat.add v15 (Nat.mul 15 nt)) u15) 15)
  let u16 :=  (Nat.add t16 (Nat.add (Nat.add (Nat.mul a1 t15) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t14) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t13) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a12 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a13 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a14 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a15 t1) (Nat.mul nt nt)))))))))))))))))
  let v16 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t15)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t14)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t13)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a12 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a13 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a14 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a15 nt) (Nat.mul nt t1)))))))))))))))))
  let a16 :=  (Nat.div (Nat.sub (Nat.add v16 (Nat.mul 16 nt)) u16) 16)
  let u17 :=  (Nat.add t17 (Nat.add (Nat.add (Nat.mul a1 t16) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t15) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t14) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t13) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a12 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a13 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a14 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a15 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a16 t1) (Nat.mul nt nt))))))))))))))))))
  let v17 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t16)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t15)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t14)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t13)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a12 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a13 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a14 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a15 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a16 nt) (Nat.mul nt t1))))))))))))))))))
  let a17 :=  (Nat.div (Nat.sub (Nat.add v17 (Nat.mul 17 nt)) u17) 17)
  (Nat.beq (Nat.add a17 q) nt || Nat.beq (Nat.add nt q) a17) &&
 (Nat.beq (Nat.add (Nat.mul 1 a1) u1) (Nat.add (Nat.mul 1 nt) v1)) &&
 (Nat.beq (Nat.add (Nat.mul 2 a2) u2) (Nat.add (Nat.mul 2 nt) v2)) &&
 (Nat.beq (Nat.add (Nat.mul 3 a3) u3) (Nat.add (Nat.mul 3 nt) v3)) &&
 (Nat.beq (Nat.add (Nat.mul 4 a4) u4) (Nat.add (Nat.mul 4 nt) v4)) &&
 (Nat.beq (Nat.add (Nat.mul 5 a5) u5) (Nat.add (Nat.mul 5 nt) v5)) &&
 (Nat.beq (Nat.add (Nat.mul 6 a6) u6) (Nat.add (Nat.mul 6 nt) v6)) &&
 (Nat.beq (Nat.add (Nat.mul 7 a7) u7) (Nat.add (Nat.mul 7 nt) v7)) &&
 (Nat.beq (Nat.add (Nat.mul 8 a8) u8) (Nat.add (Nat.mul 8 nt) v8)) &&
 (Nat.beq (Nat.add (Nat.mul 9 a9) u9) (Nat.add (Nat.mul 9 nt) v9)) &&
 (Nat.beq (Nat.add (Nat.mul 10 a10) u10) (Nat.add (Nat.mul 10 nt) v10)) &&
 (Nat.beq (Nat.add (Nat.mul 11 a11) u11) (Nat.add (Nat.mul 11 nt) v11)) &&
 (Nat.beq (Nat.add (Nat.mul 12 a12) u12) (Nat.add (Nat.mul 12 nt) v12)) &&
 (Nat.beq (Nat.add (Nat.mul 13 a13) u13) (Nat.add (Nat.mul 13 nt) v13)) &&
 (Nat.beq (Nat.add (Nat.mul 14 a14) u14) (Nat.add (Nat.mul 14 nt) v14)) &&
 (Nat.beq (Nat.add (Nat.mul 15 a15) u15) (Nat.add (Nat.mul 15 nt) v15)) &&
 (Nat.beq (Nat.add (Nat.mul 16 a16) u16) (Nat.add (Nat.mul 16 nt) v16)) &&
 (Nat.beq (Nat.add (Nat.mul 17 a17) u17) (Nat.add (Nat.mul 17 nt) v17))

def fastNorm (q m d : Nat) : Bool :=
  m ≤ 60000 && 0 < q &&
  (let v := numx m d
   eqs q (ntr v 1) (ntr v 2) (ntr v 3) (ntr v 4) (ntr v 5) (ntr v 6) (ntr v 7) (ntr v 8) (ntr v 9) (ntr v 10) (ntr v 11) (ntr v 12) (ntr v 13) (ntr v 14) (ntr v 15) (ntr v 16) (ntr v 17))

end Fermat517.NormCert

namespace Fermat517.NormCert


/- This fixed number divides 2500!, so primes above 2500 are
coprime to it. We test the omitted integers by a gcd. -/
def small : Nat := 7947796959600957702254862590703262317927824266262268612936395292533468766937017819269761787001554512094319330271761601621982822032279923629214580687104937613891355221964308065384715003733485767094408899660567910354378027852618672783912515042934115929598686696170785929860765172083423724317175919636895063846837689673347110139582101045906776752747713548888502637245278413236430803371939940944327500818539816966654608267773159311187380087419015738305436302023786598009719079254664035084898840569872138783363480874999098434419261979924138853793806772641876481686752611951606754623645192043606093612119866023100607121142421109996232705633558717209105804351125055876484295316416518651176796031957891656107576538096150126846040239117172235372515100358541946001063495018856487863347484450496713105861209334503481928981019296299312545913499683786460445436139059956771146553551112906298285358165029084018874067621716867111742336410370499909591635708002240346482779910294692571274141341088992904881261524386937824844664624867353709567182693015069127274152084293946370

def gaps (a : Nat) : Nat → Bool
 | 0 => true
 | n+1 => ((Nat.gcd small a != 1) && gaps (a+1) n)

def radius (z : Nat) : Nat := if z % 16 == 15 then (z/16) % 65536 else z % 16
def vector (z : Nat) : Nat := if z % 16 == 15 then z/(16*65536) else z/16

def pmod (p e : Nat) : Nat :=
  let u := 2 ^ (e / 65536) % p
  let v := (u ^ 256 * 2 ^ ((e/256) % 256)) % p
  (v ^ 256 * 2 ^ (e % 256)) % p

def ii (p : Nat) : Nat :=
  (16*((p-1) % 17)^15) % 17

def geo (r : Nat) : Nat := 1 + r * (1 + r * (1 + r * (1 + r * (1 + r * (1 + r * (1 + r * (1 + r * (1 + r * (1 + r * (1 + r * (1 + r * (1 + r * (1 + r * (1 + r * (1 + r * (1))))))))))))))))

def singleRoot (p m d : Nat) : Bool :=
  let k := ii p
  let e := (1+k*(p-1))/17
  let r := pmod p e
  (p-1) % 17 != 0 && 17*e == 1+k*(p-1) &&
    pack r m d % p == (m * geo r) % p

def regular (p z : Nat) : Bool :=
  if z == 0 then (p-1) % 17 == 0 && pmod p ((p-1)/17) != 1
  else fastNorm p (radius z) (vector z) && singleRoot p (radius z) (vector z)

def pProduct : List Nat → Nat
  | [] => 1
  | z :: zs => (numx (radius z) (vector z) * pProduct zs) % nM

def extract (p y : Nat) : Nat → Bool
  | 0 => true
  | k+1 => (y % nB % p == nB/2 % p) && extract p (y/nB) k

def special (p : Nat) (zs : List Nat) : Bool :=
  (p-1) % 17 == 0 && zs.length ≤ 17 &&
    zs.all (fun z => fastNorm p (radius z) (vector z)) &&
    extract p ((pProduct zs + nB/2*nC) % nM) 17

def rows (a b : Nat) (sp : List (List Nat)) : List Nat → Bool
  | [] => gaps a (b-a)
  | t::ts =>
    let p := a + t % 256
    let z := t/256
    gaps a (t % 256) &&
    (if z == 15 then special p (sp.headD []) else regular p z) &&
    rows (p+1) b (if z == 15 then sp.tail else sp) ts

def Verified (a b : Nat) : Prop := ∃ sp ts, rows a b sp ts = true

end Fermat517.NormCert

namespace Fermat517.NormCert

/- Keep the numeric interval concatenations independent of the number-field
library. The final instantiation takes P to be NormCert.Covered. -/
def Joined (a b : Nat) : Prop :=
  ∀ P : Nat → Nat → Prop,
    (∀ {x y : Nat}, 2500 < x → Verified x y → P x y) →
    (∀ {x y z : Nat}, P x y → P y z → P x z) → P a b

end Fermat517.NormCert
