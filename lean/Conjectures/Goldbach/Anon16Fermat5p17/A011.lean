import Mathlib.Data.Nat.Prime.Basic

/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part011. -/
namespace Fermat517.NormCert

def atInt (a : List Int) (x : Int) : Int := a.foldr (fun c t => c + x*t) 0

def plus : List Int → List Int → List Int
  | [], v => v
  | u, [] => u
  | a::u, b::v => (a+b)::plus u v

def times : List Int → List Int → List Int
  | [], _ => []
  | a::u, v => plus (v.map (a * ·)) (0 :: times u v)

def reduceOnce (a : List Int) : List Int :=
  plus (a.take 17) ((a.drop 17).map (2 * ·))

def allProd : List (Nat × List Int) → List Int
  | [] => [1]
  | u::us => reduceOnce (times u.2 (allProd us))

def reps (a : List Int) : Nat → List Int
  | 0 => [1]
  | k+1 => reduceOnce (times a (reps a k))

def directTrace (a : List Int) (k : Nat) : Int :=
  17 * (reps a k).headD 0

def nB : Nat :=  (Nat.pow (Nat.pow 2 192) 2)
def nM : Nat :=  (Nat.sub (Nat.pow nB 17) 2)
def nC : Nat :=  (Nat.div (Nat.sub (Nat.pow nB 17) 1) (Nat.sub nB 1))
def nt : Nat :=  (Nat.mul 17 (Nat.div nB 2))
def ntList (t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 : Nat) : List Int :=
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
  [1, ↑a1 - (nt : Int), ↑a2 - (nt : Int), ↑a3 - (nt : Int), ↑a4 - (nt : Int), ↑a5 - (nt : Int), ↑a6 - (nt : Int), ↑a7 - (nt : Int), ↑a8 - (nt : Int), ↑a9 - (nt : Int), ↑a10 - (nt : Int), ↑a11 - (nt : Int), ↑a12 - (nt : Int), ↑a13 - (nt : Int), ↑a14 - (nt : Int), ↑a15 - (nt : Int), ↑a16 - (nt : Int), ↑a17 - (nt : Int)]

def traceNat (a : List Int) (i : Nat) : Nat := (directTrace a i + nt).toNat

def newtonList (a : List Int) : List Int :=
  ntList (traceNat a 1) (traceNat a 2) (traceNat a 3) (traceNat a 4) (traceNat a 5) (traceNat a 6) (traceNat a 7) (traceNat a 8) (traceNat a 9) (traceNat a 10) (traceNat a 11) (traceNat a 12) (traceNat a 13) (traceNat a 14) (traceNat a 15) (traceNat a 16) (traceNat a 17)

def coeff (a : List Int) (i : Nat) : Int := (newtonList a)[i]?.getD 0

def newtonOk (a : List Int) (j : Nat) : Bool :=
  let k := j+1
  (k:Int) * coeff a k +
    ((List.range k).map fun i => coeff a i * directTrace a (k-i)).sum == 0

def validNorm (u : Nat × List Int) : Bool :=
  u.2.length == 17 && 0 < u.1 && (coeff u.2 17).natAbs == u.1 &&
  (List.range 17).all (newtonOk u.2)

def rootCheck (p q : Nat) (us : List (Nat × List Int)) : Bool :=
  let ts := us.filter fun u => u.1 ≤ q
  if p == 2 then
    ts.any fun u => atInt u.2 0 % (p : Int) == 0
  else if (q - 1) % 17 == 0 then
    2 ^ ((q - 1) / 17) % p != 1 ||
    (allProd ts).all (fun c => c % (p : Int) == 0)
  else
    let k := ((List.range 17).find? (fun i => (1+i*(q-1)) % 17 == 0)).getD 0
    let e := (1+k*(q-1))/17
    let r := 2^e % p
    17*e == 1+k*(q-1) && ts.any (fun u => atInt u.2 r % (p : Int) == 0)

def checkPowers (p q : Nat) (us : List (Nat × List Int)) : Nat → Bool
  | 0 => 6250000 < q
  | n+1 => 6250000 < q || (rootCheck p q us && checkPowers p (q*p) us n)

end Fermat517.NormCert
