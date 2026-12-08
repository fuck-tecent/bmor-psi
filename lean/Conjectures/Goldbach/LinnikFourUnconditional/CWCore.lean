
/-
Derived from goldbach-frontier. Copyright 2026 the authors.
Apache License, Version 2.0; see repository LICENSE.
Source: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Revision: b9a1090c996159da138958e0939535a836e49d63
Files: lean/Goldbach/Linnik4CWCore.lean
Modified by cjz97: record-type compatibility and ordinary exact-field helpers
-/

   
                                                             

                                                                                 
                                                                                            

                                                                                        
                                                                                           

                                                                                      
                                        
                                                                                                      
                   
                                                                                   
                                                                                 
                                                                                      
  

namespace Goldbach.Linnik4.CW

                              
structure Z2 where
  p : Nat
  n : Nat
deriving Inhabited

                                                  
structure G4 where
  rp : Nat
  rn : Nat
  ip : Nat
  im : Nat
deriving Inhabited

def G4.zero : G4 := ⟨0, 0, 0, 0⟩
def G4.one : G4 := ⟨1, 0, 0, 0⟩
def G4.ofNat (d : Nat) : G4 := ⟨d, 0, 0, 0⟩

def gadd (x y : G4) : G4 :=
  ⟨Nat.add x.rp y.rp, Nat.add x.rn y.rn, Nat.add x.ip y.ip, Nat.add x.im y.im⟩
def gsub (x y : G4) : G4 :=
  ⟨Nat.add x.rp y.rn, Nat.add x.rn y.rp, Nat.add x.ip y.im, Nat.add x.im y.ip⟩
def gneg (x : G4) : G4 := ⟨x.rn, x.rp, x.im, x.ip⟩
def gmul (x y : G4) : G4 :=
  ⟨Nat.add (Nat.add (Nat.mul x.rp y.rp) (Nat.mul x.rn y.rn)) (Nat.add (Nat.mul x.ip y.im) (Nat.mul x.im y.ip)),
   Nat.add (Nat.add (Nat.mul x.rp y.rn) (Nat.mul x.rn y.rp)) (Nat.add (Nat.mul x.ip y.ip) (Nat.mul x.im y.im)),
   Nat.add (Nat.add (Nat.mul x.rp y.ip) (Nat.mul x.rn y.im)) (Nat.add (Nat.mul x.ip y.rp) (Nat.mul x.im y.rn)),
   Nat.add (Nat.add (Nat.mul x.rp y.im) (Nat.mul x.rn y.ip)) (Nat.add (Nat.mul x.ip y.rn) (Nat.mul x.im y.rp))⟩
def gnsmul (k : Nat) (x : G4) : G4 := ⟨Nat.mul k x.rp, Nat.mul k x.rn, Nat.mul k x.ip, Nat.mul k x.im⟩
def gconj (x : G4) : G4 := ⟨x.rp, x.rn, x.im, x.ip⟩
                                                 
def gnorm (x : G4) : G4 := ⟨Nat.sub x.rp x.rn, Nat.sub x.rn x.rp, Nat.sub x.ip x.im, Nat.sub x.im x.ip⟩
def adiff (a b : Nat) : Nat := Nat.add (Nat.sub a b) (Nat.sub b a)
                     
def gabs1 (x : G4) : Nat := Nat.add (adiff x.rp x.rn) (adiff x.ip x.im)

                               

def ladd : List G4 → List G4 → List G4
  | [], Q => Q
  | a :: P, [] => a :: P
  | a :: P, b :: Q => gadd a b :: ladd P Q

def lsub : List G4 → List G4 → List G4
  | [], Q => Q.map gneg
  | a :: P, [] => a :: P
  | a :: P, b :: Q => gsub a b :: lsub P Q

def lmul (a : G4) (Q : List G4) : List G4 := Q.map (gmul a)
def lnsmul (k : Nat) (Q : List G4) : List G4 := Q.map (gnsmul k)

def conv : List G4 → List G4 → List G4
  | [], _ => []
  | a :: P, Q => ladd (lmul a Q) (G4.zero :: conv P Q)

                          
def nconv (P Q : List G4) : List G4 := (conv P Q).map gnorm

                                                                    
def rc (P : List G4) : List G4 := (P.map gconj).reverse

                                          
def sqp (H : List G4) : List G4 := nconv H (rc H)

def shiftR (k : Nat) (P : List G4) : List G4 := List.replicate k G4.zero ++ P

def evens : List G4 → List G4
  | [] => []
  | [a] => [a]
  | a :: _ :: P => a :: evens P

                                                                                
def halve (m : Nat) (P : List G4) : Nat × List G4 :=
  bif Nat.beq (Nat.mod m 2) 0 then (Nat.div m 2, evens P)
  else (Nat.div (Nat.add m 1) 2, evens (G4.zero :: P))

                                                       
def subOff (m : Nat) (P : List G4) (k : Nat) (Q : List G4) : Nat × List G4 :=
  bif Nat.ble k m then (m, lsub P (shiftR (Nat.sub m k) Q))
  else (k, lsub (shiftR (Nat.sub k m) P) Q)

def l1 : List G4 → Nat
  | [] => 0
  | a :: P => Nat.add (gabs1 a) (l1 P)

                    

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.mul (n + 1) (fact n)

                                             
def NT : Nat := 21
def NN : Nat := 20
                        
def DD : Nat := Nat.mul (Nat.pow 2 220) (fact 20)
                                 
def CE : Nat := Nat.mul (Nat.pow 2 401) (Nat.mul (fact 20) (fact 20))
def TWO40 : Nat := Nat.pow 2 40
                                            
def KX : Nat := 32

                                   

def gpow (q : G4) : Nat → G4
  | 0 => G4.one
  | j + 1 => gnorm (gmul (gpow q j) q)

                                    
def wt (j : Nat) : Nat := Nat.mul (Nat.pow 2 (Nat.mul 11 (Nat.sub 20 j))) (Nat.div (fact 20) (fact j))

                         
def qOf (tx ty : Z2) : G4 := ⟨tx.p, tx.n, ty.n, ty.p⟩

def spoly (tx ty : Z2) : List G4 := (List.range NT).map (fun j => gnsmul (wt j) (gpow (qOf tx ty) j))

                              
def epoly (tx ty : Z2) : List G4 := ladd (sqp (spoly tx ty)) (shiftR NN [G4.ofNat CE])

                                           
def fpoly (d : Nat) (H : List G4) : List G4 := ladd (sqp H) (shiftR (Nat.sub H.length 1) [G4.ofNat d])

                       

                      
structure SquareWitness where
  d : Nat
  H : List G4
deriving Inhabited

                               
structure Sos where
  e : Nat
  d : Nat
  H : List G4
deriving Inhabited

structure Cert where
  t0 : Z2
  t1 : Z2
  t2 : Z2
  t3 : Z2
  bn : Nat
  bd : Nat
  m1 : Nat
  m2 : Nat
  f1 : SquareWitness
  f2 : SquareWitness
  g1 : Sos
  g2 : Sos
deriving Inhabited

                                          
def lprod (tx ty : Z2) (fb : SquareWitness) : Nat × List G4 :=
  halve (Nat.add NN (Nat.sub fb.H.length 1)) (nconv (epoly tx ty) (fpoly fb.d fb.H))

                                           
def gpolyOf (mn : Nat) (fa : SquareWitness) (tx ty : Z2) (fb : SquareWitness) : Nat × List G4 :=
  let L := lprod tx ty fb
  subOff (Nat.sub fa.H.length 1) (lnsmul (Nat.mul mn (Nat.mul DD DD)) (fpoly fa.d fa.H)) L.1
    (lnsmul TWO40 L.2)

def sosOK (G : Nat × List G4) (s : Sos) : Bool :=
  let R := (subOff G.1 G.2 (Nat.sub s.H.length 1) (lnsmul (Nat.pow 2 s.e) (fpoly s.d s.H))).2
  Nat.ble 1 s.d && Nat.ble (Nat.mul 2 (l1 R)) (Nat.mul (Nat.pow 2 s.e) s.d)

def nsum : List Nat → Nat
  | [] => 0
  | a :: l => Nat.add a (nsum l)

                                        
def lterm (bn bd i : Nat) : Nat :=
  Nat.mul (Nat.mul (Nat.pow (Nat.mul 2 bn) i) (Nat.pow bd (Nat.sub 31 i))) (Nat.div (fact 31) (fact i))

def lnum (bn bd : Nat) : Nat := nsum ((List.range KX).map (lterm bn bd))
def lden (bd : Nat) : Nat := Nat.mul (Nat.pow bd 31) (fact 31)

def logOK (m1 m2 bn bd : Nat) : Bool :=
  Nat.ble (Nat.mul (Nat.mul (Nat.pow (Nat.mul m1 m2) 100) (Nat.pow 2 67)) (Nat.pow (lden bd) 100))
    (Nat.mul (Nat.pow (lnum bn bd) 100) (Nat.pow 2 8000))

                       
def tauOK (tx ty : Z2) : Bool :=
  Nat.ble (Nat.add (Nat.mul (adiff tx.p tx.n) (adiff tx.p tx.n)) (Nat.mul (adiff ty.p ty.n) (adiff ty.p ty.n)))
    16777216

def checkCert (c : Cert) : Bool :=
  tauOK c.t0 c.t1 && tauOK c.t2 c.t3 && Nat.ble 1 c.f1.d && Nat.ble 1 c.f2.d &&
  Nat.ble 1 c.m1 && Nat.ble 1 c.m2 && Nat.ble 1 c.bd &&
  sosOK (gpolyOf c.m1 c.f1 c.t0 c.t1 c.f2) c.g1 &&
  sosOK (gpolyOf c.m2 c.f2 c.t2 c.t3 c.f1) c.g2 &&
  logOK c.m1 c.m2 c.bn c.bd

def allOK (l : List Cert) : Bool := l.all checkCert

theorem allOK_append {a b : List Cert} (ha : allOK a = true) (hb : allOK b = true) :
    allOK (a ++ b) = true := by
  simp only [allOK, List.all_append, Bool.and_eq_true] at *
  exact ⟨ha, hb⟩

end Goldbach.Linnik4.CW

namespace Goldbach.Linnik4.CW.ShortFields
def pp (a b : Nat) : G4 := ⟨a, 0, b, 0⟩
def pn (a b : Nat) : G4 := ⟨a, 0, 0, b⟩
def np (a b : Nat) : G4 := ⟨0, a, b, 0⟩
def nn (a b : Nat) : G4 := ⟨0, a, 0, b⟩
end Goldbach.Linnik4.CW.ShortFields
