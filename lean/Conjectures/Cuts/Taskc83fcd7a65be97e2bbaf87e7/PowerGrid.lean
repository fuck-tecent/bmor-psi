namespace QuadAP

/-- Log indices use the common denominator 2^22 before projection. -/
def JStart (k b : Nat) : Nat :=
  (if b = 0 then 106235136 else 112984064) / 2 ^ k

def ws (_k b : Nat) : Nat := if b = 0 then 8 else 4

def NGrid (k b : Nat) : Nat :=
  ((if b = 0 then 112984064 else 115892992) / 2 ^ k - JStart k b) / ws k b + 1

def JEnd (k b : Nat) : Nat := JStart k b + ws k b * (NGrid k b - 1)

end QuadAP
