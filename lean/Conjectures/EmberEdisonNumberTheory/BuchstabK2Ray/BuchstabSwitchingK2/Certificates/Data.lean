import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.Certificates.Types

/-
Proof by Zhengwang Luo, Xidan Song and contributors to Buchstab Switching.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/Certificates/Data.lean
Directory layout and source formatting adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2

def asymptoticCert_old : RayCert where
  X_LS := 10 ^ 1831
  main_num := 11110466
  err_num := 11103630
  net_num := 6836
  den := 1000000

def asymptoticCert_new : RayCert where
  X_LS := 10 ^ 1668
  main_num := 11118411
  err_num := 11111613
  net_num := 6798
  den := 1000000

def asymptoticCert_ind : RayCert where
  X_LS := 10 ^ 1668
  main_num := 11118411
  err_num := 11111613
  net_num := 6798
  den := 1000000

def asymptoticCert : RayCert := asymptoticCert_new

def allSlabs : List SlabCert := []

def certifiedSlabStart : Nat := 10 ^ 1668
def certifiedSlabEnd : Nat := 10 ^ 1668

def certifiedHighSlabs : List SlabCert := [
]

end BuchstabSwitchingK2
