import Conjectures.Goldbach.BuchstabD1aMultibandL1.Good
import Conjectures.Goldbach.BuchstabD1aMultibandL1.RaisedGrid
open ChenMass ChenMass.Grid ChenMass.Pack.Hybrid Filter Finset
namespace Wedge717.Adaptive

def limit (y : ℕ) : ℕ :=
  if y ≤ 33000 then 169482 else if 99840 < y then 149667 else
    (if y ≤ 69000 then (if y ≤ 51000 then (if y ≤ 42000 then (if y ≤ 39000 then (if y ≤ 36000 then 172344 else 172344) else 172419) else (if y ≤ 48000 then (if y ≤ 45000 then 172719 else 172869) else 173019)) else (if y ≤ 60000 then (if y ≤ 57000 then (if y ≤ 54000 then 173169 else 173169) else 172419) else (if y ≤ 66000 then (if y ≤ 63000 then 171669 else 171219) else 171444))) else (if y ≤ 87000 then (if y ≤ 78000 then (if y ≤ 75000 then (if y ≤ 72000 then 171819 else 172194) else 172569) else (if y ≤ 84000 then (if y ≤ 81000 then 172869 else 172869) else 173319)) else (if y ≤ 96000 then (if y ≤ 93000 then (if y ≤ 90000 then 173244 else 172869) else 172944) else (if y ≤ 99000 then 172344 else 172569))))
def row (x y : ℕ) : Row := ⟨26999,x,y,min 134995 (limit y - y)⟩

end Wedge717.Adaptive
