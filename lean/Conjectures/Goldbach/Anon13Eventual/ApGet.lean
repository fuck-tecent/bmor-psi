import Conjectures.Goldbach.Anon13Eventual.ApCDefs

namespace AP.Q

theorem pr_getC : Primrec₂ getC := Primrec.list_getD (cc 0)

theorem pr_getZ : Primrec₂ (fun (l : List ℤ) (i : ℕ) => l.getD i 0) :=
  Primrec.list_getD 0

theorem pr_getN : Primrec₂ (fun (l : List ℕ) (i : ℕ) => l.getD i 0) :=
  Primrec.list_getD 0

end AP.Q
