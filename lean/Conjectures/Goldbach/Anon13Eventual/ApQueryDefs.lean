import Conjectures.Goldbach.Anon13Eventual.ApRemDefs
import Conjectures.Goldbach.Anon13Eventual.ApLead

namespace AP.Q

abbrev QueryState := UP × UP × ℤ × ℤ

def queryDiff (p : UP) : Path ℤ :=
  bindP (infP p true) fun a => bindP (infP p false) fun b => pureP (a - b)

def queryMove (x : QueryState) (d : ℕ × ℤ) : Path QueryState :=
  if d.2 = 0 then pureP x else
    bindP (queryDiff (umul x.1 x.2.1)) fun j =>
      pureP (x.2.1, urem x.1 (x.2.1, d.1), x.2.2.1 + x.2.2.2 * j, -x.2.2.2)

def queryStep (x : QueryState) : Path QueryState :=
  bindP (leadP x.2.1) (queryMove x)

def queryPush (v : Path QueryState) : Path QueryState :=
  bindP v queryStep

def ciP (p q : UP) : Path ℤ :=
  bindP (queryPush^[ubound q + 1] (pureP (p,q,0,1))) fun x => pureP x.2.2.1

def tqP (p q : UP) : Path ℤ := ciP p (umul (uder p) q)

end AP.Q
