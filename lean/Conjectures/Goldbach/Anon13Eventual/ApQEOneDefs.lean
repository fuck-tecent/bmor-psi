import Conjectures.Goldbach.Anon13Eventual.ApQDefs
import Conjectures.Goldbach.Anon13Eventual.ApRootTestDefs

/-! Single-variable elimination by the two unbounded ends and a finite root test. -/
namespace AP.Q
namespace QEOne

def atEnd (b : Bool) (ts : Tests) : Path Bool :=
  ts.foldr (fun t rest => bindP (infP t.1 b) fun s =>
    if s = t.2 then rest else []) (pureP true)

def attach (u : UP) (rest : Path UP) : Path UP :=
  bindP (leadP u) fun l => bindP rest fun p =>
    pureP (if l.2 = 0 then p else umul u p)

def productP (ts : Tests) : Path UP :=
  ts.foldr (fun t rest => attach t.1 rest) (pureP oneU)

def finiteP (ts : Tests) : Path Bool :=
  bindP (productP ts) fun p => witnessP (umul p (uder p)) ts

def accepting (ps : Path Bool) : Cond :=
  ps.flatMap fun t => if t.2 then [t.1] else []

end QEOne

def qeOne (ts : Tests) : Cond :=
  QEOne.accepting ((QEOne.atEnd false ts ++ QEOne.atEnd true ts) ++ QEOne.finiteP ts)

end AP.Q
