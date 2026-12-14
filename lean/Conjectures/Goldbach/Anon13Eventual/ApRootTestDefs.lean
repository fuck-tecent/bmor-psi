import Conjectures.Goldbach.Anon13Eventual.ApQueryDefs

namespace AP.Q

namespace RootTest

abbrev Terms := List (ℤ × UP)

/-- Each factor represents twice the indicator of its prescribed sign. -/
def factor (t : UP × ℤ) : Terms :=
  let sq := umul t.1 t.1
  if t.2 = 0 then [(2, oneU), (-2, sq)]
  else if t.2 = 1 then [(1, sq), (1, t.1)]
  else if t.2 = -1 then [(1, sq), (-1, t.1)]
  else []

def times (vs ws : Terms) : Terms :=
  vs.flatMap fun v => ws.map fun w => (v.1 * w.1, umul v.2 w.2)

def expand (ts : Tests) : Terms :=
  ts.foldr (fun t vs => times (factor t) vs) [(1, oneU)]

def queries (p : UP) (vs : Terms) : Path ℤ :=
  vs.foldr (fun v s => bindP (tqP p v.2) fun z =>
    bindP s fun w => pureP (v.1 * z + w)) (pureP 0)

end RootTest

def witnessP (p : UP) (ts : Tests) : Path Bool :=
  bindP (RootTest.queries p (RootTest.expand ts)) fun z => pureP (decide (0 < z))

end AP.Q
