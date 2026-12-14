import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeShared0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeShared1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeShared2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeShared3
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on the Astra prime pilot.
Codex, 2026-12-12. Modified to assemble the independent pages. -/

namespace Astra.Store
noncomputable def bankWheel : Archive sievePage 0 239 :=
  (Archive.chain (Archive.chain (Archive.chain pageWheel0 pageWheel1) (Archive.chain pageWheel2 pageWheel3)) (Archive.chain (Archive.chain pageWheel4 pageWheel5) (Archive.chain pageWheel6 pageWheel7)))
noncomputable def bankSmall : Archive (edgePage 32) 240 1327 :=
  (Archive.chain (Archive.chain (Archive.chain pageSmall0 pageSmall1) (Archive.chain pageSmall2 pageSmall3)) (Archive.chain (Archive.chain pageSmall4 pageSmall5) (Archive.chain pageSmall6 pageSmall7)))
noncomputable def bankLarge : Archive (edgePage 40) 1621 1769 :=
  (Archive.chain (Archive.chain (Archive.chain pageLarge0 pageLarge1) (Archive.chain pageLarge2 pageLarge3)) (Archive.chain (Archive.chain pageLarge4 pageLarge5) (Archive.chain pageLarge6 pageLarge7)))
end Astra.Store
end

section
/- Apache License 2.0. Based on the Astra pilot.
Codex, 2026-12-12. Modified to share one byte sieve and one high resolution grid before sorting the prime columns. -/

namespace Astra.Store
noncomputable def edges (j : Nat) := take 2097152 (bankSmall.get j)
noncomputable def input (p : Spec) (d i : Nat) := leaves edges bankWheel.get p d i
end Astra.Store
end

section
/- Apache License 2.0. Based on @wanyank and the Astra prime engine.
Codex, 2026-12-12. Modified to store byte projections once in certified balanced blocks for repeated product reads. -/

namespace Astra
open Store

noncomputable def actual (p : Spec) (d i : Nat) := Fast32.block edges bankWheel.get p d i

inductive Batch (p : Spec) : Nat → Nat → Type where
  | node (i d : Nat) (v : {x : Nat // x = actual p d i}) : Batch p i (i+2^d)
  | join {a b c : Nat} (left : Batch p a b) (right : Batch p b c) : Batch p a c

def Batch.load {p : Spec} (w t : Nat) : {a b : Nat} → Batch p a b → Nat
  | _,_,.node _ d v =>
    keep (atW (32768*2^d) t v.val) fun u =>
      if w=8 then u else if u=0 then 0 else spread (12+d) 8 w u (12+d)
  | _,_,@Batch.join _ a m _ left right =>
    keep (Batch.load w t left) fun x =>
    keep (Batch.load w t right) fun y =>
      x + (y <<< (w*(4096*(m-a))))

def batchRead {p : Spec} {a b : Nat} (v : Batch p a b) (w : Nat) :=
  tree (w*(8192*(b-a))) (fun t => if t<p.q-1 then v.load w t else 0) p.band 0

def panel {p : Spec} (length i : Nat) (v : Batch p (length*i) (length*(i+1))) (w : Nat) :=
  if w<8 then 0 else batchRead v w
end Astra
end
