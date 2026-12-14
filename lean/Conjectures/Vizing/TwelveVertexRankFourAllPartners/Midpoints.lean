import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.MidShort
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.MidPart5Line0
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.MidPart5Line1
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.MidPart6Line0
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.MidPart6Line1
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.MidPart6Line2
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.MidPart6Line3
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.MidPart6Line4

section

namespace Vizing12

def mid4 : Deck :=
  ⟨1029,fun i j =>
    let k := edgePos i j
    if k ≤ 48 then midCol4_0 k else
    0⟩

end Vizing12

end

section

namespace Vizing12

def mid5 : Deck :=
  ⟨25153,fun i j =>
    let k := edgePos i j
    if k ≤ 28 then midCol5_0 k else
    if k ≤ 49 then midCol5_1 k else
    0⟩

end Vizing12

end

section

namespace Vizing12

def mid6 : Deck :=
  ⟨58238,fun i j =>
    let k := edgePos i j
    if k ≤ 14 then midCol6_0 k else
    if k ≤ 22 then midCol6_1 k else
    if k ≤ 31 then midCol6_2 k else
    if k ≤ 41 then midCol6_3 k else
    if k ≤ 50 then midCol6_4 k else
    0⟩

end Vizing12

end

section

namespace Vizing12

def mid7 : Deck :=
  ⟨5252,fun i j =>
    let k := edgePos i j
    if k ≤ 51 then midCol7_0 k else
    0⟩

end Vizing12

end

section

namespace Vizing12

def mid8 : Deck := ⟨0,fun _ _ => 0⟩

end Vizing12

end
