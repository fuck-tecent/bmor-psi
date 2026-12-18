import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Strata11To17.Part000

import Conjectures.WrittenOnTheWall.TriangleCountDiversity.EarBridge

namespace WrittenOnTheWallII.GraphConjecture384b.Strata11_17
open SimpleGraph Finset UniformCert JointCert OtherBridge EarBridge

theorem ear_17_many_p23_q3_lowF {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hE : EarCore G) (hcard : (counts G).card = 17)
    (hI : (pivots G).image G.numTrianglesAtVertex = {2, 3})
    (hmany : 2 ≤ (lowTri G).card)
    {e₁ x y : α} (he₁ : e₁ ∈ lowTri G) (hx : x ∈ core G) (hy : y ∈ core G)
    (he₁x : G.Adj e₁ x) (he₁y : G.Adj e₁ y) (hxy : G.Adj x y)
    (hNe₁ : G.neighborFinset e₁ = {x, y})
    (hq : 3 = min 3 (coreNeighbors G x ∩ coreNeighbors G y).card)
    (hlow : false = decide ((G.numTrianglesAtVertex x = 2 ∧ ((lowTri G).filter (G.Adj x)).card = 1) ∨
      (G.numTrianglesAtVertex y = 2 ∧ ((lowTri G).filter (G.Adj y)).card = 1))) :
    ∃ S : Finset α, Feasible G S ∧ (17 + 1) / 2 ≤ S.card := by
  have hnd : ([2, 3] : List ℕ).Nodup := by decide
  have hI' : (pivots G).image G.numTrianglesAtVertex = ([2, 3] : List ℕ).toFinset := by
    rw [hI]; decide
  have hU := split_Strata11_17_ear_Ucard G hE hcard hnd hI'
  exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU]; decide)
    ⟨hnd, fun t ht => by rw [hI']; exact List.mem_toFinset.mpr ht,
      fun t ht => by rw [hI'] at ht; exact List.mem_toFinset.mp ht⟩
    (by simp [hmany]) he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Strata11_17_cert_ear_17_many_p23_q3_lowF_ok

def cert_ear_17_many_pnone_q0_lowT : EarCert :=
  ⟨[(-3), 0, 0, (-104), (-87), 0, 0], [⟨2, 1430⟩, ⟨3, 910⟩, ⟨4, 910⟩, ⟨5, 1165⟩, ⟨6, 1246⟩, ⟨7, 1473⟩, ⟨8, 1704⟩, ⟨9, 1704⟩, ⟨10, 1704⟩, ⟨11, 1704⟩, ⟨12, 1859⟩, ⟨13, 1859⟩, ⟨14, 1859⟩, ⟨15, 1859⟩, ⟨16, 1859⟩]⟩
theorem split_Strata11_17_cert_ear_17_many_pnone_q0_lowT_ok : checkEarDual ⟨17, true, [], 0, true, 5⟩ cert_ear_17_many_pnone_q0_lowT = true := by decide +kernel
theorem ear_17_many_pnone_q0_lowT {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hE : EarCore G) (hcard : (counts G).card = 17)
    (hI : (pivots G).image G.numTrianglesAtVertex = {})
    (hmany : 2 ≤ (lowTri G).card)
    {e₁ x y : α} (he₁ : e₁ ∈ lowTri G) (hx : x ∈ core G) (hy : y ∈ core G)
    (he₁x : G.Adj e₁ x) (he₁y : G.Adj e₁ y) (hxy : G.Adj x y)
    (hNe₁ : G.neighborFinset e₁ = {x, y})
    (hq : 0 = min 3 (coreNeighbors G x ∩ coreNeighbors G y).card)
    (hlow : true = decide ((G.numTrianglesAtVertex x = 2 ∧ ((lowTri G).filter (G.Adj x)).card = 1) ∨
      (G.numTrianglesAtVertex y = 2 ∧ ((lowTri G).filter (G.Adj y)).card = 1))) :
    ∃ S : Finset α, Feasible G S ∧ (17 + 1) / 2 ≤ S.card := by
  have hnd : ([] : List ℕ).Nodup := by decide
  have hI' : (pivots G).image G.numTrianglesAtVertex = ([] : List ℕ).toFinset := by
    rw [hI]; decide
  have hU := split_Strata11_17_ear_Ucard G hE hcard hnd hI'
  exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU]; decide)
    ⟨hnd, fun t ht => by rw [hI']; exact List.mem_toFinset.mpr ht,
      fun t ht => by rw [hI'] at ht; exact List.mem_toFinset.mp ht⟩
    (by simp [hmany]) he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Strata11_17_cert_ear_17_many_pnone_q0_lowT_ok

def cert_ear_17_many_pnone_q1_lowT : EarCert :=
  ⟨[(-7), 0, 0, 35, 0, 0, 183], [⟨2, 1238⟩, ⟨3, 910⟩, ⟨4, 910⟩, ⟨5, 1169⟩, ⟨6, 1246⟩, ⟨7, 1477⟩, ⟨8, 1708⟩, ⟨9, 1708⟩, ⟨10, 1863⟩, ⟨11, 1863⟩, ⟨12, 1946⟩, ⟨13, 1946⟩, ⟨14, 1946⟩, ⟨15, 1946⟩, ⟨16, 1946⟩]⟩
theorem split_Strata11_17_cert_ear_17_many_pnone_q1_lowT_ok : checkEarDual ⟨17, true, [], 1, true, 5⟩ cert_ear_17_many_pnone_q1_lowT = true := by decide +kernel
theorem ear_17_many_pnone_q1_lowT {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hE : EarCore G) (hcard : (counts G).card = 17)
    (hI : (pivots G).image G.numTrianglesAtVertex = {})
    (hmany : 2 ≤ (lowTri G).card)
    {e₁ x y : α} (he₁ : e₁ ∈ lowTri G) (hx : x ∈ core G) (hy : y ∈ core G)
    (he₁x : G.Adj e₁ x) (he₁y : G.Adj e₁ y) (hxy : G.Adj x y)
    (hNe₁ : G.neighborFinset e₁ = {x, y})
    (hq : 1 = min 3 (coreNeighbors G x ∩ coreNeighbors G y).card)
    (hlow : true = decide ((G.numTrianglesAtVertex x = 2 ∧ ((lowTri G).filter (G.Adj x)).card = 1) ∨
      (G.numTrianglesAtVertex y = 2 ∧ ((lowTri G).filter (G.Adj y)).card = 1))) :
    ∃ S : Finset α, Feasible G S ∧ (17 + 1) / 2 ≤ S.card := by
  have hnd : ([] : List ℕ).Nodup := by decide
  have hI' : (pivots G).image G.numTrianglesAtVertex = ([] : List ℕ).toFinset := by
    rw [hI]; decide
  have hU := split_Strata11_17_ear_Ucard G hE hcard hnd hI'
  exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU]; decide)
    ⟨hnd, fun t ht => by rw [hI']; exact List.mem_toFinset.mpr ht,
      fun t ht => by rw [hI'] at ht; exact List.mem_toFinset.mp ht⟩
    (by simp [hmany]) he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Strata11_17_cert_ear_17_many_pnone_q1_lowT_ok

def cert_ear_17_many_p3_q0_lowT : EarCert :=
  ⟨[0, (-21), 0, (-30), (-30), 0, 0], [⟨2, 1005⟩, ⟨4, 657⟩, ⟨5, 825⟩, ⟨6, 881⟩, ⟨7, 1021⟩, ⟨8, 1140⟩, ⟨9, 1156⟩, ⟨10, 1156⟩, ⟨11, 1156⟩, ⟨12, 1210⟩, ⟨13, 1236⟩, ⟨14, 1236⟩, ⟨15, 1236⟩, ⟨16, 1236⟩]⟩
theorem split_Strata11_17_cert_ear_17_many_p3_q0_lowT_ok : checkEarDual ⟨17, true, [3], 0, true, 5⟩ cert_ear_17_many_p3_q0_lowT = true := by decide +kernel
theorem ear_17_many_p3_q0_lowT {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hE : EarCore G) (hcard : (counts G).card = 17)
    (hI : (pivots G).image G.numTrianglesAtVertex = {3})
    (hmany : 2 ≤ (lowTri G).card)
    {e₁ x y : α} (he₁ : e₁ ∈ lowTri G) (hx : x ∈ core G) (hy : y ∈ core G)
    (he₁x : G.Adj e₁ x) (he₁y : G.Adj e₁ y) (hxy : G.Adj x y)
    (hNe₁ : G.neighborFinset e₁ = {x, y})
    (hq : 0 = min 3 (coreNeighbors G x ∩ coreNeighbors G y).card)
    (hlow : true = decide ((G.numTrianglesAtVertex x = 2 ∧ ((lowTri G).filter (G.Adj x)).card = 1) ∨
      (G.numTrianglesAtVertex y = 2 ∧ ((lowTri G).filter (G.Adj y)).card = 1))) :
    ∃ S : Finset α, Feasible G S ∧ (17 + 1) / 2 ≤ S.card := by
  have hnd : ([3] : List ℕ).Nodup := by decide
  have hI' : (pivots G).image G.numTrianglesAtVertex = ([3] : List ℕ).toFinset := by
    rw [hI]; decide
  have hU := split_Strata11_17_ear_Ucard G hE hcard hnd hI'
  exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU]; decide)
    ⟨hnd, fun t ht => by rw [hI']; exact List.mem_toFinset.mpr ht,
      fun t ht => by rw [hI'] at ht; exact List.mem_toFinset.mp ht⟩
    (by simp [hmany]) he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Strata11_17_cert_ear_17_many_p3_q0_lowT_ok

def cert_ear_17_many_p3_q1_lowT : EarCert :=
  ⟨[3, 0, 0, (-33), 0, 0, 111], [⟨2, 795⟩, ⟨4, 657⟩, ⟨5, 822⟩, ⟨6, 881⟩, ⟨7, 1018⟩, ⟨8, 1153⟩, ⟨9, 1153⟩, ⟨10, 1231⟩, ⟨11, 1231⟩, ⟨12, 1231⟩, ⟨13, 1266⟩, ⟨14, 1266⟩, ⟨15, 1266⟩, ⟨16, 1266⟩]⟩
theorem split_Strata11_17_cert_ear_17_many_p3_q1_lowT_ok : checkEarDual ⟨17, true, [3], 1, true, 5⟩ cert_ear_17_many_p3_q1_lowT = true := by decide +kernel
theorem ear_17_many_p3_q1_lowT {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hE : EarCore G) (hcard : (counts G).card = 17)
    (hI : (pivots G).image G.numTrianglesAtVertex = {3})
    (hmany : 2 ≤ (lowTri G).card)
    {e₁ x y : α} (he₁ : e₁ ∈ lowTri G) (hx : x ∈ core G) (hy : y ∈ core G)
    (he₁x : G.Adj e₁ x) (he₁y : G.Adj e₁ y) (hxy : G.Adj x y)
    (hNe₁ : G.neighborFinset e₁ = {x, y})
    (hq : 1 = min 3 (coreNeighbors G x ∩ coreNeighbors G y).card)
    (hlow : true = decide ((G.numTrianglesAtVertex x = 2 ∧ ((lowTri G).filter (G.Adj x)).card = 1) ∨
      (G.numTrianglesAtVertex y = 2 ∧ ((lowTri G).filter (G.Adj y)).card = 1))) :
    ∃ S : Finset α, Feasible G S ∧ (17 + 1) / 2 ≤ S.card := by
  have hnd : ([3] : List ℕ).Nodup := by decide
  have hI' : (pivots G).image G.numTrianglesAtVertex = ([3] : List ℕ).toFinset := by
    rw [hI]; decide
  have hU := split_Strata11_17_ear_Ucard G hE hcard hnd hI'
  exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU]; decide)
    ⟨hnd, fun t ht => by rw [hI']; exact List.mem_toFinset.mpr ht,
      fun t ht => by rw [hI'] at ht; exact List.mem_toFinset.mp ht⟩
    (by simp [hmany]) he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow split_Strata11_17_cert_ear_17_many_p3_q1_lowT_ok

 

end WrittenOnTheWallII.GraphConjecture384b.Strata11_17
