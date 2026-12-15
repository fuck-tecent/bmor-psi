import Conjectures.Goldbach.Anon16Fermat5p43.SPack

namespace F543Real.Cert

def Covered (q : ℕ) : Prop := ∃ a xs d c, cert q a xs d c = true

theorem t128 : Covered 128 :=
  ⟨(0), [(1,1),(2,-1),(8,-1)], (-128), (-48768), by decide +kernel⟩
theorem t173 : Covered 173 :=
  ⟨(1), [(1,1),(6,-1)], (173), (-4), by decide +kernel⟩
theorem t257 : Covered 257 :=
  ⟨(-1), [(1,1),(4,1)], (257), (243264022), by decide +kernel⟩
theorem t343 : Covered 343 :=
  ⟨(1), [(1,1),(4,-1)], (-343), (8), by decide +kernel⟩
theorem t431 : Covered 431 :=
  ⟨(-1), [(4,1),(16,-1)], (-431), (10), by decide +kernel⟩
theorem t601 : Covered 601 :=
  ⟨(1), [(1,1),(8,1)], (601), (11089236237268), by decide +kernel⟩
theorem t773 : Covered 773 :=
  ⟨(1), [(1,1),(12,-1)], (-773), (18), by decide +kernel⟩
theorem t859 : Covered 859 :=
  ⟨(1), [(7,-1),(8,1)], (-859), (20), by decide +kernel⟩
theorem t947 : Covered 947 :=
  ⟨(-1), [(12,-1),(17,-1)], (947), (-11089236237304), by decide +kernel⟩
theorem t1031 : Covered 1031 :=
  ⟨(-1), [(1,1),(9,-1)], (1031), (-24), by decide +kernel⟩
theorem t1033 : Covered 1033 :=
  ⟨(-1), [(1,1),(5,1)], (-1033), (243264052), by decide +kernel⟩
theorem t1117 : Covered 1117 :=
  ⟨(1), [(1,1),(3,-1)], (-1117), (26), by decide +kernel⟩
theorem t1289 : Covered 1289 :=
  ⟨(1), [(3,1),(10,1)], (1289), (11089236237252), by decide +kernel⟩
theorem t1291 : Covered 1291 :=
  ⟨(1), [(4,1),(14,1)], (-1291), (11089236237312), by decide +kernel⟩
theorem t1549 : Covered 1549 :=
  ⟨(0), [(1,1),(3,-1),(16,1)], (-1549), (48807), by decide +kernel⟩
theorem t1721 : Covered 1721 :=
  ⟨(0), [(1,1),(3,-1),(11,1)], (-1721), (48811), by decide +kernel⟩
theorem t1979 : Covered 1979 :=
  ⟨(-1), [(1,1),(8,1)], (-1979), (243264074), by decide +kernel⟩
theorem t2063 : Covered 2063 :=
  ⟨(-1), [(1,1),(3,-1)], (2063), (-48), by decide +kernel⟩
theorem t2237 : Covered 2237 :=
  ⟨(-1), [(1,1),(6,-1)], (-2237), (52), by decide +kernel⟩
theorem t2579 : Covered 2579 :=
  ⟨(0), [(1,1),(3,-1),(19,-1)], (-2579), (-48711), by decide +kernel⟩
theorem t2753 : Covered 2753 :=
  ⟨(0), [(1,1),(2,-1),(7,1)], (-2753), (48835), by decide +kernel⟩
theorem t2837 : Covered 2837 :=
  ⟨(1), [(1,1),(4,1),(10,-1)], (2837), (243263962), by decide +kernel⟩
theorem t3011 : Covered 3011 :=
  ⟨(1), [(1,1),(2,-1),(8,-1)], (-3011), (70), by decide +kernel⟩
theorem t3181 : Covered 3181 :=
  ⟨(1), [(1,1),(2,1),(13,1)], (3181), (12989438699611182), by decide +kernel⟩
theorem t3527 : Covered 3527 :=
  ⟨(0), [(1,1),(2,-1),(5,-1)], (3527), (-48853), by decide +kernel⟩
theorem t3613 : Covered 3613 :=
  ⟨(-1), [(1,1),(3,-1),(12,1)], (3613), (-84), by decide +kernel⟩
theorem t3697 : Covered 3697 :=
  ⟨(0), [(1,1),(4,-1),(11,1)], (3697), (48685), by decide +kernel⟩
theorem t4127 : Covered 4127 :=
  ⟨(0), [(1,1),(3,1),(8,1)], (-4127), (510161642799581), by decide +kernel⟩
theorem t4129 : Covered 4129 :=
  ⟨(0), [(6,-1),(8,-1),(19,-1)], (-4129), (-510161642799389), by decide +kernel⟩
theorem t4643 : Covered 4643 :=
  ⟨(-1), [(10,1),(17,1),(19,1)], (4643), (11089236237174), by decide +kernel⟩
theorem t4729 : Covered 4729 :=
  ⟨(0), [(1,1),(3,-1),(4,1),(18,1)], (-4729), (102280151531), by decide +kernel⟩
theorem t4817 : Covered 4817 :=
  ⟨(0), [(1,1),(2,1),(10,-1)], (-4817), (48883), by decide +kernel⟩
theorem t4903 : Covered 4903 :=
  ⟨(1), [(1,1),(2,-1),(6,-1)], (-4903), (114), by decide +kernel⟩
theorem t4987 : Covered 4987 :=
  ⟨(0), [(1,1),(4,1),(10,1)], (-4987), (510161642799601), by decide +kernel⟩
theorem t5333 : Covered 5333 :=
  ⟨(0), [(1,1),(2,-1),(4,1)], (-5333), (48895), by decide +kernel⟩
theorem t5417 : Covered 5417 :=
  ⟨(0), [(1,1),(5,-1),(9,-1)], (-5417), (-48645), by decide +kernel⟩
theorem t5419 : Covered 5419 :=
  ⟨(0), [(1,1),(3,-1),(12,1)], (-5419), (48897), by decide +kernel⟩
theorem t5503 : Covered 5503 :=
  ⟨(-1), [(1,1),(2,1),(12,-1)], (-5503), (128), by decide +kernel⟩
theorem t5591 : Covered 5591 :=
  ⟨(1), [(1,1),(3,1),(15,1)], (-5591), (12989438699611386), by decide +kernel⟩
theorem t5849 : Covered 5849 :=
  ⟨(-1), [(1,1),(4,-1),(15,-1)], (5849), (-243264164), by decide +kernel⟩
theorem t6277 : Covered 6277 :=
  ⟨(0), [(9,1),(13,1),(18,1)], (-6277), (510161642799631), by decide +kernel⟩
theorem t6449 : Covered 6449 :=
  ⟨(-1), [(1,1),(6,-1),(9,1)], (-6449), (150), by decide +kernel⟩
theorem t6451 : Covered 6451 :=
  ⟨(0), [(1,1),(3,1),(13,1)], (6451), (510161642799335), by decide +kernel⟩
theorem t6709 : Covered 6709 :=
  ⟨(0), [(1,1),(2,1),(5,-1),(16,1)], (6709), (102280151265), by decide +kernel⟩
theorem t6793 : Covered 6793 :=
  ⟨(0), [(1,1),(3,-1),(4,-1),(18,-1)], (6793), (-102280151579), by decide +kernel⟩
theorem t6967 : Covered 6967 :=
  ⟨(0), [(1,1),(2,-1),(16,1)], (-6967), (48933), by decide +kernel⟩
theorem t7309 : Covered 7309 :=
  ⟨(0), [(1,1),(6,-1),(20,1)], (7309), (48601), by decide +kernel⟩
theorem t7481 : Covered 7481 :=
  ⟨(0), [(1,1),(3,-1),(19,1)], (7481), (48597), by decide +kernel⟩
theorem t7741 : Covered 7741 :=
  ⟨(0), [(1,1),(2,1),(4,-1)], (-7741), (48951), by decide +kernel⟩
theorem t8171 : Covered 8171 :=
  ⟨(-1), [(1,1),(2,1),(4,1)], (-8171), (11089236237472), by decide +kernel⟩
theorem t8429 : Covered 8429 :=
  ⟨(0), [(1,1),(2,1),(8,-1),(18,1)], (8429), (102280151225), by decide +kernel⟩
theorem t8513 : Covered 8513 :=
  ⟨(1), [(1,1),(2,1),(15,-1)], (8513), (243263830), by decide +kernel⟩
theorem t8599 : Covered 8599 :=
  ⟨(0), [(13,1),(16,1),(18,1)], (-8599), (510161642799685), by decide +kernel⟩
theorem t9029 : Covered 9029 :=
  ⟨(-1), [(14,-1),(15,-1),(18,1)], (-9029), (-243263818), by decide +kernel⟩
theorem t9203 : Covered 9203 :=
  ⟨(0), [(1,1),(2,1),(5,1),(12,1)], (-9203), (214497024112901977), by decide +kernel⟩
theorem t9461 : Covered 9461 :=
  ⟨(0), [(1,1),(2,1),(3,1),(19,1)], (-9461), (214497024112901983), by decide +kernel⟩
theorem t9547 : Covered 9547 :=
  ⟨(0), [(3,-1),(8,1),(9,-1)], (9547), (-48993), by decide +kernel⟩
theorem t9631 : Covered 9631 :=
  ⟨(1), [(1,1),(3,-1),(7,-1)], (9631), (-224), by decide +kernel⟩
theorem t9719 : Covered 9719 :=
  ⟨(0), [(1,-1),(9,-1),(21,-1)], (-9719), (-510161642799259), by decide +kernel⟩
theorem t9803 : Covered 9803 :=
  ⟨(0), [(1,1),(2,1),(14,-1)], (9803), (48543), by decide +kernel⟩
theorem t10061 : Covered 10061 :=
  ⟨(0), [(7,1),(12,1),(21,1)], (-10061), (510161642799719), by decide +kernel⟩
theorem t10321 : Covered 10321 :=
  ⟨(0), [(1,1),(9,-1),(10,-1)], (10321), (-49011), by decide +kernel⟩
theorem t10663 : Covered 10663 :=
  ⟨(0), [(1,1),(2,-1),(5,1),(7,1)], (-10663), (102280151669), by decide +kernel⟩
theorem t10837 : Covered 10837 :=
  ⟨(0), [(1,-1),(18,-1),(21,-1)], (-10837), (-510161642799233), by decide +kernel⟩
theorem t11093 : Covered 11093 :=
  ⟨(1), [(1,1),(5,-1),(13,-1)], (11093), (-258), by decide +kernel⟩
theorem t11351 : Covered 11351 :=
  ⟨(0), [(1,1),(4,1),(10,-1),(18,1)], (-11351), (102280151685), by decide +kernel⟩
theorem t11353 : Covered 11353 :=
  ⟨(-1), [(1,1),(5,1),(17,1)], (-11353), (11089236237546), by decide +kernel⟩
theorem t11437 : Covered 11437 :=
  ⟨(1), [(1,1),(2,1),(7,1),(11,-1)], (11437), (11089236237016), by decide +kernel⟩
theorem t11783 : Covered 11783 :=
  ⟨(0), [(1,1),(3,-1),(9,1)], (-11783), (49045), by decide +kernel⟩
theorem t11867 : Covered 11867 :=
  ⟨(-1), [(1,1),(2,1),(17,1)], (11867), (11089236237006), by decide +kernel⟩
theorem t11953 : Covered 11953 :=
  ⟨(0), [(1,1),(8,-1),(15,-1)], (-11953), (-48493), by decide +kernel⟩
theorem t12041 : Covered 12041 :=
  ⟨(1), [(1,1),(2,1),(16,-1)], (-12041), (243264308), by decide +kernel⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
theorem coverage (q : ℕ) (hq : q ≤ 12100) (hp : IsPrimePow q)
    (h : q % 43 = 1 ∨ q % 43 = 42) : Covered q := by
  have aux : ∀ n : Fin 282, ∀ j : Fin 2,
      let m := n.val * 43 + (if j.val = 0 then 1 else 42)
      m ≤ 12100 → IsPrimePow m → m ∈ [128, 173, 257, 343, 431, 601, 773, 859, 947, 1031, 1033, 1117, 1289, 1291, 1549, 1721, 1979, 2063, 2237, 2579, 2753, 2837, 3011, 3181, 3527, 3613, 3697, 4127, 4129, 4643, 4729, 4817, 4903, 4987, 5333, 5417, 5419, 5503, 5591, 5849, 6277, 6449, 6451, 6709, 6793, 6967, 7309, 7481, 7741, 8171, 8429, 8513, 8599, 9029, 9203, 9461, 9547, 9631, 9719, 9803, 10061, 10321, 10663, 10837, 11093, 11351, 11353, 11437, 11783, 11867, 11953, 12041] := by decide +kernel
  have he : q ∈ [128, 173, 257, 343, 431, 601, 773, 859, 947, 1031, 1033, 1117, 1289, 1291, 1549, 1721, 1979, 2063, 2237, 2579, 2753, 2837, 3011, 3181, 3527, 3613, 3697, 4127, 4129, 4643, 4729, 4817, 4903, 4987, 5333, 5417, 5419, 5503, 5591, 5849, 6277, 6449, 6451, 6709, 6793, 6967, 7309, 7481, 7741, 8171, 8429, 8513, 8599, 9029, 9203, 9461, 9547, 9631, 9719, 9803, 10061, 10321, 10663, 10837, 11093, 11351, 11353, 11437, 11783, 11867, 11953, 12041] := by
    rcases h with h|h
    · have hs := aux ⟨q/43,by omega⟩ 0
      simp only [Fin.val_zero,Fin.val_one,if_true,ite_false,one_ne_zero] at hs
      rw [show q/43*43+1=q by omega] at hs
      exact hs hq hp
    · have hs := aux ⟨q/43,by omega⟩ 1
      simp only [Fin.val_zero,Fin.val_one,if_true,ite_false,one_ne_zero] at hs
      rw [show q/43*43+42=q by omega] at hs
      exact hs hq hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact t128
  · exact t173
  · exact t257
  · exact t343
  · exact t431
  · exact t601
  · exact t773
  · exact t859
  · exact t947
  · exact t1031
  · exact t1033
  · exact t1117
  · exact t1289
  · exact t1291
  · exact t1549
  · exact t1721
  · exact t1979
  · exact t2063
  · exact t2237
  · exact t2579
  · exact t2753
  · exact t2837
  · exact t3011
  · exact t3181
  · exact t3527
  · exact t3613
  · exact t3697
  · exact t4127
  · exact t4129
  · exact t4643
  · exact t4729
  · exact t4817
  · exact t4903
  · exact t4987
  · exact t5333
  · exact t5417
  · exact t5419
  · exact t5503
  · exact t5591
  · exact t5849
  · exact t6277
  · exact t6449
  · exact t6451
  · exact t6709
  · exact t6793
  · exact t6967
  · exact t7309
  · exact t7481
  · exact t7741
  · exact t8171
  · exact t8429
  · exact t8513
  · exact t8599
  · exact t9029
  · exact t9203
  · exact t9461
  · exact t9547
  · exact t9631
  · exact t9719
  · exact t9803
  · exact t10061
  · exact t10321
  · exact t10663
  · exact t10837
  · exact t11093
  · exact t11351
  · exact t11353
  · exact t11437
  · exact t11783
  · exact t11867
  · exact t11953
  · exact t12041

end F543Real.Cert
