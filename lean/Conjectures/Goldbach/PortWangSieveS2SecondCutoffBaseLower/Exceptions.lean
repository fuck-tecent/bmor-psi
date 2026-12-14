import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Products
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Tetrahedra
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Profiles
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Correction

section

/-! Finite cases for the three capacity constraints. Each successful
placement is witnessed by a permutation of the original list. -/

noncomputable section
namespace WangS2.Regions
open WangS1.Split WangS3.Geometry

variable {α : Type*} {v : α → ℝ} {ν : ℝ}

structure Tri (v : α → ℝ) (a b c : α) (ν : ℝ) : Prop where
  hn : 333/1000 ≤ ν
  hv : ν ≤ 1/2
  ha : v a ≤ 31/200
  hx : 0 ≤ v c
  hi : 116577/200000 ≤ v a + v b + 5*v c/2
  ho0 : v b ≤ v a
  ho1 : v c ≤ v b
  hc1 : v a + 3*v b ≤ 58241/100000
  block : ¬ Packed v [a,b,c] 0 ν
  three : ¬ (99967/200000 ≤ v a + v b + 3*v c/2)

variable {a b c : α}

set_option maxHeartbeats 1000000 in
theorem Tri.impossible (r : Tri v a b c ν) : False := by
  by_cases h1 : ν + v c/2 ≤ 49997/100000
  · refine excluded r.block [a,b] [] [c] []
      (List.Perm.refl _) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hn, r.ha, r.hc1]
    · linarith only [r.ho0, r.ho1, r.hc1]
    · linarith only [h1]
  have h1 : 49997/100000 < ν + v c/2 := lt_of_not_ge h1
  by_cases h3 : v a + v b + v c + 27/200000 ≤ ν
  · refine excluded r.block [a,b,c] [] [] []
      (List.Perm.refl _) ?_ ?_ (Or.inr ⟨rfl,rfl⟩)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h3]
    · linarith only []
  have h3 : ν < v a + v b + v c + 27/200000 := lt_of_not_ge h3
  apply r.three
  · linarith only [h1, h3]

end WangS2.Regions

end
end

section

/-! Finite cases for the three capacity constraints. Each successful
placement is witnessed by a permutation of the original list. -/

noncomputable section
namespace WangS2.Regions
open WangS1.Split WangS3.Geometry

variable {α : Type*} {v : α → ℝ} {ν : ℝ}

structure Pent (v : α → ℝ) (a b c d e : α) (ν : ℝ) : Prop where
  hn : 333/1000 ≤ ν
  hv : ν ≤ 1/2
  ha : v a ≤ 31/200
  hx : 0 ≤ v e
  hi : 116577/200000 ≤ v a + v b + v c + v d + 5*v e/2
  ho0 : v b ≤ v a
  ho1 : v c ≤ v b
  ho2 : v d ≤ v c
  ho3 : v e ≤ v d
  hc1 : v a + 3*v b ≤ 58241/100000
  hc3 : v a + v b + v c + 3*v d ≤ 58241/100000
  block : ¬ Packed v [a,b,c,d,e] 0 ν
  three : ¬ (99967/200000 ≤ v a + v b + 3*v c/2)
  wide : ¬ (1661/20000 ≤ v e ∧ 99967/200000 ≤ v a + v b + v c + v d + 3*v e/2)
  mid : ¬ (1661/20000 ≤ v c ∧ 99967/200000 ≤ v a + v b + v c + 2*v e ∧ 99967/200000 ≤ v a + v b + 3*v c/2 + v e ∧ 1661/20000 ≤ v d/2 + v e)
  small : ¬ (99967/200000 ≤ v a + v b + 3*v d/2 + 3*v e/2)
  tiny : ¬ (99967/200000 ≤ v a + v b + v c/2 + v d/2 + 2*v e)
  fo : ¬ (99967/200000 ≤ v a + v b + 2*v c ∧ 99967/200000 ≤ v b + 2*v c + v d + v e ∧ 99967/200000 ≤ v a + v b + 3*v c/2 + v e ∧ 99967/200000 ≤ v b + 3*v c/2 + v d + 2*v e)
  fe : ¬ (1661/20000 ≤ v d + v e ∧ 99967/200000 ≤ v a + v b + v c + 3*v e/2)
  sp : ¬ (99967/200000 ≤ v b + 2*v c + 3*v e/2 ∧ 99967/200000 ≤ v b + 3*v c/2 + v d + 2*v e)

variable {a b c d e : α}

set_option maxHeartbeats 1000000 in
theorem Pent.case1 (r : Pent v a b c d e ν)
    (h1 : 49997/100000 < ν + v b/2 + v c)
    (h6 : 49997/100000 < ν + v a/2 + v e)
    (h15 : ν < v b + v c + v d + v e + 27/200000)
    (h19 : ν < v a + v b + v c + 27/200000) : False := by
  by_cases h21 : v a + v b + v e + 27/200000 ≤ ν
  · by_cases h22 : ν + v c ≤ 49997/100000
    · refine excluded r.block [a,b,e] [c] [] [d]
        (List.Perm.cons a (List.Perm.cons b (List.perm_middle (a:=e) (l₁:=[c,d]) (l₂:=[])))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h21]
      · linarith only [r.ho1, r.ho3, r.hc3, h1, h6, h19]
      · linarith only [h22]
    have h22 : 49997/100000 < ν + v c := lt_of_not_ge h22
    by_cases h24 : 99967/200000 ≤ v a + v b + 3*v c/2 + v e
    · by_cases h25 : 99967/200000 ≤ v b + 3*v c/2 + v d + 2*v e
      · apply r.fo
        refine ⟨?_ ,?_ ,?_ ,?_ ⟩
        · linarith only [h19, h22]
        · linarith only [h15, h22]
        · linarith only [h24]
        · linarith only [h25]
      have h25 : v b + 3*v c/2 + v d + 2*v e < 99967/200000 := lt_of_not_ge h25
      refine excluded r.block [a,b,d] [e] [c] []
        (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[])))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.ha, r.ho3, r.hc1, r.hc3, h6, h22]
      · linarith only [r.ho0, r.ho1, r.hc1]
      · linarith only [h15, h25]
    have h24 : v a + v b + 3*v c/2 + v e < 99967/200000 := lt_of_not_ge h24
    refine excluded r.block [a,b,d] [e] [c] []
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[])))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho0, r.hc3, h6, h15, h22, h24]
    · linarith only [r.ho0, r.ho1, r.hc3, h6, h15, h24]
    · linarith only [h19, h24]
  have h21 : ν < v a + v b + v e + 27/200000 := lt_of_not_ge h21
  apply r.tiny
  · linarith only [h6, h15, h21]

set_option maxHeartbeats 1000000 in
theorem Pent.case2 (r : Pent v a b c d e ν)
    (h1 : 49997/100000 < ν + v b/2 + v c)
    (h6 : 49997/100000 < ν + v a/2 + v e)
    (h15 : ν < v b + v c + v d + v e + 27/200000)
    (h17 : v e < 1661/20000) : False := by
  by_cases h19 : v a + v b + v c + 27/200000 ≤ ν
  · refine excluded r.block [a,b,c] [d] [] [e]
      (List.Perm.refl _) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h19]
    · linarith only [h17]
    · linarith only [r.ho0, r.ho1, r.hc3, h15, h17]
  have h19 : ν < v a + v b + v c + 27/200000 := lt_of_not_ge h19
  exact r.case1 h1 h6 h15 h19

set_option maxHeartbeats 1000000 in
theorem Pent.case3 (r : Pent v a b c d e ν)
    (h1 : 49997/100000 < ν + v b/2 + v c)
    (h6 : 49997/100000 < ν + v a/2 + v e)
    (h8 : ν < v a + v b + v c + v d + 27/200000)
    (h15 : ν < v b + v c + v d + v e + 27/200000) : False := by
  by_cases h17 : 1661/20000 ≤ v e
  · apply r.wide
    refine ⟨?_ ,?_ ⟩
    · linarith only [h17]
    · linarith only [h6, h8, h15]
  have h17 : v e < 1661/20000 := lt_of_not_ge h17
  exact r.case2 h1 h6 h15 h17

set_option maxHeartbeats 1000000 in
theorem Pent.case4 (r : Pent v a b c d e ν)
    (h1 : 49997/100000 < ν + v b/2 + v c)
    (h6 : 49997/100000 < ν + v a/2 + v e)
    (h8 : ν < v a + v b + v c + v d + 27/200000)
    (h14 : ν + v a/2 ≤ 49997/100000) : False := by
  by_cases h15 : v b + v c + v d + v e + 27/200000 ≤ ν
  · refine excluded r.block [b,c,d,e] [] [a] []
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h15]
    · linarith only [r.ha]
    · linarith only [h14]
  have h15 : ν < v b + v c + v d + v e + 27/200000 := lt_of_not_ge h15
  exact r.case3 h1 h6 h8 h15

set_option maxHeartbeats 1000000 in
theorem Pent.case5 (r : Pent v a b c d e ν)
    (h8 : ν < v a + v b + v c + v d + 27/200000)
    (h14 : 49997/100000 < ν + v a/2)
    (h33 : 49997/100000 < ν + v e)
    (h35 : 1661/20000 ≤ v c)
    (h36 : 99967/200000 ≤ v a + v b + v c + 2*v e) : False := by
  by_cases h37 : ν + v d/2 ≤ 49997/100000
  · by_cases h38 : v d/2 + v e ≤ 1661/20000
    · refine excluded r.block [a,b,c] [] [d] [e]
        (List.Perm.refl _) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.ha, r.ho1, r.ho3, r.hc1, r.hc3, h33]
      · linarith only [h38]
      · linarith only [h37]
    have h38 : 1661/20000 < v d/2 + v e := lt_of_not_ge h38
    by_cases h40 : 99967/200000 ≤ v a + v b + 3*v c/2 + v e
    · apply r.mid
      refine ⟨?_ ,?_ ,?_ ,?_ ⟩
      · linarith only [r.ha, r.ho3, r.hc1, r.hc3, h40]
      · linarith only [h36]
      · linarith only [h40]
      · linarith only [h38]
    have h40 : v a + v b + 3*v c/2 + v e < 99967/200000 := lt_of_not_ge h40
    by_cases h42 : ν + v c/2 ≤ 49997/100000
    · refine excluded r.block [a,b,d,e] [] [c] []
        (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[])))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.ho3, r.hc3, h33, h35]
      · linarith only [r.ho0, r.ho1, h33, h40, h42]
      · linarith only [h42]
    have h42 : 49997/100000 < ν + v c/2 := lt_of_not_ge h42
    refine excluded r.block [a,b,c,e] [] [d] []
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[]))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h40, h42]
    · linarith only [r.ho1, r.hc3, h8, h14, h42]
    · linarith only [r.ha, r.hc1, r.hc3, h8, h38, h40]
  have h37 : 49997/100000 < ν + v d/2 := lt_of_not_ge h37
  by_cases h45 : 99967/200000 ≤ v a + v b + 3*v c/2
  · apply r.three
    · linarith only [h45]
  have h45 : v a + v b + 3*v c/2 < 99967/200000 := lt_of_not_ge h45
  by_cases h47 : 99967/200000 ≤ v a + v b + v c + 3*v e/2
  · apply r.fe
    refine ⟨?_ ,?_ ⟩
    · linarith only [r.ha, r.ho3, r.hc1, h45, h47]
    · linarith only [h47]
  have h47 : v a + v b + v c + 3*v e/2 < 99967/200000 := lt_of_not_ge h47
  by_cases h49 : v a + v b + v c + v e + 27/200000 ≤ ν
  · refine excluded r.block [a,b,c,e] [] [] [d]
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[]))))) ?_ ?_ (Or.inr ⟨rfl,rfl⟩)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h49]
    · linarith only [r.hc3, h8, h37]
  have h49 : ν < v a + v b + v c + v e + 27/200000 := lt_of_not_ge h49
  refine excluded r.block [a,b,c] [] [e] [d]
    (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[]))))) ?_ ?_ (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ha, r.hc1, r.hc3, h37, h45]
  · linarith only [r.ho3, r.hc3, h8, h37]
  · linarith only [h47, h49]

set_option maxHeartbeats 1000000 in
theorem Pent.case6 (r : Pent v a b c d e ν)
    (h8 : ν < v a + v b + v c + v d + 27/200000)
    (h14 : 49997/100000 < ν + v a/2)
    (h30 : 49997/100000 < ν + v b/2)
    (h33 : 49997/100000 < ν + v e)
    (h35 : 1661/20000 ≤ v c) : False := by
  by_cases h36 : 99967/200000 ≤ v a + v b + v c + 2*v e
  · exact r.case5 h8 h14 h33 h35 h36
  have h36 : v a + v b + v c + 2*v e < 99967/200000 := lt_of_not_ge h36
  refine excluded r.block [a,b,c,e] [] [d] []
    (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[]))))) ?_ ?_ (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [h33, h36]
  · linarith only [r.hc3, h8, h14, h30, h35]
  · linarith only [r.hi, r.hc3, h8, h36]

set_option maxHeartbeats 1000000 in
theorem Pent.case7 (r : Pent v a b c d e ν)
    (h8 : ν < v a + v b + v c + v d + 27/200000)
    (h14 : 49997/100000 < ν + v a/2)
    (h30 : 49997/100000 < ν + v b/2)
    (h33 : 49997/100000 < ν + v e) : False := by
  by_cases h35 : 1661/20000 ≤ v c
  · exact r.case6 h8 h14 h30 h33 h35
  have h35 : v c < 1661/20000 := lt_of_not_ge h35
  by_cases h53 : v a + v b + v d + v e + 27/200000 ≤ ν
  · refine excluded r.block [a,b,d,e] [] [c] []
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[])))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h53]
    · linarith only [h35]
    · linarith only [r.ha, r.hc1, r.hc3, h8, h35]
  have h53 : ν < v a + v b + v d + v e + 27/200000 := lt_of_not_ge h53
  apply r.small
  · linarith only [r.ho3, h33, h53]

set_option maxHeartbeats 1000000 in
theorem Pent.case8 (r : Pent v a b c d e ν)
    (h8 : ν < v a + v b + v c + v d + 27/200000)
    (h14 : 49997/100000 < ν + v a/2)
    (h30 : 49997/100000 < ν + v b/2)
    (h32 : v a + v b + v c + 27/200000 ≤ ν) : False := by
  by_cases h33 : ν + v e ≤ 49997/100000
  · refine excluded r.block [a,b,c] [e] [] [d]
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[]))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h32]
    · linarith only [r.ho0, r.ho2, r.hc3, h8, h30]
    · linarith only [h33]
  have h33 : 49997/100000 < ν + v e := lt_of_not_ge h33
  exact r.case7 h8 h14 h30 h33

set_option maxHeartbeats 1000000 in
theorem Pent.case9 (r : Pent v a b c d e ν)
    (h8 : ν < v a + v b + v c + v d + 27/200000)
    (h14 : 49997/100000 < ν + v a/2)
    (h30 : 49997/100000 < ν + v b/2) : False := by
  by_cases h32 : v a + v b + v c + 27/200000 ≤ ν
  · exact r.case8 h8 h14 h30 h32
  have h32 : ν < v a + v b + v c + 27/200000 := lt_of_not_ge h32
  by_cases h56 : 99967/200000 ≤ v a + v b + 3*v c/2
  · apply r.three
    · linarith only [h56]
  have h56 : v a + v b + 3*v c/2 < 99967/200000 := lt_of_not_ge h56
  refine excluded r.block [a,b,d,e] [] [c] []
    (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[])))))) ?_ ?_ (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ha, r.ho3, r.hc1, r.hc3, h30, h32]
  · linarith only [r.ho0, r.ho1, h56]
  · linarith only [h32, h56]

set_option maxHeartbeats 1000000 in
theorem Pent.case10 (r : Pent v a b c d e ν)
    (h8 : ν < v a + v b + v c + v d + 27/200000)
    (h14 : 49997/100000 < ν + v a/2) : False := by
  by_cases h30 : ν + v b/2 ≤ 49997/100000
  · refine excluded r.block [a,c,d,e] [] [b] []
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[e])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[b]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ha, r.ho1, r.ho3, r.hc3, h8, h14]
    · linarith only [r.ho0, r.hc1]
    · linarith only [h30]
  have h30 : 49997/100000 < ν + v b/2 := lt_of_not_ge h30
  exact r.case9 h8 h14 h30

set_option maxHeartbeats 1000000 in
theorem Pent.case11 (r : Pent v a b c d e ν)
    (h1 : 49997/100000 < ν + v b/2 + v c)
    (h6 : 49997/100000 < ν + v a/2 + v e)
    (h8 : ν < v a + v b + v c + v d + 27/200000) : False := by
  by_cases h14 : ν + v a/2 ≤ 49997/100000
  · exact r.case4 h1 h6 h8 h14
  have h14 : 49997/100000 < ν + v a/2 := lt_of_not_ge h14
  exact r.case10 h8 h14

set_option maxHeartbeats 1000000 in
theorem Pent.case12 (r : Pent v a b c d e ν)
    (h1 : 49997/100000 < ν + v b/2 + v c)
    (h3 : ν < v a + v b + v c + v d + v e + 27/200000)
    (h6 : 49997/100000 < ν + v a/2 + v e) : False := by
  by_cases h8 : v a + v b + v c + v d + 27/200000 ≤ ν
  · by_cases h9 : v e ≤ 1661/20000
    · refine excluded r.block [a,b,c,d] [] [] [e]
        (List.Perm.refl _) ?_ ?_ (Or.inr ⟨rfl,rfl⟩)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h8]
      · linarith only [h9]
    have h9 : 1661/20000 < v e := lt_of_not_ge h9
    by_cases h11 : 99967/200000 ≤ v a + v b + v c + v d + 3*v e/2
    · apply r.wide
      refine ⟨?_ ,?_ ⟩
      · linarith only [h9]
      · linarith only [h11]
    have h11 : v a + v b + v c + v d + 3*v e/2 < 99967/200000 := lt_of_not_ge h11
    refine excluded r.block [a,b,c,d] [] [e] []
      (List.Perm.refl _) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h8]
    · linarith only [r.ho0, r.ho1, r.ho2, r.ho3, h11]
    · linarith only [h3, h11]
  have h8 : ν < v a + v b + v c + v d + 27/200000 := lt_of_not_ge h8
  exact r.case11 h1 h6 h8

set_option maxHeartbeats 1000000 in
theorem Pent.case13 (r : Pent v a b c d e ν)
    (h1 : 49997/100000 < ν + v b/2 + v c)
    (h3 : ν < v a + v b + v c + v d + v e + 27/200000)
    (h5 : v b + v c + v d + 27/200000 ≤ ν) : False := by
  by_cases h6 : ν + v a/2 + v e ≤ 49997/100000
  · refine excluded r.block [b,c,d] [e] [a] []
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h5]
    · linarith only [r.ha]
    · linarith only [h6]
  have h6 : 49997/100000 < ν + v a/2 + v e := lt_of_not_ge h6
  exact r.case12 h1 h3 h6

set_option maxHeartbeats 1000000 in
theorem Pent.case14 (r : Pent v a b c d e ν)
    (h1 : 49997/100000 < ν + v b/2 + v c)
    (h3 : ν < v a + v b + v c + v d + v e + 27/200000) : False := by
  by_cases h5 : v b + v c + v d + 27/200000 ≤ ν
  · exact r.case13 h1 h3 h5
  have h5 : ν < v b + v c + v d + 27/200000 := lt_of_not_ge h5
  by_cases h59 : 99967/200000 ≤ v a + v b + 3*v c/2
  · apply r.three
    · linarith only [h59]
  have h59 : v a + v b + 3*v c/2 < 99967/200000 := lt_of_not_ge h59
  by_cases h61 : 99967/200000 ≤ v b + 3*v c/2 + v d + 2*v e
  · apply r.fo
    refine ⟨?_ ,?_ ,?_ ,?_ ⟩
    · linarith only [r.hn, r.ho0, r.ho1, r.hc3, h5]
    · linarith only [r.hn, r.ho0, r.hc1, r.hc3, h5, h61]
    · linarith only [r.hn, r.ho0, r.ho1, r.hc3, h5, h61]
    · linarith only [h61]
  have h61 : v b + 3*v c/2 + v d + 2*v e < 99967/200000 := lt_of_not_ge h61
  by_cases h63 : v b + v c + v e + 27/200000 ≤ ν
  · refine excluded r.block [b,c,e] [d] [a] []
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[])).trans (List.Perm.cons e (List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h63]
    · linarith only [r.hn, r.hc1, r.hc3, h5, h59]
    · linarith only [r.ho0, r.ho1, r.hc3, h5, h59]
  have h63 : ν < v b + v c + v e + 27/200000 := lt_of_not_ge h63
  refine excluded r.block [a,b] [c] [e] [d]
    (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[]))))) ?_ ?_ (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hn, r.hc1, h5, h59, h61, h63]
  · linarith only [r.hn, r.ho0, r.hc1, h61, h63]
  · linarith only [r.ho0, r.ho1, r.ho3, h59, h61, h63]

set_option maxHeartbeats 1000000 in
theorem Pent.case15 (r : Pent v a b c d e ν)
    (h1 : 49997/100000 < ν + v b/2 + v c) : False := by
  by_cases h3 : v a + v b + v c + v d + v e + 27/200000 ≤ ν
  · refine excluded r.block [a,b,c,d,e] [] [] []
      (List.Perm.refl _) ?_ ?_ (Or.inr ⟨rfl,rfl⟩)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h3]
    · linarith only []
  have h3 : ν < v a + v b + v c + v d + v e + 27/200000 := lt_of_not_ge h3
  exact r.case14 h1 h3

set_option maxHeartbeats 1000000 in
theorem Pent.impossible (r : Pent v a b c d e ν) : False := by
  by_cases h1 : ν + v b/2 + v c ≤ 49997/100000
  · refine excluded r.block [a,d,e] [c] [b] []
      (List.Perm.cons a ((List.perm_middle (a:=d) (l₁:=[b,c]) (l₂:=[e])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[b,c]) (l₂:=[])).trans (List.Perm.cons e (List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hn, r.ha, r.ho1, r.ho2, r.ho3, r.hc3]
    · linarith only [r.ho0, r.hc1]
    · linarith only [h1]
  have h1 : 49997/100000 < ν + v b/2 + v c := lt_of_not_ge h1
  exact r.case15 h1

end WangS2.Regions

end
end

section

noncomputable section
namespace WangS2.Regions
open WangS2.Repair WangS7.Poly WangS7.Poly.Cert
open scoped ENNReal

namespace CtriRow

open WangS7.Poly.Cert.Ctri

structure Area (v : Vec 3) : Prop where
  ha : v 0 ≤ 31/200
  hx : 0 ≤ v 2
  hi : 116577/200000 ≤ v 0 + v 1 + 5*v 2/2
  ho0 : v 1 ≤ v 0
  ho1 : v 2 ≤ v 1
  hc1 : v 0 + 3*v 1 ≤ 58241/100000
  hreg0 : 99967/200000 ≤ v 0 + v 1 + 3*v 2/2

def scale : Scale :=
  ⟨21997/50000,20009/1000000,6003/100000,by norm_num,by norm_num,by norm_num [z],by norm_num,by norm_num [WangS7.limit]⟩

def cap : ℝ := 5064437270/100000000000000

theorem top (v : Vec 3) (h : Area v) : (∑ i, v i) ≤ scale.t := by
  norm_num [scale,Fin.sum_univ_succ]
  linarith only [h.ha, h.ho1, h.hc1]

theorem bottom (v : Vec 3) (h : Area v) : 42843/100000 ≤ (∑ i, v i) := by
  norm_num [Fin.sum_univ_succ]
  linarith only [h.ho0, h.ho1, h.hreg0]

theorem lower (v : Vec 3) (h : Area v) (j : Fin 3) : 51331/1000000 ≤ v j := by
  fin_cases j
  · change _ ≤ v 0
    linarith only [h.ho0, h.ho1, h.hreg0]
  · change _ ≤ v 1
    linarith only [h.ha, h.ho1, h.hreg0]
  · change _ ≤ v 2
    linarith only [h.ha, h.hc1, h.hreg0]

set_option maxHeartbeats 2500000 in
theorem inside : Inside Area {x | ∀ p ∈ grid.box 3, 0 ≤ p.atPoint x} := by
  intro v h x he hm p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hr : i < 5 := List.mem_range.mp hi
  interval_cases i
  · change 0 ≤ ((488250000 : ℤ) : ℝ)/(3150000000:ℕ) + ∑ j : Fin 3, ((zget [-1, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ha, (he 0).2]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(3150000000:ℕ) + ∑ j : Fin 3, ((zget [1, -1, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho0, hm (show (0 : Fin 3) ≤ 1 by decide)]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(3150000000:ℕ) + ∑ j : Fin 3, ((zget [0, 1, -1] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho1, hm (show (1 : Fin 3) ≤ 2 by decide)]
  · change 0 ≤ ((1834591500 : ℤ) : ℝ)/(3150000000:ℕ) + ∑ j : Fin 3, ((zget [-1, -3, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hc1, (he 0).2, (he 1).2]
  · change 0 ≤ ((-3148958295 : ℤ) : ℝ)/(3150000000:ℕ) + ∑ j : Fin 3, ((zget [2, 2, 3] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hreg0, (he 0).1, (he 1).1, (he 2).1]

theorem fit : Fit (row Area) scale cap := by
  refine fit_of_plain (κ := 1/10000000) (by norm_num) ?_ ?_ top inside (by norm_num [cap]) estimate
  · intro v h i
    linarith only [lower v h i]
  · intro v h i
    norm_num [scale]
    linarith only [lower v h i]

theorem low : Low scale := by norm_num [Low,scale]

end CtriRow

namespace CwideRow

open WangS7.Poly.Cert.Cwide

structure Area (v : Vec 5) : Prop where
  ha : v 0 ≤ 31/200
  hx : 0 ≤ v 4
  hi : 116577/200000 ≤ v 0 + v 1 + v 2 + v 3 + 5*v 4/2
  ho0 : v 1 ≤ v 0
  ho1 : v 2 ≤ v 1
  ho2 : v 3 ≤ v 2
  ho3 : v 4 ≤ v 3
  hc1 : v 0 + 3*v 1 ≤ 58241/100000
  hc3 : v 0 + v 1 + v 2 + 3*v 3 ≤ 58241/100000
  hreg0 : 1661/20000 ≤ v 4
  hreg1 : 99967/200000 ≤ v 0 + v 1 + v 2 + v 3 + 3*v 4/2
  hint0 : v 0 + v 1 + 3*v 2/2 ≤ 99967/200000

def scale : Scale :=
  ⟨3121/6250,40997/3000000,41/1000,by norm_num,by norm_num,by norm_num [z],by norm_num,by norm_num [WangS7.limit]⟩

def cap : ℝ := 2014184797/100000000000000

theorem top (v : Vec 5) (h : Area v) : (∑ i, v i) ≤ scale.t := by
  norm_num [scale,Fin.sum_univ_succ]
  linarith only [h.ho3, h.hc3, h.hreg0]

theorem bottom (v : Vec 5) (h : Area v) : 45439/100000 ≤ (∑ i, v i) := by
  norm_num [Fin.sum_univ_succ]
  linarith only [h.ho0, h.ho1, h.ho2, h.ho3, h.hreg1]

theorem lower (v : Vec 5) (h : Area v) (j : Fin 5) : 42701/1000000 ≤ v j := by
  fin_cases j
  · change _ ≤ v 0
    linarith only [h.ho0, h.ho1, h.ho2, h.ho3, h.hreg1]
  · change _ ≤ v 1
    linarith only [h.ho1, h.ho2, h.ho3, h.hreg0]
  · change _ ≤ v 2
    linarith only [h.ho2, h.ho3, h.hreg0]
  · change _ ≤ v 3
    linarith only [h.ho3, h.hreg0]
  · change _ ≤ v 4
    linarith only [h.hreg0]

set_option maxHeartbeats 2500000 in
theorem inside : Inside Area {x | ∀ p ∈ grid.box 5, 0 ≤ p.atPoint x} := by
  intro v h x he hm p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hr : i < 8 := List.mem_range.mp hi
  interval_cases i
  · change 0 ≤ ((102300000 : ℤ) : ℝ)/(660000000:ℕ) + ∑ j : Fin 5, ((zget [-1, 0, 0, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ha, (he 0).2]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(660000000:ℕ) + ∑ j : Fin 5, ((zget [1, -1, 0, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho0, hm (show (0 : Fin 5) ≤ 1 by decide)]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(660000000:ℕ) + ∑ j : Fin 5, ((zget [0, 1, -1, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho1, hm (show (1 : Fin 5) ≤ 2 by decide)]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(660000000:ℕ) + ∑ j : Fin 5, ((zget [0, 0, 1, -1, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho2, hm (show (2 : Fin 5) ≤ 3 by decide)]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(660000000:ℕ) + ∑ j : Fin 5, ((zget [0, 0, 0, 1, -1] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho3, hm (show (3 : Fin 5) ≤ 4 by decide)]
  · change 0 ≤ ((384390600 : ℤ) : ℝ)/(660000000:ℕ) + ∑ j : Fin 5, ((zget [-1, -1, -1, -3, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hc3, (he 0).2, (he 1).2, (he 2).2, (he 3).2]
  · change 0 ≤ ((-54812934 : ℤ) : ℝ)/(660000000:ℕ) + ∑ j : Fin 5, ((zget [0, 0, 0, 0, 1] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hreg0, (he 4).1]
  · change 0 ≤ ((-659781474 : ℤ) : ℝ)/(660000000:ℕ) + ∑ j : Fin 5, ((zget [2, 2, 2, 2, 3] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hreg1, (he 0).1, (he 1).1, (he 2).1, (he 3).1, (he 4).1]

theorem fit : Fit (row Area) scale cap := by
  refine fit_of_plain (κ := 1/10000000) (by norm_num) ?_ ?_ top inside (by norm_num [cap]) estimate
  · intro v h i
    linarith only [lower v h i]
  · intro v h i
    norm_num [scale]
    linarith only [lower v h i]

theorem explicit (v : Vec 5) (h : Area v) : Explicit v scale.b := by
  constructor
  · have htop := top v h
    norm_num [scale] at htop ⊢
    linarith only [htop]
  intro ν hn hv
  by_contra hb
  let w : Fin 6 → ℝ := Fin.snoc (α := fun _ => ℝ) v scale.b
  have hl : List.finRange 6 = [0,1,2,3,4,5] := by decide
  rw [hl] at hb
  apply Fwide.impossible (v := w) (a := 0) (b := 1) (c := 2) (d := 3) (e := 4) (f := 5) (ν := ν)
  refine ⟨hn,hv,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_,hb⟩
  all_goals try rw [show w 0 = v 0 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (0 : Fin 5)]
  all_goals try rw [show w 1 = v 1 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (1 : Fin 5)]
  all_goals try rw [show w 2 = v 2 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (2 : Fin 5)]
  all_goals try rw [show w 3 = v 3 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (3 : Fin 5)]
  all_goals try rw [show w 4 = v 4 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (4 : Fin 5)]
  · exact h.ha
  · exact h.hx
  · exact h.hi
  · exact h.ho0
  · exact h.ho1
  · exact h.ho2
  · exact h.ho3
  · exact h.hc1
  · exact h.hc3
  · exact h.hreg0
  · exact h.hreg1
  · exact h.hint0
  · change w (Fin.last 5) = scale.b
    unfold w
    rw [Fin.snoc_last]

end CwideRow

namespace CmidRow

open WangS7.Poly.Cert.Cmid

structure Area (v : Vec 5) : Prop where
  ha : v 0 ≤ 31/200
  hx : 0 ≤ v 4
  hi : 116577/200000 ≤ v 0 + v 1 + v 2 + v 3 + 5*v 4/2
  ho0 : v 1 ≤ v 0
  ho1 : v 2 ≤ v 1
  ho2 : v 3 ≤ v 2
  ho3 : v 4 ≤ v 3
  hc1 : v 0 + 3*v 1 ≤ 58241/100000
  hc3 : v 0 + v 1 + v 2 + 3*v 3 ≤ 58241/100000
  hreg0 : 1661/20000 ≤ v 2
  hreg1 : 99967/200000 ≤ v 0 + v 1 + v 2 + 2*v 4
  hreg2 : 99967/200000 ≤ v 0 + v 1 + 3*v 2/2 + v 4
  hreg3 : 1661/20000 ≤ v 3/2 + v 4
  hint0 : v 0 + v 1 + 3*v 2/2 ≤ 99967/200000
  hint1 : v 4 ≤ 33/500

def scale : Scale :=
  ⟨533/1000,8999/1000000,27/1000,by norm_num,by norm_num,by norm_num [z],by norm_num,by norm_num [WangS7.limit]⟩

def cap : ℝ := 3115997468/100000000000000

theorem top (v : Vec 5) (h : Area v) : (∑ i, v i) ≤ scale.t := by
  norm_num [scale,Fin.sum_univ_succ]
  linarith only [h.ho3, h.hc3, h.hreg3]

theorem bottom (v : Vec 5) (h : Area v) : 99967/200000 ≤ (∑ i, v i) := by
  norm_num [Fin.sum_univ_succ]
  linarith only [h.ho3, h.hreg1]

theorem lower (v : Vec 5) (h : Area v) (j : Fin 5) : 27601/1000000 ≤ v j := by
  fin_cases j
  · change _ ≤ v 0
    linarith only [h.ho0, h.ho1, h.hreg2, h.hint1]
  · change _ ≤ v 1
    linarith only [h.ha, h.ho1, h.hreg2, h.hint1]
  · change _ ≤ v 2
    linarith only [h.ha, h.ho3, h.hc1, h.hc3, h.hreg2]
  · change _ ≤ v 3
    linarith only [h.ho3, h.hreg3]
  · change _ ≤ v 4
    linarith only [h.hc3, h.hreg1, h.hreg3]

set_option maxHeartbeats 2500000 in
theorem inside : Inside Area {x | ∀ p ∈ grid.box 5, 0 ≤ p.atPoint x} := by
  intro v h x he hm p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hr : i < 10 := List.mem_range.mp hi
  interval_cases i
  · change 0 ≤ ((5859000000 : ℤ) : ℝ)/(37800000000:ℕ) + ∑ j : Fin 5, ((zget [-1, 0, 0, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ha, (he 0).2]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(37800000000:ℕ) + ∑ j : Fin 5, ((zget [1, -1, 0, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho0, hm (show (0 : Fin 5) ≤ 1 by decide)]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(37800000000:ℕ) + ∑ j : Fin 5, ((zget [0, 1, -1, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho1, hm (show (1 : Fin 5) ≤ 2 by decide)]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(37800000000:ℕ) + ∑ j : Fin 5, ((zget [0, 0, 0, 1, -1] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho3, hm (show (3 : Fin 5) ≤ 4 by decide)]
  · change 0 ≤ ((22015098000 : ℤ) : ℝ)/(37800000000:ℕ) + ∑ j : Fin 5, ((zget [-1, -3, 0, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hc1, (he 0).2, (he 1).2]
  · change 0 ≤ ((22015098000 : ℤ) : ℝ)/(37800000000:ℕ) + ∑ j : Fin 5, ((zget [-1, -1, -1, -3, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hc3, (he 0).2, (he 1).2, (he 2).2, (he 3).2]
  · change 0 ≤ ((-18893744100 : ℤ) : ℝ)/(37800000000:ℕ) + ∑ j : Fin 5, ((zget [1, 1, 1, 0, 2] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hreg1, (he 0).1, (he 1).1, (he 2).1, (he 4).1]
  · change 0 ≤ ((-37787491980 : ℤ) : ℝ)/(37800000000:ℕ) + ∑ j : Fin 5, ((zget [2, 2, 3, 0, 2] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hreg2, (he 0).1, (he 1).1, (he 2).1, (he 4).1]
  · change 0 ≤ ((-6278568660 : ℤ) : ℝ)/(37800000000:ℕ) + ∑ j : Fin 5, ((zget [0, 0, 0, 1, 2] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hreg3, (he 3).1, (he 4).1]
  · change 0 ≤ ((2494800000 : ℤ) : ℝ)/(37800000000:ℕ) + ∑ j : Fin 5, ((zget [0, 0, 0, 0, -1] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hint1, (he 4).2]

theorem fit : Fit (row Area) scale cap := by
  refine fit_of_plain (κ := 1/10000000) (by norm_num) ?_ ?_ top inside (by norm_num [cap]) estimate
  · intro v h i
    linarith only [lower v h i]
  · intro v h i
    norm_num [scale]
    linarith only [lower v h i]

theorem explicit (v : Vec 5) (h : Area v) : Explicit v scale.b := by
  constructor
  · have htop := top v h
    norm_num [scale] at htop ⊢
    linarith only [htop]
  intro ν hn hv
  by_contra hb
  let w : Fin 6 → ℝ := Fin.snoc (α := fun _ => ℝ) v scale.b
  have hl : List.finRange 6 = [0,1,2,3,4,5] := by decide
  rw [hl] at hb
  apply Fmid.impossible (v := w) (a := 0) (b := 1) (c := 2) (d := 3) (e := 4) (f := 5) (ν := ν)
  refine ⟨hn,hv,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_,hb⟩
  all_goals try rw [show w 0 = v 0 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (0 : Fin 5)]
  all_goals try rw [show w 1 = v 1 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (1 : Fin 5)]
  all_goals try rw [show w 2 = v 2 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (2 : Fin 5)]
  all_goals try rw [show w 3 = v 3 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (3 : Fin 5)]
  all_goals try rw [show w 4 = v 4 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (4 : Fin 5)]
  · exact h.ha
  · exact h.hx
  · exact h.hi
  · exact h.ho0
  · exact h.ho1
  · exact h.ho2
  · exact h.ho3
  · exact h.hc1
  · exact h.hc3
  · exact h.hreg0
  · exact h.hreg1
  · exact h.hreg2
  · exact h.hreg3
  · exact h.hint0
  · exact h.hint1
  · change w (Fin.last 5) = scale.b
    unfold w
    rw [Fin.snoc_last]

end CmidRow

namespace CtopRow

open WangS7.Poly.Cert.Ctop

structure Area (v : Vec 5) : Prop where
  ha : v 0 ≤ 31/200
  hx : 0 ≤ v 4
  hi : 116577/200000 ≤ v 0 + v 1 + v 2 + v 3 + 5*v 4/2
  ho0 : v 1 ≤ v 0
  ho1 : v 2 ≤ v 1
  ho2 : v 3 ≤ v 2
  ho3 : v 4 ≤ v 3
  hc1 : v 0 + 3*v 1 ≤ 58241/100000
  hc3 : v 0 + v 1 + v 2 + 3*v 3 ≤ 58241/100000
  hreg0 : 1661/20000 ≤ v 2
  hreg1 : 99967/200000 ≤ v 0 + v 1 + v 2 + 2*v 4
  hreg2 : 99967/200000 ≤ v 0 + v 1 + 3*v 2/2 + v 4
  hreg3 : 1661/20000 ≤ v 3/2 + v 4
  hint0 : v 0 + v 1 + 3*v 2/2 ≤ 99967/200000
  hint1 : 33/500 ≤ v 4

def scale : Scale :=
  ⟨533/1000,23797/3000000,119/5000,by norm_num,by norm_num,by norm_num [z],by norm_num,by norm_num [WangS7.limit]⟩

def cap : ℝ := 35507076/100000000000000

theorem top (v : Vec 5) (h : Area v) : (∑ i, v i) ≤ scale.t := by
  norm_num [scale,Fin.sum_univ_succ]
  linarith only [h.ho3, h.hc3, h.hint1]

theorem bottom (v : Vec 5) (h : Area v) : 99967/200000 ≤ (∑ i, v i) := by
  norm_num [Fin.sum_univ_succ]
  linarith only [h.ho0, h.ho1, h.ho3, h.hreg2, h.hint1]

theorem lower (v : Vec 5) (h : Area v) (j : Fin 5) : 27601/1000000 ≤ v j := by
  fin_cases j
  · change _ ≤ v 0
    linarith only [h.ho0, h.ho1, h.ho3, h.hc3, h.hreg2]
  · change _ ≤ v 1
    linarith only [h.ha, h.ho1, h.ho3, h.hc3, h.hreg2]
  · change _ ≤ v 2
    linarith only [h.ho3, h.hc3, h.hreg2, h.hint1]
  · change _ ≤ v 3
    linarith only [h.ho3, h.hint1]
  · change _ ≤ v 4
    linarith only [h.hint1]

set_option maxHeartbeats 2500000 in
theorem inside : Inside Area {x | ∀ p ∈ grid.box 5, 0 ≤ p.atPoint x} := by
  intro v h x he hm p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hr : i < 7 := List.mem_range.mp hi
  interval_cases i
  · change 0 ≤ ((3580500000 : ℤ) : ℝ)/(23100000000:ℕ) + ∑ j : Fin 5, ((zget [-1, 0, 0, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ha, (he 0).2]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(23100000000:ℕ) + ∑ j : Fin 5, ((zget [1, -1, 0, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho0, hm (show (0 : Fin 5) ≤ 1 by decide)]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(23100000000:ℕ) + ∑ j : Fin 5, ((zget [0, 1, -1, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho1, hm (show (1 : Fin 5) ≤ 2 by decide)]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(23100000000:ℕ) + ∑ j : Fin 5, ((zget [0, 0, 0, 1, -1] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho3, hm (show (3 : Fin 5) ≤ 4 by decide)]
  · change 0 ≤ ((13453671000 : ℤ) : ℝ)/(23100000000:ℕ) + ∑ j : Fin 5, ((zget [-1, -1, -1, -3, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hc3, (he 0).2, (he 1).2, (he 2).2, (he 3).2]
  · change 0 ≤ ((-23092356210 : ℤ) : ℝ)/(23100000000:ℕ) + ∑ j : Fin 5, ((zget [2, 2, 3, 0, 2] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hreg2, (he 0).1, (he 1).1, (he 2).1, (he 4).1]
  · change 0 ≤ ((-1524597690 : ℤ) : ℝ)/(23100000000:ℕ) + ∑ j : Fin 5, ((zget [0, 0, 0, 0, 1] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hint1, (he 4).1]

theorem fit : Fit (row Area) scale cap := by
  refine fit_of_plain (κ := 1/10000000) (by norm_num) ?_ ?_ top inside (by norm_num [cap]) estimate
  · intro v h i
    linarith only [lower v h i]
  · intro v h i
    norm_num [scale]
    linarith only [lower v h i]

theorem explicit (v : Vec 5) (h : Area v) : Explicit v scale.b := by
  constructor
  · have htop := top v h
    norm_num [scale] at htop ⊢
    linarith only [htop]
  intro ν hn hv
  by_contra hb
  let w : Fin 6 → ℝ := Fin.snoc (α := fun _ => ℝ) v scale.b
  have hl : List.finRange 6 = [0,1,2,3,4,5] := by decide
  rw [hl] at hb
  apply Ftop.impossible (v := w) (a := 0) (b := 1) (c := 2) (d := 3) (e := 4) (f := 5) (ν := ν)
  refine ⟨hn,hv,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_,hb⟩
  all_goals try rw [show w 0 = v 0 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (0 : Fin 5)]
  all_goals try rw [show w 1 = v 1 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (1 : Fin 5)]
  all_goals try rw [show w 2 = v 2 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (2 : Fin 5)]
  all_goals try rw [show w 3 = v 3 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (3 : Fin 5)]
  all_goals try rw [show w 4 = v 4 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (4 : Fin 5)]
  · exact h.ha
  · exact h.hx
  · exact h.hi
  · exact h.ho0
  · exact h.ho1
  · exact h.ho2
  · exact h.ho3
  · exact h.hc1
  · exact h.hc3
  · exact h.hreg0
  · exact h.hreg1
  · exact h.hreg2
  · exact h.hreg3
  · exact h.hint0
  · exact h.hint1
  · change w (Fin.last 5) = scale.b
    unfold w
    rw [Fin.snoc_last]

end CtopRow

namespace CsmallRow

open WangS7.Poly.Cert.Csmall

structure Area (v : Vec 5) : Prop where
  ha : v 0 ≤ 31/200
  hx : 0 ≤ v 4
  hi : 116577/200000 ≤ v 0 + v 1 + v 2 + v 3 + 5*v 4/2
  ho0 : v 1 ≤ v 0
  ho1 : v 2 ≤ v 1
  ho2 : v 3 ≤ v 2
  ho3 : v 4 ≤ v 3
  hc1 : v 0 + 3*v 1 ≤ 58241/100000
  hc3 : v 0 + v 1 + v 2 + 3*v 3 ≤ 58241/100000
  hreg0 : 99967/200000 ≤ v 0 + v 1 + 3*v 3/2 + 3*v 4/2
  hint0 : v 0 + v 1 + 3*v 2/2 ≤ 99967/200000

def scale : Scale :=
  ⟨533/1000,4999/1000000,3/200,by norm_num,by norm_num,by norm_num [z],by norm_num,by norm_num [WangS7.limit]⟩

def cap : ℝ := 96603446/100000000000000

theorem top (v : Vec 5) (h : Area v) : (∑ i, v i) ≤ scale.t := by
  norm_num [scale,Fin.sum_univ_succ]
  linarith only [h.ha, h.ho3, h.hc1, h.hc3, h.hreg0]

theorem bottom (v : Vec 5) (h : Area v) : 99967/200000 ≤ (∑ i, v i) := by
  norm_num [Fin.sum_univ_succ]
  linarith only [h.ho2, h.ho3, h.hreg0]

theorem lower (v : Vec 5) (h : Area v) (j : Fin 5) : 27601/1000000 ≤ v j := by
  fin_cases j
  · change _ ≤ v 0
    linarith only [h.ho0, h.ho2, h.ho3, h.hc3, h.hreg0]
  · change _ ≤ v 1
    linarith only [h.ha, h.ho2, h.ho3, h.hc3, h.hreg0]
  · change _ ≤ v 2
    linarith only [h.ha, h.ho2, h.ho3, h.hc1, h.hreg0]
  · change _ ≤ v 3
    linarith only [h.ha, h.ho3, h.hc1, h.hreg0]
  · change _ ≤ v 4
    linarith only [h.ha, h.ho2, h.hc1, h.hc3, h.hreg0]

set_option maxHeartbeats 2500000 in
theorem inside : Inside Area {x | ∀ p ∈ grid.box 5, 0 ≤ p.atPoint x} := by
  intro v h x he hm p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hr : i < 7 := List.mem_range.mp hi
  interval_cases i
  · change 0 ≤ ((5580000 : ℤ) : ℝ)/(36000000:ℕ) + ∑ j : Fin 5, ((zget [-1, 0, 0, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ha, (he 0).2]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(36000000:ℕ) + ∑ j : Fin 5, ((zget [1, -1, 0, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho0, hm (show (0 : Fin 5) ≤ 1 by decide)]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(36000000:ℕ) + ∑ j : Fin 5, ((zget [0, 0, 1, -1, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho2, hm (show (2 : Fin 5) ≤ 3 by decide)]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(36000000:ℕ) + ∑ j : Fin 5, ((zget [0, 0, 0, 1, -1] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho3, hm (show (3 : Fin 5) ≤ 4 by decide)]
  · change 0 ≤ ((20966760 : ℤ) : ℝ)/(36000000:ℕ) + ∑ j : Fin 5, ((zget [-1, -3, 0, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hc1, (he 0).2, (he 1).2]
  · change 0 ≤ ((20966760 : ℤ) : ℝ)/(36000000:ℕ) + ∑ j : Fin 5, ((zget [-1, -1, -1, -3, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hc3, (he 0).2, (he 1).2, (he 2).2, (he 3).2]
  · change 0 ≤ ((-35988084 : ℤ) : ℝ)/(36000000:ℕ) + ∑ j : Fin 5, ((zget [2, 2, 0, 3, 3] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hreg0, (he 0).1, (he 1).1, (he 3).1, (he 4).1]

theorem fit : Fit (row Area) scale cap := by
  refine fit_of_plain (κ := 1/10000000) (by norm_num) ?_ ?_ top inside (by norm_num [cap]) estimate
  · intro v h i
    linarith only [lower v h i]
  · intro v h i
    norm_num [scale]
    linarith only [lower v h i]

theorem explicit (v : Vec 5) (h : Area v) : Explicit v scale.b := by
  constructor
  · have htop := top v h
    norm_num [scale] at htop ⊢
    linarith only [htop]
  intro ν hn hv
  by_contra hb
  let w : Fin 6 → ℝ := Fin.snoc (α := fun _ => ℝ) v scale.b
  have hl : List.finRange 6 = [0,1,2,3,4,5] := by decide
  rw [hl] at hb
  apply Fsmall.impossible (v := w) (a := 0) (b := 1) (c := 2) (d := 3) (e := 4) (f := 5) (ν := ν)
  refine ⟨hn,hv,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_,hb⟩
  all_goals try rw [show w 0 = v 0 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (0 : Fin 5)]
  all_goals try rw [show w 1 = v 1 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (1 : Fin 5)]
  all_goals try rw [show w 2 = v 2 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (2 : Fin 5)]
  all_goals try rw [show w 3 = v 3 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (3 : Fin 5)]
  all_goals try rw [show w 4 = v 4 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (4 : Fin 5)]
  · exact h.ha
  · exact h.hx
  · exact h.hi
  · exact h.ho0
  · exact h.ho1
  · exact h.ho2
  · exact h.ho3
  · exact h.hc1
  · exact h.hc3
  · exact h.hreg0
  · exact h.hint0
  · change w (Fin.last 5) = scale.b
    unfold w
    rw [Fin.snoc_last]

end CsmallRow

namespace CtinyRow

open WangS7.Poly.Cert.Ctiny

structure Area (v : Vec 5) : Prop where
  ha : v 0 ≤ 31/200
  hx : 0 ≤ v 4
  hi : 116577/200000 ≤ v 0 + v 1 + v 2 + v 3 + 5*v 4/2
  ho0 : v 1 ≤ v 0
  ho1 : v 2 ≤ v 1
  ho2 : v 3 ≤ v 2
  ho3 : v 4 ≤ v 3
  hc1 : v 0 + 3*v 1 ≤ 58241/100000
  hc3 : v 0 + v 1 + v 2 + 3*v 3 ≤ 58241/100000
  hreg0 : 99967/200000 ≤ v 0 + v 1 + v 2/2 + v 3/2 + 2*v 4
  hint0 : v 0 + v 1 + 3*v 2/2 ≤ 99967/200000

def scale : Scale :=
  ⟨533/1000,4999/1000000,3/200,by norm_num,by norm_num,by norm_num [z],by norm_num,by norm_num [WangS7.limit]⟩

def cap : ℝ := 215726427/100000000000000

theorem top (v : Vec 5) (h : Area v) : (∑ i, v i) ≤ scale.t := by
  norm_num [scale,Fin.sum_univ_succ]
  linarith only [h.ha, h.ho3, h.hc1, h.hc3, h.hreg0]

theorem bottom (v : Vec 5) (h : Area v) : 99967/200000 ≤ (∑ i, v i) := by
  norm_num [Fin.sum_univ_succ]
  linarith only [h.ho2, h.ho3, h.hreg0]

theorem lower (v : Vec 5) (h : Area v) (j : Fin 5) : 27601/1000000 ≤ v j := by
  fin_cases j
  · change _ ≤ v 0
    linarith only [h.ho0, h.ho2, h.ho3, h.hc3, h.hreg0]
  · change _ ≤ v 1
    linarith only [h.ha, h.ho2, h.ho3, h.hc3, h.hreg0]
  · change _ ≤ v 2
    linarith only [h.ha, h.ho2, h.ho3, h.hc1, h.hreg0]
  · change _ ≤ v 3
    linarith only [h.ha, h.ho3, h.hc1, h.hc3, h.hreg0]
  · change _ ≤ v 4
    linarith only [h.ha, h.ho3, h.hc1, h.hc3, h.hreg0]

set_option maxHeartbeats 2500000 in
theorem inside : Inside Area {x | ∀ p ∈ grid.box 5, 0 ≤ p.atPoint x} := by
  intro v h x he hm p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hr : i < 7 := List.mem_range.mp hi
  interval_cases i
  · change 0 ≤ ((11160000 : ℤ) : ℝ)/(72000000:ℕ) + ∑ j : Fin 5, ((zget [-1, 0, 0, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ha, (he 0).2]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(72000000:ℕ) + ∑ j : Fin 5, ((zget [1, -1, 0, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho0, hm (show (0 : Fin 5) ≤ 1 by decide)]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(72000000:ℕ) + ∑ j : Fin 5, ((zget [0, 0, 1, -1, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho2, hm (show (2 : Fin 5) ≤ 3 by decide)]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(72000000:ℕ) + ∑ j : Fin 5, ((zget [0, 0, 0, 1, -1] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho3, hm (show (3 : Fin 5) ≤ 4 by decide)]
  · change 0 ≤ ((41933520 : ℤ) : ℝ)/(72000000:ℕ) + ∑ j : Fin 5, ((zget [-1, -3, 0, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hc1, (he 0).2, (he 1).2]
  · change 0 ≤ ((41933520 : ℤ) : ℝ)/(72000000:ℕ) + ∑ j : Fin 5, ((zget [-1, -1, -1, -3, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hc3, (he 0).2, (he 1).2, (he 2).2, (he 3).2]
  · change 0 ≤ ((-71976168 : ℤ) : ℝ)/(72000000:ℕ) + ∑ j : Fin 5, ((zget [2, 2, 1, 1, 4] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hreg0, (he 0).1, (he 1).1, (he 2).1, (he 3).1, (he 4).1]

theorem fit : Fit (row Area) scale cap := by
  refine fit_of_plain (κ := 1/10000000) (by norm_num) ?_ ?_ top inside (by norm_num [cap]) estimate
  · intro v h i
    linarith only [lower v h i]
  · intro v h i
    norm_num [scale]
    linarith only [lower v h i]

theorem explicit (v : Vec 5) (h : Area v) : Explicit v scale.b := by
  constructor
  · have htop := top v h
    norm_num [scale] at htop ⊢
    linarith only [htop]
  intro ν hn hv
  by_contra hb
  let w : Fin 6 → ℝ := Fin.snoc (α := fun _ => ℝ) v scale.b
  have hl : List.finRange 6 = [0,1,2,3,4,5] := by decide
  rw [hl] at hb
  apply Ftiny.impossible (v := w) (a := 0) (b := 1) (c := 2) (d := 3) (e := 4) (f := 5) (ν := ν)
  refine ⟨hn,hv,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_,hb⟩
  all_goals try rw [show w 0 = v 0 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (0 : Fin 5)]
  all_goals try rw [show w 1 = v 1 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (1 : Fin 5)]
  all_goals try rw [show w 2 = v 2 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (2 : Fin 5)]
  all_goals try rw [show w 3 = v 3 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (3 : Fin 5)]
  all_goals try rw [show w 4 = v 4 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (4 : Fin 5)]
  · exact h.ha
  · exact h.hx
  · exact h.hi
  · exact h.ho0
  · exact h.ho1
  · exact h.ho2
  · exact h.ho3
  · exact h.hc1
  · exact h.hc3
  · exact h.hreg0
  · exact h.hint0
  · change w (Fin.last 5) = scale.b
    unfold w
    rw [Fin.snoc_last]

end CtinyRow

namespace CfoRow

open WangS7.Poly.Cert.Cfo

structure Area (v : Vec 5) : Prop where
  ha : v 0 ≤ 31/200
  hx : 0 ≤ v 4
  hi : 116577/200000 ≤ v 0 + v 1 + v 2 + v 3 + 5*v 4/2
  ho0 : v 1 ≤ v 0
  ho1 : v 2 ≤ v 1
  ho2 : v 3 ≤ v 2
  ho3 : v 4 ≤ v 3
  hc1 : v 0 + 3*v 1 ≤ 58241/100000
  hc3 : v 0 + v 1 + v 2 + 3*v 3 ≤ 58241/100000
  hreg0 : 99967/200000 ≤ v 0 + v 1 + 2*v 2
  hreg1 : 99967/200000 ≤ v 1 + 2*v 2 + v 3 + v 4
  hreg2 : 99967/200000 ≤ v 0 + v 1 + 3*v 2/2 + v 4
  hreg3 : 99967/200000 ≤ v 1 + 3*v 2/2 + v 3 + 2*v 4
  hint0 : v 0 + v 1 + 3*v 2/2 ≤ 99967/200000
  hint1 : v 0 + v 1 + v 2 ≤ 52/125

def scale : Scale :=
  ⟨533/1000,12997/3000000,13/1000,by norm_num,by norm_num,by norm_num [z],by norm_num,by norm_num [WangS7.limit]⟩

def cap : ℝ := 127248152/100000000000000

theorem top (v : Vec 5) (h : Area v) : (∑ i, v i) ≤ scale.t := by
  norm_num [scale,Fin.sum_univ_succ]
  linarith only [h.ho3, h.hc3, h.hint1]

theorem bottom (v : Vec 5) (h : Area v) : 99967/200000 ≤ (∑ i, v i) := by
  norm_num [Fin.sum_univ_succ]
  linarith only [h.ho0, h.ho1, h.ho3, h.hreg0, h.hreg3]

theorem lower (v : Vec 5) (h : Area v) (j : Fin 5) : 27601/1000000 ≤ v j := by
  fin_cases j
  · change _ ≤ v 0
    linarith only [h.ho0, h.ho1, h.hreg0]
  · change _ ≤ v 1
    linarith only [h.ho1, h.ho3, h.hc3, h.hreg0, h.hreg1]
  · change _ ≤ v 2
    linarith only [h.ho0, h.ho3, h.hc3, h.hreg0, h.hreg1]
  · change _ ≤ v 3
    linarith only [h.ho0, h.ho1, h.ho3, h.hreg3, h.hint1]
  · change _ ≤ v 4
    linarith only [h.ho0, h.ho1, h.hc3, h.hreg3, h.hint1]

set_option maxHeartbeats 2500000 in
theorem inside : Inside Area {x | ∀ p ∈ grid.box 5, 0 ≤ p.atPoint x} := by
  intro v h x he hm p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hr : i < 9 := List.mem_range.mp hi
  interval_cases i
  · change 0 ≤ ((41441400 : ℤ) : ℝ)/(63756000000000:ℕ) + ∑ j : Fin 5, ((zget [1, -1, 0, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho0, hm (show (0 : Fin 5) ≤ 1 by decide)]
  · change 0 ≤ ((31878000 : ℤ) : ℝ)/(63756000000000:ℕ) + ∑ j : Fin 5, ((zget [0, 1, -1, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho1, hm (show (1 : Fin 5) ≤ 2 by decide)]
  · change 0 ≤ ((35065800 : ℤ) : ℝ)/(63756000000000:ℕ) + ∑ j : Fin 5, ((zget [0, 0, 0, 1, -1] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho3, hm (show (3 : Fin 5) ≤ 4 by decide)]
  · change 0 ≤ ((37132211017440 : ℤ) : ℝ)/(63756000000000:ℕ) + ∑ j : Fin 5, ((zget [-1, -1, -1, -3, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hc3, (he 0).2, (he 1).2, (he 2).2, (he 3).2]
  · change 0 ≤ ((-31867445831760 : ℤ) : ℝ)/(63756000000000:ℕ) + ∑ j : Fin 5, ((zget [1, 1, 2, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hreg0, (he 0).1, (he 1).1, (he 2).1]
  · change 0 ≤ ((-31867373787480 : ℤ) : ℝ)/(63756000000000:ℕ) + ∑ j : Fin 5, ((zget [0, 1, 2, 1, 1] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hreg1, (he 1).1, (he 2).1, (he 3).1, (he 4).1]
  · change 0 ≤ ((-63734824719720 : ℤ) : ℝ)/(63756000000000:ℕ) + ∑ j : Fin 5, ((zget [2, 2, 3, 0, 2] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hreg2, (he 0).1, (he 1).1, (he 2).1, (he 4).1]
  · change 0 ≤ ((-63734858510400 : ℤ) : ℝ)/(63756000000000:ℕ) + ∑ j : Fin 5, ((zget [0, 2, 3, 2, 4] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hreg3, (he 1).1, (he 2).1, (he 3).1, (he 4).1]
  · change 0 ≤ ((26522559118440 : ℤ) : ℝ)/(63756000000000:ℕ) + ∑ j : Fin 5, ((zget [-1, -1, -1, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hint1, (he 0).2, (he 1).2, (he 2).2]

theorem fit : Fit (row Area) scale cap := by
  refine fit_of_plain (κ := 1/10000000) (by norm_num) ?_ ?_ top inside (by norm_num [cap]) estimate
  · intro v h i
    linarith only [lower v h i]
  · intro v h i
    norm_num [scale]
    linarith only [lower v h i]

theorem explicit (v : Vec 5) (h : Area v) : Explicit v scale.b := by
  constructor
  · have htop := top v h
    norm_num [scale] at htop ⊢
    linarith only [htop]
  intro ν hn hv
  by_contra hb
  let w : Fin 6 → ℝ := Fin.snoc (α := fun _ => ℝ) v scale.b
  have hl : List.finRange 6 = [0,1,2,3,4,5] := by decide
  rw [hl] at hb
  apply Ffo.impossible (v := w) (a := 0) (b := 1) (c := 2) (d := 3) (e := 4) (f := 5) (ν := ν)
  refine ⟨hn,hv,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_,hb⟩
  all_goals try rw [show w 0 = v 0 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (0 : Fin 5)]
  all_goals try rw [show w 1 = v 1 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (1 : Fin 5)]
  all_goals try rw [show w 2 = v 2 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (2 : Fin 5)]
  all_goals try rw [show w 3 = v 3 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (3 : Fin 5)]
  all_goals try rw [show w 4 = v 4 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (4 : Fin 5)]
  · exact h.ha
  · exact h.hx
  · exact h.hi
  · exact h.ho0
  · exact h.ho1
  · exact h.ho2
  · exact h.ho3
  · exact h.hc1
  · exact h.hc3
  · exact h.hreg0
  · exact h.hreg1
  · exact h.hreg2
  · exact h.hreg3
  · exact h.hint0
  · exact h.hint1
  · change w (Fin.last 5) = scale.b
    unfold w
    rw [Fin.snoc_last]

end CfoRow

namespace ChiRow

open WangS7.Poly.Cert.Chi

structure Area (v : Vec 5) : Prop where
  ha : v 0 ≤ 31/200
  hx : 0 ≤ v 4
  hi : 116577/200000 ≤ v 0 + v 1 + v 2 + v 3 + 5*v 4/2
  ho0 : v 1 ≤ v 0
  ho1 : v 2 ≤ v 1
  ho2 : v 3 ≤ v 2
  ho3 : v 4 ≤ v 3
  hc1 : v 0 + 3*v 1 ≤ 58241/100000
  hc3 : v 0 + v 1 + v 2 + 3*v 3 ≤ 58241/100000
  hreg0 : 99967/200000 ≤ v 0 + v 1 + 2*v 2
  hreg1 : 99967/200000 ≤ v 1 + 2*v 2 + v 3 + v 4
  hreg2 : 99967/200000 ≤ v 0 + v 1 + 3*v 2/2 + v 4
  hreg3 : 99967/200000 ≤ v 1 + 3*v 2/2 + v 3 + 2*v 4
  hint0 : v 0 + v 1 + 3*v 2/2 ≤ 99967/200000
  hint1 : 52/125 ≤ v 0 + v 1 + v 2

def scale : Scale :=
  ⟨533/1000,799/1000000,3/1250,by norm_num,by norm_num,by norm_num [z],by norm_num,by norm_num [WangS7.limit]⟩

def cap : ℝ := 16364943/100000000000000

theorem top (v : Vec 5) (h : Area v) : (∑ i, v i) ≤ scale.t := by
  norm_num [scale,Fin.sum_univ_succ]
  linarith only [h.ho3, h.hc1, h.hc3, h.hreg3, h.hint0]

theorem bottom (v : Vec 5) (h : Area v) : 99967/200000 ≤ (∑ i, v i) := by
  norm_num [Fin.sum_univ_succ]
  linarith only [h.ho0, h.ho1, h.ho3, h.hreg3, h.hint1]

theorem lower (v : Vec 5) (h : Area v) (j : Fin 5) : 27601/1000000 ≤ v j := by
  fin_cases j
  · change _ ≤ v 0
    linarith only [h.ho0, h.ho1, h.hint1]
  · change _ ≤ v 1
    linarith only [h.ho1, h.ho3, h.hc3, h.hreg3, h.hint1]
  · change _ ≤ v 2
    linarith only [h.ho0, h.ho3, h.hc3, h.hreg3, h.hint1]
  · change _ ≤ v 3
    linarith only [h.ho0, h.ho1, h.ho3, h.hreg3, h.hint0]
  · change _ ≤ v 4
    linarith only [h.ho0, h.ho1, h.hc3, h.hreg3, h.hint0]

set_option maxHeartbeats 2500000 in
theorem inside : Inside Area {x | ∀ p ∈ grid.box 5, 0 ≤ p.atPoint x} := by
  intro v h x he hm p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hr : i < 8 := List.mem_range.mp hi
  interval_cases i
  · change 0 ≤ ((0 : ℤ) : ℝ)/(138600000000:ℕ) + ∑ j : Fin 5, ((zget [1, -1, 0, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho0, hm (show (0 : Fin 5) ≤ 1 by decide)]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(138600000000:ℕ) + ∑ j : Fin 5, ((zget [0, 1, -1, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho1, hm (show (1 : Fin 5) ≤ 2 by decide)]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(138600000000:ℕ) + ∑ j : Fin 5, ((zget [0, 0, 0, 1, -1] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho3, hm (show (3 : Fin 5) ≤ 4 by decide)]
  · change 0 ≤ ((80722026000 : ℤ) : ℝ)/(138600000000:ℕ) + ∑ j : Fin 5, ((zget [-1, -3, 0, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hc1, (he 0).2, (he 1).2]
  · change 0 ≤ ((80722026000 : ℤ) : ℝ)/(138600000000:ℕ) + ∑ j : Fin 5, ((zget [-1, -1, -1, -3, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hc3, (he 0).2, (he 1).2, (he 2).2, (he 3).2]
  · change 0 ≤ ((-138554109540 : ℤ) : ℝ)/(138600000000:ℕ) + ∑ j : Fin 5, ((zget [0, 2, 3, 2, 4] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hreg3, (he 1).1, (he 2).1, (he 3).1, (he 4).1]
  · change 0 ≤ ((138554262000 : ℤ) : ℝ)/(138600000000:ℕ) + ∑ j : Fin 5, ((zget [-2, -2, -3, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hint0, (he 0).2, (he 1).2, (he 2).2]
  · change 0 ≤ ((-57657558420 : ℤ) : ℝ)/(138600000000:ℕ) + ∑ j : Fin 5, ((zget [1, 1, 1, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hint1, (he 0).1, (he 1).1, (he 2).1]

theorem fit : Fit (row Area) scale cap := by
  refine fit_of_plain (κ := 1/10000000) (by norm_num) ?_ ?_ top inside (by norm_num [cap]) estimate
  · intro v h i
    linarith only [lower v h i]
  · intro v h i
    norm_num [scale]
    linarith only [lower v h i]

theorem explicit (v : Vec 5) (h : Area v) : Explicit v scale.b := by
  constructor
  · have htop := top v h
    norm_num [scale] at htop ⊢
    linarith only [htop]
  intro ν hn hv
  by_contra hb
  let w : Fin 6 → ℝ := Fin.snoc (α := fun _ => ℝ) v scale.b
  have hl : List.finRange 6 = [0,1,2,3,4,5] := by decide
  rw [hl] at hb
  apply Fhi.impossible (v := w) (a := 0) (b := 1) (c := 2) (d := 3) (e := 4) (f := 5) (ν := ν)
  refine ⟨hn,hv,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_,hb⟩
  all_goals try rw [show w 0 = v 0 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (0 : Fin 5)]
  all_goals try rw [show w 1 = v 1 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (1 : Fin 5)]
  all_goals try rw [show w 2 = v 2 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (2 : Fin 5)]
  all_goals try rw [show w 3 = v 3 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (3 : Fin 5)]
  all_goals try rw [show w 4 = v 4 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (4 : Fin 5)]
  · exact h.ha
  · exact h.hx
  · exact h.hi
  · exact h.ho0
  · exact h.ho1
  · exact h.ho2
  · exact h.ho3
  · exact h.hc1
  · exact h.hc3
  · exact h.hreg0
  · exact h.hreg1
  · exact h.hreg2
  · exact h.hreg3
  · exact h.hint0
  · exact h.hint1
  · change w (Fin.last 5) = scale.b
    unfold w
    rw [Fin.snoc_last]

end ChiRow

namespace CfeRow

open WangS7.Poly.Cert.Cfe

structure Area (v : Vec 5) : Prop where
  ha : v 0 ≤ 31/200
  hx : 0 ≤ v 4
  hi : 116577/200000 ≤ v 0 + v 1 + v 2 + v 3 + 5*v 4/2
  ho0 : v 1 ≤ v 0
  ho1 : v 2 ≤ v 1
  ho2 : v 3 ≤ v 2
  ho3 : v 4 ≤ v 3
  hc1 : v 0 + 3*v 1 ≤ 58241/100000
  hc3 : v 0 + v 1 + v 2 + 3*v 3 ≤ 58241/100000
  hreg0 : 1661/20000 ≤ v 3 + v 4
  hreg1 : 99967/200000 ≤ v 0 + v 1 + v 2 + 3*v 4/2
  hint0 : v 0 + v 1 + 3*v 2/2 ≤ 99967/200000

def scale : Scale :=
  ⟨533/1000,799/1000000,3/1250,by norm_num,by norm_num,by norm_num [z],by norm_num,by norm_num [WangS7.limit]⟩

def cap : ℝ := 36959768/100000000000000

theorem top (v : Vec 5) (h : Area v) : (∑ i, v i) ≤ scale.t := by
  norm_num [scale,Fin.sum_univ_succ]
  linarith only [h.ha, h.ho3, h.hc1, h.hc3, h.hint0]

theorem bottom (v : Vec 5) (h : Area v) : 99967/200000 ≤ (∑ i, v i) := by
  norm_num [Fin.sum_univ_succ]
  linarith only [h.ha, h.ho3, h.hc1, h.hreg1, h.hint0]

theorem lower (v : Vec 5) (h : Area v) (j : Fin 5) : 27601/1000000 ≤ v j := by
  fin_cases j
  · change _ ≤ v 0
    linarith only [h.ho0, h.ho1, h.ho3, h.hc3, h.hreg1]
  · change _ ≤ v 1
    linarith only [h.ha, h.ho1, h.ho3, h.hc3, h.hreg1]
  · change _ ≤ v 2
    linarith only [h.ha, h.ho3, h.hc1, h.hc3, h.hreg1]
  · change _ ≤ v 3
    linarith only [h.ha, h.ho3, h.hc1, h.hreg1, h.hint0]
  · change _ ≤ v 4
    linarith only [h.ha, h.hc1, h.hreg1, h.hint0]

set_option maxHeartbeats 2500000 in
theorem inside : Inside Area {x | ∀ p ∈ grid.box 5, 0 ≤ p.atPoint x} := by
  intro v h x he hm p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hr : i < 8 := List.mem_range.mp hi
  interval_cases i
  · change 0 ≤ ((1757700000 : ℤ) : ℝ)/(11340000000:ℕ) + ∑ j : Fin 5, ((zget [-1, 0, 0, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ha, (he 0).2]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(11340000000:ℕ) + ∑ j : Fin 5, ((zget [1, -1, 0, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho0, hm (show (0 : Fin 5) ≤ 1 by decide)]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(11340000000:ℕ) + ∑ j : Fin 5, ((zget [0, 1, -1, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho1, hm (show (1 : Fin 5) ≤ 2 by decide)]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(11340000000:ℕ) + ∑ j : Fin 5, ((zget [0, 0, 0, 1, -1] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho3, hm (show (3 : Fin 5) ≤ 4 by decide)]
  · change 0 ≤ ((6604529400 : ℤ) : ℝ)/(11340000000:ℕ) + ∑ j : Fin 5, ((zget [-1, -3, 0, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hc1, (he 0).2, (he 1).2]
  · change 0 ≤ ((6604529400 : ℤ) : ℝ)/(11340000000:ℕ) + ∑ j : Fin 5, ((zget [-1, -1, -1, -3, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hc3, (he 0).2, (he 1).2, (he 2).2, (he 3).2]
  · change 0 ≤ ((-11336247594 : ℤ) : ℝ)/(11340000000:ℕ) + ∑ j : Fin 5, ((zget [2, 2, 2, 0, 3] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hreg1, (he 0).1, (he 1).1, (he 2).1, (he 4).1]
  · change 0 ≤ ((11336257800 : ℤ) : ℝ)/(11340000000:ℕ) + ∑ j : Fin 5, ((zget [-2, -2, -3, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hint0, (he 0).2, (he 1).2, (he 2).2]

theorem fit : Fit (row Area) scale cap := by
  refine fit_of_plain (κ := 1/10000000) (by norm_num) ?_ ?_ top inside (by norm_num [cap]) estimate
  · intro v h i
    linarith only [lower v h i]
  · intro v h i
    norm_num [scale]
    linarith only [lower v h i]

theorem explicit (v : Vec 5) (h : Area v) : Explicit v scale.b := by
  constructor
  · have htop := top v h
    norm_num [scale] at htop ⊢
    linarith only [htop]
  intro ν hn hv
  by_contra hb
  let w : Fin 6 → ℝ := Fin.snoc (α := fun _ => ℝ) v scale.b
  have hl : List.finRange 6 = [0,1,2,3,4,5] := by decide
  rw [hl] at hb
  apply Ffe.impossible (v := w) (a := 0) (b := 1) (c := 2) (d := 3) (e := 4) (f := 5) (ν := ν)
  refine ⟨hn,hv,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_,hb⟩
  all_goals try rw [show w 0 = v 0 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (0 : Fin 5)]
  all_goals try rw [show w 1 = v 1 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (1 : Fin 5)]
  all_goals try rw [show w 2 = v 2 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (2 : Fin 5)]
  all_goals try rw [show w 3 = v 3 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (3 : Fin 5)]
  all_goals try rw [show w 4 = v 4 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (4 : Fin 5)]
  · exact h.ha
  · exact h.hx
  · exact h.hi
  · exact h.ho0
  · exact h.ho1
  · exact h.ho2
  · exact h.ho3
  · exact h.hc1
  · exact h.hc3
  · exact h.hreg0
  · exact h.hreg1
  · exact h.hint0
  · change w (Fin.last 5) = scale.b
    unfold w
    rw [Fin.snoc_last]

end CfeRow

namespace CspRow

open WangS7.Poly.Cert.Csp

structure Area (v : Vec 5) : Prop where
  ha : v 0 ≤ 31/200
  hx : 0 ≤ v 4
  hi : 116577/200000 ≤ v 0 + v 1 + v 2 + v 3 + 5*v 4/2
  ho0 : v 1 ≤ v 0
  ho1 : v 2 ≤ v 1
  ho2 : v 3 ≤ v 2
  ho3 : v 4 ≤ v 3
  hc1 : v 0 + 3*v 1 ≤ 58241/100000
  hc3 : v 0 + v 1 + v 2 + 3*v 3 ≤ 58241/100000
  hreg0 : 99967/200000 ≤ v 1 + 2*v 2 + 3*v 4/2
  hreg1 : 99967/200000 ≤ v 1 + 3*v 2/2 + v 3 + 2*v 4
  hint0 : v 0 + v 1 + 3*v 2/2 ≤ 99967/200000

def scale : Scale :=
  ⟨533/1000,799/1000000,3/1250,by norm_num,by norm_num,by norm_num [z],by norm_num,by norm_num [WangS7.limit]⟩

def cap : ℝ := 227104/100000000000000

theorem top (v : Vec 5) (h : Area v) : (∑ i, v i) ≤ scale.t := by
  norm_num [scale,Fin.sum_univ_succ]
  linarith only [h.ho3, h.hc1, h.hc3, h.hreg0, h.hint0]

theorem bottom (v : Vec 5) (h : Area v) : 99967/200000 ≤ (∑ i, v i) := by
  norm_num [Fin.sum_univ_succ]
  linarith only [h.ho0, h.ho1, h.ho3, h.hreg0, h.hreg1]

theorem lower (v : Vec 5) (h : Area v) (j : Fin 5) : 27601/1000000 ≤ v j := by
  fin_cases j
  · change _ ≤ v 0
    linarith only [h.ho0, h.ho1, h.ho3, h.hc3, h.hreg0]
  · change _ ≤ v 1
    linarith only [h.ho0, h.ho1, h.ho3, h.hc3, h.hreg0]
  · change _ ≤ v 2
    linarith only [h.ho0, h.ho3, h.hc3, h.hreg0]
  · change _ ≤ v 3
    linarith only [h.ho0, h.ho1, h.ho3, h.hreg1, h.hint0]
  · change _ ≤ v 4
    linarith only [h.ho0, h.ho1, h.hreg0, h.hint0]

set_option maxHeartbeats 2500000 in
theorem inside : Inside Area {x | ∀ p ∈ grid.box 5, 0 ≤ p.atPoint x} := by
  intro v h x he hm p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hr : i < 8 := List.mem_range.mp hi
  interval_cases i
  · change 0 ≤ ((0 : ℤ) : ℝ)/(196560000000:ℕ) + ∑ j : Fin 5, ((zget [1, -1, 0, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho0, hm (show (0 : Fin 5) ≤ 1 by decide)]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(196560000000:ℕ) + ∑ j : Fin 5, ((zget [0, 1, -1, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho1, hm (show (1 : Fin 5) ≤ 2 by decide)]
  · change 0 ≤ ((0 : ℤ) : ℝ)/(196560000000:ℕ) + ∑ j : Fin 5, ((zget [0, 0, 0, 1, -1] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.ho3, hm (show (3 : Fin 5) ≤ 4 by decide)]
  · change 0 ≤ ((114478509600 : ℤ) : ℝ)/(196560000000:ℕ) + ∑ j : Fin 5, ((zget [-1, -3, 0, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hc1, (he 0).2, (he 1).2]
  · change 0 ≤ ((114478509600 : ℤ) : ℝ)/(196560000000:ℕ) + ∑ j : Fin 5, ((zget [-1, -1, -1, -3, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hc3, (he 0).2, (he 1).2, (he 2).2, (he 3).2]
  · change 0 ≤ ((-196494958296 : ℤ) : ℝ)/(196560000000:ℕ) + ∑ j : Fin 5, ((zget [0, 2, 4, 0, 3] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hreg0, (he 1).1, (he 2).1, (he 4).1]
  · change 0 ≤ ((-196494918984 : ℤ) : ℝ)/(196560000000:ℕ) + ∑ j : Fin 5, ((zget [0, 2, 3, 2, 4] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hreg1, (he 1).1, (he 2).1, (he 3).1, (he 4).1]
  · change 0 ≤ ((196495135200 : ℤ) : ℝ)/(196560000000:ℕ) + ∑ j : Fin 5, ((zget [-2, -2, -3, 0, 0] j.val : ℤ) : ℝ) * x j
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.hint0, (he 0).2, (he 1).2, (he 2).2]

theorem fit : Fit (row Area) scale cap := by
  refine fit_of_plain (κ := 1/10000000) (by norm_num) ?_ ?_ top inside (by norm_num [cap]) estimate
  · intro v h i
    linarith only [lower v h i]
  · intro v h i
    norm_num [scale]
    linarith only [lower v h i]

theorem explicit (v : Vec 5) (h : Area v) : Explicit v scale.b := by
  constructor
  · have htop := top v h
    norm_num [scale] at htop ⊢
    linarith only [htop]
  intro ν hn hv
  by_contra hb
  let w : Fin 6 → ℝ := Fin.snoc (α := fun _ => ℝ) v scale.b
  have hl : List.finRange 6 = [0,1,2,3,4,5] := by decide
  rw [hl] at hb
  apply Fsp.impossible (v := w) (a := 0) (b := 1) (c := 2) (d := 3) (e := 4) (f := 5) (ν := ν)
  refine ⟨hn,hv,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_,hb⟩
  all_goals try rw [show w 0 = v 0 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (0 : Fin 5)]
  all_goals try rw [show w 1 = v 1 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (1 : Fin 5)]
  all_goals try rw [show w 2 = v 2 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (2 : Fin 5)]
  all_goals try rw [show w 3 = v 3 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (3 : Fin 5)]
  all_goals try rw [show w 4 = v 4 from Fin.snoc_castSucc (α := fun _ => ℝ) v scale.b (4 : Fin 5)]
  · exact h.ha
  · exact h.hx
  · exact h.hi
  · exact h.ho0
  · exact h.ho1
  · exact h.ho2
  · exact h.ho3
  · exact h.hc1
  · exact h.hc3
  · exact h.hreg0
  · exact h.hreg1
  · exact h.hint0
  · change w (Fin.last 5) = scale.b
    unfold w
    rw [Fin.snoc_last]

end CspRow

end WangS2.Regions
end

end

section

/-! Odd exceptional rows with their certified harmonic bounds. -/

noncomputable section
namespace WangS2.Regions
open WangS2.Repair WangS2.Save WangS7.Poly

structure Band where
  n : ℕ
  odd : Odd n
  area : Vec n → Prop
  scale : Scale
  cap : ℝ
  credit : Credit
  fit : Fit (row area) scale cap
  price : Low scale ∨ ∀ v, area v → Bundle v scale.b ∨ Explicit v scale.b
  valid : Valid (5824/10000) area scale credit

def Band.cost (B : Band) := (4 / (3*B.scale.u) - B.credit.g) * B.cap

def Avoid {ι : Type*} (B : ι → Band) {r : ℕ} (v : Vec r) :=
  safe (α := fun i => (B i).n) (fun i => (B i).area) v

namespace CtriRow

def grant : Credit := ⟨5133/100000,109/5,by norm_num,by norm_num [z],by norm_num,by norm_num⟩

theorem valid : Valid (5824/10000) Area scale grant := by
  refine ⟨by norm_num [scale,grant],fun _ v h => ⟨?_,fun i => ?_⟩⟩
  · norm_num [grant]
    linarith only [bottom v h]
  · norm_num [grant]
    linarith only [lower v h i]

def band : Band := ⟨3,by decide,Area,scale,cap,grant,fit,
  Or.inl low,valid⟩

end CtriRow

namespace CwideRow

def grant : Credit := ⟨427/10000,131/5,by norm_num,by norm_num [z],by norm_num,by norm_num⟩

theorem valid : Valid (5824/10000) Area scale grant := by
  refine ⟨by norm_num [scale,grant],fun _ v h => ⟨?_,fun i => ?_⟩⟩
  · norm_num [grant]
    linarith only [bottom v h]
  · norm_num [grant]
    linarith only [lower v h i]

def band : Band := ⟨5,by decide,Area,scale,cap,grant,fit,
  Or.inr (fun v h => Or.inr (explicit v h)),valid⟩

end CwideRow

namespace CmidRow

def grant : Credit := ⟨69/2500,81/2,by norm_num,by norm_num [z],by norm_num,by norm_num⟩

theorem valid : Valid (5824/10000) Area scale grant := by
  refine ⟨by norm_num [scale,grant],fun _ v h => ⟨?_,fun i => ?_⟩⟩
  · norm_num [grant]
    linarith only [bottom v h]
  · norm_num [grant]
    linarith only [lower v h i]

def band : Band := ⟨5,by decide,Area,scale,cap,grant,fit,
  Or.inr (fun v h => Or.inr (explicit v h)),valid⟩

end CmidRow

namespace CtopRow

def grant : Credit := ⟨69/2500,81/2,by norm_num,by norm_num [z],by norm_num,by norm_num⟩

theorem valid : Valid (5824/10000) Area scale grant := by
  refine ⟨by norm_num [scale,grant],fun _ v h => ⟨?_,fun i => ?_⟩⟩
  · norm_num [grant]
    linarith only [bottom v h]
  · norm_num [grant]
    linarith only [lower v h i]

def band : Band := ⟨5,by decide,Area,scale,cap,grant,fit,
  Or.inr (fun v h => Or.inr (explicit v h)),valid⟩

end CtopRow

namespace CsmallRow

def grant : Credit := ⟨69/2500,81/2,by norm_num,by norm_num [z],by norm_num,by norm_num⟩

theorem valid : Valid (5824/10000) Area scale grant := by
  refine ⟨by norm_num [scale,grant],fun _ v h => ⟨?_,fun i => ?_⟩⟩
  · norm_num [grant]
    linarith only [bottom v h]
  · norm_num [grant]
    linarith only [lower v h i]

def band : Band := ⟨5,by decide,Area,scale,cap,grant,fit,
  Or.inr (fun v h => Or.inr (explicit v h)),valid⟩

end CsmallRow

namespace CtinyRow

def grant : Credit := ⟨69/2500,81/2,by norm_num,by norm_num [z],by norm_num,by norm_num⟩

theorem valid : Valid (5824/10000) Area scale grant := by
  refine ⟨by norm_num [scale,grant],fun _ v h => ⟨?_,fun i => ?_⟩⟩
  · norm_num [grant]
    linarith only [bottom v h]
  · norm_num [grant]
    linarith only [lower v h i]

def band : Band := ⟨5,by decide,Area,scale,cap,grant,fit,
  Or.inr (fun v h => Or.inr (explicit v h)),valid⟩

end CtinyRow

namespace CfoRow

def grant : Credit := ⟨69/2500,81/2,by norm_num,by norm_num [z],by norm_num,by norm_num⟩

theorem valid : Valid (5824/10000) Area scale grant := by
  refine ⟨by norm_num [scale,grant],fun _ v h => ⟨?_,fun i => ?_⟩⟩
  · norm_num [grant]
    linarith only [bottom v h]
  · norm_num [grant]
    linarith only [lower v h i]

def band : Band := ⟨5,by decide,Area,scale,cap,grant,fit,
  Or.inr (fun v h => Or.inr (explicit v h)),valid⟩

end CfoRow

namespace ChiRow

def grant : Credit := ⟨69/2500,81/2,by norm_num,by norm_num [z],by norm_num,by norm_num⟩

theorem valid : Valid (5824/10000) Area scale grant := by
  refine ⟨by norm_num [scale,grant],fun _ v h => ⟨?_,fun i => ?_⟩⟩
  · norm_num [grant]
    linarith only [bottom v h]
  · norm_num [grant]
    linarith only [lower v h i]

def band : Band := ⟨5,by decide,Area,scale,cap,grant,fit,
  Or.inr (fun v h => Or.inr (explicit v h)),valid⟩

end ChiRow

namespace CfeRow

def grant : Credit := ⟨69/2500,81/2,by norm_num,by norm_num [z],by norm_num,by norm_num⟩

theorem valid : Valid (5824/10000) Area scale grant := by
  refine ⟨by norm_num [scale,grant],fun _ v h => ⟨?_,fun i => ?_⟩⟩
  · norm_num [grant]
    linarith only [bottom v h]
  · norm_num [grant]
    linarith only [lower v h i]

def band : Band := ⟨5,by decide,Area,scale,cap,grant,fit,
  Or.inr (fun v h => Or.inr (explicit v h)),valid⟩

end CfeRow

namespace CspRow

def grant : Credit := ⟨69/2500,81/2,by norm_num,by norm_num [z],by norm_num,by norm_num⟩

theorem valid : Valid (5824/10000) Area scale grant := by
  refine ⟨by norm_num [scale,grant],fun _ v h => ⟨?_,fun i => ?_⟩⟩
  · norm_num [grant]
    linarith only [bottom v h]
  · norm_num [grant]
    linarith only [lower v h i]

def band : Band := ⟨5,by decide,Area,scale,cap,grant,fit,
  Or.inr (fun v h => Or.inr (explicit v h)),valid⟩

end CspRow

def short : Fin 10 → Band := ![CtriRow.band,
  CwideRow.band,
  CmidRow.band,
  CtopRow.band,
  CsmallRow.band,
  CtinyRow.band,
  CfoRow.band,
  ChiRow.band,
  CfeRow.band,
  CspRow.band]

set_option maxHeartbeats 800000 in
theorem short_cost : (∑ i, (short i).cost) ≤ 9027/1000000 := by
  norm_num [Fin.sum_univ_succ,short,Band.cost,
    CtriRow.band,CtriRow.scale,CtriRow.cap,CtriRow.grant,
    CwideRow.band,CwideRow.scale,CwideRow.cap,CwideRow.grant,
    CmidRow.band,CmidRow.scale,CmidRow.cap,CmidRow.grant,
    CtopRow.band,CtopRow.scale,CtopRow.cap,CtopRow.grant,
    CsmallRow.band,CsmallRow.scale,CsmallRow.cap,CsmallRow.grant,
    CtinyRow.band,CtinyRow.scale,CtinyRow.cap,CtinyRow.grant,
    CfoRow.band,CfoRow.scale,CfoRow.cap,CfoRow.grant,
    ChiRow.band,ChiRow.scale,ChiRow.cap,ChiRow.grant,
    CfeRow.band,CfeRow.scale,CfeRow.cap,CfeRow.grant,
    CspRow.band,CspRow.scale,CspRow.cap,CspRow.grant]

end WangS2.Regions
end

end

section

/-! Eliminate every obstruction up to five factors using the first ten rows. -/

noncomputable section
namespace WangS2.Regions
open WangS2.Repair WangS7.Poly WangS3.Geometry WangS1.Split

abbrev Digits {r : ℕ} (v : Vec r) := term v (List.finRange r)
abbrev Regular {r : ℕ} (v : Vec r) :=
  Bins.Profile (5824/10000+1/100000) v (List.finRange r)

theorem noThree {r : ℕ} {v : Vec r} (hv : Regular v) (h : Avoid short v) (hr : 3 ≤ r) :
    ¬ (99967/200000 ≤ Digits v 0 + Digits v 1 + 3*Digits v 2/2) := by
  intro hh
  have ha : Digits v 0 ≤ 31/200 := hv.cap 0
  have hc : Digits v 0 + 3*Digits v 1 ≤ 58241/100000 := by
    have hs := hv.cube 1 (by decide)
    simp only [acc_succ,acc_zero] at hs
    unfold Digits
    linarith only [hs]
  apply h 0 hr
  exact ⟨ha,hv.pos 2,by change 116577/200000 ≤ Digits v 0 + Digits v 1 + 5*Digits v 2/2
                        linarith only [hh,ha,hc],
    hv.mono (show 0 ≤ 1 by decide),hv.mono (show 1 ≤ 2 by decide),hc,hh⟩

structure Excluded (v : ℕ → ℝ) : Prop where
  three : ¬ (99967/200000 ≤ v 0 + v 1 + 3*v 2/2)
  wide : ¬ (1661/20000 ≤ v 4 ∧ 99967/200000 ≤ v 0 + v 1 + v 2 + v 3 + 3*v 4/2)
  mid : ¬ (1661/20000 ≤ v 2 ∧ 99967/200000 ≤ v 0 + v 1 + v 2 + 2*v 4 ∧ 99967/200000 ≤ v 0 + v 1 + 3*v 2/2 + v 4 ∧ 1661/20000 ≤ v 3/2 + v 4)
  small : ¬ (99967/200000 ≤ v 0 + v 1 + 3*v 3/2 + 3*v 4/2)
  tiny : ¬ (99967/200000 ≤ v 0 + v 1 + v 2/2 + v 3/2 + 2*v 4)
  fo : ¬ (99967/200000 ≤ v 0 + v 1 + 2*v 2 ∧ 99967/200000 ≤ v 1 + 2*v 2 + v 3 + v 4 ∧ 99967/200000 ≤ v 0 + v 1 + 3*v 2/2 + v 4 ∧ 99967/200000 ≤ v 1 + 3*v 2/2 + v 3 + 2*v 4)
  fe : ¬ (1661/20000 ≤ v 3 + v 4 ∧ 99967/200000 ≤ v 0 + v 1 + v 2 + 3*v 4/2)
  sp : ¬ (99967/200000 ≤ v 1 + 2*v 2 + 3*v 4/2 ∧ 99967/200000 ≤ v 1 + 3*v 2/2 + v 3 + 2*v 4)

theorem noFive {r : ℕ} {v : Vec r} (hv : Regular v) (h : Avoid short v) (hr : 5 ≤ r) :
    Excluded (Digits v) := by
  let w := Digits v
  have hthree := noThree hv h (by omega)
  have hle : w 0 + w 1 + 3*w 2/2 ≤ 99967/200000 := (lt_of_not_ge hthree).le
  have ha : w 0 ≤ 31/200 := hv.cap 0
  have hx : 0 ≤ w 4 := hv.pos 4
  have ho0 : w 1 ≤ w 0 := hv.mono (show 0 ≤ 1 by decide)
  have ho1 : w 2 ≤ w 1 := hv.mono (show 1 ≤ 2 by decide)
  have ho2 : w 3 ≤ w 2 := hv.mono (show 2 ≤ 3 by decide)
  have ho3 : w 4 ≤ w 3 := hv.mono (show 3 ≤ 4 by decide)
  have hc1 : w 0 + 3*w 1 ≤ 58241/100000 := by
    have hs := hv.cube 1 (by decide)
    simp only [acc_succ,acc_zero] at hs
    unfold w Digits
    linarith only [hs]
  have hc3 : w 0 + w 1 + w 2 + 3*w 3 ≤ 58241/100000 := by
    have hs := hv.cube 3 (by decide)
    simp only [acc_succ,acc_zero] at hs
    unfold w Digits
    linarith only [hs]
  refine ⟨hthree,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨u0,u1⟩
    unfold Digits at u0 u1
    have hi : 116577/200000 ≤ w 0 + w 1 + w 2 + w 3 + 5*w 4/2 := by
      change 116577/200000 ≤ term v (List.finRange r) 0 + term v (List.finRange r) 1 + term v (List.finRange r) 2 + term v (List.finRange r) 3 + 5*term v (List.finRange r) 4/2
      linarith only [u0, u1]
    exact h 1 hr ⟨ha,hx,hi,ho0,ho1,ho2,ho3,hc1,hc3,u0,u1,hle⟩
  · rintro ⟨u0,u1,u2,u3⟩
    unfold Digits at u0 u1 u2 u3
    have hi : 116577/200000 ≤ w 0 + w 1 + w 2 + w 3 + 5*w 4/2 := by
      change 116577/200000 ≤ term v (List.finRange r) 0 + term v (List.finRange r) 1 + term v (List.finRange r) 2 + term v (List.finRange r) 3 + 5*term v (List.finRange r) 4/2
      linarith only [ho3, u1, u3]
    rcases le_total (w 4) (33/500) with hside|hside
    · exact h 2 hr ⟨ha,hx,hi,ho0,ho1,ho2,ho3,hc1,hc3,u0,u1,u2,u3,hle,hside⟩
    · exact h 3 hr ⟨ha,hx,hi,ho0,ho1,ho2,ho3,hc1,hc3,u0,u1,u2,u3,hle,hside⟩
  · intro u0
    unfold Digits at u0
    have hi : 116577/200000 ≤ w 0 + w 1 + w 2 + w 3 + 5*w 4/2 := by
      change 116577/200000 ≤ term v (List.finRange r) 0 + term v (List.finRange r) 1 + term v (List.finRange r) 2 + term v (List.finRange r) 3 + 5*term v (List.finRange r) 4/2
      linarith only [ha, ho2, hc1, hc3, u0]
    exact h 4 hr ⟨ha,hx,hi,ho0,ho1,ho2,ho3,hc1,hc3,u0,hle⟩
  · intro u0
    unfold Digits at u0
    have hi : 116577/200000 ≤ w 0 + w 1 + w 2 + w 3 + 5*w 4/2 := by
      change 116577/200000 ≤ term v (List.finRange r) 0 + term v (List.finRange r) 1 + term v (List.finRange r) 2 + term v (List.finRange r) 3 + 5*term v (List.finRange r) 4/2
      linarith only [ha, ho2, ho3, hc1, u0]
    exact h 5 hr ⟨ha,hx,hi,ho0,ho1,ho2,ho3,hc1,hc3,u0,hle⟩
  · rintro ⟨u0,u1,u2,u3⟩
    unfold Digits at u0 u1 u2 u3
    have hi : 116577/200000 ≤ w 0 + w 1 + w 2 + w 3 + 5*w 4/2 := by
      change 116577/200000 ≤ term v (List.finRange r) 0 + term v (List.finRange r) 1 + term v (List.finRange r) 2 + term v (List.finRange r) 3 + 5*term v (List.finRange r) 4/2
      linarith only [ho0, ho1, hc3, u2, u3]
    rcases le_total (w 0 + w 1 + w 2) (52/125) with hside|hside
    · exact h 6 hr ⟨ha,hx,hi,ho0,ho1,ho2,ho3,hc1,hc3,u0,u1,u2,u3,hle,hside⟩
    · exact h 7 hr ⟨ha,hx,hi,ho0,ho1,ho2,ho3,hc1,hc3,u0,u1,u2,u3,hle,hside⟩
  · rintro ⟨u0,u1⟩
    unfold Digits at u0 u1
    have hi : 116577/200000 ≤ w 0 + w 1 + w 2 + w 3 + 5*w 4/2 := by
      change 116577/200000 ≤ term v (List.finRange r) 0 + term v (List.finRange r) 1 + term v (List.finRange r) 2 + term v (List.finRange r) 3 + 5*term v (List.finRange r) 4/2
      linarith only [u0, u1]
    exact h 8 hr ⟨ha,hx,hi,ho0,ho1,ho2,ho3,hc1,hc3,u0,u1,hle⟩
  · rintro ⟨u0,u1⟩
    unfold Digits at u0 u1
    have hi : 116577/200000 ≤ w 0 + w 1 + w 2 + w 3 + 5*w 4/2 := by
      change 116577/200000 ≤ term v (List.finRange r) 0 + term v (List.finRange r) 1 + term v (List.finRange r) 2 + term v (List.finRange r) 3 + 5*term v (List.finRange r) 4/2
      linarith only [ho0, ho1, hc3, u0, u1]
    exact h 9 hr ⟨ha,hx,hi,ho0,ho1,ho2,ho3,hc1,hc3,u0,u1,hle⟩

theorem pack3 {v : Vec 3} {ν : ℝ} (hn : 333/1000 ≤ ν) (hu : ν ≤ 1/2)
    (hv : Regular v) (hs : Avoid short v)
    (hi : Obstruction v (List.finRange 3) 0 2) :
    Packed v (List.finRange 3) 0 ν := by
  by_contra hb
  have he : List.finRange 3 = [0,1,2] := by decide
  rw [he] at hb
  unfold Obstruction at hi
  have hc1 := hv.cube 1 (by decide)
  simp only [acc_succ,acc_zero] at hi hc1
  apply Tri.impossible (v := v) (a := 0) (b := 1) (c := 2) (ν := ν)
  refine ⟨hn,
    hu,
    hv.cap 0,
    hv.pos 2,
    ?_,
    hv.mono (show 0 ≤ 1 by decide),
    hv.mono (show 1 ≤ 2 by decide),
    ?_,
    hb,
    noThree hv hs le_rfl⟩
  · simp [term,he] at hi
    linarith only [hi]
  · simp [term,he] at hc1
    linarith only [hc1]

theorem pack5 {v : Vec 5} {ν : ℝ} (hn : 333/1000 ≤ ν) (hu : ν ≤ 1/2)
    (hv : Regular v) (hs : Avoid short v)
    (hi : Obstruction v (List.finRange 5) 0 4) :
    Packed v (List.finRange 5) 0 ν := by
  by_contra hb
  have he : List.finRange 5 = [0,1,2,3,4] := by decide
  rw [he] at hb
  unfold Obstruction at hi
  have hc1 := hv.cube 1 (by decide)
  have hc3 := hv.cube 3 (by decide)
  have ex := noFive hv hs le_rfl
  simp only [acc_succ,acc_zero] at hi hc1 hc3
  apply Pent.impossible (v := v) (a := 0) (b := 1) (c := 2) (d := 3) (e := 4) (ν := ν)
  refine ⟨hn,
    hu,
    hv.cap 0,
    hv.pos 4,
    ?_,
    hv.mono (show 0 ≤ 1 by decide),
    hv.mono (show 1 ≤ 2 by decide),
    hv.mono (show 2 ≤ 3 by decide),
    hv.mono (show 3 ≤ 4 by decide),
    ?_,
    ?_,
    hb,
    ex.three,
    ex.wide,
    ex.mid,
    ex.small,
    ex.tiny,
    ex.fo,
    ex.fe,
    ex.sp⟩
  · simp [term,he] at hi
    linarith only [hi]
  · simp [term,he] at hc1
    linarith only [hc1]
  · simp [term,he] at hc3
    linarith only [hc3]

end WangS2.Regions
end

end
