import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Feasible

section

/-! Finite cases for the three capacity constraints. Each successful
placement is witnessed by a permutation of the original list. -/

noncomputable section
namespace WangS3.Geometry
open WangS1.Split

variable {α : Type*} {v : α → ℝ} {m ν : ℝ}

structure SixRange (v : α → ℝ) (a b c d e f : α) (m ν : ℝ) : Prop where
  hm : 899/10000 ≤ m
  hu : m ≤ 25/128
  hn : 333/1000 ≤ ν
  hv : ν ≤ 1/2
  ha : v a ≤ 9/100
  hx : 0 ≤ v f
  hi : 116577/200000 ≤ m + v a + v b + v c + v d + v e + 5*v f/2
  ho0 : v b ≤ v a
  ho1 : v c ≤ v b
  ho2 : v d ≤ v c
  ho3 : v e ≤ v d
  ho4 : v f ≤ v e
  hc0 : m + 3*v a ≤ 233/400
  hc2 : m + v a + v b + 3*v c ≤ 233/400
  hc4 : m + v a + v b + v c + v d + 3*v e ≤ 233/400
  block : ¬ Packed v [a,b,c,d,e,f] m ν
  wide : ¬ (1661/20000 ≤ v d)
  thin : ¬ (99967/200000 ≤ m + v b + v c + 2*v d)
  big : ¬ (1661/20000 ≤ v e/2 + v f)
  cross : ¬ (1661/20000 ≤ v b ∧ 23/625 ≤ v f ∧ v c ≤ 8/125)
  trip : ¬ (1661/20000 ≤ v c ∧ 23/625 ≤ v f)
  low : ¬ (1661/20000 ≤ v a ∧ 4/25 ≤ m ∧ 9/250 ≤ v f ∧ v b ≤ 8/125)
  high : ¬ (99967/200000 ≤ m + v a + v b + v c + v d + v f ∧ 1661/20000 ≤ v d + v f/2)
  mid : ¬ (99967/200000 ≤ m + v a + v b + v c + v d + v f ∧ 1661/20000 ≤ v b ∧ 7/20 ≤ m + v a + v b)
  tri : ¬ (99967/200000 ≤ m + v a + v b + v c + v e + v f)
  top : ¬ (97/500 ≤ m ∧ 13/200 ≤ v d ∧ 273/500 ≤ m + v a + v b + v c + v d + v e + v f)

variable {a b c d e f : α}

set_option maxHeartbeats 1000000 in
theorem SixRange.case1 (r : SixRange v a b c d e f m ν)
    (h16 : ν < m + v b + v d + v e + v f + 27/200000)
    (h22 : ν < m + v a + v b + v d + 27/200000)
    (h27 : 49997/100000 < ν + v b/2 + v c/2 + v f)
    (h30 : 1661/20000 < v b)
    (h33 : 1661/20000 < v d + v f)
    (h35 : 8/125 < v c) : False := by
  by_cases h43 : ν + v b/2 + v d/2 + v f ≤ 49997/100000
  · by_cases h44 : m + v a + v b + v f + 27/200000 ≤ ν
    · by_cases h45 : m + v b + v c + v d + 27/200000 ≤ ν
      · refine excluded r.block [b,c,d] [f] [a,e] []
          ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[a,e]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
        all_goals simp only [mass_cons,mass_nil]
        · linarith only [h45]
        · linarith only [r.ha, r.ho0, r.ho4, r.hc4, h22, h27, h35]
        · linarith only [r.ho0, r.ho4, r.hc4, h16, h22, h30, h35]
      have h45 : ν < m + v b + v c + v d + 27/200000 := lt_of_not_ge h45
      refine excluded r.block [a,c,e] [f] [b,d] []
        (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[b,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b,d]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.ho0, r.ho4, r.hc4, h16, h27, h30, h33]
      · linarith only [r.ho0, r.ho2, r.ho4, r.hc4, h16, h27]
      · linarith only [h43]
    have h44 : ν < m + v a + v b + v f + 27/200000 := lt_of_not_ge h44
    refine excluded r.block [a,c,e] [f] [b,d] []
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[b,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b,d]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho0, r.ho4, r.hc4, h16, h27, h30, h33]
    · linarith only [r.ha, r.ho0, r.ho2, r.ho4, r.hc2, r.hc4, h27, h44]
    · linarith only [h43]
  have h43 : 49997/100000 < ν + v b/2 + v d/2 + v f := lt_of_not_ge h43
  by_cases h49 : m + v a + v b + v e + 27/200000 ≤ ν
  · refine excluded r.block [a,b,e] [d,f] [] [c]
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[c,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[c]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h49]
    · linarith only [r.ho0, r.ho4, r.hc4, h16, h27, h30]
    · linarith only [r.ho0, r.ho2, r.ho4, r.hc4, h16, h30]
  have h49 : ν < m + v a + v b + v e + 27/200000 := lt_of_not_ge h49
  apply r.mid
  refine ⟨?_ ,?_ ,?_ ⟩
  · linarith only [r.ho0, r.ho4, r.hc4, h16, h35, h43, h49]
  · linarith only [h30]
  · linarith only [r.ha, r.ho0, r.ho4, r.hc4, h16, h35, h43, h49]

set_option maxHeartbeats 1000000 in
theorem SixRange.case2 (r : SixRange v a b c d e f m ν)
    (h16 : ν < m + v b + v d + v e + v f + 27/200000)
    (h22 : ν < m + v a + v b + v d + 27/200000)
    (h27 : 49997/100000 < ν + v b/2 + v c/2 + v f)
    (h30 : 1661/20000 < v b)
    (h33 : 1661/20000 < v d + v f) : False := by
  by_cases h35 : v c ≤ 8/125
  · by_cases h36 : 23/625 ≤ v f
    · apply r.cross
      refine ⟨?_ ,?_ ,?_ ⟩
      · linarith only [h30]
      · linarith only [h36]
      · linarith only [h35]
    have h36 : v f < 23/625 := lt_of_not_ge h36
    by_cases h38 : m + v b + v c + v d + 27/200000 ≤ ν
    · refine excluded r.block [b,c,d] [a] [] [e,f]
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c (List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h38]
      · linarith only [r.ho0, r.ho2, r.hc4, h16, h27, h30, h33, h36]
      · linarith only [r.hu, r.ha, r.ho0, r.ho2, r.ho4, r.hc4, h16, h36]
    have h38 : ν < m + v b + v c + v d + 27/200000 := lt_of_not_ge h38
    by_cases h40 : 7/20 ≤ m + v a + v b
    · apply r.mid
      refine ⟨?_ ,?_ ,?_ ⟩
      · linarith only [r.ho0, h27, h30, h35, h38]
      · linarith only [h30]
      · linarith only [h40]
    have h40 : m + v a + v b < 7/20 := lt_of_not_ge h40
    refine excluded r.block [a,b,f] [c] [d] [e]
      (List.Perm.cons a (List.Perm.cons b (List.perm_middle (a:=f) (l₁:=[c,d,e]) (l₂:=[])))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho0, r.ho4, r.hc4, h27, h35, h38, h40]
    · linarith only [r.ho0, r.ho2, r.ho4, r.hc4, h27, h30, h35, h38]
    · linarith only [r.ho0, r.ho2, h30, h35, h38, h40]
  have h35 : 8/125 < v c := lt_of_not_ge h35
  exact r.case1 h16 h22 h27 h30 h33 h35

set_option maxHeartbeats 1000000 in
theorem SixRange.case3 (r : SixRange v a b c d e f m ν)
    (h16 : ν < m + v b + v d + v e + v f + 27/200000)
    (h22 : ν < m + v a + v b + v d + 27/200000)
    (h27 : 49997/100000 < ν + v b/2 + v c/2 + v f)
    (h30 : 1661/20000 < v b)
    (h32 : m + v b + v c + v e + 27/200000 ≤ ν) : False := by
  by_cases h33 : v d + v f ≤ 1661/20000
  · refine excluded r.block [b,c,e] [a] [] [d,f]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c (List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[f])))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h32]
    · linarith only [h33]
    · linarith only [r.hu, r.ha, r.ho0, r.ho2, r.ho3, r.ho4, r.hc4, h16]
  have h33 : 1661/20000 < v d + v f := lt_of_not_ge h33
  exact r.case2 h16 h22 h27 h30 h33

set_option maxHeartbeats 1000000 in
theorem SixRange.case4 (r : SixRange v a b c d e f m ν)
    (h16 : ν < m + v b + v d + v e + v f + 27/200000)
    (h22 : ν < m + v a + v b + v d + 27/200000)
    (h27 : 49997/100000 < ν + v b/2 + v c/2 + v f)
    (h30 : 1661/20000 < v b) : False := by
  by_cases h32 : m + v b + v c + v e + 27/200000 ≤ ν
  · exact r.case3 h16 h22 h27 h30 h32
  have h32 : ν < m + v b + v c + v e + 27/200000 := lt_of_not_ge h32
  apply r.tri
  · linarith only [r.ho0, r.ho3, r.ho4, r.hc2, r.hc4, h27, h30, h32]

set_option maxHeartbeats 1000000 in
theorem SixRange.case5 (r : SixRange v a b c d e f m ν)
    (h16 : ν < m + v b + v d + v e + v f + 27/200000)
    (h22 : ν < m + v a + v b + v d + 27/200000)
    (h27 : 49997/100000 < ν + v b/2 + v c/2 + v f)
    (h29 : m + v c + v d + v e + v f + 27/200000 ≤ ν) : False := by
  by_cases h30 : v b ≤ 1661/20000
  · refine excluded r.block [c,d,e,f] [a] [] [b]
      ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a,b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a,b]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a,b]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h29]
    · linarith only [h30]
    · linarith only [r.hu, r.ha, r.ho2, r.ho3, r.ho4, r.hc4, h16, h30]
  have h30 : 1661/20000 < v b := lt_of_not_ge h30
  exact r.case4 h16 h22 h27 h30

set_option maxHeartbeats 1000000 in
theorem SixRange.case6 (r : SixRange v a b c d e f m ν)
    (h16 : ν < m + v b + v d + v e + v f + 27/200000)
    (h20 : 49997/100000 < ν + v b + v e)
    (h22 : ν < m + v a + v b + v d + 27/200000)
    (h27 : 49997/100000 < ν + v b/2 + v c/2 + v f)
    (h29 : ν < m + v c + v d + v e + v f + 27/200000) : False := by
  by_cases h53 : m + v b + v c + v d + 27/200000 ≤ ν
  · refine excluded r.block [b,c,d] [e] [a] [f]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[f])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h53]
    · linarith only [r.ho4, r.hc4, h22, h27, h29]
    · linarith only [r.hu, r.ho2, r.ho4, r.hc4, h16, h20, h22, h29]
  have h53 : ν < m + v b + v c + v d + 27/200000 := lt_of_not_ge h53
  by_cases h55 : 1661/20000 ≤ v d + v f/2
  · apply r.high
    refine ⟨?_ ,?_ ⟩
    · linarith only [r.ho0, h22, h27, h53]
    · linarith only [h55]
  have h55 : v d + v f/2 < 1661/20000 := lt_of_not_ge h55
  by_cases h57 : m + v b + v c + v e + 27/200000 ≤ ν
  · by_cases h58 : ν + v d + v f ≤ 49997/100000
    · refine excluded r.block [b,c,e] [d,f] [] [a]
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[a]) (l₂:=[])))))))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h57]
      · linarith only [r.ho4, r.hc4, h16, h27, h29]
      · linarith only [h58]
    have h58 : 49997/100000 < ν + v d + v f := lt_of_not_ge h58
    refine excluded r.block [a,b,e] [c] [f] [d]
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[c,d]) (l₂:=[f])).trans (List.Perm.cons e (List.Perm.cons c (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ho0, r.ho4, r.hc4, h29, h53, h55, h58]
    · linarith only [h55]
    · linarith only [r.hu, r.ho0, r.ho1, r.ho4, r.hc4, h16, h22, h55]
  have h57 : ν < m + v b + v c + v e + 27/200000 := lt_of_not_ge h57
  apply r.tri
  · linarith only [r.ho0, r.ho1, h27, h57]

set_option maxHeartbeats 1000000 in
theorem SixRange.case7 (r : SixRange v a b c d e f m ν)
    (h16 : ν < m + v b + v d + v e + v f + 27/200000)
    (h20 : 49997/100000 < ν + v b + v e)
    (h22 : ν < m + v a + v b + v d + 27/200000)
    (h27 : 49997/100000 < ν + v b/2 + v c/2 + v f) : False := by
  by_cases h29 : m + v c + v d + v e + v f + 27/200000 ≤ ν
  · exact r.case5 h16 h22 h27 h29
  have h29 : ν < m + v c + v d + v e + v f + 27/200000 := lt_of_not_ge h29
  exact r.case6 h16 h20 h22 h27 h29

set_option maxHeartbeats 1000000 in
theorem SixRange.case8 (r : SixRange v a b c d e f m ν)
    (h7 : 49997/100000 < ν + v a + v e)
    (h16 : ν < m + v b + v d + v e + v f + 27/200000)
    (h20 : 49997/100000 < ν + v b + v e)
    (h22 : ν < m + v a + v b + v d + 27/200000)
    (h26 : v b/2 + v c/2 ≤ 1661/20000) : False := by
  by_cases h27 : ν + v b/2 + v c/2 + v f ≤ 49997/100000
  · refine excluded r.block [a,d,e] [f] [b,c] []
      (List.Perm.cons a ((List.perm_middle (a:=d) (l₁:=[b,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[b,c]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b,c]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ha, r.ho2, r.ho3, r.hc4, h7, h20]
    · linarith only [h26]
    · linarith only [h27]
  have h27 : 49997/100000 < ν + v b/2 + v c/2 + v f := lt_of_not_ge h27
  exact r.case7 h16 h20 h22 h27

set_option maxHeartbeats 1000000 in
theorem SixRange.case9 (r : SixRange v a b c d e f m ν)
    (h7 : 49997/100000 < ν + v a + v e)
    (h16 : ν < m + v b + v d + v e + v f + 27/200000)
    (h20 : 49997/100000 < ν + v b + v e)
    (h22 : ν < m + v a + v b + v d + 27/200000) : False := by
  by_cases h26 : v b/2 + v c/2 ≤ 1661/20000
  · exact r.case8 h7 h16 h20 h22 h26
  have h26 : 1661/20000 < v b/2 + v c/2 := lt_of_not_ge h26
  by_cases h62 : m + v a + v b + v f + 27/200000 ≤ ν
  · refine excluded r.block [a,b,f] [c,e] [] [d]
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=f) (l₁:=[c,d,e]) (l₂:=[])).trans (List.Perm.cons f (List.Perm.cons c (List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h62]
    · linarith only [r.ho2, r.ho4, r.hc4, h7, h16]
    · linarith only [r.ho0, r.ho4, r.hc4, h7, h16, h26]
  have h62 : ν < m + v a + v b + v f + 27/200000 := lt_of_not_ge h62
  by_cases h64 : v c/2 + v d/2 + v f/2 ≤ 1661/20000
  · by_cases h65 : m + v b + v c + v f + 27/200000 ≤ ν
    · refine excluded r.block [b,c,f] [e] [a,d] []
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=f) (l₁:=[a,d,e]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h65]
      · linarith only [r.ha, r.ho0, r.hc2, r.hc4, h7, h26, h62, h64]
      · linarith only [r.ha, r.ho0, r.ho4, r.hc2, r.hc4, h16, h26, h62]
    have h65 : ν < m + v b + v c + v f + 27/200000 := lt_of_not_ge h65
    apply r.tri
    · linarith only [h7, h65]
  have h64 : 1661/20000 < v c/2 + v d/2 + v f/2 := lt_of_not_ge h64
  refine excluded r.block [b,c,e] [a] [f] [d]
    ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[f])).trans (List.Perm.cons e (List.Perm.cons a (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))))) ?_ ?_ (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho4, r.hc4, h7, h16, h64]
  · linarith only [r.ha, r.ho0, r.ho4, r.hc2, r.hc4, h7, h26, h62]
  · linarith only [r.ha, r.ho0, r.ho4, r.hc2, r.hc4, h16, h26, h62]

set_option maxHeartbeats 1000000 in
theorem SixRange.case10 (r : SixRange v a b c d e f m ν)
    (h1 : v e/2 + v f < 1661/20000)
    (h7 : 49997/100000 < ν + v a + v e)
    (h16 : ν < m + v b + v d + v e + v f + 27/200000)
    (h20 : 49997/100000 < ν + v b + v e) : False := by
  by_cases h22 : m + v a + v b + v d + 27/200000 ≤ ν
  · by_cases h23 : ν + v c + v e ≤ 49997/100000
    · refine excluded r.block [a,b,f] [c,e] [] [d]
        (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=f) (l₁:=[c,d,e]) (l₂:=[])).trans (List.Perm.cons f (List.Perm.cons c (List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.ho3, r.ho4, h22]
      · linarith only [r.ho2, r.ho4, r.hc4, h7, h16]
      · linarith only [h23]
    have h23 : 49997/100000 < ν + v c + v e := lt_of_not_ge h23
    refine excluded r.block [a,b,d] [c] [e] [f]
      (List.Perm.cons a (List.Perm.cons b (List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h22]
    · linarith only [h1]
    · linarith only [r.hu, r.ho0, r.ho1, r.ho2, r.ho3, r.ho4, r.hc4, h16]
  have h22 : ν < m + v a + v b + v d + 27/200000 := lt_of_not_ge h22
  exact r.case9 h7 h16 h20 h22

set_option maxHeartbeats 1000000 in
theorem SixRange.case11 (r : SixRange v a b c d e f m ν)
    (h1 : v e/2 + v f < 1661/20000)
    (h3 : m + v a + v d + v f + 27/200000 ≤ ν)
    (h7 : 49997/100000 < ν + v a + v e)
    (h16 : ν < m + v b + v d + v e + v f + 27/200000) : False := by
  by_cases h20 : ν + v b + v e ≤ 49997/100000
  · refine excluded r.block [a,d,f] [b,e] [] [c]
      (List.Perm.cons a ((List.perm_middle (a:=d) (l₁:=[b,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=f) (l₁:=[b,c,e]) (l₂:=[])).trans (List.Perm.cons f (List.Perm.cons b (List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h3]
    · linarith only [r.ho4, r.hc4, h7, h16]
    · linarith only [h20]
  have h20 : 49997/100000 < ν + v b + v e := lt_of_not_ge h20
  exact r.case10 h1 h7 h16 h20

set_option maxHeartbeats 1000000 in
theorem SixRange.case12 (r : SixRange v a b c d e f m ν)
    (h1 : v e/2 + v f < 1661/20000)
    (h3 : m + v a + v d + v f + 27/200000 ≤ ν)
    (h6 : v c ≤ 1661/20000)
    (h7 : 49997/100000 < ν + v a + v e)
    (h15 : ν + v a ≤ 49997/100000) : False := by
  by_cases h16 : m + v b + v d + v e + v f + 27/200000 ≤ ν
  · by_cases h17 : m + v a + v b + v d + v f + 27/200000 ≤ ν
    · refine excluded r.block [a,b,d,f] [] [c,e] []
        (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[c,e]) (l₂:=[])))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h17]
      · linarith only [r.hm, r.ho0, r.ho1, r.ho3, r.hc4, h6]
      · linarith only [r.ho0, r.ho1, r.ho2, r.ho3, h15]
    have h17 : ν < m + v a + v b + v d + v f + 27/200000 := lt_of_not_ge h17
    refine excluded r.block [b,d,e,f] [a] [] [c]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[a,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a,c]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a,c]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h16]
    · linarith only [h6]
    · linarith only [h15]
  have h16 : ν < m + v b + v d + v e + v f + 27/200000 := lt_of_not_ge h16
  exact r.case11 h1 h3 h7 h16

set_option maxHeartbeats 1000000 in
theorem SixRange.case13 (r : SixRange v a b c d e f m ν)
    (h6 : v c ≤ 1661/20000)
    (h69 : ν < m + v a + v b + v d + v e + v f + 27/200000)
    (h71 : ν + v e/2 ≤ 49997/100000)
    (h72 : m + v a + v b + v d + v e + 27/200000 ≤ ν)
    (h73 : ν < m + v a + v b + v c + v d + 27/200000) : False := by
  by_cases h81 : ν + v f ≤ 49997/100000
  · refine excluded r.block [a,b,d,e] [f] [] [c]
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[c]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h72]
    · linarith only [h6]
    · linarith only [h81]
  have h81 : 49997/100000 < ν + v f := lt_of_not_ge h81
  by_cases h83 : v c + v f/2 ≤ 1661/20000
  · refine excluded r.block [a,b,d,e] [] [f] [c]
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[c]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ha, r.ho0, r.ho2, r.ho4, r.hc4, h73, h81]
    · linarith only [h83]
    · linarith only [r.ho4, h71]
  have h83 : 1661/20000 < v c + v f/2 := lt_of_not_ge h83
  by_cases h85 : m + v a + v b + v c + v e + 27/200000 ≤ ν
  · by_cases h86 : v d + v f/2 ≤ 1661/20000
    · refine excluded r.block [a,b,c,e] [] [f] [d]
        (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h85]
      · linarith only [h86]
      · linarith only [r.ho4, r.hc4, h69, h83]
    have h86 : 1661/20000 < v d + v f/2 := lt_of_not_ge h86
    apply r.high
    refine ⟨?_ ,?_ ⟩
    · linarith only [h73, h81]
    · linarith only [h86]
  have h85 : ν < m + v a + v b + v c + v e + 27/200000 := lt_of_not_ge h85
  apply r.tri
  · linarith only [h81, h85]

set_option maxHeartbeats 1000000 in
theorem SixRange.case14 (r : SixRange v a b c d e f m ν)
    (h1 : v e/2 + v f < 1661/20000)
    (h6 : v c ≤ 1661/20000)
    (h69 : ν < m + v a + v b + v d + v e + v f + 27/200000)
    (h71 : ν + v e/2 ≤ 49997/100000)
    (h72 : m + v a + v b + v d + v e + 27/200000 ≤ ν)
    (h73 : ν < m + v a + v b + v c + v d + 27/200000) : False := by
  by_cases h77 : ν + v c/2 + v f/2 ≤ 49997/100000
  · by_cases h78 : ν + v d ≤ 49997/100000
    · refine excluded r.block [a,b,d,e] [] [c,f] []
        (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h72]
      · linarith only [r.ho4, h1, h6]
      · linarith only [h77]
    have h78 : 49997/100000 < ν + v d := lt_of_not_ge h78
    refine excluded r.block [a,b,d,e] [] [c,f] []
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h72]
    · linarith only [r.hm, r.ho0, r.ho1, r.ho4, r.hc4, h6, h73, h78]
    · linarith only [h77]
  have h77 : 49997/100000 < ν + v c/2 + v f/2 := lt_of_not_ge h77
  exact r.case13 h6 h69 h71 h72 h73

set_option maxHeartbeats 1000000 in
theorem SixRange.case15 (r : SixRange v a b c d e f m ν)
    (h1 : v e/2 + v f < 1661/20000)
    (h6 : v c ≤ 1661/20000)
    (h69 : ν < m + v a + v b + v d + v e + v f + 27/200000)
    (h71 : ν + v e/2 ≤ 49997/100000)
    (h72 : m + v a + v b + v d + v e + 27/200000 ≤ ν) : False := by
  by_cases h73 : m + v a + v b + v c + v d + 27/200000 ≤ ν
  · by_cases h74 : ν + v f ≤ 49997/100000
    · refine excluded r.block [a,b,c,d] [f] [] [e]
        (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[e]) (l₂:=[])))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h73]
      · linarith only [r.hi, r.hc4, h1]
      · linarith only [h74]
    have h74 : 49997/100000 < ν + v f := lt_of_not_ge h74
    refine excluded r.block [a,b,c,d] [] [e] [f]
      (List.Perm.refl _) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h73]
    · linarith only [h1]
    · linarith only [h71]
  have h73 : ν < m + v a + v b + v c + v d + 27/200000 := lt_of_not_ge h73
  exact r.case14 h1 h6 h69 h71 h72 h73

set_option maxHeartbeats 1000000 in
theorem SixRange.case16 (r : SixRange v a b c d e f m ν)
    (h72 : ν < m + v a + v b + v d + v e + 27/200000)
    (h95 : 49997/100000 < ν + v b/2 + v d/2)
    (h98 : 49997/100000 < ν + v b/2 + v f/2)
    (h101 : 1661/20000 < v b/2 + v f)
    (h103 : 8/125 < v c) : False := by
  by_cases h107 : 99967/200000 ≤ m + v a + v b + v c + v d + v f
  · by_cases h108 : v d + v f/2 ≤ 1661/20000
    · refine excluded r.block [a,b,c] [e] [f] [d]
        (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.ha, r.ho0, r.ho3, r.ho4, r.hc4, h95, h101]
      · linarith only [h108]
      · linarith only [r.ha, r.ho0, r.ho4, r.hc4, h72, h101, h103]
    have h108 : 1661/20000 < v d + v f/2 := lt_of_not_ge h108
    apply r.high
    refine ⟨?_ ,?_ ⟩
    · linarith only [h107]
    · linarith only [h108]
  have h107 : m + v a + v b + v c + v d + v f < 99967/200000 := lt_of_not_ge h107
  by_cases h111 : v d + v f/2 ≤ 1661/20000
  · refine excluded r.block [a,b,c] [e] [f] [d]
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ha, r.ho0, r.ho3, r.ho4, h95, h101, h107]
    · linarith only [h111]
    · linarith only [r.ho4, r.hc4, h72, h103, h107]
  have h111 : 1661/20000 < v d + v f/2 := lt_of_not_ge h111
  by_cases h113 : m + v a + v b + v d + v f + 27/200000 ≤ ν
  · refine excluded r.block [a,b,d,f] [] [c,e] []
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[c,e]) (l₂:=[])))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h113]
    · linarith only [r.ha, r.ho0, r.ho4, r.hc4, h72, h98, h107]
    · linarith only [r.ha, r.ho0, r.ho2, r.hc4, h72, h101, h107, h111]
  have h113 : ν < m + v a + v b + v d + v f + 27/200000 := lt_of_not_ge h113
  refine excluded r.block [a,b,e,f] [d] [] [c]
    (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[c,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[c,d]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ha, r.ho0, r.ho4, r.hc4, h98, h103, h111]
  · linarith only [r.ha, r.ho0, r.hc4, h72, h98, h107, h113]
  · linarith only [r.ho2, h107, h113]

set_option maxHeartbeats 1000000 in
theorem SixRange.case17 (r : SixRange v a b c d e f m ν)
    (h72 : ν < m + v a + v b + v d + v e + 27/200000)
    (h95 : 49997/100000 < ν + v b/2 + v d/2)
    (h98 : 49997/100000 < ν + v b/2 + v f/2)
    (h101 : 1661/20000 < v b/2 + v f) : False := by
  by_cases h103 : v c ≤ 8/125
  · by_cases h104 : 1661/20000 ≤ v b
    · apply r.cross
      refine ⟨?_ ,?_ ,?_ ⟩
      · linarith only [h104]
      · linarith only [r.ha, r.ho0, h101]
      · linarith only [h103]
    have h104 : v b < 1661/20000 := lt_of_not_ge h104
    refine excluded r.block [a,c,d,f] [e] [] [b]
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=f) (l₁:=[b,e]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=e) (l₁:=[b]) (l₂:=[]))))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho4, r.hc4, h98, h101, h104]
    · linarith only [h104]
    · linarith only [r.hu, r.ha, r.ho2, r.ho3, r.hc4, h72, h104]
  have h103 : 8/125 < v c := lt_of_not_ge h103
  exact r.case16 h72 h95 h98 h101 h103

set_option maxHeartbeats 1000000 in
theorem SixRange.case18 (r : SixRange v a b c d e f m ν)
    (h72 : ν < m + v a + v b + v d + v e + 27/200000)
    (h95 : 49997/100000 < ν + v b/2 + v d/2)
    (h97 : m + v a + v c + v d + v e + 27/200000 ≤ ν)
    (h98 : 49997/100000 < ν + v b/2 + v f/2)
    (h100 : ν + v b/2 ≤ 49997/100000) : False := by
  by_cases h101 : v b/2 + v f ≤ 1661/20000
  · refine excluded r.block [a,c,d,e] [] [b] [f]
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[b]) (l₂:=[f]))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h97]
    · linarith only [h101]
    · linarith only [h100]
  have h101 : 1661/20000 < v b/2 + v f := lt_of_not_ge h101
  exact r.case17 h72 h95 h98 h101

set_option maxHeartbeats 1000000 in
theorem SixRange.case19 (r : SixRange v a b c d e f m ν)
    (h72 : ν < m + v a + v b + v d + v e + 27/200000)
    (h90 : v a/2 + v c/2 ≤ 1661/20000)
    (h95 : 49997/100000 < ν + v b/2 + v d/2)
    (h97 : m + v a + v c + v d + v e + 27/200000 ≤ ν)
    (h98 : 49997/100000 < ν + v b/2 + v f/2) : False := by
  by_cases h100 : ν + v b/2 ≤ 49997/100000
  · exact r.case18 h72 h95 h97 h98 h100
  have h100 : 49997/100000 < ν + v b/2 := lt_of_not_ge h100
  by_cases h116 : 99967/200000 ≤ m + v a + v b + v c + v d + v f
  · by_cases h117 : 1661/20000 ≤ v b
    · apply r.mid
      refine ⟨?_ ,?_ ,?_ ⟩
      · linarith only [h116]
      · linarith only [h117]
      · linarith only [r.ha, r.ho0, r.ho2, r.hc4, h72, h90, h100]
    have h117 : v b < 1661/20000 := lt_of_not_ge h117
    refine excluded r.block [a,c,d,f] [e] [] [b]
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=f) (l₁:=[b,e]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=e) (l₁:=[b]) (l₂:=[]))))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ha, r.ho2, r.ho4, r.hc2, r.hc4, h72, h100]
    · linarith only [h117]
    · linarith only [r.hu, r.ha, r.ho2, r.hc4, h72, h100, h117]
  have h116 : m + v a + v b + v c + v d + v f < 99967/200000 := lt_of_not_ge h116
  by_cases h120 : m + v a + v b + v e + v f + 27/200000 ≤ ν
  · refine excluded r.block [a,b,e,f] [] [c] [d]
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[c,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[c,d]) (l₂:=[])))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h120]
    · linarith only [r.ha, r.hi, r.ho0, r.ho2, r.hc4, h72, h100, h116]
    · linarith only [r.hu, r.ha, r.hi, r.ho0, r.ho2, r.hc4, h72, h116]
  have h120 : ν < m + v a + v b + v e + v f + 27/200000 := lt_of_not_ge h120
  apply r.cross
  refine ⟨?_ ,?_ ,?_ ⟩
  · linarith only [r.hu, r.ha, r.ho2, r.ho4, r.hc4, h72, h100, h120]
  · linarith only [r.hu, r.ha, r.ho0, r.ho2, r.ho3, r.hc4, h100, h120]
  · linarith only [r.ha, r.ho0, r.ho3, h100, h116, h120]

set_option maxHeartbeats 1000000 in
theorem SixRange.case20 (r : SixRange v a b c d e f m ν)
    (h72 : ν < m + v a + v b + v d + v e + 27/200000)
    (h90 : v a/2 + v c/2 ≤ 1661/20000)
    (h91 : 49997/100000 < ν + v a/2 + v c/2)
    (h95 : 49997/100000 < ν + v b/2 + v d/2)
    (h97 : m + v a + v c + v d + v e + 27/200000 ≤ ν) : False := by
  by_cases h98 : ν + v b/2 + v f/2 ≤ 49997/100000
  · refine excluded r.block [a,c,d,e] [] [b,f] []
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[b]) (l₂:=[f]))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h97]
    · linarith only [r.ha, r.ho0, r.ho2, r.ho3, r.ho4, r.hc4, h72, h91]
    · linarith only [h98]
  have h98 : 49997/100000 < ν + v b/2 + v f/2 := lt_of_not_ge h98
  exact r.case19 h72 h90 h95 h97 h98

set_option maxHeartbeats 1000000 in
theorem SixRange.case21 (r : SixRange v a b c d e f m ν)
    (h72 : ν < m + v a + v b + v d + v e + 27/200000)
    (h95 : 49997/100000 < ν + v b/2 + v d/2)
    (h97 : ν < m + v a + v c + v d + v e + 27/200000)
    (h124 : 49997/100000 < ν + v d)
    (h126 : m + v b + v c + v d + v e + 27/200000 ≤ ν)
    (h127 : 49997/100000 < ν + v a/2 + v f/2)
    (h129 : ν + v a/2 ≤ 49997/100000) : False := by
  by_cases h130 : v a/2 + v f ≤ 1661/20000
  · refine excluded r.block [b,c,d,e] [] [a] [f]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[f])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h126]
    · linarith only [h130]
    · linarith only [h129]
  have h130 : 1661/20000 < v a/2 + v f := lt_of_not_ge h130
  by_cases h132 : v b ≤ 8/125
  · apply r.low
    refine ⟨?_ ,?_ ,?_ ,?_ ⟩
    · linarith only [r.ho2, r.ho4, r.hc4, h72, h95, h97, h130]
    · linarith only [r.ha, r.ho1, r.ho2, r.hc4, h72, h95, h132]
    · linarith only [r.ha, h130]
    · linarith only [h132]
  have h132 : 8/125 < v b := lt_of_not_ge h132
  by_cases h134 : v d + v f/2 ≤ 1661/20000
  · refine excluded r.block [a,b,c] [e] [f] [d]
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ha, r.ho4, r.hc4, h124, h130]
    · linarith only [h134]
    · linarith only [r.ha, r.ho4, r.hc4, h97, h130, h132]
  have h134 : 1661/20000 < v d + v f/2 := lt_of_not_ge h134
  by_cases h136 : 99967/200000 ≤ m + v a + v b + v c + v d + v f
  · apply r.high
    refine ⟨?_ ,?_ ⟩
    · linarith only [h136]
    · linarith only [h134]
  have h136 : m + v a + v b + v c + v d + v f < 99967/200000 := lt_of_not_ge h136
  refine excluded r.block [a,c,d,f] [] [b,e] []
    (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[b,e]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho1, r.ho2, h95, h136]
  · linarith only [r.ha, r.ho4, r.hc4, h97, h127, h136]
  · linarith only [r.ha, r.ho2, r.hc4, h72, h97, h130, h134, h136]

set_option maxHeartbeats 1000000 in
theorem SixRange.case22 (r : SixRange v a b c d e f m ν)
    (h72 : ν < m + v a + v b + v d + v e + 27/200000)
    (h95 : 49997/100000 < ν + v b/2 + v d/2)
    (h97 : ν < m + v a + v c + v d + v e + 27/200000)
    (h124 : 49997/100000 < ν + v d)
    (h126 : m + v b + v c + v d + v e + 27/200000 ≤ ν)
    (h127 : 49997/100000 < ν + v a/2 + v f/2) : False := by
  by_cases h129 : ν + v a/2 ≤ 49997/100000
  · exact r.case21 h72 h95 h97 h124 h126 h127 h129
  have h129 : 49997/100000 < ν + v a/2 := lt_of_not_ge h129
  by_cases h139 : m + v a + v c + v d + v f + 27/200000 ≤ ν
  · refine excluded r.block [a,c,d,f] [e] [] [b]
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=f) (l₁:=[b,e]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=e) (l₁:=[b]) (l₂:=[]))))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h139]
    · linarith only [r.hu, r.ha, r.ho2, r.hc2, r.hc4, h97, h129]
    · linarith only [r.hu, r.ha, r.ho2, r.hc4, h72, h97]
  have h139 : ν < m + v a + v c + v d + v f + 27/200000 := lt_of_not_ge h139
  by_cases h141 : 1661/20000 ≤ v d + v f/2
  · apply r.high
    refine ⟨?_ ,?_ ⟩
    · linarith only [r.hu, r.ha, r.ho1, r.ho2, r.hc4, h72, h129, h139]
    · linarith only [h141]
  have h141 : v d + v f/2 < 1661/20000 := lt_of_not_ge h141
  refine excluded r.block [a,b,c] [e] [f] [d]
    (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hu, r.ha, r.hc2, r.hc4, h97, h129, h139, h141]
  · linarith only [h141]
  · linarith only [r.hu, r.ha, r.ho1, r.hc4, h97, h129, h141]

set_option maxHeartbeats 1000000 in
theorem SixRange.case23 (r : SixRange v a b c d e f m ν)
    (h72 : ν < m + v a + v b + v d + v e + 27/200000)
    (h95 : 49997/100000 < ν + v b/2 + v d/2)
    (h97 : ν < m + v a + v c + v d + v e + 27/200000)
    (h124 : 49997/100000 < ν + v d)
    (h126 : m + v b + v c + v d + v e + 27/200000 ≤ ν) : False := by
  by_cases h127 : ν + v a/2 + v f/2 ≤ 49997/100000
  · refine excluded r.block [b,c,d,e] [] [a,f] []
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[f])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h126]
    · linarith only [r.ha, r.ho1, r.ho2, r.ho4, r.hc4, h95, h97]
    · linarith only [h127]
  have h127 : 49997/100000 < ν + v a/2 + v f/2 := lt_of_not_ge h127
  exact r.case22 h72 h95 h97 h124 h126 h127

set_option maxHeartbeats 1000000 in
theorem SixRange.case24 (r : SixRange v a b c d e f m ν)
    (h6 : v c ≤ 1661/20000)
    (h72 : ν < m + v a + v b + v d + v e + 27/200000)
    (h95 : 49997/100000 < ν + v b/2 + v d/2)
    (h97 : ν < m + v a + v c + v d + v e + 27/200000)
    (h123 : v b ≤ 1661/20000)
    (h124 : 49997/100000 < ν + v d)
    (h126 : ν < m + v b + v c + v d + v e + 27/200000)
    (h144 : m + v a + v c + v d + 27/200000 ≤ ν) : False := by
  by_cases h145 : ν + v b/2 + v f ≤ 49997/100000
  · refine excluded r.block [a,c,d] [f] [b] [e]
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[b,e]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h144]
    · linarith only [r.ho2, r.hc4, h6, h95, h97, h123]
    · linarith only [h145]
  have h145 : 49997/100000 < ν + v b/2 + v f := lt_of_not_ge h145
  by_cases h147 : ν + v e + v f ≤ 49997/100000
  · refine excluded r.block [a,c,d] [e,f] [] [b]
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[b]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b]) (l₂:=[]))))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ha, r.ho1, r.ho2, r.ho4, r.hc2, r.hc4, h145]
    · linarith only [h123]
    · linarith only [h147]
  have h147 : 49997/100000 < ν + v e + v f := lt_of_not_ge h147
  by_cases h149 : 99967/200000 ≤ m + v a + v b + v c + v d + v f
  · by_cases h150 : 1661/20000 ≤ v d + v f/2
    · apply r.high
      refine ⟨?_ ,?_ ⟩
      · linarith only [h149]
      · linarith only [h150]
    have h150 : v d + v f/2 < 1661/20000 := lt_of_not_ge h150
    refine excluded r.block [a,b,c] [e] [f] [d]
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ho4, r.hc2, r.hc4, h97, h124, h126, h147]
    · linarith only [h150]
    · linarith only [r.hu, r.ho4, r.hc4, h72, h97, h124, h126, h150]
  have h149 : m + v a + v b + v c + v d + v f < 99967/200000 := lt_of_not_ge h149
  refine excluded r.block [b,c,d,f] [] [a,e] []
    ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[a,e]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho0, r.ho1, r.ho2, h95, h149]
  · linarith only [r.ho2, r.hc4, h72, h124, h126, h147, h149]
  · linarith only [r.hu, r.hi, r.ho2, r.hc4, h72, h97, h126, h149]

set_option maxHeartbeats 1000000 in
theorem SixRange.case25 (r : SixRange v a b c d e f m ν)
    (h6 : v c ≤ 1661/20000)
    (h72 : ν < m + v a + v b + v d + v e + 27/200000)
    (h95 : 49997/100000 < ν + v b/2 + v d/2)
    (h97 : ν < m + v a + v c + v d + v e + 27/200000)
    (h123 : v b ≤ 1661/20000)
    (h124 : 49997/100000 < ν + v d)
    (h126 : ν < m + v b + v c + v d + v e + 27/200000) : False := by
  by_cases h144 : m + v a + v c + v d + 27/200000 ≤ ν
  · exact r.case24 h6 h72 h95 h97 h123 h124 h126 h144
  have h144 : ν < m + v a + v c + v d + 27/200000 := lt_of_not_ge h144
  by_cases h154 : 1661/20000 ≤ v d + v f/2
  · apply r.high
    refine ⟨?_ ,?_ ⟩
    · linarith only [r.hi, r.ho1, r.ho2, r.hc4, h95, h144]
    · linarith only [h154]
  have h154 : v d + v f/2 < 1661/20000 := lt_of_not_ge h154
  by_cases h156 : ν + v a/2 + v f ≤ 49997/100000
  · refine excluded r.block [b,c,d] [f] [a] [e]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[a,e]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.hi, r.ho2, r.hc2, r.hc4, h124, h144, h154]
    · linarith only [r.ha, r.ho1, r.ho2, r.hc4, h95, h144]
    · linarith only [h156]
  have h156 : 49997/100000 < ν + v a/2 + v f := lt_of_not_ge h156
  apply r.top
  refine ⟨?_ ,?_ ,?_ ⟩
  · linarith only [r.ha, r.ho1, r.hc2, h124, h144, h154, h156]
  · linarith only [r.hu, r.ha, r.ho1, r.hc2, h124, h144]
  · linarith only [r.hu, r.ha, r.ho1, r.ho4, r.hc2, h144, h154, h156]

set_option maxHeartbeats 1000000 in
theorem SixRange.case26 (r : SixRange v a b c d e f m ν)
    (h6 : v c ≤ 1661/20000)
    (h72 : ν < m + v a + v b + v d + v e + 27/200000)
    (h95 : 49997/100000 < ν + v b/2 + v d/2)
    (h97 : ν < m + v a + v c + v d + v e + 27/200000)
    (h123 : v b ≤ 1661/20000)
    (h124 : 49997/100000 < ν + v d) : False := by
  by_cases h126 : m + v b + v c + v d + v e + 27/200000 ≤ ν
  · exact r.case23 h72 h95 h97 h124 h126
  have h126 : ν < m + v b + v c + v d + v e + 27/200000 := lt_of_not_ge h126
  exact r.case25 h6 h72 h95 h97 h123 h124 h126

set_option maxHeartbeats 1000000 in
theorem SixRange.case27 (r : SixRange v a b c d e f m ν)
    (h6 : v c ≤ 1661/20000)
    (h72 : ν < m + v a + v b + v d + v e + 27/200000)
    (h95 : 49997/100000 < ν + v b/2 + v d/2)
    (h97 : ν < m + v a + v c + v d + v e + 27/200000)
    (h123 : v b ≤ 1661/20000) : False := by
  by_cases h124 : ν + v d ≤ 49997/100000
  · refine excluded r.block [a,c,e,f] [d] [] [b]
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[b,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[b,d]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[]))))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ha, r.ho1, r.ho4, r.hc2, r.hc4, h95, h97]
    · linarith only [h123]
    · linarith only [h124]
  have h124 : 49997/100000 < ν + v d := lt_of_not_ge h124
  exact r.case26 h6 h72 h95 h97 h123 h124

set_option maxHeartbeats 1000000 in
theorem SixRange.case28 (r : SixRange v a b c d e f m ν)
    (h6 : v c ≤ 1661/20000)
    (h72 : ν < m + v a + v b + v d + v e + 27/200000)
    (h90 : v a/2 + v c/2 ≤ 1661/20000)
    (h91 : 49997/100000 < ν + v a/2 + v c/2)
    (h95 : 49997/100000 < ν + v b/2 + v d/2)
    (h97 : ν < m + v a + v c + v d + v e + 27/200000) : False := by
  by_cases h123 : v b ≤ 1661/20000
  · exact r.case27 h6 h72 h95 h97 h123
  have h123 : 1661/20000 < v b := lt_of_not_ge h123
  by_cases h159 : m + v a + v b + v c + 27/200000 ≤ ν
  · refine excluded r.block [a,b,c] [e,f] [] [d]
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h159]
    · linarith only [r.ho2, h6]
    · linarith only [r.ho4, r.hc4, h97, h123]
  have h159 : ν < m + v a + v b + v c + 27/200000 := lt_of_not_ge h159
  by_cases h161 : 7/20 ≤ m + v a + v b
  · apply r.mid
    refine ⟨?_ ,?_ ,?_ ⟩
    · linarith only [r.hi, r.hc4, h95, h97, h159]
    · linarith only [h123]
    · linarith only [h161]
  have h161 : m + v a + v b < 7/20 := lt_of_not_ge h161
  by_cases h163 : ν + v d ≤ 49997/100000
  · refine excluded r.block [a,b,e,f] [d] [] [c]
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[c,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[c,d]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ha, r.ho0, r.ho4, r.hc4, h91, h95, h159, h161]
    · linarith only [r.hc2, h90, h91, h159]
    · linarith only [h163]
  have h163 : 49997/100000 < ν + v d := lt_of_not_ge h163
  apply r.high
  refine ⟨?_ ,?_ ⟩
  · linarith only [r.hi, r.hc4, h159, h163]
  · linarith only [r.hi, r.hc2, r.hc4, h159, h161, h163]

set_option maxHeartbeats 1000000 in
theorem SixRange.case29 (r : SixRange v a b c d e f m ν)
    (h6 : v c ≤ 1661/20000)
    (h72 : ν < m + v a + v b + v d + v e + 27/200000)
    (h90 : v a/2 + v c/2 ≤ 1661/20000)
    (h91 : 49997/100000 < ν + v a/2 + v c/2)
    (h95 : 49997/100000 < ν + v b/2 + v d/2) : False := by
  by_cases h97 : m + v a + v c + v d + v e + 27/200000 ≤ ν
  · exact r.case20 h72 h90 h91 h95 h97
  have h97 : ν < m + v a + v c + v d + v e + 27/200000 := lt_of_not_ge h97
  exact r.case28 h6 h72 h90 h91 h95 h97

set_option maxHeartbeats 1000000 in
theorem SixRange.case30 (r : SixRange v a b c d e f m ν)
    (h6 : v c ≤ 1661/20000)
    (h72 : ν < m + v a + v b + v d + v e + 27/200000)
    (h90 : v a/2 + v c/2 ≤ 1661/20000)
    (h91 : 49997/100000 < ν + v a/2 + v c/2)
    (h94 : m + v a + v c + v e + v f + 27/200000 ≤ ν) : False := by
  by_cases h95 : ν + v b/2 + v d/2 ≤ 49997/100000
  · refine excluded r.block [a,c,e,f] [] [b,d] []
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[b,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b,d]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h94]
    · linarith only [r.ho0, r.ho2, h90]
    · linarith only [h95]
  have h95 : 49997/100000 < ν + v b/2 + v d/2 := lt_of_not_ge h95
  exact r.case29 h6 h72 h90 h91 h95

set_option maxHeartbeats 1000000 in
theorem SixRange.case31 (r : SixRange v a b c d e f m ν)
    (h6 : v c ≤ 1661/20000)
    (h72 : ν < m + v a + v b + v d + v e + 27/200000)
    (h90 : v a/2 + v c/2 ≤ 1661/20000)
    (h91 : 49997/100000 < ν + v a/2 + v c/2)
    (h93 : m + v a + v d + v e + v f + 27/200000 ≤ ν) : False := by
  by_cases h94 : m + v a + v c + v e + v f + 27/200000 ≤ ν
  · exact r.case30 h6 h72 h90 h91 h94
  have h94 : ν < m + v a + v c + v e + v f + 27/200000 := lt_of_not_ge h94
  by_cases h166 : ν + v b/2 + v c/2 ≤ 49997/100000
  · refine excluded r.block [a,d,e,f] [] [b,c] []
      (List.Perm.cons a ((List.perm_middle (a:=d) (l₁:=[b,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[b,c]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b,c]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h93]
    · linarith only [r.ho3, r.ho4, r.hc2, r.hc4, h90, h91, h94]
    · linarith only [h166]
  have h166 : 49997/100000 < ν + v b/2 + v c/2 := lt_of_not_ge h166
  apply r.tri
  · linarith only [r.ho1, h94, h166]

set_option maxHeartbeats 1000000 in
theorem SixRange.case32 (r : SixRange v a b c d e f m ν)
    (h6 : v c ≤ 1661/20000)
    (h72 : ν < m + v a + v b + v d + v e + 27/200000)
    (h90 : v a/2 + v c/2 ≤ 1661/20000)
    (h91 : 49997/100000 < ν + v a/2 + v c/2) : False := by
  by_cases h93 : m + v a + v d + v e + v f + 27/200000 ≤ ν
  · exact r.case31 h6 h72 h90 h91 h93
  have h93 : ν < m + v a + v d + v e + v f + 27/200000 := lt_of_not_ge h93
  apply r.low
  refine ⟨?_ ,?_ ,?_ ,?_ ⟩
  · linarith only [r.hu, r.ho1, r.ho2, r.ho4, r.hc4, h72, h91, h93]
  · linarith only [r.ha, r.ho1, r.ho2, r.ho4, r.hc4, h72, h91, h93]
  · linarith only [r.hu, r.ha, r.ho1, r.ho2, r.ho4, r.hc4, h91, h93]
  · linarith only [r.hu, r.ha, r.ho1, r.ho2, r.ho4, r.hc4, h91, h93]

set_option maxHeartbeats 1000000 in
theorem SixRange.case33 (r : SixRange v a b c d e f m ν)
    (h6 : v c ≤ 1661/20000)
    (h15 : 49997/100000 < ν + v a)
    (h72 : ν < m + v a + v b + v d + v e + 27/200000)
    (h90 : v a/2 + v c/2 ≤ 1661/20000) : False := by
  by_cases h91 : ν + v a/2 + v c/2 ≤ 49997/100000
  · refine excluded r.block [b,d,e,f] [] [a,c] []
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[a,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a,c]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a,c]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ha, r.ho0, r.ho2, r.ho3, r.ho4, r.hc4, h15]
    · linarith only [h90]
    · linarith only [h91]
  have h91 : 49997/100000 < ν + v a/2 + v c/2 := lt_of_not_ge h91
  exact r.case32 h6 h72 h90 h91

set_option maxHeartbeats 1000000 in
theorem SixRange.case34 (r : SixRange v a b c d e f m ν)
    (h6 : v c ≤ 1661/20000)
    (h15 : 49997/100000 < ν + v a)
    (h90 : 1661/20000 < v a/2 + v c/2)
    (h171 : ν < m + v b + v c + v d + v f + 27/200000)
    (h173 : v d + v f/2 < 1661/20000) : False := by
  by_cases h175 : ν + v b ≤ 49997/100000
  · refine excluded r.block [a,d,e,f] [b] [] [c]
      (List.Perm.cons a ((List.perm_middle (a:=d) (l₁:=[b,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[b,c]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b,c]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ha, r.ho1, r.ho4, r.hc2, r.hc4, h15, h90, h173]
    · linarith only [h6]
    · linarith only [h175]
  have h175 : 49997/100000 < ν + v b := lt_of_not_ge h175
  by_cases h177 : ν + v d ≤ 49997/100000
  · by_cases h178 : m + v a + v b + v e + v f + 27/200000 ≤ ν
    · refine excluded r.block [a,b,e,f] [d] [] [c]
        (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[c,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[c,d]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h178]
      · linarith only [h6]
      · linarith only [h177]
    have h178 : ν < m + v a + v b + v e + v f + 27/200000 := lt_of_not_ge h178
    by_cases h180 : m + v a + v b + v d + 27/200000 ≤ ν
    · refine excluded r.block [a,b,d] [e] [c] [f]
        (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h180]
      · linarith only [r.ho4, r.hc4, h6, h15, h171]
      · linarith only [r.ho4, r.hc2, r.hc4, h15, h90, h171, h178]
    have h180 : ν < m + v a + v b + v d + 27/200000 := lt_of_not_ge h180
    refine excluded r.block [a,c,e,f] [] [b,d] []
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[b,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b,d]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ha, r.ho4, r.hc2, r.hc4, h15, h90, h175, h180]
    · linarith only [r.ha, r.ho0, r.ho4, r.hc2, r.hc4, h15, h90, h178]
    · linarith only [r.ha, r.ho0, r.ho4, r.hc2, r.hc4, h90, h178, h180]
  have h177 : 49997/100000 < ν + v d := lt_of_not_ge h177
  refine excluded r.block [a,b,d] [e,f] [] [c]
    (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[c]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ha, r.hi, r.hc2, r.hc4, h90, h173, h177]
  · linarith only [r.hc2, h90, h171, h173, h177]
  · linarith only [r.ho4, r.hc2, r.hc4, h90, h171, h173, h177]

set_option maxHeartbeats 1000000 in
theorem SixRange.case35 (r : SixRange v a b c d e f m ν)
    (h6 : v c ≤ 1661/20000)
    (h15 : 49997/100000 < ν + v a)
    (h90 : 1661/20000 < v a/2 + v c/2)
    (h171 : ν < m + v b + v c + v d + v f + 27/200000) : False := by
  by_cases h173 : 1661/20000 ≤ v d + v f/2
  · apply r.high
    refine ⟨?_ ,?_ ⟩
    · linarith only [h15, h171]
    · linarith only [h173]
  have h173 : v d + v f/2 < 1661/20000 := lt_of_not_ge h173
  exact r.case34 h6 h15 h90 h171 h173

set_option maxHeartbeats 1000000 in
theorem SixRange.case36 (r : SixRange v a b c d e f m ν)
    (h6 : v c ≤ 1661/20000)
    (h15 : 49997/100000 < ν + v a)
    (h72 : ν < m + v a + v b + v d + v e + 27/200000)
    (h90 : 1661/20000 < v a/2 + v c/2)
    (h170 : ν + v a/2 + v e/2 ≤ 49997/100000) : False := by
  by_cases h171 : m + v b + v c + v d + v f + 27/200000 ≤ ν
  · refine excluded r.block [b,c,d,f] [] [a,e] []
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[a,e]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h171]
    · linarith only [r.ha, r.hc4, h15, h72, h90]
    · linarith only [h170]
  have h171 : ν < m + v b + v c + v d + v f + 27/200000 := lt_of_not_ge h171
  exact r.case35 h6 h15 h90 h171

set_option maxHeartbeats 1000000 in
theorem SixRange.case37 (r : SixRange v a b c d e f m ν)
    (h6 : v c ≤ 1661/20000)
    (h15 : 49997/100000 < ν + v a)
    (h72 : ν < m + v a + v b + v d + v e + 27/200000)
    (h90 : 1661/20000 < v a/2 + v c/2) : False := by
  by_cases h170 : ν + v a/2 + v e/2 ≤ 49997/100000
  · exact r.case36 h6 h15 h72 h90 h170
  have h170 : 49997/100000 < ν + v a/2 + v e/2 := lt_of_not_ge h170
  by_cases h184 : ν + v a/2 ≤ 49997/100000
  · refine excluded r.block [b,c,d,f] [] [a] [e]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[a,e]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho2, r.ho4, r.hc2, r.hc4, h90, h170]
    · linarith only [r.ha, r.hc4, h72, h90, h170]
    · linarith only [h184]
  have h184 : 49997/100000 < ν + v a/2 := lt_of_not_ge h184
  apply r.high
  refine ⟨?_ ,?_ ⟩
  · linarith only [r.ha, r.hi, r.hc4, h72, h90, h184]
  · linarith only [r.ha, r.hi, r.hc2, r.hc4, h72, h90, h184]

set_option maxHeartbeats 1000000 in
theorem SixRange.case38 (r : SixRange v a b c d e f m ν)
    (h6 : v c ≤ 1661/20000)
    (h15 : 49997/100000 < ν + v a)
    (h72 : ν < m + v a + v b + v d + v e + 27/200000) : False := by
  by_cases h90 : v a/2 + v c/2 ≤ 1661/20000
  · exact r.case33 h6 h15 h72 h90
  have h90 : 1661/20000 < v a/2 + v c/2 := lt_of_not_ge h90
  exact r.case37 h6 h15 h72 h90

set_option maxHeartbeats 1000000 in
theorem SixRange.case39 (r : SixRange v a b c d e f m ν)
    (h1 : v e/2 + v f < 1661/20000)
    (h6 : v c ≤ 1661/20000)
    (h15 : 49997/100000 < ν + v a)
    (h69 : ν < m + v a + v b + v d + v e + v f + 27/200000)
    (h71 : ν + v e/2 ≤ 49997/100000) : False := by
  by_cases h72 : m + v a + v b + v d + v e + 27/200000 ≤ ν
  · exact r.case15 h1 h6 h69 h71 h72
  have h72 : ν < m + v a + v b + v d + v e + 27/200000 := lt_of_not_ge h72
  exact r.case38 h6 h15 h72

set_option maxHeartbeats 1000000 in
theorem SixRange.case40 (r : SixRange v a b c d e f m ν)
    (h71 : 49997/100000 < ν + v e/2)
    (h189 : m + v a + v c + v d + v e + v f + 27/200000 ≤ ν)
    (h190 : v c ≤ 8/125) : False := by
  by_cases h191 : 23/625 ≤ v f
  · by_cases h192 : 1661/20000 ≤ v b
    · apply r.cross
      refine ⟨?_ ,?_ ,?_ ⟩
      · linarith only [h192]
      · linarith only [h191]
      · linarith only [h190]
    have h192 : v b < 1661/20000 := lt_of_not_ge h192
    refine excluded r.block [a,c,d,e,f] [] [] [b]
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[b]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b]) (l₂:=[]))))))))) ?_ ?_ (Or.inr ⟨rfl,rfl⟩)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h189]
    · linarith only [h192]
  have h191 : v f < 23/625 := lt_of_not_ge h191
  by_cases h195 : m + v a + v b + v c + v d + 27/200000 ≤ ν
  · refine excluded r.block [a,b,c,d] [] [] [e,f]
      (List.Perm.refl _) ?_ ?_ (Or.inr ⟨rfl,rfl⟩)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h195]
    · linarith only [r.hi, r.hc4, h191]
  have h195 : ν < m + v a + v b + v c + v d + 27/200000 := lt_of_not_ge h195
  by_cases h197 : 1661/20000 ≤ v b
  · apply r.mid
    refine ⟨?_ ,?_ ,?_ ⟩
    · linarith only [r.hi, r.hc4, h71, h195]
    · linarith only [h197]
    · linarith only [r.ho2, r.hc4, h71, h190, h195]
  have h197 : v b < 1661/20000 := lt_of_not_ge h197
  refine excluded r.block [a,c,d,e,f] [] [] [b]
    (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[b]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b]) (l₂:=[]))))))))) ?_ ?_ (Or.inr ⟨rfl,rfl⟩)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hu, r.ha, r.ho2, r.ho4, r.hc4, h71, h190, h195]
  · linarith only [h197]

set_option maxHeartbeats 1000000 in
theorem SixRange.case41 (r : SixRange v a b c d e f m ν)
    (h69 : ν < m + v a + v b + v d + v e + v f + 27/200000)
    (h71 : 49997/100000 < ν + v e/2)
    (h189 : m + v a + v c + v d + v e + v f + 27/200000 ≤ ν) : False := by
  by_cases h190 : v c ≤ 8/125
  · exact r.case40 h71 h189 h190
  have h190 : 8/125 < v c := lt_of_not_ge h190
  by_cases h200 : 7/20 ≤ m + v a + v b
  · by_cases h201 : 1661/20000 ≤ v b
    · apply r.mid
      refine ⟨?_ ,?_ ,?_ ⟩
      · linarith only [r.ho4, r.hc4, h69, h71, h190]
      · linarith only [h201]
      · linarith only [h200]
    have h201 : v b < 1661/20000 := lt_of_not_ge h201
    refine excluded r.block [a,c,d,e,f] [] [] [b]
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[b]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b]) (l₂:=[]))))))))) ?_ ?_ (Or.inr ⟨rfl,rfl⟩)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h189]
    · linarith only [h201]
  have h200 : m + v a + v b < 7/20 := lt_of_not_ge h200
  refine excluded r.block [a,b,c,d] [] [] [e,f]
    (List.Perm.refl _) ?_ ?_ (Or.inr ⟨rfl,rfl⟩)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho2, r.ho4, r.hc4, h69, h71, h200]
  · linarith only [r.ho4, r.hc4, h69, h71, h190]

set_option maxHeartbeats 1000000 in
theorem SixRange.case42 (r : SixRange v a b c d e f m ν)
    (h4 : ν < m + v a + v b + v c + v d + v f + 27/200000)
    (h69 : ν < m + v a + v b + v d + v e + v f + 27/200000)
    (h71 : 49997/100000 < ν + v e/2)
    (h189 : ν < m + v a + v c + v d + v e + v f + 27/200000) : False := by
  by_cases h205 : v b ≤ 8/125
  · by_cases h206 : 9/250 ≤ v f
    · by_cases h207 : 1661/20000 ≤ v a
      · apply r.low
        refine ⟨?_ ,?_ ,?_ ,?_ ⟩
        · linarith only [h207]
        · linarith only [r.ha, r.ho2, r.ho4, r.hc4, h4, h69, h71, h189]
        · linarith only [h206]
        · linarith only [h205]
      have h207 : v a < 1661/20000 := lt_of_not_ge h207
      refine excluded r.block [b,c,d,e,f] [] [] [a]
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a]) (l₂:=[])))))))))) ?_ ?_ (Or.inr ⟨rfl,rfl⟩)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.hu, r.ho2, r.ho4, r.hc4, h4, h69, h71, h189]
      · linarith only [h207]
    have h206 : v f < 9/250 := lt_of_not_ge h206
    refine excluded r.block [a,b,c,d] [] [] [e,f]
      (List.Perm.refl _) ?_ ?_ (Or.inr ⟨rfl,rfl⟩)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ha, r.ho1, r.ho2, r.hc4, h71, h205]
    · linarith only [r.hu, r.ha, r.ho2, r.hc4, h69, h71, h189, h206]
  have h205 : 8/125 < v b := lt_of_not_ge h205
  by_cases h211 : m + v a + v b + v c + v d + 27/200000 ≤ ν
  · refine excluded r.block [a,b,c,d] [] [] [e,f]
      (List.Perm.refl _) ?_ ?_ (Or.inr ⟨rfl,rfl⟩)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h211]
    · linarith only [r.ho4, r.hc4, h71, h189, h205]
  have h211 : ν < m + v a + v b + v c + v d + 27/200000 := lt_of_not_ge h211
  apply r.top
  refine ⟨?_ ,?_ ,?_ ⟩
  · linarith only [r.ha, r.ho2, r.ho4, r.hc4, h69, h71, h189, h211]
  · linarith only [r.hu, r.ha, r.ho4, r.hc4, h69, h71, h189, h211]
  · linarith only [r.hu, r.ha, r.ho2, r.hc4, h69, h71, h189, h211]

set_option maxHeartbeats 1000000 in
theorem SixRange.case43 (r : SixRange v a b c d e f m ν)
    (h4 : ν < m + v a + v b + v c + v d + v f + 27/200000)
    (h69 : ν < m + v a + v b + v d + v e + v f + 27/200000)
    (h71 : 49997/100000 < ν + v e/2) : False := by
  by_cases h189 : m + v a + v c + v d + v e + v f + 27/200000 ≤ ν
  · exact r.case41 h69 h71 h189
  have h189 : ν < m + v a + v c + v d + v e + v f + 27/200000 := lt_of_not_ge h189
  exact r.case42 h4 h69 h71 h189

set_option maxHeartbeats 1000000 in
theorem SixRange.case44 (r : SixRange v a b c d e f m ν)
    (h4 : ν < m + v a + v b + v c + v d + v f + 27/200000)
    (h69 : ν < m + v a + v b + v d + v e + v f + 27/200000)
    (h71 : 49997/100000 < ν + v e/2) : False := by
  by_cases h187 : v d + v f ≤ 1661/20000
  · refine excluded r.block [a,b,c,e] [] [] [d,f]
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f]))))) ?_ ?_ (Or.inr ⟨rfl,rfl⟩)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ha, r.ho0, r.ho3, r.ho4, r.hc4, h69, h71]
    · linarith only [h187]
  have h187 : 1661/20000 < v d + v f := lt_of_not_ge h187
  exact r.case43 h4 h69 h71

set_option maxHeartbeats 1000000 in
theorem SixRange.case45 (r : SixRange v a b c d e f m ν)
    (h1 : v e/2 + v f < 1661/20000)
    (h4 : ν < m + v a + v b + v c + v d + v f + 27/200000)
    (h6 : v c ≤ 1661/20000)
    (h15 : 49997/100000 < ν + v a)
    (h69 : ν < m + v a + v b + v d + v e + v f + 27/200000) : False := by
  by_cases h71 : ν + v e/2 ≤ 49997/100000
  · exact r.case39 h1 h6 h15 h69 h71
  have h71 : 49997/100000 < ν + v e/2 := lt_of_not_ge h71
  exact r.case44 h4 h69 h71

set_option maxHeartbeats 1000000 in
theorem SixRange.case46 (r : SixRange v a b c d e f m ν)
    (h1 : v e/2 + v f < 1661/20000)
    (h4 : ν < m + v a + v b + v c + v d + v f + 27/200000)
    (h6 : v c ≤ 1661/20000)
    (h15 : 49997/100000 < ν + v a) : False := by
  by_cases h69 : m + v a + v b + v d + v e + v f + 27/200000 ≤ ν
  · refine excluded r.block [a,b,d,e,f] [] [] [c]
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[c]) (l₂:=[])))))))) ?_ ?_ (Or.inr ⟨rfl,rfl⟩)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h69]
    · linarith only [h6]
  have h69 : ν < m + v a + v b + v d + v e + v f + 27/200000 := lt_of_not_ge h69
  exact r.case45 h1 h4 h6 h15 h69

set_option maxHeartbeats 1000000 in
theorem SixRange.case47 (r : SixRange v a b c d e f m ν)
    (h1 : v e/2 + v f < 1661/20000)
    (h3 : m + v a + v d + v f + 27/200000 ≤ ν)
    (h4 : ν < m + v a + v b + v c + v d + v f + 27/200000)
    (h6 : v c ≤ 1661/20000)
    (h7 : 49997/100000 < ν + v a + v e) : False := by
  by_cases h15 : ν + v a ≤ 49997/100000
  · exact r.case12 h1 h3 h6 h7 h15
  have h15 : 49997/100000 < ν + v a := lt_of_not_ge h15
  exact r.case46 h1 h4 h6 h15

set_option maxHeartbeats 1000000 in
theorem SixRange.case48 (r : SixRange v a b c d e f m ν)
    (h1 : v e/2 + v f < 1661/20000)
    (h3 : m + v a + v d + v f + 27/200000 ≤ ν)
    (h4 : ν < m + v a + v b + v c + v d + v f + 27/200000)
    (h6 : v c ≤ 1661/20000) : False := by
  by_cases h7 : ν + v a + v e ≤ 49997/100000
  · by_cases h8 : m + v a + v d + v e + 27/200000 ≤ ν
    · by_cases h9 : m + v a + v b + v d + 27/200000 ≤ ν
      · refine excluded r.block [a,b,d] [e] [c,f] []
          (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])))))) ?_ ?_ (Or.inl ?_)
        all_goals simp only [mass_cons,mass_nil]
        · linarith only [h9]
        · linarith only [r.ho4, h1, h6]
        · linarith only [r.ho0, r.ho1, r.ho2, r.ho3, r.ho4, h7]
      have h9 : ν < m + v a + v b + v d + 27/200000 := lt_of_not_ge h9
      refine excluded r.block [b,d,f] [a,e] [] [c]
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[a,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=f) (l₁:=[a,c,e]) (l₂:=[])).trans (List.Perm.cons f (List.Perm.cons a (List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[]))))))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.ho0, r.ho4, h8]
      · linarith only [h6]
      · linarith only [h7]
    have h8 : ν < m + v a + v d + v e + 27/200000 := lt_of_not_ge h8
    by_cases h12 : ν + v a + v b ≤ 49997/100000
    · refine excluded r.block [b,d,f] [a,e] [] [c]
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[a,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=f) (l₁:=[a,c,e]) (l₂:=[])).trans (List.Perm.cons f (List.Perm.cons a (List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[]))))))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.ho0, h3]
      · linarith only [h6]
      · linarith only [h7]
    have h12 : 49997/100000 < ν + v a + v b := lt_of_not_ge h12
    refine excluded r.block [b,d,f] [a,e] [] [c]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[a,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=f) (l₁:=[a,c,e]) (l₂:=[])).trans (List.Perm.cons f (List.Perm.cons a (List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[]))))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho0, h3]
    · linarith only [h6]
    · linarith only [h7]
  have h7 : 49997/100000 < ν + v a + v e := lt_of_not_ge h7
  exact r.case47 h1 h3 h4 h6 h7

set_option maxHeartbeats 1000000 in
theorem SixRange.case49 (r : SixRange v a b c d e f m ν)
    (h6 : 1661/20000 < v c)
    (h214 : v f < 23/625)
    (h216 : ν < m + v a + v b + v c + v d + 27/200000)
    (h226 : m + v a + v b + v d + v e + 27/200000 ≤ ν) : False := by
  by_cases h227 : ν + v c/2 ≤ 49997/100000
  · refine excluded r.block [a,b,d,e] [] [c] [f]
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h226]
    · linarith only [r.ha, r.ho0, r.ho1, h214]
    · linarith only [h227]
  have h227 : 49997/100000 < ν + v c/2 := lt_of_not_ge h227
  by_cases h229 : ν + v f ≤ 49997/100000
  · by_cases h230 : v d ≤ 1661/20000
    · refine excluded r.block [a,b,c,e] [f] [] [d]
        (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.hc2, r.hc4, h6, h216, h227]
      · linarith only [h230]
      · linarith only [h229]
    have h230 : 1661/20000 < v d := lt_of_not_ge h230
    apply r.wide
    · linarith only [h230]
  have h229 : 49997/100000 < ν + v f := lt_of_not_ge h229
  by_cases h233 : 1661/20000 ≤ v d + v f/2
  · apply r.high
    refine ⟨?_ ,?_ ⟩
    · linarith only [h216, h229]
    · linarith only [h233]
  have h233 : v d + v f/2 < 1661/20000 := lt_of_not_ge h233
  refine excluded r.block [a,b,c,e] [] [f] [d]
    (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hc2, r.hc4, h6, h214, h216, h229]
  · linarith only [h233]
  · linarith only [r.hc2, h6, h216, h233]

set_option maxHeartbeats 1000000 in
theorem SixRange.case50 (r : SixRange v a b c d e f m ν)
    (h6 : 1661/20000 < v c)
    (h214 : v f < 23/625)
    (h237 : 49997/100000 < ν + v c/2 + v d)
    (h246 : ν < m + v a + v b + v d + 27/200000) : False := by
  by_cases h252 : m + v b + v c + v d + 27/200000 ≤ ν
  · refine excluded r.block [b,c,d] [e] [a] [f]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[f])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h252]
    · linarith only [r.ha, h214]
    · linarith only [r.ha, r.ho2, r.hc2, r.hc4, h6, h246]
  have h252 : ν < m + v b + v c + v d + 27/200000 := lt_of_not_ge h252
  by_cases h254 : 1661/20000 ≤ v d + v f/2
  · by_cases h255 : 99967/200000 ≤ m + v a + v b + v c + v d + v f
    · apply r.high
      refine ⟨?_ ,?_ ⟩
      · linarith only [h255]
      · linarith only [h254]
    have h255 : m + v a + v b + v c + v d + v f < 99967/200000 := lt_of_not_ge h255
    by_cases h257 : 1661/20000 ≤ v d
    · apply r.wide
      · linarith only [h257]
    have h257 : v d < 1661/20000 := lt_of_not_ge h257
    refine excluded r.block [a,b,e,f] [c] [] [d]
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[c,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[c,d]) (l₂:=[])))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hc4, h6, h214, h237, h255]
    · linarith only [h257]
    · linarith only [r.hi, r.ho0, r.ho1, r.hc4, h252, h255]
  have h254 : v d + v f/2 < 1661/20000 := lt_of_not_ge h254
  refine excluded r.block [a,b,e] [c] [f] [d]
    (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[c,d]) (l₂:=[f])).trans (List.Perm.cons e (List.Perm.cons c (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hi, r.hc2, r.hc4, h6, h237, h254]
  · linarith only [h254]
  · linarith only [r.hc2, h6, h246, h254]

set_option maxHeartbeats 1000000 in
theorem SixRange.case51 (r : SixRange v a b c d e f m ν)
    (h6 : 1661/20000 < v c)
    (h214 : v f < 23/625)
    (h237 : 49997/100000 < ν + v c/2 + v d)
    (h245 : ν + v a/2 + v e ≤ 49997/100000) : False := by
  by_cases h246 : m + v a + v b + v d + 27/200000 ≤ ν
  · by_cases h247 : m + v b + v c + v d + v f + 27/200000 ≤ ν
    · refine excluded r.block [b,c,d,f] [e] [a] []
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=f) (l₁:=[a,e]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[])))))))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h247]
      · linarith only [r.ha]
      · linarith only [h245]
    have h247 : ν < m + v b + v c + v d + v f + 27/200000 := lt_of_not_ge h247
    by_cases h249 : ν + v a ≤ 49997/100000
    · refine excluded r.block [b,c,d] [a] [] [e,f]
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c (List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.ho0, r.ho1, h246]
      · linarith only [r.hi, r.hc4, h214]
      · linarith only [h249]
    have h249 : 49997/100000 < ν + v a := lt_of_not_ge h249
    refine excluded r.block [a,b,d] [e] [c] [f]
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h246]
    · linarith only [r.ha, r.ho0, r.ho1, h214]
    · linarith only [r.ho0, r.ho1, h245]
  have h246 : ν < m + v a + v b + v d + 27/200000 := lt_of_not_ge h246
  exact r.case50 h6 h214 h237 h246

set_option maxHeartbeats 1000000 in
theorem SixRange.case52 (r : SixRange v a b c d e f m ν)
    (h6 : 1661/20000 < v c)
    (h214 : v f < 23/625)
    (h226 : ν < m + v a + v b + v d + v e + 27/200000)
    (h237 : 49997/100000 < ν + v c/2 + v d) : False := by
  by_cases h245 : ν + v a/2 + v e ≤ 49997/100000
  · exact r.case51 h6 h214 h237 h245
  have h245 : 49997/100000 < ν + v a/2 + v e := lt_of_not_ge h245
  by_cases h261 : m + v b + v c + v d + v e + 27/200000 ≤ ν
  · refine excluded r.block [b,c,d,e] [] [a] [f]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[f])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h261]
    · linarith only [r.ha, h214]
    · linarith only [r.ha, r.ho2, r.hc2, r.hc4, h6, h226]
  have h261 : ν < m + v b + v c + v d + v e + 27/200000 := lt_of_not_ge h261
  by_cases h263 : ν + v d/2 + v f ≤ 49997/100000
  · refine excluded r.block [a,b,c] [f] [d] [e]
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=f) (l₁:=[d,e]) (l₂:=[]))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hc2, r.hc4, h6, h245, h261]
    · linarith only [r.ho0, r.ho1, r.ho2, r.hc4, h245, h261]
    · linarith only [h263]
  have h263 : 49997/100000 < ν + v d/2 + v f := lt_of_not_ge h263
  apply r.high
  refine ⟨?_ ,?_ ⟩
  · linarith only [r.ho2, r.hc4, h6, h214, h226, h263]
  · linarith only [r.ho4, r.hc2, r.hc4, h6, h226, h263]

set_option maxHeartbeats 1000000 in
theorem SixRange.case53 (r : SixRange v a b c d e f m ν)
    (h6 : 1661/20000 < v c)
    (h214 : v f < 23/625)
    (h222 : 49997/100000 < ν + v a/2 + v c)
    (h226 : ν < m + v a + v b + v d + v e + 27/200000)
    (h236 : m + v a + v b + v e + 27/200000 ≤ ν) : False := by
  by_cases h237 : ν + v c/2 + v d ≤ 49997/100000
  · by_cases h238 : ν + v b/2 + v d + v f/2 ≤ 49997/100000
    · refine excluded r.block [a,c,e] [d] [b,f] []
        (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[b,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[f]))))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.ho1, h236]
      · linarith only [r.ha, r.ho0, h214]
      · linarith only [h238]
    have h238 : 49997/100000 < ν + v b/2 + v d + v f/2 := lt_of_not_ge h238
    by_cases h240 : m + v a + v b + v d + 27/200000 ≤ ν
    · by_cases h241 : ν + v a/2 + v e/2 + v f ≤ 49997/100000
      · refine excluded r.block [a,b,d] [c] [] [e,f]
          (List.Perm.cons a (List.Perm.cons b (List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])))) ?_ ?_ (Or.inl ?_)
        all_goals simp only [mass_cons,mass_nil]
        · linarith only [h240]
        · linarith only [r.hi, r.hc4, h214]
        · linarith only [r.hi, r.ho0, r.ho1, r.ho4, r.hc2, h6, h237, h241]
      have h241 : 49997/100000 < ν + v a/2 + v e/2 + v f := lt_of_not_ge h241
      refine excluded r.block [a,b,d] [c] [] [e,f]
        (List.Perm.cons a (List.Perm.cons b (List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.ha, r.ho4, r.hc2, r.hc4, h6, h237, h241]
      · linarith only [r.hi, r.hc4, h214]
      · linarith only [r.hc2, r.hc4, h6, h226, h237]
    have h240 : ν < m + v a + v b + v d + 27/200000 := lt_of_not_ge h240
    refine excluded r.block [a,b,e] [d] [c] [f]
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[c,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[f])))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ha, r.ho0, r.ho4, r.hc2, r.hc4, h6, h222, h238]
    · linarith only [r.ha, r.ho0, r.ho1, h214]
    · linarith only [h237]
  have h237 : 49997/100000 < ν + v c/2 + v d := lt_of_not_ge h237
  exact r.case52 h6 h214 h226 h237

set_option maxHeartbeats 1000000 in
theorem SixRange.case54 (r : SixRange v a b c d e f m ν)
    (h6 : 1661/20000 < v c)
    (h214 : v f < 23/625)
    (h222 : 49997/100000 < ν + v a/2 + v c)
    (h226 : ν < m + v a + v b + v d + v e + 27/200000) : False := by
  by_cases h236 : m + v a + v b + v e + 27/200000 ≤ ν
  · exact r.case53 h6 h214 h222 h226 h236
  have h236 : ν < m + v a + v b + v e + 27/200000 := lt_of_not_ge h236
  refine excluded r.block [b,c,f] [a] [d] [e]
    ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c (List.perm_middle (a:=f) (l₁:=[a,d,e]) (l₂:=[])))))) ?_ ?_ (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho3, r.hc2, r.hc4, h6, h214, h222, h236]
  · linarith only [r.ha, r.hc4, h222, h236]
  · linarith only [r.ha, r.hc2, r.hc4, h6, h222, h236]

set_option maxHeartbeats 1000000 in
theorem SixRange.case55 (r : SixRange v a b c d e f m ν)
    (h6 : 1661/20000 < v c)
    (h214 : v f < 23/625)
    (h216 : ν < m + v a + v b + v c + v d + 27/200000)
    (h222 : 49997/100000 < ν + v a/2 + v c) : False := by
  by_cases h226 : m + v a + v b + v d + v e + 27/200000 ≤ ν
  · exact r.case49 h6 h214 h216 h226
  have h226 : ν < m + v a + v b + v d + v e + 27/200000 := lt_of_not_ge h226
  exact r.case54 h6 h214 h222 h226

set_option maxHeartbeats 1000000 in
theorem SixRange.case56 (r : SixRange v a b c d e f m ν)
    (h6 : 1661/20000 < v c)
    (h214 : v f < 23/625)
    (h216 : ν < m + v a + v b + v c + v d + 27/200000)
    (h218 : 49997/100000 < ν + v a/2 + v c + v e/2) : False := by
  by_cases h222 : ν + v a/2 + v c ≤ 49997/100000
  · by_cases h223 : m + v b + v d + v e + v f + 27/200000 ≤ ν
    · refine excluded r.block [b,d,e,f] [c] [a] []
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[a,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a,c]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[a,c]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[])))))))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h223]
      · linarith only [r.ha]
      · linarith only [h222]
    have h223 : ν < m + v b + v d + v e + v f + 27/200000 := lt_of_not_ge h223
    refine excluded r.block [b,d,e] [c] [a] [f]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[a,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a,c]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[f])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho0, r.ho1, r.ho2, r.hc2, r.hc4, h6, h218]
    · linarith only [r.ha, h214]
    · linarith only [h222]
  have h222 : 49997/100000 < ν + v a/2 + v c := lt_of_not_ge h222
  exact r.case55 h6 h214 h216 h222

set_option maxHeartbeats 1000000 in
theorem SixRange.case57 (r : SixRange v a b c d e f m ν)
    (h3 : m + v a + v d + v f + 27/200000 ≤ ν)
    (h6 : 1661/20000 < v c)
    (h214 : v f < 23/625)
    (h216 : ν < m + v a + v b + v c + v d + 27/200000) : False := by
  by_cases h218 : ν + v a/2 + v c + v e/2 ≤ 49997/100000
  · by_cases h219 : m + v b + v d + v e + 27/200000 ≤ ν
    · refine excluded r.block [b,d,f] [c] [a,e] []
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[a,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=f) (l₁:=[a,c,e]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[e])))))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.ho0, h3]
      · linarith only [r.ha, r.hi, r.hc4, h214]
      · linarith only [h218]
    have h219 : ν < m + v b + v d + v e + 27/200000 := lt_of_not_ge h219
    refine excluded r.block [b,d,f] [a] [c,e] []
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[a,c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[a,c,e]) (l₂:=[])))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho0, h3]
    · linarith only [r.hn, r.ho0, r.ho1, r.hc4, h219]
    · linarith only [r.ho2, r.hc2, r.hc4, h6, h219]
  have h218 : 49997/100000 < ν + v a/2 + v c + v e/2 := lt_of_not_ge h218
  exact r.case56 h6 h214 h216 h218

set_option maxHeartbeats 1000000 in
theorem SixRange.case58 (r : SixRange v a b c d e f m ν)
    (h3 : m + v a + v d + v f + 27/200000 ≤ ν)
    (h6 : 1661/20000 < v c)
    (h214 : v f < 23/625) : False := by
  by_cases h216 : m + v a + v b + v c + v d + 27/200000 ≤ ν
  · refine excluded r.block [a,b,c,d] [] [] [e,f]
      (List.Perm.refl _) ?_ ?_ (Or.inr ⟨rfl,rfl⟩)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h216]
    · linarith only [r.hi, r.hc4, h214]
  have h216 : ν < m + v a + v b + v c + v d + 27/200000 := lt_of_not_ge h216
  exact r.case57 h3 h6 h214 h216

set_option maxHeartbeats 1000000 in
theorem SixRange.case59 (r : SixRange v a b c d e f m ν)
    (h3 : m + v a + v d + v f + 27/200000 ≤ ν)
    (h6 : 1661/20000 < v c) : False := by
  by_cases h214 : 23/625 ≤ v f
  · apply r.trip
    refine ⟨?_ ,?_ ⟩
    · linarith only [h6]
    · linarith only [h214]
  have h214 : v f < 23/625 := lt_of_not_ge h214
  exact r.case58 h3 h6 h214

set_option maxHeartbeats 1000000 in
theorem SixRange.case60 (r : SixRange v a b c d e f m ν)
    (h1 : v e/2 + v f < 1661/20000)
    (h3 : m + v a + v d + v f + 27/200000 ≤ ν)
    (h4 : ν < m + v a + v b + v c + v d + v f + 27/200000) : False := by
  by_cases h6 : v c ≤ 1661/20000
  · exact r.case48 h1 h3 h4 h6
  have h6 : 1661/20000 < v c := lt_of_not_ge h6
  exact r.case59 h3 h6

set_option maxHeartbeats 1000000 in
theorem SixRange.case61 (r : SixRange v a b c d e f m ν)
    (h1 : v e/2 + v f < 1661/20000)
    (h3 : m + v a + v d + v f + 27/200000 ≤ ν) : False := by
  by_cases h4 : m + v a + v b + v c + v d + v f + 27/200000 ≤ ν
  · refine excluded r.block [a,b,c,d,f] [] [] [e]
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[e]) (l₂:=[])))))) ?_ ?_ (Or.inr ⟨rfl,rfl⟩)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h4]
    · linarith only [r.hi, r.hc4, h1]
  have h4 : ν < m + v a + v b + v c + v d + v f + 27/200000 := lt_of_not_ge h4
  exact r.case60 h1 h3 h4

set_option maxHeartbeats 1000000 in
theorem SixRange.case62 (r : SixRange v a b c d e f m ν)
    (h3 : ν < m + v a + v d + v f + 27/200000)
    (h267 : ν + v a + v b/2 + v e/2 ≤ 49997/100000)
    (h268 : ν < m + v c + v d + v f + 27/200000)
    (h282 : 49997/100000 < ν + v a + v b/2 + v c/2)
    (h284 : m + v c + v e + v f + 27/200000 ≤ ν)
    (h285 : v a ≤ 1661/20000) : False := by
  by_cases h286 : ν + v a + v d ≤ 49997/100000
  · refine excluded r.block [c,e,f] [a,d] [] [b]
      ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,b,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[a,b,d]) (l₂:=[])).trans (List.Perm.cons f (List.Perm.cons a (List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[]))))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h284]
    · linarith only [r.ho0, h285]
    · linarith only [h286]
  have h286 : 49997/100000 < ν + v a + v d := lt_of_not_ge h286
  by_cases h288 : 1661/20000 ≤ v d + v f/2
  · apply r.high
    refine ⟨?_ ,?_ ⟩
    · linarith only [r.ho1, h268, h282]
    · linarith only [h288]
  have h288 : v d + v f/2 < 1661/20000 := lt_of_not_ge h288
  by_cases h290 : ν + v c + v d ≤ 49997/100000
  · refine excluded r.block [b,e,f] [c,d] [] [a]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[a,c,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[a,c,d]) (l₂:=[])).trans (List.Perm.cons f ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d])).trans (List.Perm.cons c (List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[])))))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ho0, r.ho2, r.ho4, r.hc4, h268, h285, h286]
    · linarith only [h285]
    · linarith only [h290]
  have h290 : 49997/100000 < ν + v c + v d := lt_of_not_ge h290
  by_cases h292 : v d/2 + v e/2 + v f ≤ 1661/20000
  · refine excluded r.block [b,c] [a] [d,e] [f]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b (List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.hi, r.ho0, r.hc2, r.hc4, h286, h288, h290]
    · linarith only [h292]
    · linarith only [r.hu, r.ho1, r.hc4, h267, h268, h285, h288]
  have h292 : 1661/20000 < v d/2 + v e/2 + v f := lt_of_not_ge h292
  refine excluded r.block [a,b] [c,e] [f] [d]
    (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho4, r.hc4, h288, h290, h292]
  · linarith only [h288]
  · linarith only [r.hu, r.ho1, r.ho4, r.hc4, h3, h268, h288, h290]

set_option maxHeartbeats 1000000 in
theorem SixRange.case63 (r : SixRange v a b c d e f m ν)
    (h268 : ν < m + v c + v d + v f + 27/200000)
    (h285 : 1661/20000 < v a)
    (h295 : v d + v f/2 < 1661/20000)
    (h297 : 49997/100000 < ν + v a/2 + v b + v d/2)
    (h299 : ν < m + v a + v d + 27/200000)
    (h303 : 7/20 ≤ m + v a + v b) : False := by
  by_cases h304 : 1661/20000 ≤ v b
  · apply r.mid
    refine ⟨?_ ,?_ ,?_ ⟩
    · linarith only [r.hi, r.ho2, r.hc4, h268, h297, h299]
    · linarith only [h304]
    · linarith only [h303]
  have h304 : v b < 1661/20000 := lt_of_not_ge h304
  by_cases h306 : ν + v a + v d ≤ 49997/100000
  · refine excluded r.block [c,e,f] [a,d] [] [b]
      ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,b,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[a,b,d]) (l₂:=[])).trans (List.Perm.cons f (List.Perm.cons a (List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[]))))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ho4, r.hc2, r.hc4, h285, h297, h299, h304]
    · linarith only [h304]
    · linarith only [h306]
  have h306 : 49997/100000 < ν + v a + v d := lt_of_not_ge h306
  by_cases h308 : ν + v a/2 + v c + v d/2 ≤ 49997/100000
  · refine excluded r.block [b,e,f] [c] [a,d] []
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[a,c,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[a,c,d]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ha, r.ho2, r.ho4, r.hc4, h299, h304, h306]
    · linarith only [r.ha, r.hi, r.ho2, r.hc2, r.hc4, h295]
    · linarith only [h308]
  have h308 : 49997/100000 < ν + v a/2 + v c + v d/2 := lt_of_not_ge h308
  by_cases h310 : m + v b + v c + 27/200000 ≤ ν
  · refine excluded r.block [b,c] [d] [a,e,f] []
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c (List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h310]
    · linarith only [r.hu, r.ha, r.ho1, r.ho4, r.hc4, h295, h299, h308]
    · linarith only [r.hu, r.ha, r.hi, r.ho1, r.ho2, r.hc4, h295, h299]
  have h310 : ν < m + v b + v c + 27/200000 := lt_of_not_ge h310
  refine excluded r.block [a,e,f] [c,d] [] [b]
    (List.Perm.cons a ((List.perm_middle (a:=e) (l₁:=[b,c,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[b,c,d]) (l₂:=[])).trans (List.Perm.cons f ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d])).trans (List.Perm.cons c (List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[]))))))))) ?_ ?_ (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hu, r.ha, r.ho4, r.hc2, r.hc4, h295, h308, h310]
  · linarith only [h304]
  · linarith only [r.hu, r.hi, r.hc2, r.hc4, h295, h299, h304, h310]

set_option maxHeartbeats 1000000 in
theorem SixRange.case64 (r : SixRange v a b c d e f m ν)
    (h268 : ν < m + v c + v d + v f + 27/200000)
    (h280 : v b/2 + v c/2 ≤ 1661/20000)
    (h285 : 1661/20000 < v a)
    (h295 : v d + v f/2 < 1661/20000)
    (h297 : 49997/100000 < ν + v a/2 + v b + v d/2)
    (h299 : ν < m + v a + v d + 27/200000) : False := by
  by_cases h303 : 7/20 ≤ m + v a + v b
  · exact r.case63 h268 h285 h295 h297 h299 h303
  have h303 : m + v a + v b < 7/20 := lt_of_not_ge h303
  refine excluded r.block [a,e,f] [c] [b,d] []
    (List.Perm.cons a ((List.perm_middle (a:=e) (l₁:=[b,c,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[b,c,d]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d]))))))) ?_ ?_ (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ha, r.ho2, r.hc4, h295, h297, h299, h303]
  · linarith only [r.hn, r.hi, r.hc4, h280, h295, h299, h303]
  · linarith only [r.hi, r.ho1, r.hc2, r.hc4, h295, h299, h303]

set_option maxHeartbeats 1000000 in
theorem SixRange.case65 (r : SixRange v a b c d e f m ν)
    (h267 : ν + v a + v b/2 + v e/2 ≤ 49997/100000)
    (h268 : ν < m + v c + v d + v f + 27/200000)
    (h280 : v b/2 + v c/2 ≤ 1661/20000)
    (h285 : 1661/20000 < v a)
    (h295 : v d + v f/2 < 1661/20000)
    (h297 : 49997/100000 < ν + v a/2 + v b + v d/2) : False := by
  by_cases h299 : m + v a + v d + 27/200000 ≤ ν
  · by_cases h300 : ν + v a/2 + v d + v f ≤ 49997/100000
    · refine excluded r.block [a,d] [b,e,f] [] [c]
        (List.Perm.cons a ((List.perm_middle (a:=d) (l₁:=[b,c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[c]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h299]
      · linarith only [r.ho1, h280]
      · linarith only [r.ho4, r.hc4, h268, h285]
    have h300 : 49997/100000 < ν + v a/2 + v d + v f := lt_of_not_ge h300
    refine excluded r.block [a,d] [c,e,f] [] [b]
      (List.Perm.cons a ((List.perm_middle (a:=d) (l₁:=[b,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[b]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b]) (l₂:=[]))))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ha, h295, h300]
    · linarith only [r.ho0, r.ho4, h267, h295, h300]
    · linarith only [r.ho1, r.ho4, r.hc4, h268, h285]
  have h299 : ν < m + v a + v d + 27/200000 := lt_of_not_ge h299
  exact r.case64 h268 h280 h285 h295 h297 h299

set_option maxHeartbeats 1000000 in
theorem SixRange.case66 (r : SixRange v a b c d e f m ν)
    (h267 : ν + v a + v b/2 + v e/2 ≤ 49997/100000)
    (h268 : ν < m + v c + v d + v f + 27/200000)
    (h280 : v b/2 + v c/2 ≤ 1661/20000)
    (h284 : m + v c + v e + v f + 27/200000 ≤ ν)
    (h285 : 1661/20000 < v a)
    (h295 : v d + v f/2 < 1661/20000) : False := by
  by_cases h297 : ν + v a/2 + v b + v d/2 ≤ 49997/100000
  · refine excluded r.block [c,e,f] [b] [a,d] []
      ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,b,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[a,b,d]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[d])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h284]
    · linarith only [r.ha, r.hi, r.ho2, r.hc2, r.hc4, h295]
    · linarith only [h297]
  have h297 : 49997/100000 < ν + v a/2 + v b + v d/2 := lt_of_not_ge h297
  exact r.case65 h267 h268 h280 h285 h295 h297

set_option maxHeartbeats 1000000 in
theorem SixRange.case67 (r : SixRange v a b c d e f m ν)
    (h267 : ν + v a + v b/2 + v e/2 ≤ 49997/100000)
    (h268 : ν < m + v c + v d + v f + 27/200000)
    (h280 : v b/2 + v c/2 ≤ 1661/20000)
    (h282 : 49997/100000 < ν + v a + v b/2 + v c/2)
    (h284 : m + v c + v e + v f + 27/200000 ≤ ν)
    (h285 : 1661/20000 < v a) : False := by
  by_cases h295 : 1661/20000 ≤ v d + v f/2
  · apply r.high
    refine ⟨?_ ,?_ ⟩
    · linarith only [r.ho1, h268, h282]
    · linarith only [h295]
  have h295 : v d + v f/2 < 1661/20000 := lt_of_not_ge h295
  exact r.case66 h267 h268 h280 h284 h285 h295

set_option maxHeartbeats 1000000 in
theorem SixRange.case68 (r : SixRange v a b c d e f m ν)
    (h3 : ν < m + v a + v d + v f + 27/200000)
    (h267 : ν + v a + v b/2 + v e/2 ≤ 49997/100000)
    (h268 : ν < m + v c + v d + v f + 27/200000)
    (h280 : v b/2 + v c/2 ≤ 1661/20000)
    (h282 : 49997/100000 < ν + v a + v b/2 + v c/2)
    (h284 : m + v c + v e + v f + 27/200000 ≤ ν) : False := by
  by_cases h285 : v a ≤ 1661/20000
  · exact r.case62 h3 h267 h268 h282 h284 h285
  have h285 : 1661/20000 < v a := lt_of_not_ge h285
  exact r.case67 h267 h268 h280 h282 h284 h285

set_option maxHeartbeats 1000000 in
theorem SixRange.case69 (r : SixRange v a b c d e f m ν)
    (h3 : ν < m + v a + v d + v f + 27/200000)
    (h267 : ν + v a + v b/2 + v e/2 ≤ 49997/100000)
    (h268 : ν < m + v c + v d + v f + 27/200000)
    (h280 : v b/2 + v c/2 ≤ 1661/20000)
    (h282 : 49997/100000 < ν + v a + v b/2 + v c/2) : False := by
  by_cases h284 : m + v c + v e + v f + 27/200000 ≤ ν
  · exact r.case68 h3 h267 h268 h280 h282 h284
  have h284 : ν < m + v c + v e + v f + 27/200000 := lt_of_not_ge h284
  apply r.tri
  · linarith only [r.ho1, h282, h284]

set_option maxHeartbeats 1000000 in
theorem SixRange.case70 (r : SixRange v a b c d e f m ν)
    (h3 : ν < m + v a + v d + v f + 27/200000)
    (h267 : ν + v a + v b/2 + v e/2 ≤ 49997/100000)
    (h268 : ν < m + v c + v d + v f + 27/200000)
    (h280 : v b/2 + v c/2 ≤ 1661/20000)
    (h281 : m + v d + v e + v f + 27/200000 ≤ ν) : False := by
  by_cases h282 : ν + v a + v b/2 + v c/2 ≤ 49997/100000
  · refine excluded r.block [d,e,f] [a] [b,c] []
      ((List.perm_middle (a:=d) (l₁:=[a,b,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a,b,c]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a,b,c]) (l₂:=[])))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h281]
    · linarith only [h280]
    · linarith only [h282]
  have h282 : 49997/100000 < ν + v a + v b/2 + v c/2 := lt_of_not_ge h282
  exact r.case69 h3 h267 h268 h280 h282

set_option maxHeartbeats 1000000 in
theorem SixRange.case71 (r : SixRange v a b c d e f m ν)
    (h3 : ν < m + v a + v d + v f + 27/200000)
    (h267 : ν + v a + v b/2 + v e/2 ≤ 49997/100000)
    (h268 : ν < m + v c + v d + v f + 27/200000)
    (h274 : 49997/100000 < ν + v a/2 + v b + v c)
    (h280 : v b/2 + v c/2 ≤ 1661/20000) : False := by
  by_cases h281 : m + v d + v e + v f + 27/200000 ≤ ν
  · exact r.case70 h3 h267 h268 h280 h281
  have h281 : ν < m + v d + v e + v f + 27/200000 := lt_of_not_ge h281
  by_cases h315 : m + v c + v d + 27/200000 ≤ ν
  · refine excluded r.block [c,d] [b,e] [a] [f]
      ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a,b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons b (List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[f])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h315]
    · linarith only [r.ho4, r.hc4, h274, h281]
    · linarith only [r.hu, r.ho0, r.ho1, r.ho2, r.ho4, r.hc4, h274, h281]
  have h315 : ν < m + v c + v d + 27/200000 := lt_of_not_ge h315
  apply r.high
  refine ⟨?_ ,?_ ⟩
  · linarith only [r.hu, r.hn, r.ho0, r.ho1, r.ho2, r.hc4, h281, h315]
  · linarith only [r.hu, r.hn, r.ho0, r.ho1, r.ho4, r.hc4, h281, h315]

set_option maxHeartbeats 1000000 in
theorem SixRange.case72 (r : SixRange v a b c d e f m ν)
    (h3 : ν < m + v a + v d + v f + 27/200000)
    (h268 : ν < m + v c + v d + v f + 27/200000)
    (h280 : 1661/20000 < v b/2 + v c/2)
    (h319 : ν < m + v b + v c + 27/200000) : False := by
  by_cases h325 : m + v a + v e + v f + 27/200000 ≤ ν
  · by_cases h326 : 99967/200000 ≤ m + v a + v b + v c + v d + v f
    · by_cases h327 : v b/2 + v d/2 ≤ 1661/20000
      · refine excluded r.block [a,e,f] [c] [b,d] []
          (List.Perm.cons a ((List.perm_middle (a:=e) (l₁:=[b,c,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[b,c,d]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d]))))))) ?_ ?_ (Or.inl ?_)
        all_goals simp only [mass_cons,mass_nil]
        · linarith only [h325]
        · linarith only [h327]
        · linarith only [r.ho0, r.ho2, r.hc2, h280, h319]
      have h327 : 1661/20000 < v b/2 + v d/2 := lt_of_not_ge h327
      apply r.high
      refine ⟨?_ ,?_ ⟩
      · linarith only [r.hn, r.hi, r.ho0, r.hc4, h319, h327]
      · linarith only [r.ha, r.hi, r.ho0, r.hc2, r.hc4, h280, h327]
    have h326 : m + v a + v b + v c + v d + v f < 99967/200000 := lt_of_not_ge h326
    refine excluded r.block [c,e,f] [a] [b,d] []
      ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,b,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a,b,d]) (l₂:=[])))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho0, r.ho1, h325]
    · linarith only [r.hn, r.hi, r.ho0, r.hc4, h319, h326]
    · linarith only [r.hi, r.hc4, h268, h319, h326]
  have h325 : ν < m + v a + v e + v f + 27/200000 := lt_of_not_ge h325
  by_cases h331 : v c/2 + v f ≤ 1661/20000
  · refine excluded r.block [a,d] [b,e] [c] [f]
      (List.Perm.cons a ((List.perm_middle (a:=d) (l₁:=[b,c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.Perm.cons b (List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hn, r.ha, r.ho0, r.ho4, r.hc2, r.hc4, h280, h325]
    · linarith only [h331]
    · linarith only [r.ho0, r.ho4, r.hc2, r.hc4, h268, h280, h319]
  have h331 : 1661/20000 < v c/2 + v f := lt_of_not_ge h331
  by_cases h333 : 1661/20000 ≤ v c
  · apply r.trip
    refine ⟨?_ ,?_ ⟩
    · linarith only [h333]
    · linarith only [r.hn, r.ho1, r.hc2, r.hc4, h3, h325, h331]
  have h333 : v c < 1661/20000 := lt_of_not_ge h333
  refine excluded r.block [d,e,f] [a,b] [] [c]
    ((List.perm_middle (a:=d) (l₁:=[a,b,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a,b,c]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a,b,c]) (l₂:=[])))))) ?_ ?_ (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hn, r.ho0, r.ho4, r.hc4, h280, h331, h333]
  · linarith only [h333]
  · linarith only [r.ho4, r.hc4, h268, h331, h333]

set_option maxHeartbeats 1000000 in
theorem SixRange.case73 (r : SixRange v a b c d e f m ν)
    (h3 : ν < m + v a + v d + v f + 27/200000)
    (h268 : ν < m + v c + v d + v f + 27/200000)
    (h280 : 1661/20000 < v b/2 + v c/2)
    (h318 : v d ≤ 1661/20000) : False := by
  by_cases h319 : m + v b + v c + 27/200000 ≤ ν
  · by_cases h320 : 99967/200000 ≤ m + v a + v b + v c + v d + v f
    · refine excluded r.block [b,c] [a,e,f] [] [d]
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c (List.Perm.cons a ((List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h319]
      · linarith only [h318]
      · linarith only [r.ho1, r.ho4, r.hc4, h268, h280]
    have h320 : m + v a + v b + v c + v d + v f < 99967/200000 := lt_of_not_ge h320
    by_cases h322 : m + v c + v e + v f + 27/200000 ≤ ν
    · refine excluded r.block [c,e,f] [a,b] [] [d]
        ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,b,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a,b,d]) (l₂:=[])))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h322]
      · linarith only [h318]
      · linarith only [h268, h320]
    have h322 : ν < m + v c + v e + v f + 27/200000 := lt_of_not_ge h322
    refine excluded r.block [b,c] [a,f] [d,e] []
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c (List.Perm.cons a (List.perm_middle (a:=f) (l₁:=[d,e]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h319]
    · linarith only [r.hn, r.ho0, r.ho1, r.ho4, r.hc4, h280, h322]
    · linarith only [r.ho1, r.ho3, r.ho4, r.hc4, h280, h322]
  have h319 : ν < m + v b + v c + 27/200000 := lt_of_not_ge h319
  exact r.case72 h3 h268 h280 h319

set_option maxHeartbeats 1000000 in
theorem SixRange.case74 (r : SixRange v a b c d e f m ν)
    (h3 : ν < m + v a + v d + v f + 27/200000)
    (h268 : ν < m + v c + v d + v f + 27/200000)
    (h280 : 1661/20000 < v b/2 + v c/2) : False := by
  by_cases h318 : v d ≤ 1661/20000
  · exact r.case73 h3 h268 h280 h318
  have h318 : 1661/20000 < v d := lt_of_not_ge h318
  apply r.wide
  · linarith only [h318]

set_option maxHeartbeats 1000000 in
theorem SixRange.case75 (r : SixRange v a b c d e f m ν)
    (h3 : ν < m + v a + v d + v f + 27/200000)
    (h267 : ν + v a + v b/2 + v e/2 ≤ 49997/100000)
    (h268 : ν < m + v c + v d + v f + 27/200000)
    (h274 : 49997/100000 < ν + v a/2 + v b + v c) : False := by
  by_cases h280 : v b/2 + v c/2 ≤ 1661/20000
  · exact r.case71 h3 h267 h268 h274 h280
  have h280 : 1661/20000 < v b/2 + v c/2 := lt_of_not_ge h280
  exact r.case74 h3 h268 h280

set_option maxHeartbeats 1000000 in
theorem SixRange.case76 (r : SixRange v a b c d e f m ν)
    (h1 : v e/2 + v f < 1661/20000)
    (h3 : ν < m + v a + v d + v f + 27/200000)
    (h267 : ν + v a + v b/2 + v e/2 ≤ 49997/100000)
    (h268 : ν < m + v c + v d + v f + 27/200000) : False := by
  by_cases h274 : ν + v a/2 + v b + v c ≤ 49997/100000
  · by_cases h275 : m + v d + v e + v f + 27/200000 ≤ ν
    · refine excluded r.block [d,e,f] [b] [a,c] []
        ((List.perm_middle (a:=d) (l₁:=[a,b,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a,b,c]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[a,b,c]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c])))))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h275]
      · linarith only [r.hn, r.ha, r.ho1, h274]
      · linarith only [r.hu, r.hn, r.ho0, r.ho2, r.ho4, r.hc4, h268, h274]
    have h275 : ν < m + v d + v e + v f + 27/200000 := lt_of_not_ge h275
    by_cases h277 : ν + v a + v d + v e/2 ≤ 49997/100000
    · refine excluded r.block [b,c] [a,d] [e] [f]
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b (List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.hu, r.hn, r.ho0, r.ho1, h274]
      · linarith only [h1]
      · linarith only [h277]
    have h277 : 49997/100000 < ν + v a + v d + v e/2 := lt_of_not_ge h277
    refine excluded r.block [a,f] [b,c] [d] [e]
      (List.Perm.cons a (List.perm_middle (a:=f) (l₁:=[b,c,d,e]) (l₂:=[]))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ha, r.ho1, r.ho2, r.ho3, r.ho4, r.hc4, h277]
    · linarith only [r.ho1, r.ho2, r.ho3, r.ho4, r.hc4, h275, h277]
    · linarith only [r.hu, r.ho1, r.ho2, r.ho4, r.hc4, h268, h275, h277]
  have h274 : 49997/100000 < ν + v a/2 + v b + v c := lt_of_not_ge h274
  exact r.case75 h3 h267 h268 h274

set_option maxHeartbeats 1000000 in
theorem SixRange.case77 (r : SixRange v a b c d e f m ν)
    (h1 : v e/2 + v f < 1661/20000)
    (h3 : ν < m + v a + v d + v f + 27/200000)
    (h267 : ν + v a + v b/2 + v e/2 ≤ 49997/100000) : False := by
  by_cases h268 : m + v c + v d + v f + 27/200000 ≤ ν
  · by_cases h269 : ν + v a/2 + v b + v d ≤ 49997/100000
    · refine excluded r.block [c,e,f] [a] [b,d] []
        ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,b,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a,b,d]) (l₂:=[])))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.ho3, h268]
      · linarith only [r.hn, r.ho0, r.ho2, h3, h268, h269]
      · linarith only [r.hu, r.ha, r.hi, r.ho1, r.ho2, r.ho3, r.ho4, h269]
    have h269 : 49997/100000 < ν + v a/2 + v b + v d := lt_of_not_ge h269
    by_cases h271 : v b ≤ 1661/20000
    · refine excluded r.block [c,d,f] [a] [b,e] []
        ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a,b]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[a,b,e]) (l₂:=[])))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h268]
      · linarith only [r.hn, r.ho2, r.ho3, r.hc4, h1, h3, h271]
      · linarith only [h267]
    have h271 : 1661/20000 < v b := lt_of_not_ge h271
    refine excluded r.block [c,d,f] [b] [a,e] []
      ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a,b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=f) (l₁:=[a,b,e]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[e])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h268]
    · linarith only [r.hn, r.ha, r.ho2, r.ho3, r.hc4, h1, h3, h271]
    · linarith only [r.ho0, h267]
  have h268 : ν < m + v c + v d + v f + 27/200000 := lt_of_not_ge h268
  exact r.case76 h1 h3 h267 h268

set_option maxHeartbeats 1000000 in
theorem SixRange.case78 (r : SixRange v a b c d e f m ν)
    (h3 : ν < m + v a + v d + v f + 27/200000)
    (h267 : 49997/100000 < ν + v a + v b/2 + v e/2)
    (h340 : ν < m + v b + v d + v f + 27/200000)
    (h343 : m + v a + v c + 27/200000 ≤ ν)
    (h349 : v a/2 + v d/2 ≤ 1661/20000)
    (h350 : 49997/100000 < ν + v a/2 + v c + v d/2) : False := by
  by_cases h352 : m + v c + v d + v f + 27/200000 ≤ ν
  · by_cases h353 : ν + v a/2 + v b ≤ 49997/100000
    · refine excluded r.block [c,d,f] [b] [a] [e]
        ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a,b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=f) (l₁:=[a,b,e]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[e])))))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h352]
      · linarith only [r.ha, r.ho2, r.ho4, r.hc4, h3, h267, h340, h350]
      · linarith only [h353]
    have h353 : 49997/100000 < ν + v a/2 + v b := lt_of_not_ge h353
    by_cases h355 : 1661/20000 ≤ v b
    · apply r.mid
      refine ⟨?_ ,?_ ,?_ ⟩
      · linarith only [r.hu, r.ho2, r.ho4, r.hc4, h3, h340, h350, h353]
      · linarith only [h355]
      · linarith only [r.ha, r.ho0, r.ho2, r.ho4, r.hc4, h340, h349, h353]
    have h355 : v b < 1661/20000 := lt_of_not_ge h355
    refine excluded r.block [c,d,e] [a,f] [] [b]
      ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a,b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a,b]) (l₂:=[f])).trans (List.Perm.cons e (List.Perm.cons a (List.perm_middle (a:=f) (l₁:=[b]) (l₂:=[]))))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ho0, r.ho2, r.ho4, r.hc2, r.hc4, h3, h353]
    · linarith only [h355]
    · linarith only [r.hu, r.ha, r.ho2, r.ho4, r.hc4, h340, h353, h355]
  have h352 : ν < m + v c + v d + v f + 27/200000 := lt_of_not_ge h352
  by_cases h358 : ν + v b/2 + v c + v f/2 ≤ 49997/100000
  · refine excluded r.block [a,d] [c] [b,f] [e]
      (List.Perm.cons a ((List.perm_middle (a:=d) (l₁:=[b,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons c (List.Perm.cons b (List.perm_middle (a:=f) (l₁:=[e]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho2, h343]
    · linarith only [r.ho4, r.hc4, h267, h352]
    · linarith only [h358]
  have h358 : 49997/100000 < ν + v b/2 + v c + v f/2 := lt_of_not_ge h358
  by_cases h360 : 1661/20000 ≤ v d + v f/2
  · apply r.high
    refine ⟨?_ ,?_ ⟩
    · linarith only [r.hu, r.ho2, r.ho4, r.hc4, h267, h340, h352, h358]
    · linarith only [h360]
  have h360 : v d + v f/2 < 1661/20000 := lt_of_not_ge h360
  refine excluded r.block [a,b] [d,e,f] [] [c]
    (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[c]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hu, r.ho0, r.ho4, r.hc2, r.hc4, h352, h358, h360]
  · linarith only [r.ho4, r.hc2, r.hc4, h267, h340, h352, h360]
  · linarith only [r.hu, r.ho4, r.hc4, h3, h267, h340, h352, h360]

set_option maxHeartbeats 1000000 in
theorem SixRange.case79 (r : SixRange v a b c d e f m ν)
    (h3 : ν < m + v a + v d + v f + 27/200000)
    (h267 : 49997/100000 < ν + v a + v b/2 + v e/2)
    (h340 : ν < m + v b + v d + v f + 27/200000)
    (h343 : m + v a + v c + 27/200000 ≤ ν)
    (h344 : 49997/100000 < ν + v b/2 + v d + v e/2 + v f)
    (h347 : 1661/20000 < v c/2 + v d)
    (h349 : v a/2 + v d/2 ≤ 1661/20000) : False := by
  by_cases h350 : ν + v a/2 + v c + v d/2 ≤ 49997/100000
  · refine excluded r.block [b,e,f] [c] [a,d] []
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[a,c,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[a,c,d]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d])))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho0, r.ho2, r.ho4, r.hc4, h267, h344, h347]
    · linarith only [r.ha, r.ho0, r.ho2, r.ho4, r.hc4, h3, h267, h350]
    · linarith only [h350]
  have h350 : 49997/100000 < ν + v a/2 + v c + v d/2 := lt_of_not_ge h350
  exact r.case78 h3 h267 h340 h343 h349 h350

set_option maxHeartbeats 1000000 in
theorem SixRange.case80 (r : SixRange v a b c d e f m ν)
    (h3 : ν < m + v a + v d + v f + 27/200000)
    (h267 : 49997/100000 < ν + v a + v b/2 + v e/2)
    (h340 : ν < m + v b + v d + v f + 27/200000)
    (h343 : m + v a + v c + 27/200000 ≤ ν)
    (h344 : 49997/100000 < ν + v b/2 + v d + v e/2 + v f)
    (h347 : 1661/20000 < v c/2 + v d) : False := by
  by_cases h349 : v a/2 + v d/2 ≤ 1661/20000
  · exact r.case79 h3 h267 h340 h343 h344 h347 h349
  have h349 : 1661/20000 < v a/2 + v d/2 := lt_of_not_ge h349
  apply r.high
  refine ⟨?_ ,?_ ⟩
  · linarith only [r.ha, r.ho2, r.ho4, r.hc4, h3, h267, h340, h349]
  · linarith only [r.ha, r.hi, r.ho2, r.hc2, r.hc4, h349]

set_option maxHeartbeats 1000000 in
theorem SixRange.case81 (r : SixRange v a b c d e f m ν)
    (h3 : ν < m + v a + v d + v f + 27/200000)
    (h267 : 49997/100000 < ν + v a + v b/2 + v e/2)
    (h340 : ν < m + v b + v d + v f + 27/200000)
    (h343 : m + v a + v c + 27/200000 ≤ ν)
    (h344 : 49997/100000 < ν + v b/2 + v d + v e/2 + v f)
    (h346 : m + v b + v e + v f + 27/200000 ≤ ν) : False := by
  by_cases h347 : v c/2 + v d ≤ 1661/20000
  · refine excluded r.block [b,e,f] [a] [c] [d]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[a,c,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a,c,d]) (l₂:=[])))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h346]
    · linarith only [h347]
    · linarith only [r.hu, r.ha, r.ho2, r.ho4, r.hc4, h3, h340, h347]
  have h347 : 1661/20000 < v c/2 + v d := lt_of_not_ge h347
  exact r.case80 h3 h267 h340 h343 h344 h347

set_option maxHeartbeats 1000000 in
theorem SixRange.case82 (r : SixRange v a b c d e f m ν)
    (h3 : ν < m + v a + v d + v f + 27/200000)
    (h267 : 49997/100000 < ν + v a + v b/2 + v e/2)
    (h340 : ν < m + v b + v d + v f + 27/200000)
    (h343 : m + v a + v c + 27/200000 ≤ ν)
    (h344 : 49997/100000 < ν + v b/2 + v d + v e/2 + v f) : False := by
  by_cases h346 : m + v b + v e + v f + 27/200000 ≤ ν
  · exact r.case81 h3 h267 h340 h343 h344 h346
  have h346 : ν < m + v b + v e + v f + 27/200000 := lt_of_not_ge h346
  by_cases h364 : v b/2 + v f ≤ 1661/20000
  · refine excluded r.block [c,d,e] [a] [b] [f]
      ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a,b]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[a,b]) (l₂:=[f])))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ho0, r.ho2, r.ho4, r.hc4, h267, h344, h346]
    · linarith only [h364]
    · linarith only [r.hu, r.ha, r.ho0, r.ho2, r.hc4, h3, h346, h364]
  have h364 : 1661/20000 < v b/2 + v f := lt_of_not_ge h364
  by_cases h366 : 1661/20000 ≤ v b
  · apply r.cross
    refine ⟨?_ ,?_ ,?_ ⟩
    · linarith only [h366]
    · linarith only [r.ha, r.ho0, h364]
    · linarith only [r.ho0, r.ho4, r.hc4, h3, h267, h344, h346, h366]
  have h366 : v b < 1661/20000 := lt_of_not_ge h366
  refine excluded r.block [c,d,e] [a,f] [] [b]
    ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a,b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a,b]) (l₂:=[f])).trans (List.Perm.cons e (List.Perm.cons a (List.perm_middle (a:=f) (l₁:=[b]) (l₂:=[]))))))))) ?_ ?_ (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho4, r.hc4, h267, h364, h366]
  · linarith only [h366]
  · linarith only [r.hu, r.ha, r.ho2, r.ho3, r.ho4, r.hc4, h346, h366]

set_option maxHeartbeats 1000000 in
theorem SixRange.case83 (r : SixRange v a b c d e f m ν)
    (h3 : ν < m + v a + v d + v f + 27/200000)
    (h267 : 49997/100000 < ν + v a + v b/2 + v e/2)
    (h340 : ν < m + v b + v d + v f + 27/200000)
    (h343 : m + v a + v c + 27/200000 ≤ ν) : False := by
  by_cases h344 : ν + v b/2 + v d + v e/2 + v f ≤ 49997/100000
  · refine excluded r.block [a,c] [e,f] [b,d] []
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[b,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b,d]) (l₂:=[]))))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h343]
    · linarith only [r.ha, r.hi, r.ho0, r.ho2, r.hc2, r.hc4, h267, h344]
    · linarith only [r.ho3, h344]
  have h344 : 49997/100000 < ν + v b/2 + v d + v e/2 + v f := lt_of_not_ge h344
  exact r.case82 h3 h267 h340 h343 h344

set_option maxHeartbeats 1000000 in
theorem SixRange.case84 (r : SixRange v a b c d e f m ν)
    (h3 : ν < m + v a + v d + v f + 27/200000)
    (h267 : 49997/100000 < ν + v a + v b/2 + v e/2)
    (h340 : ν < m + v b + v d + v f + 27/200000)
    (h342 : m + v a + v d + 27/200000 ≤ ν) : False := by
  by_cases h343 : m + v a + v c + 27/200000 ≤ ν
  · exact r.case83 h3 h267 h340 h343
  have h343 : ν < m + v a + v c + 27/200000 := lt_of_not_ge h343
  by_cases h369 : m + v c + v d + v f + 27/200000 ≤ ν
  · refine excluded r.block [c,d,f] [a] [b] [e]
      ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a,b]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[a,b,e]) (l₂:=[])))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h369]
    · linarith only [r.ha, r.ho0, r.ho3, r.hc4, h267, h343]
    · linarith only [r.hu, r.ha, r.ho0, r.hc2, h343]
  have h369 : ν < m + v c + v d + v f + 27/200000 := lt_of_not_ge h369
  refine excluded r.block [a,d] [b,e,f] [] [c]
    (List.Perm.cons a ((List.perm_middle (a:=d) (l₁:=[b,c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[c]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [h342]
  · linarith only [r.ha, r.ho1, r.ho4, r.hc2, r.hc4, h267, h343, h369]
  · linarith only [r.hu, r.ho4, r.hc2, r.hc4, h267, h343, h369]

set_option maxHeartbeats 1000000 in
theorem SixRange.case85 (r : SixRange v a b c d e f m ν)
    (h3 : ν < m + v a + v d + v f + 27/200000)
    (h267 : 49997/100000 < ν + v a + v b/2 + v e/2)
    (h340 : ν < m + v b + v d + v f + 27/200000) : False := by
  by_cases h342 : m + v a + v d + 27/200000 ≤ ν
  · exact r.case84 h3 h267 h340 h342
  have h342 : ν < m + v a + v d + 27/200000 := lt_of_not_ge h342
  by_cases h372 : 97/500 ≤ m
  · apply r.top
    refine ⟨?_ ,?_ ,?_ ⟩
    · linarith only [h372]
    · linarith only [r.hu, r.ha, r.ho0, r.ho2, r.hc4, h267, h342]
    · linarith only [r.hu, r.ha, r.hi, r.ho2, h267, h342]
  have h372 : m < 97/500 := lt_of_not_ge h372
  apply r.mid
  refine ⟨?_ ,?_ ,?_ ⟩
  · linarith only [r.ha, r.hi, r.ho2, r.hc4, h267, h342, h372]
  · linarith only [r.ha, r.ho2, r.hc2, r.hc4, h267, h342, h372]
  · linarith only [r.ha, r.ho2, r.hc2, r.hc4, h267, h342, h372]

set_option maxHeartbeats 1000000 in
theorem SixRange.case86 (r : SixRange v a b c d e f m ν)
    (h3 : ν < m + v a + v d + v f + 27/200000)
    (h267 : 49997/100000 < ν + v a + v b/2 + v e/2)
    (h337 : ν < m + v b + v c + v d + 27/200000)
    (h339 : ν + v a + v c/2 ≤ 49997/100000) : False := by
  by_cases h340 : m + v b + v d + v f + 27/200000 ≤ ν
  · refine excluded r.block [b,d,f] [a] [c] [e]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[a,c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[a,c,e]) (l₂:=[])))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h340]
    · linarith only [r.ha, r.ho1, r.ho4, r.hc4, h3, h267, h337]
    · linarith only [h339]
  have h340 : ν < m + v b + v d + v f + 27/200000 := lt_of_not_ge h340
  exact r.case85 h3 h267 h340

set_option maxHeartbeats 1000000 in
theorem SixRange.case87 (r : SixRange v a b c d e f m ν)
    (h3 : ν < m + v a + v d + v f + 27/200000)
    (h337 : ν < m + v b + v c + v d + 27/200000)
    (h339 : 49997/100000 < ν + v a + v c/2) : False := by
  by_cases h375 : 1661/20000 ≤ v d + v f/2
  · apply r.high
    refine ⟨?_ ,?_ ⟩
    · linarith only [r.ha, r.ho1, r.ho2, h3, h337, h339, h375]
    · linarith only [h375]
  have h375 : v d + v f/2 < 1661/20000 := lt_of_not_ge h375
  by_cases h377 : v a/2 + v e ≤ 1661/20000
  · by_cases h378 : m + v b + v c + v f + 27/200000 ≤ ν
    · refine excluded r.block [b,c,f] [d] [a] [e]
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=f) (l₁:=[a,d,e]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e])))))))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h378]
      · linarith only [h377]
      · linarith only [r.hu, r.ha, h3, h375]
    have h378 : ν < m + v b + v c + v f + 27/200000 := lt_of_not_ge h378
    by_cases h380 : m + v a + v b + 27/200000 ≤ ν
    · refine excluded r.block [a,b] [c] [d,e] [f]
        (List.Perm.refl _) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h380]
      · linarith only [r.hu, r.ha, r.ho1, r.ho4, r.hc4, h3, h339, h378]
      · linarith only [r.hu, r.ho0, r.ho4, r.hc2, r.hc4, h3, h339, h378]
    have h380 : ν < m + v a + v b + 27/200000 := lt_of_not_ge h380
    apply r.mid
    refine ⟨?_ ,?_ ,?_ ⟩
    · linarith only [r.hu, r.ha, h3, h339, h380]
    · linarith only [r.hu, r.ha, r.hc2, h339, h380]
    · linarith only [r.ha, r.hc2, h339, h380]
  have h377 : 1661/20000 < v a/2 + v e := lt_of_not_ge h377
  refine excluded r.block [b,c,e] [f] [a,d] []
    ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a,d]) (l₂:=[])))))))) ?_ ?_ (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hu, r.ha, r.ho1, r.ho4, r.hc4, h3, h339, h377]
  · linarith only [r.ha, r.ho1, r.ho2, r.hc4, h3, h339, h375, h377]
  · linarith only [r.ha, r.ho1, r.ho2, r.ho4, r.hc4, h3, h337, h377]

set_option maxHeartbeats 1000000 in
theorem SixRange.case88 (r : SixRange v a b c d e f m ν)
    (h3 : ν < m + v a + v d + v f + 27/200000)
    (h267 : 49997/100000 < ν + v a + v b/2 + v e/2)
    (h337 : ν < m + v b + v c + v d + 27/200000) : False := by
  by_cases h339 : ν + v a + v c/2 ≤ 49997/100000
  · exact r.case86 h3 h267 h337 h339
  have h339 : 49997/100000 < ν + v a + v c/2 := lt_of_not_ge h339
  exact r.case87 h3 h337 h339

set_option maxHeartbeats 1000000 in
theorem SixRange.case89 (r : SixRange v a b c d e f m ν)
    (h1 : v e/2 + v f < 1661/20000)
    (h3 : ν < m + v a + v d + v f + 27/200000)
    (h267 : 49997/100000 < ν + v a + v b/2 + v e/2) : False := by
  by_cases h337 : m + v b + v c + v d + 27/200000 ≤ ν
  · refine excluded r.block [b,c,d] [a] [e] [f]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c (List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h337]
    · linarith only [h1]
    · linarith only [r.hu, r.ha, r.ho1, r.ho2, r.ho3, r.ho4, r.hc4, h3]
  have h337 : ν < m + v b + v c + v d + 27/200000 := lt_of_not_ge h337
  exact r.case88 h3 h267 h337

set_option maxHeartbeats 1000000 in
theorem SixRange.case90 (r : SixRange v a b c d e f m ν)
    (h1 : v e/2 + v f < 1661/20000)
    (h3 : ν < m + v a + v d + v f + 27/200000) : False := by
  by_cases h267 : ν + v a + v b/2 + v e/2 ≤ 49997/100000
  · exact r.case77 h1 h3 h267
  have h267 : 49997/100000 < ν + v a + v b/2 + v e/2 := lt_of_not_ge h267
  exact r.case89 h1 h3 h267

set_option maxHeartbeats 1000000 in
theorem SixRange.case91 (r : SixRange v a b c d e f m ν)
    (h1 : v e/2 + v f < 1661/20000) : False := by
  by_cases h3 : m + v a + v d + v f + 27/200000 ≤ ν
  · exact r.case61 h1 h3
  have h3 : ν < m + v a + v d + v f + 27/200000 := lt_of_not_ge h3
  exact r.case90 h1 h3

set_option maxHeartbeats 1000000 in
theorem SixRange.impossible (r : SixRange v a b c d e f m ν) : False := by
  by_cases h1 : 1661/20000 ≤ v e/2 + v f
  · apply r.big
    · linarith only [h1]
  have h1 : v e/2 + v f < 1661/20000 := lt_of_not_ge h1
  exact r.case91 h1

end WangS3.Geometry

end
end
