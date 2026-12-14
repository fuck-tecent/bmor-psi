import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Profiles

section

/-! Finite cases for the three capacity constraints. Each successful
placement is witnessed by a permutation of the original list. -/

noncomputable section
namespace WangS2.Regions
open WangS1.Split WangS3.Geometry

variable {α : Type*} {v : α → ℝ} {ν : ℝ}

structure Fwide (v : α → ℝ) (a b c d e f : α) (ν : ℝ) : Prop where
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
  hreg0 : 1661/20000 ≤ v e
  hreg1 : 99967/200000 ≤ v a + v b + v c + v d + 3*v e/2
  hint0 : v a + v b + 3*v c/2 ≤ 99967/200000
  byb : v f = 41/1000
  block : ¬ Flexible v [a,b,c,d,e,f] 0 ν

variable {a b c d e f : α}

set_option maxHeartbeats 1000000 in
theorem Fwide.case1 (r : Fwide v a b c d e f ν)
    (h3 : ν < v a + v b + v c + v d + v e + 27/200000)
    (h5 : 7677/6250 < 3*ν/2 + 2*v a + v b/2 + 3*v c + v d/2 + v e/2) : False := by
  by_cases h13 : ν + v d/2 ≤ 47947/100000
  · by_cases h14 : v a + v b + v c + v e + 27/200000 ≤ ν
    · refine r.block ⟨[a,b,c,e],[],[d,f],[],
        (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f]))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h14, r.byb]
      · linarith only [h13, r.byb]
      · linarith only [r.ho0, r.ho1, r.ho2, r.hc3, r.byb]
    have h14 : ν < v a + v b + v c + v e + 27/200000 := lt_of_not_ge h14
    by_cases h16 : v a + v b + v c + 8227/200000 ≤ ν
    · refine r.block ⟨[a,b,c,f],[d],[],[e],
        (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=f) (l₁:=[d,e]) (l₂:=[]))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h16, r.byb]
      · linarith only [r.ho3, r.hc3, r.hreg0, h14, r.byb]
      · linarith only [r.ho1, r.ho2, r.ho3, r.hc3, h5, h14, r.byb]
      · linarith only [r.ho3, r.hc3, h14, r.byb]
      · linarith only [r.ho1, r.ho2, r.ho3, r.hc3, h5, h14, r.byb]
    have h16 : ν < v a + v b + v c + 8227/200000 := lt_of_not_ge h16
    by_cases h18 : v b + v c + v d + v e + 27/200000 ≤ ν
    · refine r.block ⟨[b,c,d,e],[f],[a],[],
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a]) (l₂:=[])))))))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h18, r.byb]
      · linarith only [r.ha, r.ho3, r.hc3, r.hreg0, h16, r.byb]
      · linarith only [r.ha, r.byb]
      · linarith only [r.ha, r.ho3, r.hc3, r.hreg0, h16, r.byb]
      · linarith only [r.ha, r.ho3, r.hc3, r.hreg0, h16, r.byb]
    have h18 : ν < v b + v c + v d + v e + 27/200000 := lt_of_not_ge h18
    refine r.block ⟨[b,c,d,f],[a],[],[e],
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[a,e]) (l₂:=[])))))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg0, h5, r.byb]
    · linarith only [r.ho3, r.hc3, r.hreg0, h18, r.byb]
    · linarith only [r.ho1, r.ho3, r.hc3, h5, h16, h18, r.byb]
    · linarith only [r.ho3, r.hc3, h18, r.byb]
    · linarith only [r.ho1, r.ho3, r.hc3, h5, h16, h18, r.byb]
  have h13 : 47947/100000 < ν + v d/2 := lt_of_not_ge h13
  by_cases h21 : v a + v b + v c + v e + 8227/200000 ≤ ν
  · refine r.block ⟨[a,b,c,e,f],[],[],[d],
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))),?_,(by simp),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h21, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho2, r.hc3, r.byb]
    · linarith only [r.ho3, r.hc3, h3, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho2, r.ho3, r.hc3, h3, r.byb]
  have h21 : ν < v a + v b + v c + v e + 8227/200000 := lt_of_not_ge h21
  refine r.block ⟨[a,b,c,d],[f],[],[e],
    (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[e]) (l₂:=[])))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho3, r.hc3, r.hreg0, h13, r.byb]
  · linarith only [r.ho3, r.hc3, r.hreg0, h21, r.byb]
  · linarith only [r.ho3, r.hc3, h13, h21, r.byb]
  · linarith only [r.ho3, r.hc3, r.hreg0, h21, r.byb]
  · linarith only [r.ho3, r.hc3, r.hreg0, h21, r.byb]

set_option maxHeartbeats 1000000 in
theorem Fwide.case2 (r : Fwide v a b c d e f ν)
    (h1 : 49997/100000 < ν + v a/2 + v c)
    (h3 : ν < v a + v b + v c + v d + v e + 27/200000) : False := by
  by_cases h5 : 3*ν/2 + 2*v a + v b/2 + 3*v c + v d/2 + v e/2 ≤ 7677/6250
  · by_cases h6 : ν + v a ≤ 49997/100000
    · by_cases h7 : ν + v a + v c ≤ 116527/200000
      · refine r.block ⟨[b,d,e,f],[a],[],[c],
          ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[a,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a,c]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a,c]) (l₂:=[])))))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
        all_goals simp only [mass_cons,mass_nil]
        · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg0, h1, r.byb]
        · linarith only [r.ho2, r.ho3, r.hreg0, h7, r.byb]
        · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg0, r.byb]
        · linarith only [h7, r.byb]
        · linarith only [h5, r.byb]
      have h7 : 116527/200000 < ν + v a + v c := lt_of_not_ge h7
      by_cases h9 : v b + v c + v d + v e + 27/200000 ≤ ν
      · refine r.block ⟨[b,c,d,e],[f],[a],[],
          ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a]) (l₂:=[])))))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
        all_goals simp only [mass_cons,mass_nil]
        · linarith only [h9, r.byb]
        · linarith only [r.ho0, r.ho1, r.ho2, r.ho3, r.hreg1, h6, r.byb]
        · linarith only [r.ha, r.byb]
      have h9 : ν < v b + v c + v d + v e + 27/200000 := lt_of_not_ge h9
      refine r.block ⟨[b,c,d,f],[a],[],[e],
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[a,e]) (l₂:=[])))))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.ho3, r.hc3, r.hreg0, h5, h7, r.byb]
      · linarith only [r.ho3, r.hc3, r.hreg0, h9, r.byb]
      · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, h7, h9, r.byb]
      · linarith only [r.ho3, r.hc3, h9, r.byb]
      · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, h7, h9, r.byb]
    have h6 : 49997/100000 < ν + v a := lt_of_not_ge h6
    refine r.block ⟨[b,c,d,e],[],[a],[f],
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[f])))))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho3, r.hc3, r.hreg0, h6, r.byb]
    · linarith only [r.ho0, r.ho2, r.ho3, r.hreg0, r.hreg1, h5, r.byb]
    · linarith only [r.ha, r.byb]
    · linarith only [r.ho2, r.ho3, r.hreg0, r.hreg1, h5, r.byb]
    · linarith only [r.ha, r.ho2, r.ho3, r.hreg0, h5, r.byb]
  have h5 : 7677/6250 < 3*ν/2 + 2*v a + v b/2 + 3*v c + v d/2 + v e/2 := lt_of_not_ge h5
  exact r.case1 h3 h5

set_option maxHeartbeats 1000000 in
theorem Fwide.case3 (r : Fwide v a b c d e f ν)
    (h1 : 49997/100000 < ν + v a/2 + v c) : False := by
  by_cases h3 : v a + v b + v c + v d + v e + 27/200000 ≤ ν
  · refine r.block ⟨[a,b,c,d,e],[],[],[f],
      (List.Perm.refl _),?_,(by simp),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h3, r.byb]
    · linarith only [r.byb]
  have h3 : ν < v a + v b + v c + v d + v e + 27/200000 := lt_of_not_ge h3
  exact r.case2 h1 h3

set_option maxHeartbeats 1000000 in
theorem Fwide.impossible (r : Fwide v a b c d e f ν) : False := by
  by_cases h1 : ν + v a/2 + v c ≤ 49997/100000
  · refine r.block ⟨[b,d,e,f],[c],[a],[],
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[a,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a,c]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[a,c]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[])))))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hn, r.ho0, r.ho2, r.ho3, r.hc3, r.byb]
    · linarith only [h1, r.byb]
    · linarith only [r.ha, r.byb]
  have h1 : 49997/100000 < ν + v a/2 + v c := lt_of_not_ge h1
  exact r.case3 h1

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

structure Fmid (v : α → ℝ) (a b c d e f : α) (ν : ℝ) : Prop where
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
  hreg0 : 1661/20000 ≤ v c
  hreg1 : 99967/200000 ≤ v a + v b + v c + 2*v e
  hreg2 : 99967/200000 ≤ v a + v b + 3*v c/2 + v e
  hreg3 : 1661/20000 ≤ v d/2 + v e
  hint0 : v a + v b + 3*v c/2 ≤ 99967/200000
  hint1 : v e ≤ 33/500
  byb : v f = 27/1000
  block : ¬ Flexible v [a,b,c,d,e,f] 0 ν

variable {a b c d e f : α}

set_option maxHeartbeats 1000000 in
theorem Fmid.case1 (r : Fmid v a b c d e f ν)
    (h8 : ν < v a + v b + v c + 5427/200000) : False := by
  by_cases h11 : v a + v b + v c + 27/200000 ≤ ν
  · refine r.block ⟨[a,b,c],[d],[],[e,f],
      (List.Perm.refl _),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h11, r.byb]
    · linarith only [r.ho3, r.hc3, r.hreg3, h8, r.byb]
    · linarith only [r.hint1, r.byb]
    · linarith only [r.ho3, r.hc3, r.hreg3, h8, r.byb]
    · linarith only [r.ho3, r.hc3, r.hreg3, h8, r.byb]
  have h11 : ν < v a + v b + v c + 27/200000 := lt_of_not_ge h11
  by_cases h13 : v a + v b + v d + v e + 27/200000 ≤ ν
  · refine r.block ⟨[a,b,d,e],[],[c,f],[],
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h13, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg3, h11, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg3, r.byb]
  have h13 : ν < v a + v b + v d + v e + 27/200000 := lt_of_not_ge h13
  by_cases h15 : v a + v b + v e + 5427/200000 ≤ ν
  · refine r.block ⟨[a,b,e,f],[],[c,d],[],
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[c,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[c,d]) (l₂:=[])))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h15, r.byb]
    · linarith only [r.ha, r.ho3, r.hc1, r.hc3, h11, h13, r.byb]
    · linarith only [r.ho0, r.ho1, r.hc3, r.byb]
    · linarith only [r.ho3, r.hc3, h13, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg3, h13, r.byb]
  have h15 : ν < v a + v b + v e + 5427/200000 := lt_of_not_ge h15
  by_cases h17 : v a + v b + v e + 27/200000 ≤ ν
  · refine r.block ⟨[a,b,e],[f],[c,d],[],
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[c,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[c,d]) (l₂:=[])))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h17, r.byb]
    · linarith only [r.ha, r.ho3, r.hc1, r.hc3, h15, r.byb]
    · linarith only [r.ho0, r.ho1, r.hc3, r.byb]
    · linarith only [r.ho3, r.hc3, r.hreg3, h15, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg3, h15, r.byb]
  have h17 : ν < v a + v b + v e + 27/200000 := lt_of_not_ge h17
  refine r.block ⟨[a,b,f],[c],[e],[d],
    (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=f) (l₁:=[c,d,e]) (l₂:=[])).trans (List.Perm.cons f (List.Perm.cons c (List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[]))))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hn, r.ha, r.hc1, r.byb]
  · linarith only [r.ho3, r.hc3, r.hreg3, h17, r.byb]
  · linarith only [r.hn, r.hc3, r.hreg2, r.hint1, h17, r.byb]
  · linarith only [r.ho3, r.hc3, h17, r.byb]
  · linarith only [r.ho3, r.hc3, r.hint1, h17, r.byb]

set_option maxHeartbeats 1000000 in
theorem Fmid.case2 (r : Fmid v a b c d e f ν)
    (h4 : 48647/100000 < ν + v a)
    (h8 : ν < v a + v b + v c + 5427/200000) : False := by
  by_cases h10 : v b + v c + v e + 5427/200000 ≤ ν
  · exact r.case1 h8
  have h10 : ν < v b + v c + v e + 5427/200000 := lt_of_not_ge h10
  by_cases h20 : 3*ν/2 + 5*v a/2 + v b/2 + v c/2 + v d/2 + 5*v e/2 ≤ 59741/50000
  · refine r.block ⟨[b,c,d],[f],[a,e],[],
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[a,e]) (l₂:=[])))))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho3, r.hc3, r.hreg3, h4, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg3, h10, r.byb]
    · linarith only [r.hn, r.ha, r.ho3, r.hc3, h10, r.byb]
    · linarith only [r.ho3, r.hc3, r.hreg3, h10, r.byb]
    · linarith only [h20, r.byb]
  have h20 : 59741/50000 < 3*ν/2 + 5*v a/2 + v b/2 + v c/2 + v d/2 + 5*v e/2 := lt_of_not_ge h20
  by_cases h22 : v a + v c + v e + 27/200000 ≤ ν
  · refine r.block ⟨[a,c,e],[d],[b,f],[],
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[b,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[f]))))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h22, r.byb]
    · linarith only [r.ho0, r.ho3, r.hc3, r.hreg3, h10, h20, r.byb]
    · linarith only [r.ho0, r.hc1, r.byb]
    · linarith only [r.ho0, r.ho3, r.hc3, r.hreg3, h10, r.byb]
    · linarith only [r.ho0, r.ho3, r.hc1, r.hc3, r.hreg3, h10, r.byb]
  have h22 : ν < v a + v c + v e + 27/200000 := lt_of_not_ge h22
  refine r.block ⟨[b,c,d],[e],[a,f],[],
    ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[f])))))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ha, r.ho3, r.hc3, r.hreg3, h20, r.byb]
  · linarith only [r.ha, r.ho1, r.ho3, r.hc3, h10, h22, r.byb]
  · linarith only [r.ha, r.byb]
  · linarith only [r.ha, r.ho1, r.ho3, r.hc3, h10, h22, r.byb]
  · linarith only [r.ha, r.ho1, r.ho3, r.hc3, h10, h22, r.byb]

set_option maxHeartbeats 1000000 in
theorem Fmid.case3 (r : Fmid v a b c d e f ν)
    (h4 : 48647/100000 < ν + v a)
    (h6 : ν < v a + v b + v c + v e + 27/200000) : False := by
  by_cases h8 : v a + v b + v c + 5427/200000 ≤ ν
  · refine r.block ⟨[a,b,c,f],[],[e],[d],
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=f) (l₁:=[d,e]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[]))))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h8, r.byb]
    · linarith only [r.ho3, r.hc3, r.hreg3, h6, r.byb]
    · linarith only [r.ho0, r.ho1, r.hc3, r.hreg2, r.hint1, r.byb]
    · linarith only [r.ho3, r.hc3, h6, r.byb]
    · linarith only [r.ho3, r.hc3, r.hint1, h6, r.byb]
  have h8 : ν < v a + v b + v c + 5427/200000 := lt_of_not_ge h8
  exact r.case2 h4 h8

set_option maxHeartbeats 1000000 in
theorem Fmid.case4 (r : Fmid v a b c d e f ν)
    (h2 : ν < v a + v b + v c + v e + 5427/200000)
    (h4 : 48647/100000 < ν + v a) : False := by
  by_cases h6 : v a + v b + v c + v e + 27/200000 ≤ ν
  · refine r.block ⟨[a,b,c,e],[],[],[d,f],
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f]))))),?_,(by simp),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h6, r.byb]
    · linarith only [r.ho0, r.ho1, r.hc3, r.hreg2, r.hint1, r.byb]
    · linarith only [r.ho3, r.hc3, r.hreg3, h2, r.byb]
    · linarith only [r.ho3, r.hc3, r.hreg3, h2, r.byb]
  have h6 : ν < v a + v b + v c + v e + 27/200000 := lt_of_not_ge h6
  exact r.case3 h4 h6

set_option maxHeartbeats 1000000 in
theorem Fmid.case5 (r : Fmid v a b c d e f ν)
    (h1 : v b + v c + v d + 27/200000 ≤ ν)
    (h2 : ν < v a + v b + v c + v e + 5427/200000) : False := by
  by_cases h4 : ν + v a ≤ 48647/100000
  · refine r.block ⟨[b,c,d],[a],[f],[e],
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d (List.Perm.cons a (List.perm_middle (a:=f) (l₁:=[e]) (l₂:=[]))))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h1, r.byb]
    · linarith only [h4, r.byb]
    · linarith only [r.hint1, r.byb]
  have h4 : 48647/100000 < ν + v a := lt_of_not_ge h4
  exact r.case4 h2 h4

set_option maxHeartbeats 1000000 in
theorem Fmid.case6 (r : Fmid v a b c d e f ν)
    (h1 : v b + v c + v d + 27/200000 ≤ ν) : False := by
  by_cases h2 : v a + v b + v c + v e + 5427/200000 ≤ ν
  · refine r.block ⟨[a,b,c,e,f],[],[],[d],
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))),?_,(by simp),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h2, r.byb]
    · linarith only [r.ho0, r.ho1, r.hc3, r.hreg2, r.hint1, r.byb]
  have h2 : ν < v a + v b + v c + v e + 5427/200000 := lt_of_not_ge h2
  exact r.case5 h1 h2

set_option maxHeartbeats 1000000 in
theorem Fmid.impossible (r : Fmid v a b c d e f ν) : False := by
  by_cases h1 : v b + v c + v d + 27/200000 ≤ ν
  · exact r.case6 h1
  have h1 : ν < v b + v c + v d + 27/200000 := lt_of_not_ge h1
  refine r.block ⟨[a,b,f],[c],[d],[e],
    (List.Perm.cons a (List.Perm.cons b (List.perm_middle (a:=f) (l₁:=[c,d,e]) (l₂:=[])))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hn, r.ho0, r.ho3, r.hc3, r.hreg3, h1, r.byb]
  · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg3, h1, r.byb]
  · linarith only [r.hn, r.ho0, r.ho1, r.ho3, r.hc3, h1, r.byb]
  · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, h1, r.byb]
  · linarith only [r.hn, r.ho0, r.ho1, r.ho3, r.hc3, h1, r.byb]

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

structure Ftop (v : α → ℝ) (a b c d e f : α) (ν : ℝ) : Prop where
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
  hreg0 : 1661/20000 ≤ v c
  hreg1 : 99967/200000 ≤ v a + v b + v c + 2*v e
  hreg2 : 99967/200000 ≤ v a + v b + 3*v c/2 + v e
  hreg3 : 1661/20000 ≤ v d/2 + v e
  hint0 : v a + v b + 3*v c/2 ≤ 99967/200000
  hint1 : 33/500 ≤ v e
  byb : v f = 119/5000
  block : ¬ Flexible v [a,b,c,d,e,f] 0 ν

variable {a b c d e f : α}

set_option maxHeartbeats 1000000 in
theorem Ftop.case1 (r : Ftop v a b c d e f ν)
    (h3 : ν < v a + v b + v c + v e + 4787/200000)
    (h5 : 49997/100000 < ν + v a) : False := by
  by_cases h7 : v a + v b + v e + 4787/200000 ≤ ν
  · by_cases h8 : v a + v b + v c + v e + 27/200000 ≤ ν
    · refine r.block ⟨[a,b,c,e],[f],[],[d],
        (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h8, r.byb]
      · linarith only [r.ho3, r.hc3, r.hint1, h3, r.byb]
      · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg2, r.byb]
    have h8 : ν < v a + v b + v c + v e + 27/200000 := lt_of_not_ge h8
    by_cases h10 : v a + v b + v c + 4787/200000 ≤ ν
    · refine r.block ⟨[a,b,c,f],[],[e],[d],
        (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=f) (l₁:=[d,e]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[]))))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h10, r.byb]
      · linarith only [r.ho3, r.hc3, r.hint1, h8, r.byb]
      · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg2, r.byb]
      · linarith only [r.ho3, r.hc3, h8, r.byb]
      · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg2, h8, r.byb]
    have h10 : ν < v a + v b + v c + 4787/200000 := lt_of_not_ge h10
    by_cases h12 : v a + v b + v c + 27/200000 ≤ ν
    · refine r.block ⟨[a,b,c],[e,f],[],[d],
        (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h12, r.byb]
      · linarith only [r.ho3, r.hc3, r.hint1, h10, r.byb]
      · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg2, r.byb]
    have h12 : ν < v a + v b + v c + 27/200000 := lt_of_not_ge h12
    refine r.block ⟨[a,b,e,f],[],[c,d],[],
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[c,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[c,d]) (l₂:=[])))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h7, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hint1, h12, r.byb]
    · linarith only [r.ho0, r.ho1, r.hc3, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hint1, h12, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hint1, h12, r.byb]
  have h7 : ν < v a + v b + v e + 4787/200000 := lt_of_not_ge h7
  by_cases h15 : v a + v b + v e + 27/200000 ≤ ν
  · refine r.block ⟨[a,b,e],[c],[],[d,f],
      (List.Perm.cons a (List.Perm.cons b (List.perm_middle (a:=e) (l₁:=[c,d]) (l₂:=[f])))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h15, r.byb]
    · linarith only [r.ho3, r.hc3, r.hint1, h7, r.byb]
    · linarith only [r.ho1, r.ho3, r.hc3, r.hreg2, h5, h7, r.byb]
    · linarith only [r.ho3, r.hc3, r.hint1, h7, r.byb]
    · linarith only [r.ho3, r.hc3, r.hint1, h7, r.byb]
  have h15 : ν < v a + v b + v e + 27/200000 := lt_of_not_ge h15
  refine r.block ⟨[b,c,e,f],[d],[a],[],
    ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[a,d]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[])))))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho3, r.hc3, r.hint1, h5, r.byb]
  · linarith only [r.ha, r.ho3, r.hc3, r.hreg2, r.hint1, h15, r.byb]
  · linarith only [r.ha, r.byb]

set_option maxHeartbeats 1000000 in
theorem Ftop.case2 (r : Ftop v a b c d e f ν)
    (h1 : 47617/100000 < ν + v a)
    (h3 : ν < v a + v b + v c + v e + 4787/200000) : False := by
  by_cases h5 : ν + v a ≤ 49997/100000
  · refine r.block ⟨[b,c,e,f],[a],[],[d],
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a,d]) (l₂:=[])))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho3, r.hc3, r.hint1, h1, r.byb]
    · linarith only [h5, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg2, r.byb]
  have h5 : 49997/100000 < ν + v a := lt_of_not_ge h5
  exact r.case1 h3 h5

set_option maxHeartbeats 1000000 in
theorem Ftop.case3 (r : Ftop v a b c d e f ν)
    (h1 : 47617/100000 < ν + v a) : False := by
  by_cases h3 : v a + v b + v c + v e + 4787/200000 ≤ ν
  · refine r.block ⟨[a,b,c,e,f],[],[],[d],
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))),?_,(by simp),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h3, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg2, r.byb]
  have h3 : ν < v a + v b + v c + v e + 4787/200000 := lt_of_not_ge h3
  exact r.case2 h1 h3

set_option maxHeartbeats 1000000 in
theorem Ftop.impossible (r : Ftop v a b c d e f ν) : False := by
  by_cases h1 : ν + v a ≤ 47617/100000
  · refine r.block ⟨[b,c,d],[a,f],[],[e],
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d (List.Perm.cons a (List.perm_middle (a:=f) (l₁:=[e]) (l₂:=[]))))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hn, r.ho0, r.ho1, r.ho3, r.hc3, r.hint1, r.byb]
    · linarith only [h1, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg2, r.byb]
  have h1 : 47617/100000 < ν + v a := lt_of_not_ge h1
  exact r.case3 h1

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

structure Fsmall (v : α → ℝ) (a b c d e f : α) (ν : ℝ) : Prop where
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
  hreg0 : 99967/200000 ≤ v a + v b + 3*v d/2 + 3*v e/2
  hint0 : v a + v b + 3*v c/2 ≤ 99967/200000
  byb : v f = 3/200
  block : ¬ Flexible v [a,b,c,d,e,f] 0 ν

variable {a b c d e f : α}

set_option maxHeartbeats 1000000 in
theorem Fsmall.case1 (r : Fsmall v a b c d e f ν)
    (h1 : 49997/100000 < ν + v a/2 + v c)
    (h5 : ν < v a + v b + v d + v e + 27/200000) : False := by
  by_cases h7 : v a + v b + v d + 3027/200000 ≤ ν
  · by_cases h8 : ν + v d ≤ 49997/100000
    · refine r.block ⟨[a,b,d,f],[e],[],[c],
        (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=f) (l₁:=[c,e]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[])))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h7, r.byb]
      · linarith only [r.ho3, h8, r.byb]
      · linarith only [r.ho3, r.hc3, r.hreg0, r.byb]
    have h8 : 49997/100000 < ν + v d := lt_of_not_ge h8
    by_cases h10 : v d/2 + v e ≤ 12199/100000
    · by_cases h11 : 3*ν/2 + v a/2 + v b/2 + v c/2 + 5*v d/2 + 3*v e ≤ 31033/25000
      · refine r.block ⟨[a,b,c,f],[],[d],[e],
          (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=f) (l₁:=[d,e]) (l₂:=[]))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
        all_goals simp only [mass_cons,mass_nil]
        · linarith only [r.ha, r.ho3, r.hc1, r.hc3, r.hreg0, h8, r.byb]
        · linarith only [r.ha, r.ho2, r.ho3, r.hc1, r.hc3, h5, r.byb]
        · linarith only [r.ho2, r.hc3, r.hreg0, h8, h11, r.byb]
        · linarith only [r.ho2, r.ho3, r.hc3, h5, r.byb]
        · linarith only [h11, r.byb]
      have h11 : 31033/25000 < 3*ν/2 + v a/2 + v b/2 + v c/2 + 5*v d/2 + 3*v e := lt_of_not_ge h11
      refine r.block ⟨[a,c,d,e,f],[],[b],[],
        (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[b]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b]) (l₂:=[]))))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.ha, r.ho3, r.hc3, r.hreg0, h8, h10, r.byb]
      · linarith only [r.ho0, r.ho2, r.ho3, r.hc3, h5, h11, r.byb]
      · linarith only [r.ho0, r.ho2, r.ho3, r.hc3, h5, h11, r.byb]
    have h10 : 12199/100000 < v d/2 + v e := lt_of_not_ge h10
    refine r.block ⟨[b,c,d,e,f],[],[a],[],
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a]) (l₂:=[])))))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho0, r.ho2, r.ho3, r.hc3, r.hreg0, h8, r.byb]
    · linarith only [r.ha, r.ho2, r.ho3, r.hc3, h5, h10, r.byb]
    · linarith only [r.ha, r.byb]
  have h7 : ν < v a + v b + v d + 3027/200000 := lt_of_not_ge h7
  by_cases h15 : ν + v b/2 + v e ≤ 49997/100000
  · refine r.block ⟨[a,c,d,f],[e],[b],[],
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=f) (l₁:=[b,e]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=e) (l₁:=[b]) (l₂:=[]))))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ha, r.ho2, r.ho3, r.hc3, r.hreg0, h1, r.byb]
    · linarith only [h15, r.byb]
    · linarith only [r.ho0, r.hc1, r.byb]
  have h15 : 49997/100000 < ν + v b/2 + v e := lt_of_not_ge h15
  by_cases h17 : v b + v c + v d + v e + 27/200000 ≤ ν
  · refine r.block ⟨[b,c,d,e],[f],[a],[],
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a]) (l₂:=[])))))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h17, r.byb]
    · linarith only [r.ha, r.ho2, r.hc1, r.hc3, h7, r.byb]
    · linarith only [r.ha, r.byb]
  have h17 : ν < v b + v c + v d + v e + 27/200000 := lt_of_not_ge h17
  refine r.block ⟨[a,c,d,f],[],[b,e],[],
    (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[b,e]) (l₂:=[]))))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho3, r.hc3, r.hreg0, h15, h17, r.byb]
  · linarith only [r.ho0, r.ho3, r.hc3, r.hreg0, h7, h17, r.byb]
  · linarith only [r.ho0, r.ho2, r.ho3, r.hc1, r.hc3, r.byb]
  · linarith only [r.ho0, r.ho3, r.hc3, h17, r.byb]
  · linarith only [r.ho0, r.ho3, r.hc1, r.hc3, h17, r.byb]

set_option maxHeartbeats 1000000 in
theorem Fsmall.case2 (r : Fsmall v a b c d e f ν)
    (h1 : 49997/100000 < ν + v a/2 + v c)
    (h3 : ν < v a + v b + v d + v e + 3027/200000) : False := by
  by_cases h5 : v a + v b + v d + v e + 27/200000 ≤ ν
  · refine r.block ⟨[a,b,d,e],[],[c,f],[],
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h5, r.byb]
    · linarith only [r.ha, r.ho2, r.ho3, r.hc1, r.hc3, h3, r.byb]
    · linarith only [r.ho3, r.hc3, r.hreg0, r.byb]
  have h5 : ν < v a + v b + v d + v e + 27/200000 := lt_of_not_ge h5
  exact r.case1 h1 h5

set_option maxHeartbeats 1000000 in
theorem Fsmall.case3 (r : Fsmall v a b c d e f ν)
    (h1 : 49997/100000 < ν + v a/2 + v c) : False := by
  by_cases h3 : v a + v b + v d + v e + 3027/200000 ≤ ν
  · refine r.block ⟨[a,b,d,e,f],[],[],[c],
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[c]) (l₂:=[])))))))),?_,(by simp),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h3, r.byb]
    · linarith only [r.ho3, r.hc3, r.hreg0, r.byb]
  have h3 : ν < v a + v b + v d + v e + 3027/200000 := lt_of_not_ge h3
  exact r.case2 h1 h3

set_option maxHeartbeats 1000000 in
theorem Fsmall.impossible (r : Fsmall v a b c d e f ν) : False := by
  by_cases h1 : ν + v a/2 + v c ≤ 49997/100000
  · refine r.block ⟨[b,c,d,f],[e],[a],[],
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=f) (l₁:=[a,e]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[])))))))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hn, r.ho0, r.ho3, r.hc1, r.hc3, r.hreg0, r.byb]
    · linarith only [r.ho2, r.ho3, h1, r.byb]
    · linarith only [r.ha, r.byb]
    · linarith only [r.ha, r.ho2, r.ho3, h1, r.byb]
    · linarith only [r.ha, r.ho2, r.ho3, r.hc1, r.hc3, h1, r.byb]
  have h1 : 49997/100000 < ν + v a/2 + v c := lt_of_not_ge h1
  exact r.case3 h1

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

structure Ftiny (v : α → ℝ) (a b c d e f : α) (ν : ℝ) : Prop where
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
  hreg0 : 99967/200000 ≤ v a + v b + v c/2 + v d/2 + 2*v e
  hint0 : v a + v b + 3*v c/2 ≤ 99967/200000
  byb : v f = 3/200
  block : ¬ Flexible v [a,b,c,d,e,f] 0 ν

variable {a b c d e f : α}

set_option maxHeartbeats 1000000 in
theorem Ftiny.case1 (r : Ftiny v a b c d e f ν)
    (h5 : ν < v a + v b + v c + v e + 27/200000)
    (h7 : v d/2 + v e ≤ 12199/100000)
    (h8 : 49997/100000 < ν + v b/2 + v c)
    (h10 : 49997/100000 < ν + v c/2 + v d/2 + v e) : False := by
  by_cases h14 : ν + v a/2 ≤ 48497/100000
  · by_cases h15 : v b + v c + v d + v e + 27/200000 ≤ ν
    · by_cases h16 : v b + v c + v d + v e + 3027/200000 ≤ ν
      · refine r.block ⟨[b,c,d,e,f],[],[a],[],
          ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a]) (l₂:=[])))))))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
        all_goals simp only [mass_cons,mass_nil]
        · linarith only [h16, r.byb]
        · linarith only [h14, r.byb]
        · linarith only [r.ha, r.byb]
        · linarith only [r.ha, h14, r.byb]
        · linarith only [r.ha, r.ho3, r.hc1, r.hc3, r.hreg0, h14, r.byb]
      have h16 : ν < v b + v c + v d + v e + 3027/200000 := lt_of_not_ge h16
      refine r.block ⟨[b,c,d,e],[f],[a],[],
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a]) (l₂:=[])))))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h15, r.byb]
      · linarith only [r.ho0, r.ho3, r.hc1, r.hc3, r.hreg0, h16, r.byb]
      · linarith only [r.ha, r.byb]
    have h15 : ν < v b + v c + v d + v e + 27/200000 := lt_of_not_ge h15
    refine r.block ⟨[a,c,d,f],[],[b,e],[],
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[b,e]) (l₂:=[]))))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ha, r.ho3, r.hc3, r.hreg0, h8, h10, r.byb]
    · linarith only [r.ho0, r.ho3, r.hc3, r.hreg0, h15, r.byb]
    · linarith only [r.ho0, r.ho2, r.ho3, r.hc1, r.hc3, r.byb]
    · linarith only [r.ho0, r.ho3, r.hc3, h15, r.byb]
    · linarith only [r.ho0, r.ho3, r.hc1, r.hc3, h15, r.byb]
  have h14 : 48497/100000 < ν + v a/2 := lt_of_not_ge h14
  by_cases h20 : ν + v c/2 + v e/2 ≤ 49997/100000
  · refine r.block ⟨[a,b,d,f],[],[c,e],[],
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[c,e]) (l₂:=[])))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ha, r.ho2, r.hc1, r.hc3, h14, r.byb]
    · linarith only [h20, r.byb]
    · linarith only [r.ho3, r.hc3, r.hreg0, r.byb]
  have h20 : 49997/100000 < ν + v c/2 + v e/2 := lt_of_not_ge h20
  by_cases h22 : v a + v b + v c + 3027/200000 ≤ ν
  · by_cases h23 : 3*ν/2 + v a/2 + v b/2 + v c/2 + 5*v d/2 + 3*v e ≤ 31033/25000
    · refine r.block ⟨[a,b,c,f],[],[d],[e],
        (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=f) (l₁:=[d,e]) (l₂:=[]))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h22, r.byb]
      · linarith only [r.ha, r.ho3, r.hc1, r.hc3, r.hreg0, h5, r.byb]
      · linarith only [r.ho3, r.hc3, r.hreg0, h20, h23, r.byb]
      · linarith only [r.ho3, r.hc3, h5, r.byb]
      · linarith only [h23, r.byb]
    have h23 : 31033/25000 < 3*ν/2 + v a/2 + v b/2 + v c/2 + 5*v d/2 + 3*v e := lt_of_not_ge h23
    refine r.block ⟨[a,c,d,e,f],[],[b],[],
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[b]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b]) (l₂:=[]))))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ha, r.ho3, r.hc3, r.hreg0, h7, h20, r.byb]
    · linarith only [r.ho0, r.ho2, r.ho3, r.hc3, h5, h23, r.byb]
    · linarith only [r.ho0, r.ho2, r.ho3, r.hc3, h5, h23, r.byb]
  have h22 : ν < v a + v b + v c + 3027/200000 := lt_of_not_ge h22
  refine r.block ⟨[a,c,d,e,f],[],[b],[],
    (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[b]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b]) (l₂:=[]))))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ha, r.ho3, r.hc3, r.hreg0, h20, h22, r.byb]
  · linarith only [r.ha, r.ho3, r.hc1, r.hc3, r.hreg0, h22, r.byb]
  · linarith only [r.ho3, r.hc1, r.hc3, r.hreg0, h20, h22, r.byb]

set_option maxHeartbeats 1000000 in
theorem Ftiny.case2 (r : Ftiny v a b c d e f ν)
    (h5 : ν < v a + v b + v c + v e + 27/200000)
    (h7 : v d/2 + v e ≤ 12199/100000)
    (h8 : 49997/100000 < ν + v b/2 + v c) : False := by
  by_cases h10 : ν + v c/2 + v d/2 + v e ≤ 49997/100000
  · by_cases h11 : v a + v c + v e + 3027/200000 ≤ ν
    · refine r.block ⟨[a,c,e,f],[],[b,d],[],
        (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[b,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b,d]) (l₂:=[]))))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h11, r.byb]
      · linarith only [r.ha, r.ho2, r.hc1, r.hreg0, h10, r.byb]
      · linarith only [r.ho0, r.ho2, r.hc1, r.hc3, r.byb]
      · linarith only [r.ho0, r.ho2, r.hc1, r.hc3, r.hreg0, h10, r.byb]
      · linarith only [r.ho0, r.ho2, r.hc1, r.hc3, r.hreg0, h10, r.byb]
    have h11 : ν < v a + v c + v e + 3027/200000 := lt_of_not_ge h11
    refine r.block ⟨[b,c,e,f],[a],[],[d],
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a,d]) (l₂:=[])))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hn, r.ho3, r.hc1, r.hc3, r.hreg0, h11, r.byb]
    · linarith only [r.ha, r.ho3, r.hc3, r.hreg0, h11, r.byb]
    · linarith only [r.ha, r.ho3, r.hc3, r.hreg0, h8, h11, r.byb]
  have h10 : 49997/100000 < ν + v c/2 + v d/2 + v e := lt_of_not_ge h10
  exact r.case1 h5 h7 h8 h10

set_option maxHeartbeats 1000000 in
theorem Ftiny.case3 (r : Ftiny v a b c d e f ν)
    (h1 : 49997/100000 < ν + v a/2 + v c)
    (h5 : ν < v a + v b + v c + v e + 27/200000)
    (h7 : v d/2 + v e ≤ 12199/100000) : False := by
  by_cases h8 : ν + v b/2 + v c ≤ 49997/100000
  · refine r.block ⟨[a,d,e,f],[],[b,c],[],
      (List.Perm.cons a ((List.perm_middle (a:=d) (l₁:=[b,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[b,c]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b,c]) (l₂:=[]))))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ha, r.ho3, r.hc3, r.hreg0, h1, h7, r.byb]
    · linarith only [r.ha, r.ho2, r.ho3, r.hc1, r.hreg0, h8, r.byb]
    · linarith only [r.hn, r.ho0, r.hc1, h8, r.byb]
    · linarith only [r.ho0, r.hc1, h8, r.byb]
    · linarith only [r.hn, r.ho0, r.ho3, r.hc1, r.hc3, h8, r.byb]
  have h8 : 49997/100000 < ν + v b/2 + v c := lt_of_not_ge h8
  exact r.case2 h5 h7 h8

set_option maxHeartbeats 1000000 in
theorem Ftiny.case4 (r : Ftiny v a b c d e f ν)
    (h1 : 49997/100000 < ν + v a/2 + v c)
    (h5 : ν < v a + v b + v c + v e + 27/200000) : False := by
  by_cases h7 : v d/2 + v e ≤ 12199/100000
  · exact r.case3 h1 h5 h7
  have h7 : 12199/100000 < v d/2 + v e := lt_of_not_ge h7
  by_cases h27 : ν + v b ≤ 49997/100000
  · refine r.block ⟨[a,c,d,f],[b],[],[e],
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[b,e]) (l₂:=[]))))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ha, r.ho3, r.hc3, r.hreg0, h1, h7, r.byb]
    · linarith only [h27, r.byb]
    · linarith only [r.ho2, r.ho3, r.hc3, r.hreg0, r.byb]
    · linarith only [r.ho2, r.ho3, r.hc3, r.hreg0, h27, r.byb]
    · linarith only [r.ho2, r.ho3, r.hc3, r.hreg0, h27, r.byb]
  have h27 : 49997/100000 < ν + v b := lt_of_not_ge h27
  by_cases h29 : ν + v e ≤ 49997/100000
  · refine r.block ⟨[a,b,c,f],[e],[],[d],
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=f) (l₁:=[d,e]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[]))))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho0, r.ho2, r.ho3, r.hc3, h7, h27, r.byb]
    · linarith only [h29, r.byb]
    · linarith only [r.ho2, r.ho3, r.hc3, r.hreg0, r.byb]
    · linarith only [r.ho3, r.hc3, h5, r.byb]
    · linarith only [r.ho2, r.ho3, r.hc3, r.hreg0, h5, r.byb]
  have h29 : 49997/100000 < ν + v e := lt_of_not_ge h29
  refine r.block ⟨[b,c,d,e,f],[],[a],[],
    ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a]) (l₂:=[])))))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho0, r.ho2, r.ho3, r.hc3, r.hreg0, h29, r.byb]
  · linarith only [r.ha, r.ho3, r.hc3, h5, h7, r.byb]
  · linarith only [r.ha, r.byb]

set_option maxHeartbeats 1000000 in
theorem Ftiny.case5 (r : Ftiny v a b c d e f ν)
    (h1 : 49997/100000 < ν + v a/2 + v c)
    (h3 : ν < v a + v b + v c + v e + 3027/200000) : False := by
  by_cases h5 : v a + v b + v c + v e + 27/200000 ≤ ν
  · refine r.block ⟨[a,b,c,e],[f],[],[d],
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h5, r.byb]
    · linarith only [r.ha, r.ho3, r.hc1, r.hc3, r.hreg0, h3, r.byb]
    · linarith only [r.ho2, r.ho3, r.hc3, r.hreg0, r.byb]
  have h5 : ν < v a + v b + v c + v e + 27/200000 := lt_of_not_ge h5
  exact r.case4 h1 h5

set_option maxHeartbeats 1000000 in
theorem Ftiny.case6 (r : Ftiny v a b c d e f ν)
    (h1 : 49997/100000 < ν + v a/2 + v c) : False := by
  by_cases h3 : v a + v b + v c + v e + 3027/200000 ≤ ν
  · refine r.block ⟨[a,b,c,e,f],[],[],[d],
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))),?_,(by simp),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h3, r.byb]
    · linarith only [r.ho2, r.ho3, r.hc3, r.hreg0, r.byb]
  have h3 : ν < v a + v b + v c + v e + 3027/200000 := lt_of_not_ge h3
  exact r.case5 h1 h3

set_option maxHeartbeats 1000000 in
theorem Ftiny.impossible (r : Ftiny v a b c d e f ν) : False := by
  by_cases h1 : ν + v a/2 + v c ≤ 49997/100000
  · refine r.block ⟨[b,c,d,f],[e],[a],[],
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=f) (l₁:=[a,e]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[])))))))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hn, r.ho0, r.hc3, h1, r.byb]
    · linarith only [r.ho2, r.ho3, h1, r.byb]
    · linarith only [r.ha, r.byb]
    · linarith only [r.ha, r.ho2, r.ho3, h1, r.byb]
    · linarith only [r.ha, r.ho2, r.ho3, r.hc1, r.hc3, h1, r.byb]
  have h1 : 49997/100000 < ν + v a/2 + v c := lt_of_not_ge h1
  exact r.case6 h1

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

structure Ffo (v : α → ℝ) (a b c d e f : α) (ν : ℝ) : Prop where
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
  hreg0 : 99967/200000 ≤ v a + v b + 2*v c
  hreg1 : 99967/200000 ≤ v b + 2*v c + v d + v e
  hreg2 : 99967/200000 ≤ v a + v b + 3*v c/2 + v e
  hreg3 : 99967/200000 ≤ v b + 3*v c/2 + v d + 2*v e
  hint0 : v a + v b + 3*v c/2 ≤ 99967/200000
  hint1 : v a + v b + v c ≤ 52/125
  byb : v f = 13/1000
  block : ¬ Flexible v [a,b,c,d,e,f] 0 ν

variable {a b c d e f : α}

set_option maxHeartbeats 1000000 in
theorem Ffo.case1 (r : Ffo v a b c d e f ν)
    (h2 : ν < v a + v b + v c + v e + 27/200000)
    (h4 : 49997/100000 < ν + v a/2 + v d) : False := by
  by_cases h6 : v a + v b + v c + 2627/200000 ≤ ν
  · by_cases h7 : v b + v c + v d + v e + 27/200000 ≤ ν
    · refine r.block ⟨[a,b,c,f],[],[d],[e],
        (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=f) (l₁:=[d,e]) (l₂:=[]))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h6, r.byb]
      · linarith only [r.ho3, r.hc3, r.hint1, h2, r.byb]
      · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg0, r.byb]
      · linarith only [r.ho3, r.hc3, h2, r.byb]
      · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg0, h2, r.byb]
    have h7 : ν < v b + v c + v d + v e + 27/200000 := lt_of_not_ge h7
    refine r.block ⟨[a,b,c,f],[d],[e],[],
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=f) (l₁:=[d,e]) (l₂:=[]))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h6, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg0, h7, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg0, r.byb]
  have h6 : ν < v a + v b + v c + 2627/200000 := lt_of_not_ge h6
  by_cases h10 : ν + v c/2 + v e ≤ 49997/100000
  · refine r.block ⟨[a,b,d,f],[],[c,e],[],
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[c,e]) (l₂:=[])))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho0, r.ho3, r.hc3, r.hreg1, r.hreg3, h4, r.byb]
    · linarith only [r.ho0, r.ho1, r.hc3, r.hreg3, r.hint1, h10, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.byb]
    · linarith only [r.ho0, r.ho1, r.hint1, h10, r.byb]
    · linarith only [r.ho1, r.ho3, r.hc3, r.hint1, h4, h10, r.byb]
  have h10 : 49997/100000 < ν + v c/2 + v e := lt_of_not_ge h10
  by_cases h12 : v a + v b + v d + v e + 27/200000 ≤ ν
  · refine r.block ⟨[a,b,d,e],[],[c],[f],
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h12, r.byb]
    · linarith only [r.ho0, r.ho1, r.hint1, h6, r.byb]
    · linarith only [r.ho0, r.ho1, r.hint1, r.byb]
  have h12 : ν < v a + v b + v d + v e + 27/200000 := lt_of_not_ge h12
  refine r.block ⟨[a,b,d,f],[],[c,e],[],
    (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[c,e]) (l₂:=[])))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho0, r.ho3, r.hc3, r.hreg3, r.hint1, h10, r.byb]
  · linarith only [r.ho0, r.ho3, r.hc3, r.hreg1, r.hreg3, h12, r.byb]
  · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.byb]
  · linarith only [r.ho3, r.hc3, h12, r.byb]
  · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hint1, h12, r.byb]

set_option maxHeartbeats 1000000 in
theorem Ffo.case2 (r : Ffo v a b c d e f ν)
    (h1 : v b + v c + v e + 2627/200000 ≤ ν)
    (h2 : ν < v a + v b + v c + v e + 27/200000) : False := by
  by_cases h4 : ν + v a/2 + v d ≤ 49997/100000
  · refine r.block ⟨[b,c,e,f],[],[a,d],[],
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a,d]) (l₂:=[])))))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h1, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hreg3, r.hint1, h4, r.byb]
    · linarith only [r.ho1, r.ho3, r.hc3, r.hreg1, r.hreg3, r.byb]
    · linarith only [r.ho1, r.ho3, r.hc3, r.hreg3, r.hint1, h4, r.byb]
    · linarith only [r.ho1, r.ho3, r.hc3, r.hreg3, r.hint1, h4, r.byb]
  have h4 : 49997/100000 < ν + v a/2 + v d := lt_of_not_ge h4
  exact r.case1 h2 h4

set_option maxHeartbeats 1000000 in
theorem Ffo.case3 (r : Ffo v a b c d e f ν)
    (h1 : v b + v c + v e + 2627/200000 ≤ ν) : False := by
  by_cases h2 : v a + v b + v c + v e + 27/200000 ≤ ν
  · refine r.block ⟨[a,b,c,e],[],[],[d,f],
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f]))))),?_,(by simp),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h2, r.byb]
    · linarith only [r.ho0, r.ho1, r.hc3, r.hreg0, r.byb]
  have h2 : ν < v a + v b + v c + v e + 27/200000 := lt_of_not_ge h2
  exact r.case2 h1 h2

set_option maxHeartbeats 1000000 in
theorem Ffo.impossible (r : Ffo v a b c d e f ν) : False := by
  by_cases h1 : v b + v c + v e + 2627/200000 ≤ ν
  · exact r.case3 h1
  have h1 : ν < v b + v c + v e + 2627/200000 := lt_of_not_ge h1
  refine r.block ⟨[b,c,e],[d,f],[a],[],
    ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[a]) (l₂:=[])))))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hn, r.ho0, r.ho1, r.ho3, r.hc3, r.hint1, r.byb]
  · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hint1, h1, r.byb]
  · linarith only [r.ho1, r.ho3, r.hc3, r.hreg3, r.hint1, r.byb]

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

structure Fhi (v : α → ℝ) (a b c d e f : α) (ν : ℝ) : Prop where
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
  hreg0 : 99967/200000 ≤ v a + v b + 2*v c
  hreg1 : 99967/200000 ≤ v b + 2*v c + v d + v e
  hreg2 : 99967/200000 ≤ v a + v b + 3*v c/2 + v e
  hreg3 : 99967/200000 ≤ v b + 3*v c/2 + v d + 2*v e
  hint0 : v a + v b + 3*v c/2 ≤ 99967/200000
  hint1 : 52/125 ≤ v a + v b + v c
  byb : v f = 3/1250
  block : ¬ Flexible v [a,b,c,d,e,f] 0 ν

variable {a b c d e f : α}

set_option maxHeartbeats 1000000 in
theorem Fhi.case1 (r : Fhi v a b c d e f ν)
    (h2 : ν < v a + v b + v c + v e + 27/200000)
    (h4 : 49877/100000 < ν + v a/2 + v d)
    (h8 : 3*ν/2 + v a/2 + v b/2 + v c/2 + 3*v d + 3*v e ≤ 62381/50000) : False := by
  by_cases h9 : ν + v c/2 + v e ≤ 49997/100000
  · refine r.block ⟨[a,b,d,f],[],[c,e],[],
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[c,e]) (l₂:=[])))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho0, r.ho3, r.hc3, r.hreg3, r.hint1, h4, r.byb]
    · linarith only [r.ho0, r.ho1, r.hc3, r.hreg3, r.hint0, h9, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.byb]
    · linarith only [r.ho0, r.ho1, r.hint0, h9, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hint0, h9, r.byb]
  have h9 : 49997/100000 < ν + v c/2 + v e := lt_of_not_ge h9
  by_cases h11 : v a + v b + v c + 507/200000 ≤ ν
  · refine r.block ⟨[a,b,c,f],[],[],[d,e],
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=f) (l₁:=[d,e]) (l₂:=[]))))),?_,(by simp),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h11, r.byb]
    · linarith only [r.ho3, r.hc3, r.hint1, r.byb]
    · linarith only [r.ho3, r.hc3, h2, r.byb]
    · linarith only [h8, r.byb]
  have h11 : ν < v a + v b + v c + 507/200000 := lt_of_not_ge h11
  by_cases h13 : ν + v c/2 ≤ 49997/100000
  · by_cases h14 : v a + v b + v d + v e + 27/200000 ≤ ν
    · refine r.block ⟨[a,b,d,e],[],[c],[f],
        (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h14, r.byb]
      · linarith only [h13, r.byb]
      · linarith only [r.ho0, r.ho1, r.hint0, r.byb]
    have h14 : ν < v a + v b + v d + v e + 27/200000 := lt_of_not_ge h14
    refine r.block ⟨[a,b,d,f],[],[c,e],[],
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[c,e]) (l₂:=[])))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho0, r.ho3, r.hc1, r.hc3, r.hreg3, h9, r.byb]
    · linarith only [r.ho0, r.ho3, r.hc3, r.hreg3, r.hint1, h14, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.byb]
    · linarith only [r.ho3, r.hc3, h14, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hint0, h14, r.byb]
  have h13 : 49997/100000 < ν + v c/2 := lt_of_not_ge h13
  refine r.block ⟨[a,b,c],[d,f],[],[e],
    (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[e]) (l₂:=[])))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hint0, h13, r.byb]
  · linarith only [r.ho3, r.hc1, r.hc3, r.hreg3, r.hint0, h11, r.byb]
  · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, h11, h13, r.byb]

set_option maxHeartbeats 1000000 in
theorem Fhi.case2 (r : Fhi v a b c d e f ν)
    (h2 : ν < v a + v b + v c + v e + 27/200000)
    (h4 : 49877/100000 < ν + v a/2 + v d) : False := by
  by_cases h8 : 3*ν/2 + v a/2 + v b/2 + v c/2 + 3*v d + 3*v e ≤ 62381/50000
  · exact r.case1 h2 h4 h8
  have h8 : 62381/50000 < 3*ν/2 + v a/2 + v b/2 + v c/2 + 3*v d + 3*v e := lt_of_not_ge h8
  refine r.block ⟨[a,b,c,f],[],[d],[e],
    (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=f) (l₁:=[d,e]) (l₂:=[]))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho3, r.hc3, h8, r.byb]
  · linarith only [r.ho3, r.hc3, h2, h8, r.byb]
  · linarith only [r.ho3, r.hc3, r.hint1, r.byb]
  · linarith only [r.ho3, r.hc3, h2, r.byb]
  · linarith only [r.ho3, r.hc3, r.hint1, h2, r.byb]

set_option maxHeartbeats 1000000 in
theorem Fhi.case3 (r : Fhi v a b c d e f ν)
    (h1 : v b + v c + v e + 27/200000 ≤ ν)
    (h2 : ν < v a + v b + v c + v e + 27/200000) : False := by
  by_cases h4 : ν + v a/2 + v d ≤ 49877/100000
  · by_cases h5 : v b + v c + v e + 507/200000 ≤ ν
    · refine r.block ⟨[b,c,e,f],[],[a,d],[],
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a,d]) (l₂:=[])))))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h5, r.byb]
      · linarith only [r.ho0, r.ho1, r.ho3, r.hreg3, r.hint0, h4, r.byb]
      · linarith only [r.ho1, r.ho3, r.hc3, r.hreg3, r.hint1, r.byb]
      · linarith only [r.ho1, r.ho3, r.hc3, r.hreg3, r.hint0, h4, r.byb]
      · linarith only [r.ho1, r.ho3, r.hc3, r.hreg3, r.hint0, h4, r.byb]
    have h5 : ν < v b + v c + v e + 507/200000 := lt_of_not_ge h5
    refine r.block ⟨[b,c,e],[a],[],[d,f],
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c (List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[f])))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h1, r.byb]
    · linarith only [r.ho3, r.hc1, r.hc3, r.hreg3, r.hint0, h5, r.byb]
    · linarith only [r.hc3, r.hint1, r.byb]
  have h4 : 49877/100000 < ν + v a/2 + v d := lt_of_not_ge h4
  exact r.case2 h2 h4

set_option maxHeartbeats 1000000 in
theorem Fhi.case4 (r : Fhi v a b c d e f ν)
    (h1 : v b + v c + v e + 27/200000 ≤ ν) : False := by
  by_cases h2 : v a + v b + v c + v e + 27/200000 ≤ ν
  · refine r.block ⟨[a,b,c,e],[],[],[d,f],
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f]))))),?_,(by simp),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h2, r.byb]
    · linarith only [r.hc3, r.hint1, r.byb]
  have h2 : ν < v a + v b + v c + v e + 27/200000 := lt_of_not_ge h2
  exact r.case3 h1 h2

set_option maxHeartbeats 1000000 in
theorem Fhi.impossible (r : Fhi v a b c d e f ν) : False := by
  by_cases h1 : v b + v c + v e + 27/200000 ≤ ν
  · exact r.case4 h1
  have h1 : ν < v b + v c + v e + 27/200000 := lt_of_not_ge h1
  refine r.block ⟨[a,b,f],[d],[c,e],[],
    (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=f) (l₁:=[c,d,e]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e])))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hn, r.ho3, r.hc1, r.hc3, r.hint0, h1, r.byb]
  · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, h1, r.byb]
  · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.byb]
  · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, h1, r.byb]
  · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hint0, h1, r.byb]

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

structure Ffe (v : α → ℝ) (a b c d e f : α) (ν : ℝ) : Prop where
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
  hreg0 : 1661/20000 ≤ v d + v e
  hreg1 : 99967/200000 ≤ v a + v b + v c + 3*v e/2
  hint0 : v a + v b + 3*v c/2 ≤ 99967/200000
  byb : v f = 3/1250
  block : ¬ Flexible v [a,b,c,d,e,f] 0 ν

variable {a b c d e f : α}

set_option maxHeartbeats 1000000 in
theorem Ffe.case1 (r : Ffe v a b c d e f ν)
    (h5 : ν < v a + v b + v c + 507/200000)
    (h8 : 49997/100000 < ν + v a/2 + v d) : False := by
  by_cases h10 : ν + v c/2 + v e ≤ 49997/100000
  · refine r.block ⟨[a,b,d,f],[],[c,e],[],
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[c,e]) (l₂:=[])))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ha, r.ho3, r.hc1, r.hc3, r.hreg1, h8, r.byb]
    · linarith only [r.ha, r.hc1, r.hreg1, r.hint0, h10, r.byb]
    · linarith only [r.ho1, r.ho3, r.hc3, h8, h10, r.byb]
    · linarith only [r.ho0, r.ho1, r.hint0, h10, r.byb]
    · linarith only [r.ho1, r.ho3, r.hc3, r.hint0, h8, h10, r.byb]
  have h10 : 49997/100000 < ν + v c/2 + v e := lt_of_not_ge h10
  by_cases h12 : ν + v a/2 ≤ 49997/100000
  · by_cases h13 : v b + v c + v d + v e + 27/200000 ≤ ν
    · refine r.block ⟨[b,c,d,e],[],[a],[f],
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[f])))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h13, r.byb]
      · linarith only [h12, r.byb]
      · linarith only [r.ha, r.byb]
    have h13 : ν < v b + v c + v d + v e + 27/200000 := lt_of_not_ge h13
    refine r.block ⟨[a,b,d,f],[],[c,e],[],
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[c,e]) (l₂:=[])))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho3, r.hc1, r.hc3, r.hreg1, h10, h13, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, h13, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, h13, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hint0, h13, r.byb]
  have h12 : 49997/100000 < ν + v a/2 := lt_of_not_ge h12
  by_cases h16 : ν + v c/2 ≤ 49997/100000
  · refine r.block ⟨[a,b,d,e,f],[],[c],[],
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[c]) (l₂:=[])))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ha, r.ho3, r.hc1, r.hc3, h5, h12, r.byb]
    · linarith only [h16, r.byb]
    · linarith only [r.ho0, r.ho1, r.hint0, r.byb]
  have h16 : 49997/100000 < ν + v c/2 := lt_of_not_ge h16
  refine r.block ⟨[a,b,c],[d,f],[],[e],
    (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[e]) (l₂:=[])))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hint0, h16, r.byb]
  · linarith only [r.ha, r.hc1, r.hc3, r.hint0, h5, r.byb]
  · linarith only [r.ho1, r.ho3, r.hc3, h5, h12, h16, r.byb]

set_option maxHeartbeats 1000000 in
theorem Ffe.case2 (r : Ffe v a b c d e f ν)
    (h5 : ν < v a + v b + v c + 507/200000)
    (h7 : v b + v c + v e + 507/200000 ≤ ν) : False := by
  by_cases h8 : ν + v a/2 + v d ≤ 49997/100000
  · refine r.block ⟨[b,c,e,f],[d],[a],[],
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[a,d]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[])))))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h7, r.byb]
    · linarith only [h8, r.byb]
    · linarith only [r.ha, r.byb]
  have h8 : 49997/100000 < ν + v a/2 + v d := lt_of_not_ge h8
  exact r.case1 h5 h8

set_option maxHeartbeats 1000000 in
theorem Ffe.case3 (r : Ffe v a b c d e f ν)
    (h1 : 49997/100000 < ν + v c + v e/2)
    (h5 : ν < v a + v b + v c + 507/200000) : False := by
  by_cases h7 : v b + v c + v e + 507/200000 ≤ ν
  · exact r.case2 h5 h7
  have h7 : ν < v b + v c + v e + 507/200000 := lt_of_not_ge h7
  by_cases h19 : ν + v c + v d + v e ≤ 116527/200000
  · refine r.block ⟨[a,b,f],[e],[c,d],[],
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=f) (l₁:=[c,d,e]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=e) (l₁:=[c,d]) (l₂:=[])))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho3, r.hc1, r.hc3, r.hint0, h1, h7, r.byb]
    · linarith only [r.ho0, r.ho3, r.hc3, h7, h19, r.byb]
    · linarith only [r.ho0, r.ho1, r.hc3, r.byb]
    · linarith only [h19, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hint0, h19, r.byb]
  have h19 : 116527/200000 < ν + v c + v d + v e := lt_of_not_ge h19
  refine r.block ⟨[b,c,e],[d,f],[a],[],
    ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[a]) (l₂:=[])))))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, h19, r.byb]
  · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hint0, h7, r.byb]
  · linarith only [r.ho1, r.ho3, r.hc3, r.hint0, h7, h19, r.byb]

set_option maxHeartbeats 1000000 in
theorem Ffe.case4 (r : Ffe v a b c d e f ν)
    (h1 : 49997/100000 < ν + v c + v e/2)
    (h3 : ν < v a + v b + v c + v e + 27/200000) : False := by
  by_cases h5 : v a + v b + v c + 507/200000 ≤ ν
  · refine r.block ⟨[a,b,c,f],[],[],[d,e],
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=f) (l₁:=[d,e]) (l₂:=[]))))),?_,(by simp),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h5, r.byb]
    · linarith only [r.ho3, r.hc3, r.hreg1, r.byb]
    · linarith only [r.ho3, r.hc3, h3, r.byb]
    · linarith only [r.ho3, r.hc3, r.hreg1, h3, r.byb]
  have h5 : ν < v a + v b + v c + 507/200000 := lt_of_not_ge h5
  exact r.case3 h1 h5

set_option maxHeartbeats 1000000 in
theorem Ffe.case5 (r : Ffe v a b c d e f ν)
    (h1 : 49997/100000 < ν + v c + v e/2) : False := by
  by_cases h3 : v a + v b + v c + v e + 27/200000 ≤ ν
  · refine r.block ⟨[a,b,c,e],[],[],[d,f],
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f]))))),?_,(by simp),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h3, r.byb]
    · linarith only [r.ho3, r.hc3, r.hreg1, r.byb]
  have h3 : ν < v a + v b + v c + v e + 27/200000 := lt_of_not_ge h3
  exact r.case4 h1 h3

set_option maxHeartbeats 1000000 in
theorem Ffe.impossible (r : Ffe v a b c d e f ν) : False := by
  by_cases h1 : ν + v c + v e/2 ≤ 49997/100000
  · refine r.block ⟨[a,b,f],[c],[e],[d],
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=f) (l₁:=[c,d,e]) (l₂:=[])).trans (List.Perm.cons f (List.Perm.cons c (List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[]))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hn, r.ha, r.hc1, r.byb]
    · linarith only [h1, r.byb]
    · linarith only [r.ho3, r.hc3, r.hreg1, r.byb]
  have h1 : 49997/100000 < ν + v c + v e/2 := lt_of_not_ge h1
  exact r.case5 h1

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

structure Fsp (v : α → ℝ) (a b c d e f : α) (ν : ℝ) : Prop where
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
  hreg0 : 99967/200000 ≤ v b + 2*v c + 3*v e/2
  hreg1 : 99967/200000 ≤ v b + 3*v c/2 + v d + 2*v e
  hint0 : v a + v b + 3*v c/2 ≤ 99967/200000
  byb : v f = 3/1250
  block : ¬ Flexible v [a,b,c,d,e,f] 0 ν

variable {a b c d e f : α}

set_option maxHeartbeats 1000000 in
theorem Fsp.case1 (r : Fsp v a b c d e f ν)
    (h1 : ν + v c ≤ 49997/100000) : False := by
  by_cases h2 : 3*ν/2 + v a/2 + v b/2 + 2*v c + 3*v d + 3*v e ≤ 62381/50000
  · by_cases h3 : ν + v c + v d + v e ≤ 116527/200000
    · refine r.block ⟨[a,b,f],[c],[],[d,e],
        (List.Perm.cons a (List.Perm.cons b (List.perm_middle (a:=f) (l₁:=[c,d,e]) (l₂:=[])))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.hn, r.ho3, r.hc1, r.hc3, r.hreg0, r.hint0, r.byb]
      · linarith only [r.ho0, r.ho1, r.ho3, r.hreg1, r.hint0, h3, r.byb]
      · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg0, r.byb]
      · linarith only [h3, r.byb]
      · linarith only [h2, r.byb]
    have h3 : 116527/200000 < ν + v c + v d + v e := lt_of_not_ge h3
    by_cases h5 : v b + v c + v e + 507/200000 ≤ ν
    · refine r.block ⟨[b,c,e,f],[d],[a],[],
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[a,d]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[])))))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h5, r.byb]
      · linarith only [r.ho0, r.ho3, r.hreg0, r.hreg1, r.hint0, h2, r.byb]
      · linarith only [r.ho1, r.ho3, r.hc3, r.hreg0, r.hint0, r.byb]
    have h5 : ν < v b + v c + v e + 507/200000 := lt_of_not_ge h5
    refine r.block ⟨[b,c,e],[d,f],[a],[],
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[a]) (l₂:=[])))))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, h3, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hint0, h5, r.byb]
    · linarith only [r.ho1, r.ho3, r.hc3, r.hint0, h3, h5, r.byb]
  have h2 : 62381/50000 < 3*ν/2 + v a/2 + v b/2 + 2*v c + 3*v d + 3*v e := lt_of_not_ge h2
  by_cases h8 : v b + v c + v e + 507/200000 ≤ ν
  · refine r.block ⟨[b,c,e,f],[d],[a],[],
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[a,d]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[])))))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h8, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg0, h1, r.byb]
    · linarith only [r.ho1, r.ho3, r.hc3, r.hreg0, r.hint0, r.byb]
  have h8 : ν < v b + v c + v e + 507/200000 := lt_of_not_ge h8
  refine r.block ⟨[b,c,e],[d,f],[a],[],
    ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[a]) (l₂:=[])))))))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg0, h2, r.byb]
  · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, h2, h8, r.byb]
  · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, h2, h8, r.byb]

set_option maxHeartbeats 1000000 in
theorem Fsp.case2 (r : Fsp v a b c d e f ν)
    (h1 : 49997/100000 < ν + v c) : False := by
  by_cases h11 : v a + v b + v c + v e + 27/200000 ≤ ν
  · refine r.block ⟨[a,b,c,e],[],[],[d,f],
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f]))))),?_,(by simp),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h11, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg0, r.byb]
  have h11 : ν < v a + v b + v c + v e + 27/200000 := lt_of_not_ge h11
  by_cases h13 : v a + v b + v c + 507/200000 ≤ ν
  · refine r.block ⟨[a,b,c,f],[],[],[d,e],
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=f) (l₁:=[d,e]) (l₂:=[]))))),?_,(by simp),Or.inr ⟨?_,?_,?_⟩⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h13, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg0, r.byb]
    · linarith only [r.ho3, r.hc3, h11, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg0, h11, r.byb]
  have h13 : ν < v a + v b + v c + 507/200000 := lt_of_not_ge h13
  by_cases h15 : v a + v b + v c + 27/200000 ≤ ν
  · refine r.block ⟨[a,b,c],[d,f],[],[e],
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[e]) (l₂:=[])))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h15, r.byb]
    · linarith only [r.ho3, r.hc1, r.hc3, r.hreg0, r.hint0, h13, r.byb]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hreg0, r.byb]
  have h15 : ν < v a + v b + v c + 27/200000 := lt_of_not_ge h15
  by_cases h17 : v a + v b + v d + v e + 27/200000 ≤ ν
  · refine r.block ⟨[a,b,d,e],[],[c],[f],
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])))))),?_,le_trans ?_ (le_max_right _ _),Or.inl ?_⟩
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h17, r.byb]
    · linarith only [r.hint0, h15, r.byb]
    · linarith only [r.ho0, r.ho1, r.hint0, r.byb]
  have h17 : ν < v a + v b + v d + v e + 27/200000 := lt_of_not_ge h17
  refine r.block ⟨[a,b,d,f],[],[c,e],[],
    (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[c,e]) (l₂:=[])))))),?_,le_trans ?_ (le_max_right _ _),Or.inr ⟨?_,?_,?_⟩⟩
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho3, r.hc1, r.hc3, r.hreg0, r.hint0, h1, r.byb]
  · linarith only [r.ho0, r.ho3, r.hc1, r.hc3, r.hreg0, h17, r.byb]
  · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.byb]
  · linarith only [r.ho3, r.hc3, h17, r.byb]
  · linarith only [r.ho0, r.ho1, r.ho3, r.hc3, r.hint0, h17, r.byb]

set_option maxHeartbeats 1000000 in
theorem Fsp.impossible (r : Fsp v a b c d e f ν) : False := by
  by_cases h1 : ν + v c ≤ 49997/100000
  · exact r.case1 h1
  have h1 : 49997/100000 < ν + v c := lt_of_not_ge h1
  exact r.case2 h1

end WangS2.Regions

end
end
