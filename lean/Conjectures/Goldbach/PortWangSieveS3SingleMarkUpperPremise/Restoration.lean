import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Placements
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Feasible

section

/-! The six-prime obstruction is covered by eight convex regions. -/

noncomputable section
namespace WangS3.Geometry
open WangS1.Split WangS4.Pack
variable {α : Type*} {v : α → ℝ} {m ν : ℝ} {xs : List α}

def sixMask (m a b c d e x : ℝ) (i : Fin 8) : Prop :=
  match i with
  | 0 => 1661/20000 ≤ e/2 + x
  | 1 => 1661/20000 ≤ b ∧ 23/625 ≤ x ∧ c ≤ 8/125
  | 2 => 1661/20000 ≤ c ∧ 23/625 ≤ x
  | 3 => 1661/20000 ≤ a ∧ 4/25 ≤ m ∧ 9/250 ≤ x ∧ b ≤ 8/125
  | 4 => 99967/200000 ≤ m+a+b+c+d+x ∧ 1661/20000 ≤ d+x/2
  | 5 => 99967/200000 ≤ m+a+b+c+d+x ∧ 1661/20000 ≤ b ∧ 7/20 ≤ m+a+b
  | 6 => 99967/200000 ≤ m+a+b+c+e+x
  | 7 => 97/500 ≤ m ∧ 13/200 ≤ d ∧ 273/500 ≤ m+a+b+c+d+e+x

def Six (v : α → ℝ) (xs : List α) (m : ℝ) (i : Fin 8) : Prop :=
  sixMask m (term v xs 0) (term v xs 1) (term v xs 2) (term v xs 3)
    (term v xs 4) (term v xs 5) i

set_option maxHeartbeats 800000 in
theorem six (hm : 899/10000 ≤ m) (hu : m ≤ 25/128)
    (hn : 333/1000 ≤ ν) (hv : ν ≤ 1/2)
    (h : UpperData (5825/10000-m) v xs) (hi : 5 < xs.length)
    (he : Obstruction v xs m 5)
    (hh : ¬ HighFour v xs m) (hl : ¬ LowFour v xs m)
    (hs : ∀ i, ¬ Six v xs m i) :
    Packed v (xs.take 6) m ν := by
  obtain ⟨a,b,c,d,e,f,ys,rfl⟩ : ∃ a b c d e f ys, xs = a::b::c::d::e::f::ys := by
    cases xs with
    | nil => simp at hi
    | cons a xs =>
      cases xs with
      | nil => simp at hi
      | cons b xs =>
        cases xs with
        | nil => simp at hi
        | cons c xs =>
          cases xs with
          | nil => simp at hi
          | cons d xs =>
            cases xs with
            | nil => simp at hi
            | cons e xs =>
              cases xs with
              | nil => simp at hi
              | cons f ys => exact ⟨a,b,c,d,e,f,ys,rfl⟩
  have h₀ := h.cube 0 (by decide)
  have h₂ := h.cube 2 (by decide)
  have h₄ := h.cube 4 (by decide)
  simp only [Obstruction] at he
  simp [acc,term] at he h₀ h₂ h₄
  by_contra hf
  apply SixRange.impossible (v:=v) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) (f:=f) (m:=m) (ν:=ν)
  exact ⟨hm,hu,hn,hv,by simpa [term] using h.cap 0,
    by simpa [term] using h.pos 5,by linarith only [he],
    by simpa [term] using h.mono (show 0 ≤ 1 by decide),
    by simpa [term] using h.mono (show 1 ≤ 2 by decide),
    by simpa [term] using h.mono (show 2 ≤ 3 by decide),
    by simpa [term] using h.mono (show 3 ≤ 4 by decide),
    by simpa [term] using h.mono (show 4 ≤ 5 by decide),
    by linarith only [h₀],by linarith only [h₂],by linarith only [h₄],hf,
    fun h' => hh (high_four h (by simp [term]; linarith only [h'])),
    fun h' => hl (by simp [LowFour,term]; linarith only [h']),hs 0,hs 1,hs 2,hs 3,hs 4,hs 5,hs 6,hs 7⟩

end WangS3.Geometry

end
end

section

/-! Prefix certificates for the fine upper correction. Each successful
placement is witnessed by a permutation of the original list. -/

noncomputable section
namespace WangS3.Geometry
open WangS1.Split

variable {α : Type*} {v : α → ℝ} {m ν : ℝ}

structure WideSix (v : α → ℝ) (a b c d e f : α) (m ν : ℝ) : Prop where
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
  block : ¬ Wide v [a,b,c,d,e,f] m ν
  wide : ¬ (1661/20000 ≤ v d)
  thin : ¬ (99967/200000 ≤ m + v b + v c + 2*v d)
  flat : ¬ (61/1000 ≤ v f ∧ v a ≤ v f + 1/125)
  double : ¬ (71/1000 ≤ v d ∧ v a ≤ v d + 1/250 ∧ 3/125 ≤ v f ∧ v e ≤ 23/500 ∧ v e ≤ v f + 1/500 ∧ 99967/200000 ≤ m + v a + v b + v c + v d + v f ∧ 1661/20000 ≤ v d + v f/2)
  triple : ¬ (71/1000 ≤ v c ∧ v a ≤ v c + 1/250 ∧ 7/200 ≤ v f ∧ v d ≤ 23/500 ∧ v d ≤ v f + 9/1000 ∧ 99967/200000 ≤ m + v a + v b + v c + v e + v f ∧ v e ≤ v f + 1/500)

variable {a b c d e f : α}

set_option maxHeartbeats 1000000 in
theorem WideSix.case1 (r : WideSix v a b c d e f m ν)
    (h8 : ν < m + v a + v b + v c + 27/200000)
    (h10 : ν + v a + v d + v e ≤ 116527/200000)
    (h11 : 49997/100000 < ν + v d + v e)
    (h13 : 1932739/2000000 < 3*ν/2 + 5*v c/2 + 3*v d/2 + 2*v f)
    (h17 : ν < m + v b + v c + v e + v f + 27/200000)
    (h19 : ν + v a/2 + v f ≤ 49997/100000) : False := by
  by_cases h20 : m + v b + v c + v d + 27/200000 ≤ ν
  · refine not_wide r.block [b,c,d] [f] [a] [e]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[a,e]) (l₂:=[])))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h20]
    · linarith only [r.ho3, r.ho4, h10]
    · linarith only [r.hc4, h8, h10, h11]
    · linarith only [r.ho3, r.ho4, r.hc4, h8, h10, h11]
    · linarith only [h19]
  have h20 : ν < m + v b + v c + v d + 27/200000 := lt_of_not_ge h20
  by_cases h22 : m + v c + v d + v e + v f + 27/200000 ≤ ν
  · refine not_wide r.block [c,d,e,f] [a] [] [b]
      ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a,b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a,b]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a,b]) (l₂:=[])))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h22]
    · linarith only [r.ho0, r.ho4, r.hc2, r.hc4, h11, h13, h17, h20]
    · linarith only [r.ho0, h10, h11]
    · linarith only [r.ho0, r.ho4, r.hc2, h10, h11, h13, h17, h20]
    · linarith only [r.hu, r.ho0, r.ho4, r.hc2, h10, h13, h17, h20]
  have h22 : ν < m + v c + v d + v e + v f + 27/200000 := lt_of_not_ge h22
  by_cases h24 : v e ≤ v f + 1/500
  · by_cases h25 : 99967/200000 ≤ m + v a + v b + v c + v d + v f
    · apply r.double
      refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
      · linarith only [r.ho0, r.ho1, r.ho4, r.hc4, h10, h13, h20, h22]
      · linarith only [r.ho1, r.ho4, r.hc4, h11, h13, h20, h22]
      · linarith only [r.ho0, r.ho1, r.ho2, r.hc2, r.hc4, h13, h17]
      · linarith only [r.hc4, h8, h11]
      · linarith only [h24]
      · linarith only [h25]
      · linarith only [r.ho0, r.ho1, r.ho4, r.hc4, h10, h13, h22]
    have h25 : m + v a + v b + v c + v d + v f < 99967/200000 := lt_of_not_ge h25
    refine not_wide r.block [a,b,e] [d,f] [] [c]
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[c,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[c]) (l₂:=[])))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho4, r.hc4, h11, h13, h25]
    · linarith only [r.ho0, r.ho1, r.ho4, h10]
    · linarith only [r.ho0, r.ho1, h10, h11]
    · linarith only [r.ho0, r.ho1, r.ho4, r.hc4, h11, h17]
    · linarith only [h8, h25]
  have h24 : v f + 1/500 < v e := lt_of_not_ge h24
  refine not_wide r.block [a,b,e] [d,f] [] [c]
    (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[c,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[c]) (l₂:=[])))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho0, r.ho1, r.hc4, h11, h13, h17, h24]
  · linarith only [r.ho0, r.ho1, r.hc4, h17, h24]
  · linarith only [r.ho0, r.ho1, r.hc4, h11, h17, h24]
  · linarith only [r.ho0, r.ho1, r.hc4, h11, h17, h24]
  · linarith only [r.ho0, r.ho1, r.hc4, h8, h13, h17, h24]

set_option maxHeartbeats 1000000 in
theorem WideSix.case2 (r : WideSix v a b c d e f m ν)
    (h5 : ν < m + v b + v c + v d + v f + 27/200000)
    (h8 : ν < m + v a + v b + v c + 27/200000)
    (h10 : ν + v a + v d + v e ≤ 116527/200000)
    (h11 : 49997/100000 < ν + v d + v e)
    (h13 : 1932739/2000000 < 3*ν/2 + 5*v c/2 + 3*v d/2 + 2*v f)
    (h17 : ν < m + v b + v c + v e + v f + 27/200000) : False := by
  by_cases h19 : ν + v a/2 + v f ≤ 49997/100000
  · exact r.case1 h8 h10 h11 h13 h17 h19
  have h19 : 49997/100000 < ν + v a/2 + v f := lt_of_not_ge h19
  by_cases h29 : v a ≤ v c + 1/250
  · apply r.triple
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · linarith only [r.hu, r.ho0, r.ho4, r.hc4, h8, h10, h13, h19]
    · linarith only [h29]
    · linarith only [r.hu, r.ho0, r.ho1, r.hc2, r.hc4, h13, h17, h19]
    · linarith only [r.hu, r.ho0, r.ho1, r.ho4, r.hc4, h8, h10, h19]
    · linarith only [r.hu, r.ho0, r.ho1, r.ho4, r.hc2, h10, h17, h19]
    · linarith only [r.ho4, h8, h17, h19]
    · linarith only [r.ho0, r.ho1, r.hc2, r.hc4, h5, h13, h17, h19]
  have h29 : v c + 1/250 < v a := lt_of_not_ge h29
  refine not_wide r.block [a,b,d] [c] [] [e,f]
    (List.Perm.cons a (List.Perm.cons b (List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho4, r.hc4, h10, h11, h13, h19, h29]
  · linarith only [r.ho3, r.ho4, h10, h29]
  · linarith only [r.ho3, r.ho4, r.hc4, h8, h10, h19]
  · linarith only [r.ho3, r.ho4, r.hc4, h8, h10, h19, h29]
  · linarith only [r.ho3, r.ho4, h10, h11, h13, h29]

set_option maxHeartbeats 1000000 in
theorem WideSix.case3 (r : WideSix v a b c d e f m ν)
    (h5 : ν < m + v b + v c + v d + v f + 27/200000)
    (h8 : ν < m + v a + v b + v c + 27/200000)
    (h10 : ν + v a + v d + v e ≤ 116527/200000)
    (h11 : 49997/100000 < ν + v d + v e)
    (h13 : 1932739/2000000 < 3*ν/2 + 5*v c/2 + 3*v d/2 + 2*v f) : False := by
  by_cases h17 : m + v b + v c + v e + v f + 27/200000 ≤ ν
  · refine not_wide r.block [b,c,e,f] [d] [] [a]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[a,d]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[])))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h17]
    · linarith only [r.hi, r.ho0, r.ho1, r.ho2, r.ho4, r.hc2, h10, h13]
    · linarith only [h10, h11]
    · linarith only [r.hi, r.ho2, r.ho4, r.hc2, h10, h11, h13]
    · linarith only [r.hi, r.ho0, r.ho1, r.ho2, r.ho4, r.hc2, h10, h13]
  have h17 : ν < m + v b + v c + v e + v f + 27/200000 := lt_of_not_ge h17
  exact r.case2 h5 h8 h10 h11 h13 h17

set_option maxHeartbeats 1000000 in
theorem WideSix.case4 (r : WideSix v a b c d e f m ν)
    (h5 : ν < m + v b + v c + v d + v f + 27/200000)
    (h8 : ν < m + v a + v b + v c + 27/200000)
    (h10 : ν + v a + v d + v e ≤ 116527/200000)
    (h11 : 49997/100000 < ν + v d + v e) : False := by
  by_cases h13 : 3*ν/2 + 5*v c/2 + 3*v d/2 + 2*v f ≤ 1932739/2000000
  · by_cases h14 : m + v a + v b + v d + 27/200000 ≤ ν
    · refine not_wide r.block [a,b,e] [d] [f] [c]
        (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[c,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[c]) (l₂:=[])))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.hu, r.ho0, r.hc4, h8, h10, h11, h14]
      · linarith only [r.ho0, r.ho1, r.ho4, h10]
      · linarith only [r.ho0, r.ho1, r.hc4, h8, h10, h11, h13]
      · linarith only [h13]
      · linarith only [r.hu, r.hi, r.ho0, r.ho1, r.ho2, r.ho4, h8, h10]
    have h14 : ν < m + v a + v b + v d + 27/200000 := lt_of_not_ge h14
    refine not_wide r.block [a,b,e] [] [c,d,f] []
      (List.Perm.cons a (List.Perm.cons b (List.perm_middle (a:=e) (l₁:=[c,d]) (l₂:=[f])))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ho0, r.ho2, r.hc4, h8, h10, h11]
    · linarith only [r.ho0, r.ho1, r.ho4, h10]
    · linarith only [r.ho0, r.ho1, r.ho2, r.hc4, h8, h10, h11, h13]
    · linarith only [r.ho2, h13]
    · linarith only [r.hu, r.hi, r.ho0, r.ho1, r.ho4, r.hc2, h10, h14]
  have h13 : 1932739/2000000 < 3*ν/2 + 5*v c/2 + 3*v d/2 + 2*v f := lt_of_not_ge h13
  exact r.case3 h5 h8 h10 h11 h13

set_option maxHeartbeats 1000000 in
theorem WideSix.case5 (r : WideSix v a b c d e f m ν)
    (h1 : m + v b + v c + v e + 27/200000 ≤ ν)
    (h5 : ν < m + v b + v c + v d + v f + 27/200000)
    (h8 : ν < m + v a + v b + v c + 27/200000)
    (h10 : ν + v a + v d + v e ≤ 116527/200000) : False := by
  by_cases h11 : ν + v d + v e ≤ 49997/100000
  · refine not_wide r.block [b,c,f] [d,e] [] [a]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=f) (l₁:=[a,d,e]) (l₂:=[])).trans (List.Perm.cons f ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[])))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho4, h1]
    · linarith only [h10]
    · linarith only [r.ha]
    · linarith only [r.ha, h10]
    · linarith only [h11]
  have h11 : 49997/100000 < ν + v d + v e := lt_of_not_ge h11
  exact r.case4 h5 h8 h10 h11

set_option maxHeartbeats 1000000 in
theorem WideSix.case6 (r : WideSix v a b c d e f m ν)
    (h1 : m + v b + v c + v e + 27/200000 ≤ ν)
    (h4 : 3*ν/2 + 5*v a/2 + 3*v d/2 + 3*v f/2 ≤ 1932739/2000000)
    (h5 : ν < m + v b + v c + v d + v f + 27/200000)
    (h8 : ν < m + v a + v b + v c + 27/200000) : False := by
  by_cases h10 : ν + v a + v d + v e ≤ 116527/200000
  · exact r.case5 h1 h5 h8 h10
  have h10 : 116527/200000 < ν + v a + v d + v e := lt_of_not_ge h10
  by_cases h32 : ν + v e + v f ≤ 49997/100000
  · by_cases h33 : m + v b + v c + v d + 27/200000 ≤ ν
    · refine not_wide r.block [b,c,d] [e,f] [] [a]
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a]) (l₂:=[])))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h33]
      · linarith only [r.ho4, r.hc4, h5]
      · linarith only [r.ha]
      · linarith only [r.ha, r.ho4, r.hc4, h5]
      · linarith only [h32]
    have h33 : ν < m + v b + v c + v d + 27/200000 := lt_of_not_ge h33
    refine not_wide r.block [b,d,e,f] [] [a,c] []
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[a,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a,c]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a,c]) (l₂:=[])))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho2, r.ho4, r.hc4, h10]
    · linarith only [r.hu, r.hi, r.ho0, r.ho1, r.hc2, r.hc4, h4, h33]
    · linarith only [r.ha, r.ho0, r.ho1]
    · linarith only [r.ha, r.hi, r.ho0, r.ho1, r.hc2, r.hc4, h4, h33]
    · linarith only [r.hu, r.hi, r.ho0, r.ho1, r.hc2, r.hc4, h4, h33]
  have h32 : 49997/100000 < ν + v e + v f := lt_of_not_ge h32
  refine not_wide r.block [b,c,e,f] [] [a] [d]
    ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a,d]) (l₂:=[])))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho4, r.hc4, h10]
  · linarith only [r.hu, r.ho0, r.hc2, r.hc4, h4, h5, h8, h32]
  · linarith only [r.hu, r.ho0, r.ho4, r.hc2, r.hc4, h4, h8, h32]
  · linarith only [r.hu, r.ho0, r.hc2, r.hc4, h4, h5, h8, h32]
  · linarith only [r.hu, r.ho0, r.hc2, h4, h5, h8]

set_option maxHeartbeats 1000000 in
theorem WideSix.case7 (r : WideSix v a b c d e f m ν)
    (h1 : m + v b + v c + v e + 27/200000 ≤ ν)
    (h4 : 3*ν/2 + 5*v a/2 + 3*v d/2 + 3*v f/2 ≤ 1932739/2000000)
    (h5 : ν < m + v b + v c + v d + v f + 27/200000)
    (h7 : 3*ν/2 + 5*v d/2 + 3*v e/2 + 2*v f ≤ 1932739/2000000) : False := by
  by_cases h8 : m + v a + v b + v c + 27/200000 ≤ ν
  · refine not_wide r.block [a,b,c] [e] [f] [d]
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h8]
    · linarith only [r.ho0, r.ho1, r.ho2, r.ho4, r.hc4, h5]
    · linarith only [r.hm, r.ha, r.ho0, r.ho1, r.ho2, r.ho4, r.hc4]
    · linarith only [h7]
    · linarith only [r.hu, r.ho0, r.ho1, r.ho2, r.ho3, r.ho4, r.hc4, h5]
  have h8 : ν < m + v a + v b + v c + 27/200000 := lt_of_not_ge h8
  exact r.case6 h1 h4 h5 h8

set_option maxHeartbeats 1000000 in
theorem WideSix.case8 (r : WideSix v a b c d e f m ν)
    (h1 : m + v b + v c + v e + 27/200000 ≤ ν)
    (h4 : 3*ν/2 + 5*v a/2 + 3*v d/2 + 3*v f/2 ≤ 1932739/2000000)
    (h5 : ν < m + v b + v c + v d + v f + 27/200000) : False := by
  by_cases h7 : 3*ν/2 + 5*v d/2 + 3*v e/2 + 2*v f ≤ 1932739/2000000
  · exact r.case7 h1 h4 h5 h7
  have h7 : 1932739/2000000 < 3*ν/2 + 5*v d/2 + 3*v e/2 + 2*v f := lt_of_not_ge h7
  by_cases h37 : m + v c + v d + v e + v f + 27/200000 ≤ ν
  · refine not_wide r.block [c,d,e,f] [] [a,b] []
      ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a,b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a,b]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a,b]) (l₂:=[])))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h37]
    · linarith only [r.ho0, r.ho1, r.ho2, r.ho4, r.hc4, h4, h5, h7]
    · linarith only [r.hm, r.ho0, r.ho2, r.ho4, r.hc4, h4, h5, h7]
    · linarith only [r.ho0, r.ho1, r.ho2, r.ho4, r.hc4, h4, h5, h7]
    · linarith only [r.ho0, r.ho1, r.ho2, r.ho4, r.hc4, h4, h5, h7]
  have h37 : ν < m + v c + v d + v e + v f + 27/200000 := lt_of_not_ge h37
  by_cases h39 : v a ≤ v f + 1/125
  · apply r.flat
    refine ⟨?_ ,?_ ⟩
    · linarith only [r.ho0, r.ho1, r.ho2, r.ho4, r.hc4, h5, h7, h37]
    · linarith only [h39]
  have h39 : v f + 1/125 < v a := lt_of_not_ge h39
  refine not_wide r.block [a,b,c] [d] [e] [f]
    (List.Perm.refl _) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hm, r.ho0, r.ho1, r.ho2, r.ho4, r.hc4, h7, h37]
  · linarith only [r.ho1, r.ho2, r.ho4, r.hc4, h37, h39]
  · linarith only [r.hm, r.ho1, r.ho2, r.ho4, r.hc4, h7, h37, h39]
  · linarith only [r.hm, r.ho1, r.ho2, r.ho4, r.hc4, h7, h37, h39]
  · linarith only [r.ho0, r.ho1, r.ho2, r.ho4, r.hc4, h7, h37, h39]

set_option maxHeartbeats 1000000 in
theorem WideSix.case9 (r : WideSix v a b c d e f m ν)
    (h1 : m + v b + v c + v e + 27/200000 ≤ ν)
    (h4 : 3*ν/2 + 5*v a/2 + 3*v d/2 + 3*v f/2 ≤ 1932739/2000000) : False := by
  by_cases h5 : m + v b + v c + v d + v f + 27/200000 ≤ ν
  · refine not_wide r.block [b,c,d,f] [] [a] [e]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[a,e]) (l₂:=[])))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h5]
    · linarith only [r.hu, r.hi, r.ho0, r.ho1, r.ho2, r.ho3, r.hc4, h4]
    · linarith only [r.hm, r.ha, r.ho1, r.ho2, r.ho3, r.hc4]
    · linarith only [r.hu, r.hi, r.ho0, r.ho1, r.ho2, r.ho3, r.hc4, h4]
    · linarith only [r.hu, r.hi, r.ho0, r.ho1, r.ho3, r.ho4, r.hc2, h4]
  have h5 : ν < m + v b + v c + v d + v f + 27/200000 := lt_of_not_ge h5
  exact r.case8 h1 h4 h5

set_option maxHeartbeats 1000000 in
theorem WideSix.case10 (r : WideSix v a b c d e f m ν)
    (h4 : 1932739/2000000 < 3*ν/2 + 5*v a/2 + 3*v d/2 + 3*v f/2)
    (h51 : ν < m + v b + v c + v d + v f + 27/200000)
    (h58 : ν < m + v a + v b + v c + 27/200000)
    (h60 : ν + v e + v f ≤ 49997/100000) : False := by
  by_cases h61 : m + v b + v c + v d + 27/200000 ≤ ν
  · by_cases h62 : ν + v a/2 + v e ≤ 49997/100000
    · by_cases h63 : 3*ν/2 + 2*v a + 2*v e + 5*v f/2 ≤ 1932739/2000000
      · refine not_wide r.block [b,c,d] [] [a,e] [f]
          ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c (List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
        all_goals simp only [mass_cons,mass_nil]
        · linarith only [h61]
        · linarith only [r.ha, r.ho4, h62, h63]
        · linarith only [r.ha, r.ho4, r.hc4, h4, h58]
        · linarith only [h63]
        · linarith only [r.hu, r.ha, r.hi, r.ho0, r.ho2, r.ho4, r.hc2, h62]
      have h63 : 1932739/2000000 < 3*ν/2 + 2*v a + 2*v e + 5*v f/2 := lt_of_not_ge h63
      refine not_wide r.block [b,c,e,f] [] [a] [d]
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a,d]) (l₂:=[])))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.ha, r.ho4, r.hc4, h4]
      · linarith only [r.ha, r.ho4, r.hc4, h58, h62, h63]
      · linarith only [r.ha, r.ho4, r.hc4, h58, h63]
      · linarith only [r.ha, r.ho4, r.hc4, h58, h62, h63]
      · linarith only [r.ha, r.ho4, h62, h63]
    have h62 : 49997/100000 < ν + v a/2 + v e := lt_of_not_ge h62
    refine not_wide r.block [b,c,d] [e,f] [] [a]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a]) (l₂:=[])))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ho0, r.ho2, r.hc2, r.hc4, h58, h62]
    · linarith only [r.ho4, r.hc4, h51]
    · linarith only [r.ha]
    · linarith only [r.ha, r.ho4, r.hc4, h51]
    · linarith only [h60]
  have h61 : ν < m + v b + v c + v d + 27/200000 := lt_of_not_ge h61
  by_cases h67 : ν + v d ≤ 49997/100000
  · refine not_wide r.block [b,c,e,f] [d] [] [a]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[a,d]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[])))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ha, r.ho4, r.hc4, h4]
    · linarith only [r.ho2, r.hc2, h61]
    · linarith only [r.ha]
    · linarith only [r.ha, r.ho2, r.hc2, h61]
    · linarith only [h67]
  have h67 : 49997/100000 < ν + v d := lt_of_not_ge h67
  apply r.thin
  · linarith only [h61, h67]

set_option maxHeartbeats 1000000 in
theorem WideSix.case11 (r : WideSix v a b c d e f m ν)
    (h4 : 1932739/2000000 < 3*ν/2 + 5*v a/2 + 3*v d/2 + 3*v f/2)
    (h51 : ν < m + v b + v c + v d + v f + 27/200000)
    (h58 : ν < m + v a + v b + v c + 27/200000) : False := by
  by_cases h60 : ν + v e + v f ≤ 49997/100000
  · exact r.case10 h4 h51 h58 h60
  have h60 : 49997/100000 < ν + v e + v f := lt_of_not_ge h60
  refine not_wide r.block [b,c,e,f] [d] [] [a]
    ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[a,d]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[])))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho4, r.hc4, h4, h51, h60]
  · linarith only [r.hu, r.ho0, r.ho4, r.hc2, r.hc4, h51, h58, h60]
  · linarith only [r.ho4, r.hc4, h51, h60]
  · linarith only [r.hu, r.ho0, r.ho4, r.hc2, r.hc4, h51, h58, h60]
  · linarith only [r.hu, r.ho0, r.ho4, r.hc2, r.hc4, h51, h58, h60]

set_option maxHeartbeats 1000000 in
theorem WideSix.case12 (r : WideSix v a b c d e f m ν)
    (h4 : 1932739/2000000 < 3*ν/2 + 5*v a/2 + 3*v d/2 + 3*v f/2)
    (h46 : ν < m + v a + v b + v d + v e + 27/200000)
    (h50 : 3*ν/2 + 2*v d + 5*v e/2 + 3*v f/2 ≤ 1932739/2000000)
    (h51 : ν < m + v b + v c + v d + v f + 27/200000)
    (h57 : ν + v d/2 + v f ≤ 49997/100000) : False := by
  by_cases h58 : m + v a + v b + v c + 27/200000 ≤ ν
  · refine not_wide r.block [a,b,c] [f] [d] [e]
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=f) (l₁:=[d,e]) (l₂:=[]))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h58]
    · linarith only [r.ho2, r.ho4, r.hc4, h46]
    · linarith only [r.hm, r.ho1, r.ho2, r.ho4, r.hc4, h4, h50, h51]
    · linarith only [h50]
    · linarith only [h57]
  have h58 : ν < m + v a + v b + v c + 27/200000 := lt_of_not_ge h58
  exact r.case11 h4 h51 h58

set_option maxHeartbeats 1000000 in
theorem WideSix.case13 (r : WideSix v a b c d e f m ν)
    (h46 : ν < m + v a + v b + v d + v e + 27/200000)
    (h51 : ν < m + v b + v c + v d + v f + 27/200000)
    (h57 : 49997/100000 < ν + v d/2 + v f)
    (h71 : 1932739/2000000 < 3*ν/2 + 5*v b/2 + 3*v e/2 + 2*v f)
    (h73 : 49997/100000 < ν + v e + v f) : False := by
  by_cases h75 : 3*ν/2 + 5*v d/2 + 3*v e/2 + 2*v f ≤ 1932739/2000000
  · refine not_wide r.block [a,b,c] [e] [f] [d]
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ho0, r.ho4, r.hc2, r.hc4, h51, h57, h73]
    · linarith only [r.ho2, r.ho4, r.hc4, h46]
    · linarith only [r.ho4, h57, h73, h75]
    · linarith only [h75]
    · linarith only [r.ho0, r.ho4, r.hc4, h51, h71]
  have h75 : 1932739/2000000 < 3*ν/2 + 5*v d/2 + 3*v e/2 + 2*v f := lt_of_not_ge h75
  by_cases h77 : 71/1000 ≤ v d
  · by_cases h78 : v e ≤ 23/500
    · by_cases h79 : 99967/200000 ≤ m + v a + v b + v c + v d + v f
      · apply r.double
        refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
        · linarith only [r.ho2, r.ho4, r.hc4, h46, h75, h79]
        · linarith only [r.ho4, r.hc4, h51, h57, h73, h75]
        · linarith only [r.ho0, r.ho2, r.hc2, r.hc4, h51, h71, h75]
        · linarith only [r.ho4, r.hc4, h79]
        · linarith only [r.ho0, r.ho1, r.ho2, r.hc4, h51, h57, h71, h73]
        · linarith only [h79]
        · linarith only [r.ho2, r.ho4, r.hc4, h46, h75]
      have h79 : m + v a + v b + v c + v d + v f < 99967/200000 := lt_of_not_ge h79
      refine not_wide r.block [a,b,c] [d] [] [e,f]
        (List.Perm.refl _) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.ho4, r.hc4, h57, h75, h79]
      · linarith only [r.ho2, r.ho4, r.hc4, h46]
      · linarith only [r.ho4, h78]
      · linarith only [r.ho2, r.ho4, r.hc4, h46, h78]
      · linarith only [r.ho0, r.ho1, r.ho2, h51, h79]
    have h78 : 23/500 < v e := lt_of_not_ge h78
    refine not_wide r.block [a,b,e,f] [] [c] [d]
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[c,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[c,d]) (l₂:=[])))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho2, r.ho4, r.hc4, h57, h77]
    · linarith only [r.ho2, r.ho4, r.hc4, h46, h57, h78]
    · linarith only [r.ho2, r.ho4, r.hc4, h46, h57, h78]
    · linarith only [r.ho2, r.ho4, r.hc4, h46, h57, h78]
    · linarith only [r.ho0, r.ho1, r.ho2, r.ho4, r.hc4, h51, h77, h78]
  have h77 : v d < 71/1000 := lt_of_not_ge h77
  refine not_wide r.block [a,b,e,f] [] [c] [d]
    (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[c,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[c,d]) (l₂:=[])))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho2, r.ho4, r.hc4, h46, h57, h75]
  · linarith only [r.ho2, r.ho4, r.hc4, h46, h75, h77]
  · linarith only [r.ho0, r.ho1, r.ho4, r.hc4, h51, h57, h75, h77]
  · linarith only [r.ho2, r.ho4, r.hc4, h46, h75, h77]
  · linarith only [r.ho2, r.ho4, r.hc4, h46, h75, h77]

set_option maxHeartbeats 1000000 in
theorem WideSix.case14 (r : WideSix v a b c d e f m ν)
    (h46 : ν < m + v a + v b + v d + v e + 27/200000)
    (h51 : ν < m + v b + v c + v d + v f + 27/200000)
    (h57 : 49997/100000 < ν + v d/2 + v f)
    (h71 : 1932739/2000000 < 3*ν/2 + 5*v b/2 + 3*v e/2 + 2*v f) : False := by
  by_cases h73 : ν + v e + v f ≤ 49997/100000
  · refine not_wide r.block [a,c,d] [e,f] [] [b]
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[b]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b]) (l₂:=[]))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ha, r.ho2, r.ho4, r.hc2, r.hc4, h57, h71]
    · linarith only [r.ho0, r.ho4, r.hc4, h51]
    · linarith only [r.ha, r.ho0]
    · linarith only [r.ha, r.ho0, r.ho4, r.hc4, h51]
    · linarith only [h73]
  have h73 : 49997/100000 < ν + v e + v f := lt_of_not_ge h73
  exact r.case13 h46 h51 h57 h71 h73

set_option maxHeartbeats 1000000 in
theorem WideSix.case15 (r : WideSix v a b c d e f m ν)
    (h4 : 1932739/2000000 < 3*ν/2 + 5*v a/2 + 3*v d/2 + 3*v f/2)
    (h46 : ν < m + v a + v b + v d + v e + 27/200000)
    (h51 : ν < m + v b + v c + v d + v f + 27/200000)
    (h57 : 49997/100000 < ν + v d/2 + v f) : False := by
  by_cases h71 : 3*ν/2 + 5*v b/2 + 3*v e/2 + 2*v f ≤ 1932739/2000000
  · refine not_wide r.block [a,c,d] [e] [f] [b]
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[b]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b]) (l₂:=[]))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ha, r.ho1, r.ho2, r.ho4, r.hc2, r.hc4, h57]
    · linarith only [r.ho0, r.ho4, r.hc4, h51]
    · linarith only [r.ha, r.ho0, r.ho1, r.ho2, r.ho4, h57, h71]
    · linarith only [h71]
    · linarith only [r.hu, r.ho0, r.ho2, r.ho4, r.hc4, h4, h46, h51]
  have h71 : 1932739/2000000 < 3*ν/2 + 5*v b/2 + 3*v e/2 + 2*v f := lt_of_not_ge h71
  exact r.case14 h46 h51 h57 h71

set_option maxHeartbeats 1000000 in
theorem WideSix.case16 (r : WideSix v a b c d e f m ν)
    (h4 : 1932739/2000000 < 3*ν/2 + 5*v a/2 + 3*v d/2 + 3*v f/2)
    (h46 : ν < m + v a + v b + v d + v e + 27/200000)
    (h50 : 3*ν/2 + 2*v d + 5*v e/2 + 3*v f/2 ≤ 1932739/2000000)
    (h51 : ν < m + v b + v c + v d + v f + 27/200000) : False := by
  by_cases h57 : ν + v d/2 + v f ≤ 49997/100000
  · exact r.case12 h4 h46 h50 h51 h57
  have h57 : 49997/100000 < ν + v d/2 + v f := lt_of_not_ge h57
  exact r.case15 h4 h46 h51 h57

set_option maxHeartbeats 1000000 in
theorem WideSix.case17 (r : WideSix v a b c d e f m ν)
    (h4 : 1932739/2000000 < 3*ν/2 + 5*v a/2 + 3*v d/2 + 3*v f/2)
    (h43 : ν < m + v b + v c + v d + v e + v f + 27/200000)
    (h46 : ν < m + v a + v b + v d + v e + 27/200000)
    (h50 : 3*ν/2 + 2*v d + 5*v e/2 + 3*v f/2 ≤ 1932739/2000000) : False := by
  by_cases h51 : m + v b + v c + v d + v f + 27/200000 ≤ ν
  · by_cases h52 : m + v a + v b + v c + 27/200000 ≤ ν
    · refine not_wide r.block [b,c,d,f] [e] [] [a]
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=f) (l₁:=[a,e]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[])))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h51]
      · linarith only [r.ho4, r.hc4, h43]
      · linarith only [r.ha]
      · linarith only [r.ha, r.ho4, r.hc4, h43]
      · linarith only [r.hu, r.ho0, r.ho2, r.ho3, r.ho4, r.hc4, h43, h46]
    have h52 : ν < m + v a + v b + v c + 27/200000 := lt_of_not_ge h52
    by_cases h54 : ν + v a/2 + v d/2 ≤ 49997/100000
    · refine not_wide r.block [b,c,e,f] [d] [] [a]
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[a,d]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[])))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.ha, r.ho4, r.hc4, h4]
      · linarith only [r.ha, r.hi, r.hc4, h51, h52, h54]
      · linarith only [r.ha]
      · linarith only [r.ha, r.hi, r.hc4, h51, h52, h54]
      · linarith only [r.hi, r.hc4, h51, h52, h54]
    have h54 : 49997/100000 < ν + v a/2 + v d/2 := lt_of_not_ge h54
    refine not_wide r.block [b,c,d,f] [e] [] [a]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=f) (l₁:=[a,e]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[])))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h51]
    · linarith only [r.hu, r.ha, r.ho0, r.hc4, h46, h52]
    · linarith only [r.ha]
    · linarith only [r.hu, r.ha, r.ho0, r.hc4, h46, h52]
    · linarith only [r.hu, r.ha, r.ho0, r.hc4, h46, h52]
  have h51 : ν < m + v b + v c + v d + v f + 27/200000 := lt_of_not_ge h51
  exact r.case16 h4 h46 h50 h51

set_option maxHeartbeats 1000000 in
theorem WideSix.case18 (r : WideSix v a b c d e f m ν)
    (h4 : 1932739/2000000 < 3*ν/2 + 5*v a/2 + 3*v d/2 + 3*v f/2)
    (h43 : ν < m + v b + v c + v d + v e + v f + 27/200000)
    (h46 : ν < m + v a + v b + v d + v e + 27/200000) : False := by
  by_cases h50 : 3*ν/2 + 2*v d + 5*v e/2 + 3*v f/2 ≤ 1932739/2000000
  · exact r.case17 h4 h43 h46 h50
  have h50 : 1932739/2000000 < 3*ν/2 + 2*v d + 5*v e/2 + 3*v f/2 := lt_of_not_ge h50
  refine not_wide r.block [c,d,e,f] [b] [] [a]
    ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a,b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a,b]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[a,b]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[])))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hm, r.ho1, r.ho2, r.ho3, r.ho4, r.hc4, h4, h50]
  · linarith only [r.ha, r.ho0, r.ho2, r.ho4, r.hc4, h46, h50]
  · linarith only [r.ha]
  · linarith only [r.ha, r.ho0, r.ho2, r.ho4, r.hc4, h46, h50]
  · linarith only [r.ha, r.ho0, r.ho2, r.ho4, r.hc4, h46, h50]

set_option maxHeartbeats 1000000 in
theorem WideSix.case19 (r : WideSix v a b c d e f m ν)
    (h4 : 1932739/2000000 < 3*ν/2 + 5*v a/2 + 3*v d/2 + 3*v f/2)
    (h42 : ν + v a/2 ≤ 49997/100000)
    (h43 : ν < m + v b + v c + v d + v e + v f + 27/200000)
    (h45 : 3*ν/2 + 2*v c + 5*v f/2 ≤ 1932739/2000000) : False := by
  by_cases h46 : m + v a + v b + v d + v e + 27/200000 ≤ ν
  · by_cases h47 : ν + v f ≤ 49997/100000
    · refine not_wide r.block [a,b,d,e] [] [c] [f]
        (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h46]
      · linarith only [r.ho0, r.ho1, r.ho4, r.hc4, h43]
      · linarith only [r.hm, r.ho0, r.ho1, r.ho2, r.ho3, r.ho4, r.hc4]
      · linarith only [h45]
      · linarith only [r.ho0, r.ho1, h42]
    have h47 : 49997/100000 < ν + v f := lt_of_not_ge h47
    refine not_wide r.block [a,b,d,e] [] [c] [f]
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ho0, r.ho2, r.ho3, r.ho4, r.hc4, h43, h47]
    · linarith only [r.ho0, r.ho1, r.ho4, r.hc4, h43]
    · linarith only [r.hm, r.ho0, r.ho1, r.ho2, r.ho3, r.ho4, r.hc4]
    · linarith only [h45]
    · linarith only [r.ho0, r.ho1, h42]
  have h46 : ν < m + v a + v b + v d + v e + 27/200000 := lt_of_not_ge h46
  exact r.case18 h4 h43 h46

set_option maxHeartbeats 1000000 in
theorem WideSix.case20 (r : WideSix v a b c d e f m ν)
    (h2 : ν < m + v a + v b + v c + v d + v f + 27/200000)
    (h4 : 1932739/2000000 < 3*ν/2 + 5*v a/2 + 3*v d/2 + 3*v f/2)
    (h42 : ν + v a/2 ≤ 49997/100000)
    (h43 : ν < m + v b + v c + v d + v e + v f + 27/200000) : False := by
  by_cases h45 : 3*ν/2 + 2*v c + 5*v f/2 ≤ 1932739/2000000
  · exact r.case19 h4 h42 h43 h45
  have h45 : 1932739/2000000 < 3*ν/2 + 2*v c + 5*v f/2 := lt_of_not_ge h45
  by_cases h85 : 3*ν/2 + 2*v e + 5*v f/2 ≤ 1932739/2000000
  · refine not_wide r.block [a,b,c,d] [] [e] [f]
      (List.Perm.refl _) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ha, r.ho0, r.ho1, r.ho4, r.hc4, h43, h45]
    · linarith only [r.ho4, r.hc4, h2]
    · linarith only [r.hm, r.ho0, r.ho1, r.ho3, r.ho4, r.hc4, h45, h85]
    · linarith only [h85]
    · linarith only [r.ho0, r.ho1, r.ho4, r.hc4, h43, h45, h85]
  have h85 : 1932739/2000000 < 3*ν/2 + 2*v e + 5*v f/2 := lt_of_not_ge h85
  apply r.flat
  refine ⟨?_ ,?_ ⟩
  · linarith only [r.ho0, r.ho1, r.ho4, r.hc4, h43, h45, h85]
  · linarith only [r.hm, r.ho1, r.ho3, r.ho4, r.hc4, h43, h45, h85]

set_option maxHeartbeats 1000000 in
theorem WideSix.case21 (r : WideSix v a b c d e f m ν)
    (h2 : ν < m + v a + v b + v c + v d + v f + 27/200000)
    (h4 : 1932739/2000000 < 3*ν/2 + 5*v a/2 + 3*v d/2 + 3*v f/2)
    (h42 : ν + v a/2 ≤ 49997/100000) : False := by
  by_cases h43 : m + v b + v c + v d + v e + v f + 27/200000 ≤ ν
  · refine not_wide r.block [b,c,d,e,f] [] [a] []
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a]) (l₂:=[])))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h43]
    · linarith only [r.ha, h42]
    · linarith only [r.ha]
    · linarith only [r.ha, h42]
    · linarith only [h42]
  have h43 : ν < m + v b + v c + v d + v e + v f + 27/200000 := lt_of_not_ge h43
  exact r.case20 h2 h4 h42 h43

set_option maxHeartbeats 1000000 in
theorem WideSix.case22 (r : WideSix v a b c d e f m ν)
    (h42 : 49997/100000 < ν + v a/2)
    (h89 : ν < m + v a + v b + v c + v e + v f + 27/200000)
    (h91 : ν < m + v a + v b + v d + v e + v f + 27/200000)
    (h95 : ν < m + v b + v c + v d + v e + v f + 27/200000)
    (h97 : 1932739/2000000 < 3*ν/2 + 5*v a/2 + 2*v f)
    (h99 : 49997/100000 < ν + v f)
    (h101 : 1932739/2000000 < 3*ν/2 + 5*v c/2 + 2*v f)
    (h103 : 49997/100000 < ν + v c/2)
    (h105 : v e ≤ 23/500)
    (h106 : 71/1000 ≤ v c)
    (h107 : 1661/20000 ≤ v d + v f/2) : False := by
  by_cases h108 : 71/1000 ≤ v d
  · by_cases h109 : 3*ν/2 + 5*v d/2 + 2*v f ≤ 1932739/2000000
    · refine not_wide r.block [a,b,c,e] [] [f] [d]
        (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.ho4, r.hc2, r.hc4, h99, h101, h108]
      · linarith only [r.ho4, r.hc4, h95, h97, h109]
      · linarith only [r.ho4, r.hc4, h91, h99, h103, h109]
      · linarith only [h109]
      · linarith only [r.ho4, r.hc4, h95, h97]
    have h109 : 1932739/2000000 < 3*ν/2 + 5*v d/2 + 2*v f := lt_of_not_ge h109
    by_cases h111 : v a ≤ v d + 1/250
    · by_cases h112 : 99967/200000 ≤ m + v a + v b + v c + v d + v f
      · apply r.double
        refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
        · linarith only [r.ho4, r.hc4, h91, h101, h109, h112]
        · linarith only [h111]
        · linarith only [r.hc2, r.hc4, h89, h101, h109]
        · linarith only [r.ho4, r.hc4, h112]
        · linarith only [r.hc4, h89, h99, h109, h112]
        · linarith only [h112]
        · linarith only [r.ho4, r.hc4, h95, h97, h109]
      have h112 : m + v a + v b + v c + v d + v f < 99967/200000 := lt_of_not_ge h112
      refine not_wide r.block [a,b,c,d] [] [e] [f]
        (List.Perm.refl _) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h99, h112]
      · linarith only [r.ho4, r.hc4, h89, h105, h108]
      · linarith only [r.ho4, h105]
      · linarith only [r.ho4, r.hc4, h89, h105, h108]
      · linarith only [r.ho4, r.hc4, h91, h101]
    have h111 : v d + 1/250 < v a := lt_of_not_ge h111
    refine not_wide r.block [a,b,c,e] [] [d] [f]
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f]))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho4, r.hc4, h95, h99, h109, h111]
    · linarith only [r.ho4, r.hc4, h95, h111]
    · linarith only [r.ho4, r.hc4, h91, h95, h103, h111]
    · linarith only [r.ho4, r.hc4, h42, h95, h111]
    · linarith only [r.ho4, r.hc4, h95, h99, h109, h111]
  have h108 : v d < 71/1000 := lt_of_not_ge h108
  by_cases h116 : 3*ν/2 + 5*v d/2 + 2*v f ≤ 1932739/2000000
  · refine not_wide r.block [a,b,c,e] [] [f] [d]
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho4, r.hc2, r.hc4, h99, h101, h107]
    · linarith only [r.ho4, r.hc4, h91, h101, h116]
    · linarith only [r.ho4, h105, h108]
    · linarith only [h116]
    · linarith only [r.ho4, r.hc4, h91, h101]
  have h116 : 1932739/2000000 < 3*ν/2 + 5*v d/2 + 2*v f := lt_of_not_ge h116
  refine not_wide r.block [a,b,c,d] [] [] [e,f]
    (List.Perm.refl _) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inr ⟨rfl,rfl⟩)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho4, r.hc4, h95, h97, h108, h116]
  · linarith only [r.ho4, r.hc4, h91, h105, h106]
  · linarith only [r.ho4, h105]
  · linarith only [r.ho4, r.hc4, h91, h105, h106]

set_option maxHeartbeats 1000000 in
theorem WideSix.case23 (r : WideSix v a b c d e f m ν)
    (h42 : 49997/100000 < ν + v a/2)
    (h91 : ν < m + v a + v b + v d + v e + v f + 27/200000)
    (h95 : ν < m + v b + v c + v d + v e + v f + 27/200000)
    (h97 : 1932739/2000000 < 3*ν/2 + 5*v a/2 + 2*v f)
    (h99 : 49997/100000 < ν + v f)
    (h101 : 1932739/2000000 < 3*ν/2 + 5*v c/2 + 2*v f)
    (h103 : 49997/100000 < ν + v c/2)
    (h105 : v e ≤ 23/500)
    (h106 : 71/1000 ≤ v c)
    (h107 : v d + v f/2 < 1661/20000) : False := by
  by_cases h119 : 7/200 ≤ v f
  · by_cases h120 : v d ≤ v f + 9/1000
    · by_cases h121 : v d ≤ 23/500
      · by_cases h122 : 99967/200000 ≤ m + v a + v b + v c + v e + v f
        · apply r.triple
          refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
          · linarith only [r.hu, r.ho0, r.ho3, r.ho4, r.hc4, h95, h101, h122]
          · linarith only [r.ho4, r.hc4, h95, h99, h101, h103]
          · linarith only [r.hu, r.ho0, r.hc2, r.hc4, h95, h97, h101, h120]
          · linarith only [r.ho4, r.hc4, h120, h122]
          · linarith only [h120]
          · linarith only [h122]
          · linarith only [r.ho3, r.hc4, h95, h97, h99, h122]
        have h122 : m + v a + v b + v c + v e + v f < 99967/200000 := lt_of_not_ge h122
        refine not_wide r.block [a,b,c,f] [] [d] [e]
          (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=f) (l₁:=[d,e]) (l₂:=[]))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
        all_goals simp only [mass_cons,mass_nil]
        · linarith only [r.ho4, h99, h122]
        · linarith only [r.ho4, r.hc4, h91, h106, h121]
        · linarith only [h105, h121]
        · linarith only [r.ho4, r.hc4, h91, h105, h106, h121]
        · linarith only [r.hu, r.ho0, r.ho4, r.hc4, h91, h95, h121]
      have h121 : 23/500 < v d := lt_of_not_ge h121
      refine not_wide r.block [a,b,c,f] [] [d] [e]
        (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=f) (l₁:=[d,e]) (l₂:=[]))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.ho4, r.hc2, r.hc4, h99, h101, h121]
      · linarith only [r.ho4, r.hc4, h91, h105, h106, h120]
      · linarith only [r.ho4, h105, h120]
      · linarith only [r.ho4, r.hc4, h91, h105, h106, h120]
      · linarith only [r.ho4, r.hc4, h91, h101, h120]
    have h120 : v f + 9/1000 < v d := lt_of_not_ge h120
    refine not_wide r.block [a,b,c,f] [] [e] [d]
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=f) (l₁:=[d,e]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[]))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho4, r.hc2, r.hc4, h99, h101, h120]
    · linarith only [r.ho4, r.hc4, h91, h101, h107]
    · linarith only [r.hc4, h42, h95, h97, h99, h107]
    · linarith only [r.ho4, r.hc4, h91, h101, h107]
    · linarith only [r.ho4, r.hc4, h91, h101]
  have h119 : v f < 7/200 := lt_of_not_ge h119
  refine not_wide r.block [a,b,c,f] [] [] [d,e]
    (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=f) (l₁:=[d,e]) (l₂:=[]))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inr ⟨rfl,rfl⟩)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hu, r.ho0, r.ho4, r.hc2, r.hc4, h95, h101, h119]
  · linarith only [r.ho4, r.hc4, h95, h97, h107]
  · linarith only [r.hc4, h91, h99, h101, h107, h119]
  · linarith only [r.ho4, r.hc4, h91, h101, h107, h119]

set_option maxHeartbeats 1000000 in
theorem WideSix.case24 (r : WideSix v a b c d e f m ν)
    (h42 : 49997/100000 < ν + v a/2)
    (h89 : ν < m + v a + v b + v c + v e + v f + 27/200000)
    (h91 : ν < m + v a + v b + v d + v e + v f + 27/200000)
    (h95 : ν < m + v b + v c + v d + v e + v f + 27/200000)
    (h97 : 1932739/2000000 < 3*ν/2 + 5*v a/2 + 2*v f)
    (h99 : 49997/100000 < ν + v f)
    (h101 : 1932739/2000000 < 3*ν/2 + 5*v c/2 + 2*v f)
    (h103 : 49997/100000 < ν + v c/2)
    (h105 : v e ≤ 23/500)
    (h106 : 71/1000 ≤ v c) : False := by
  by_cases h107 : 1661/20000 ≤ v d + v f/2
  · exact r.case22 h42 h89 h91 h95 h97 h99 h101 h103 h105 h106 h107
  have h107 : v d + v f/2 < 1661/20000 := lt_of_not_ge h107
  exact r.case23 h42 h91 h95 h97 h99 h101 h103 h105 h106 h107

set_option maxHeartbeats 1000000 in
theorem WideSix.case25 (r : WideSix v a b c d e f m ν)
    (h42 : 49997/100000 < ν + v a/2)
    (h89 : ν < m + v a + v b + v c + v e + v f + 27/200000)
    (h91 : ν < m + v a + v b + v d + v e + v f + 27/200000)
    (h95 : ν < m + v b + v c + v d + v e + v f + 27/200000)
    (h97 : 1932739/2000000 < 3*ν/2 + 5*v a/2 + 2*v f)
    (h99 : 49997/100000 < ν + v f)
    (h101 : 1932739/2000000 < 3*ν/2 + 5*v c/2 + 2*v f)
    (h103 : 49997/100000 < ν + v c/2)
    (h105 : v e ≤ 23/500) : False := by
  by_cases h106 : 71/1000 ≤ v c
  · exact r.case24 h42 h89 h91 h95 h97 h99 h101 h103 h105 h106
  have h106 : v c < 71/1000 := lt_of_not_ge h106
  refine not_wide r.block [a,b,c,d] [] [] [e,f]
    (List.Perm.refl _) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inr ⟨rfl,rfl⟩)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho4, r.hc4, h95, h97, h101, h106]
  · linarith only [r.ho4, r.hc4, h95, h97, h105]
  · linarith only [r.ho4, h105]
  · linarith only [r.ho4, r.hc4, h95, h97, h105]

set_option maxHeartbeats 1000000 in
theorem WideSix.case26 (r : WideSix v a b c d e f m ν)
    (h42 : 49997/100000 < ν + v a/2)
    (h89 : ν < m + v a + v b + v c + v e + v f + 27/200000)
    (h91 : ν < m + v a + v b + v d + v e + v f + 27/200000)
    (h95 : ν < m + v b + v c + v d + v e + v f + 27/200000)
    (h97 : 1932739/2000000 < 3*ν/2 + 5*v a/2 + 2*v f)
    (h99 : 49997/100000 < ν + v f)
    (h101 : 1932739/2000000 < 3*ν/2 + 5*v c/2 + 2*v f)
    (h103 : 49997/100000 < ν + v c/2) : False := by
  by_cases h105 : v e ≤ 23/500
  · exact r.case25 h42 h89 h91 h95 h97 h99 h101 h103 h105
  have h105 : 23/500 < v e := lt_of_not_ge h105
  refine not_wide r.block [a,b,c,d] [] [] [e,f]
    (List.Perm.refl _) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inr ⟨rfl,rfl⟩)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho4, r.hc4, h91, h103, h105]
  · linarith only [r.ho4, r.hc4, h91, h101, h103]
  · linarith only [r.ho4, r.hc4, h91, h95, h97, h103]
  · linarith only [r.ho4, r.hc4, h91, h95, h97, h103]

set_option maxHeartbeats 1000000 in
theorem WideSix.case27 (r : WideSix v a b c d e f m ν)
    (h42 : 49997/100000 < ν + v a/2)
    (h89 : ν < m + v a + v b + v c + v e + v f + 27/200000)
    (h91 : ν < m + v a + v b + v d + v e + v f + 27/200000)
    (h95 : ν < m + v b + v c + v d + v e + v f + 27/200000)
    (h97 : 1932739/2000000 < 3*ν/2 + 5*v a/2 + 2*v f)
    (h99 : 49997/100000 < ν + v f)
    (h101 : 1932739/2000000 < 3*ν/2 + 5*v c/2 + 2*v f) : False := by
  by_cases h103 : ν + v c/2 ≤ 49997/100000
  · refine not_wide r.block [a,b,d,f] [] [c] [e]
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[c,e]) (l₂:=[])))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho4, r.hc4, h99, h101, h103]
    · linarith only [r.ho4, r.hc4, h91]
    · linarith only [r.ho0, r.ho1, r.ho4, r.hc4, h42, h95]
    · linarith only [r.ho4, r.hc4, h42, h91, h95]
    · linarith only [h103]
  have h103 : 49997/100000 < ν + v c/2 := lt_of_not_ge h103
  exact r.case26 h42 h89 h91 h95 h97 h99 h101 h103

set_option maxHeartbeats 1000000 in
theorem WideSix.case28 (r : WideSix v a b c d e f m ν)
    (h42 : 49997/100000 < ν + v a/2)
    (h89 : ν < m + v a + v b + v c + v e + v f + 27/200000)
    (h91 : ν < m + v a + v b + v d + v e + v f + 27/200000)
    (h95 : ν < m + v b + v c + v d + v e + v f + 27/200000)
    (h97 : 1932739/2000000 < 3*ν/2 + 5*v a/2 + 2*v f)
    (h99 : 49997/100000 < ν + v f) : False := by
  by_cases h101 : 3*ν/2 + 5*v c/2 + 2*v f ≤ 1932739/2000000
  · refine not_wide r.block [a,b,d,e] [] [f] [c]
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[c]) (l₂:=[])))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ho0, r.ho2, r.ho4, r.hc4, h42, h95, h99]
    · linarith only [r.ho4, r.hc4, h95, h97, h101]
    · linarith only [r.ho4, r.hc4, h42, h95, h99, h101]
    · linarith only [h101]
    · linarith only [r.ho4, r.hc4, h95, h97]
  have h101 : 1932739/2000000 < 3*ν/2 + 5*v c/2 + 2*v f := lt_of_not_ge h101
  exact r.case27 h42 h89 h91 h95 h97 h99 h101

set_option maxHeartbeats 1000000 in
theorem WideSix.case29 (r : WideSix v a b c d e f m ν)
    (h42 : 49997/100000 < ν + v a/2)
    (h89 : ν < m + v a + v b + v c + v e + v f + 27/200000)
    (h91 : ν < m + v a + v b + v d + v e + v f + 27/200000)
    (h95 : ν < m + v b + v c + v d + v e + v f + 27/200000)
    (h97 : 1932739/2000000 < 3*ν/2 + 5*v a/2 + 2*v f) : False := by
  by_cases h99 : ν + v f ≤ 49997/100000
  · refine not_wide r.block [a,c,d,e] [f] [] [b]
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[b]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b]) (l₂:=[]))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ha, r.ho1, r.ho2, r.ho4, r.hc4, h42, h97]
    · linarith only [r.ho0, r.ho4, r.hc4, h95]
    · linarith only [r.ha, r.ho0]
    · linarith only [r.ha, r.ho0, r.ho4, r.hc4, h95]
    · linarith only [h99]
  have h99 : 49997/100000 < ν + v f := lt_of_not_ge h99
  exact r.case28 h42 h89 h91 h95 h97 h99

set_option maxHeartbeats 1000000 in
theorem WideSix.case30 (r : WideSix v a b c d e f m ν)
    (h42 : 49997/100000 < ν + v a/2)
    (h89 : ν < m + v a + v b + v c + v e + v f + 27/200000)
    (h91 : ν < m + v a + v b + v d + v e + v f + 27/200000)
    (h95 : ν < m + v b + v c + v d + v e + v f + 27/200000) : False := by
  by_cases h97 : 3*ν/2 + 5*v a/2 + 2*v f ≤ 1932739/2000000
  · refine not_wide r.block [b,c,d,e] [] [f] [a]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a]) (l₂:=[])))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ho0, r.ho1, r.ho2, r.hc2, r.hc4, h42]
    · linarith only [r.ho4, r.hc4, h95]
    · linarith only [r.ha, h42, h97]
    · linarith only [h97]
    · linarith only [r.hu, r.ho0, r.ho1, r.ho4, r.hc4, h42, h89, h95]
  have h97 : 1932739/2000000 < 3*ν/2 + 5*v a/2 + 2*v f := lt_of_not_ge h97
  exact r.case29 h42 h89 h91 h95 h97

set_option maxHeartbeats 1000000 in
theorem WideSix.case31 (r : WideSix v a b c d e f m ν)
    (h42 : 49997/100000 < ν + v a/2)
    (h89 : ν < m + v a + v b + v c + v e + v f + 27/200000)
    (h91 : ν < m + v a + v b + v d + v e + v f + 27/200000)
    (h94 : ν + v a ≤ 116527/200000) : False := by
  by_cases h95 : m + v b + v c + v d + v e + v f + 27/200000 ≤ ν
  · refine not_wide r.block [b,c,d,e,f] [] [] [a]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a]) (l₂:=[])))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inr ⟨rfl,rfl⟩)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h95]
    · linarith only [h94]
    · linarith only [r.ha]
    · linarith only [r.ha, h94]
  have h95 : ν < m + v b + v c + v d + v e + v f + 27/200000 := lt_of_not_ge h95
  exact r.case30 h42 h89 h91 h95

set_option maxHeartbeats 1000000 in
theorem WideSix.case32 (r : WideSix v a b c d e f m ν)
    (h42 : 49997/100000 < ν + v a/2)
    (h89 : ν < m + v a + v b + v c + v e + v f + 27/200000)
    (h91 : ν < m + v a + v b + v d + v e + v f + 27/200000) : False := by
  by_cases h94 : ν + v a ≤ 116527/200000
  · exact r.case31 h42 h89 h91 h94
  have h94 : 116527/200000 < ν + v a := lt_of_not_ge h94
  refine not_wide r.block [a,b,c,e] [] [] [d,f]
    (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f]))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inr ⟨rfl,rfl⟩)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hu, r.ha, r.ho0, r.ho4, r.hc4, h91, h94]
  · linarith only [r.ho4, r.hc4, h89]
  · linarith only [r.ha, r.ho4, r.hc4, h89, h94]
  · linarith only [r.ha, r.ho4, r.hc4, h89, h94]

set_option maxHeartbeats 1000000 in
theorem WideSix.case33 (r : WideSix v a b c d e f m ν)
    (h2 : ν < m + v a + v b + v c + v d + v f + 27/200000)
    (h42 : 49997/100000 < ν + v a/2)
    (h89 : ν < m + v a + v b + v c + v e + v f + 27/200000)
    (h91 : ν < m + v a + v b + v d + v e + v f + 27/200000) : False := by
  by_cases h93 : 3*ν/2 + 5*v a/2 ≤ 1932739/2000000
  · exact r.case32 h42 h89 h91
  have h93 : 1932739/2000000 < 3*ν/2 + 5*v a/2 := lt_of_not_ge h93
  refine not_wide r.block [a,b,c,d] [] [] [e,f]
    (List.Perm.refl _) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inr ⟨rfl,rfl⟩)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hu, r.ha, r.ho0, r.ho4, r.hc4, h89, h91, h93]
  · linarith only [r.ho4, r.hc4, h2]
  · linarith only [r.ha, r.ho4, r.hc4, h2, h93]
  · linarith only [r.ha, r.ho4, r.hc4, h2, h93]

set_option maxHeartbeats 1000000 in
theorem WideSix.case34 (r : WideSix v a b c d e f m ν)
    (h2 : ν < m + v a + v b + v c + v d + v f + 27/200000)
    (h42 : 49997/100000 < ν + v a/2)
    (h89 : ν < m + v a + v b + v c + v e + v f + 27/200000) : False := by
  by_cases h91 : m + v a + v b + v d + v e + v f + 27/200000 ≤ ν
  · refine not_wide r.block [a,b,d,e,f] [] [] [c]
      (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[c]) (l₂:=[])))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inr ⟨rfl,rfl⟩)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h91]
    · linarith only [r.ho4, r.hc2, r.hc4, h2, h89]
    · linarith only [r.ha, r.ho0, r.ho1]
    · linarith only [r.ha, r.ho0, r.ho1, r.ho4, r.hc2, r.hc4, h2, h89]
  have h91 : ν < m + v a + v b + v d + v e + v f + 27/200000 := lt_of_not_ge h91
  exact r.case33 h2 h42 h89 h91

set_option maxHeartbeats 1000000 in
theorem WideSix.case35 (r : WideSix v a b c d e f m ν)
    (h2 : ν < m + v a + v b + v c + v d + v f + 27/200000)
    (h42 : 49997/100000 < ν + v a/2)
    (h88 : v d ≤ 1661/20000) : False := by
  by_cases h89 : m + v a + v b + v c + v e + v f + 27/200000 ≤ ν
  · refine not_wide r.block [a,b,c,e,f] [] [] [d]
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))) ?_ (Or.inl ?_) (Or.inr ⟨rfl,rfl⟩)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h89]
    · linarith only [h88]
  have h89 : ν < m + v a + v b + v c + v e + v f + 27/200000 := lt_of_not_ge h89
  exact r.case34 h2 h42 h89

set_option maxHeartbeats 1000000 in
theorem WideSix.case36 (r : WideSix v a b c d e f m ν)
    (h2 : ν < m + v a + v b + v c + v d + v f + 27/200000)
    (h42 : 49997/100000 < ν + v a/2) : False := by
  by_cases h88 : v d ≤ 1661/20000
  · exact r.case35 h2 h42 h88
  have h88 : 1661/20000 < v d := lt_of_not_ge h88
  apply r.wide
  · linarith only [h88]

set_option maxHeartbeats 1000000 in
theorem WideSix.case37 (r : WideSix v a b c d e f m ν)
    (h2 : ν < m + v a + v b + v c + v d + v f + 27/200000)
    (h4 : 1932739/2000000 < 3*ν/2 + 5*v a/2 + 3*v d/2 + 3*v f/2) : False := by
  by_cases h42 : ν + v a/2 ≤ 49997/100000
  · exact r.case21 h2 h4 h42
  have h42 : 49997/100000 < ν + v a/2 := lt_of_not_ge h42
  exact r.case36 h2 h42

set_option maxHeartbeats 1000000 in
theorem WideSix.case38 (r : WideSix v a b c d e f m ν)
    (h1 : m + v b + v c + v e + 27/200000 ≤ ν)
    (h2 : ν < m + v a + v b + v c + v d + v f + 27/200000) : False := by
  by_cases h4 : 3*ν/2 + 5*v a/2 + 3*v d/2 + 3*v f/2 ≤ 1932739/2000000
  · exact r.case9 h1 h4
  have h4 : 1932739/2000000 < 3*ν/2 + 5*v a/2 + 3*v d/2 + 3*v f/2 := lt_of_not_ge h4
  exact r.case37 h2 h4

set_option maxHeartbeats 1000000 in
theorem WideSix.case39 (r : WideSix v a b c d e f m ν)
    (h1 : m + v b + v c + v e + 27/200000 ≤ ν) : False := by
  by_cases h2 : m + v a + v b + v c + v d + v f + 27/200000 ≤ ν
  · refine not_wide r.block [a,b,c,d,f] [] [] [e]
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[e]) (l₂:=[])))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inr ⟨rfl,rfl⟩)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h2]
    · linarith only [r.hm, r.hv, r.ho0, r.ho1, r.ho2, r.ho3, r.hc4]
    · linarith only [r.hm, r.ho0, r.ho1, r.ho2, r.ho3, r.hc4]
    · linarith only [r.hm, r.hv, r.ho0, r.ho1, r.ho2, r.ho3, r.hc4]
  have h2 : ν < m + v a + v b + v c + v d + v f + 27/200000 := lt_of_not_ge h2
  exact r.case38 h1 h2

set_option maxHeartbeats 1000000 in
theorem WideSix.case40 (r : WideSix v a b c d e f m ν)
    (h1 : ν < m + v b + v c + v e + 27/200000)
    (h134 : 1932739/2000000 < 3*ν/2 + 5*v b/2 + 3*v d/2 + 3*v e/2 + 2*v f)
    (h137 : 49997/100000 < ν + v c/2 + v d + v f)
    (h143 : 49997/100000 < ν + v d + v e + v f)
    (h145 : ν + v c + v d/2 + v e/2 ≤ 49997/100000)
    (h146 : ν < m + v b + v d + v f + 27/200000) : False := by
  by_cases h148 : 3*ν/2 + 3*v c/2 + 5*v d/2 + 3*v e/2 + 2*v f ≤ 1932739/2000000
  · refine not_wide r.block [a,b] [c,e] [f] [d]
      (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ho0, r.ho2, r.ho4, r.hc4, h1, h137, h143]
    · linarith only [r.ho0, r.ho1, r.ho4, r.hc4, h1]
    · linarith only [r.ho2, r.ho4, h137, h143, h148]
    · linarith only [h148]
    · linarith only [r.ho0, r.ho4, r.hc4, h1, h134, h146]
  have h148 : 1932739/2000000 < 3*ν/2 + 3*v c/2 + 5*v d/2 + 3*v e/2 + 2*v f := lt_of_not_ge h148
  by_cases h150 : 71/1000 ≤ v d
  · by_cases h151 : v e ≤ 23/500
    · by_cases h152 : 99967/200000 ≤ m + v a + v b + v c + v d + v f
      · apply r.double
        refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
        · linarith only [r.ho0, r.ho1, r.ho4, r.hc4, h1, h148, h152]
        · linarith only [r.ho4, r.hc4, h1, h137, h143, h146, h148]
        · linarith only [r.ho0, r.ho2, r.hc4, h134, h143, h145, h146, h148]
        · linarith only [r.ho4, r.hc4, h152]
        · linarith only [r.ho0, r.ho1, r.ho2, r.hc4, h134, h137, h143, h146]
        · linarith only [h152]
        · linarith only [r.ho0, r.ho4, r.hc4, h1, h134, h146, h148]
      have h152 : m + v a + v b + v c + v d + v f < 99967/200000 := lt_of_not_ge h152
      refine not_wide r.block [a,b] [c,d] [] [e,f]
        (List.Perm.refl _) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.ho2, r.ho4, r.hc4, h137, h148, h152]
      · linarith only [r.ho0, r.ho1, r.ho4, r.hc4, h1]
      · linarith only [r.ho4, h151]
      · linarith only [r.ho0, r.ho1, r.ho4, r.hc4, h1, h151]
      · linarith only [r.ho0, r.ho1, r.ho2, h146, h152]
    have h151 : 23/500 < v e := lt_of_not_ge h151
    refine not_wide r.block [a,e,f] [b] [c] [d]
      (List.Perm.cons a ((List.perm_middle (a:=e) (l₁:=[b,c,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b,c,d]) (l₂:=[]))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho1, r.ho2, r.ho4, r.hc4, h137, h150]
    · linarith only [r.ho0, r.ho1, r.ho4, r.hc4, h1, h137, h151]
    · linarith only [r.ho0, r.ho1, r.ho2, r.ho4, r.hc4, h137, h146, h151]
    · linarith only [r.ho0, r.ho1, r.ho2, r.ho4, r.hc4, h1, h137, h151]
    · linarith only [r.ho0, r.ho4, r.hc4, h1, h146, h150, h151]
  have h150 : v d < 71/1000 := lt_of_not_ge h150
  refine not_wide r.block [a,e,f] [b] [c] [d]
    (List.Perm.cons a ((List.perm_middle (a:=e) (l₁:=[b,c,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b,c,d]) (l₂:=[]))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho0, r.ho4, r.hc4, h1, h134, h137]
  · linarith only [r.ho0, r.ho1, r.ho4, r.hc4, h1, h146, h148, h150]
  · linarith only [r.ho0, r.ho1, r.ho4, r.hc4, h137, h146, h148, h150]
  · linarith only [r.ho0, r.ho1, r.ho4, r.hc4, h1, h146, h148, h150]
  · linarith only [r.ho0, r.ho1, r.ho4, r.hc4, h1, h146, h148, h150]

set_option maxHeartbeats 1000000 in
theorem WideSix.case41 (r : WideSix v a b c d e f m ν)
    (h1 : ν < m + v b + v c + v e + 27/200000)
    (h134 : 1932739/2000000 < 3*ν/2 + 5*v b/2 + 3*v d/2 + 3*v e/2 + 2*v f)
    (h137 : 49997/100000 < ν + v c/2 + v d + v f)
    (h143 : 49997/100000 < ν + v d + v e + v f)
    (h145 : ν + v c + v d/2 + v e/2 ≤ 49997/100000) : False := by
  by_cases h146 : m + v b + v d + v f + 27/200000 ≤ ν
  · refine not_wide r.block [b,d,f] [c,e] [] [a]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[a,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=f) (l₁:=[a,c,e]) (l₂:=[])).trans (List.Perm.cons f ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[e])).trans (List.Perm.cons c (List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[])))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h146]
    · linarith only [r.ho3, r.hc2, r.hc4, h1]
    · linarith only [r.ho4, r.hc4, h1, h143]
    · linarith only [r.ho3, r.ho4, r.hc2, r.hc4, h1, h137]
    · linarith only [r.ho3, h145]
  have h146 : ν < m + v b + v d + v f + 27/200000 := lt_of_not_ge h146
  exact r.case40 h1 h134 h137 h143 h145 h146

set_option maxHeartbeats 1000000 in
theorem WideSix.case42 (r : WideSix v a b c d e f m ν)
    (h1 : ν < m + v b + v c + v e + 27/200000)
    (h134 : 1932739/2000000 < 3*ν/2 + 5*v b/2 + 3*v d/2 + 3*v e/2 + 2*v f)
    (h143 : 49997/100000 < ν + v d + v e + v f)
    (h145 : 49997/100000 < ν + v c + v d/2 + v e/2) : False := by
  by_cases h157 : m + v a + v d + v e + 27/200000 ≤ ν
  · by_cases h158 : 3*ν/2 + 3*v b/2 + 5*v c/2 + 2*v f ≤ 1932739/2000000
    · refine not_wide r.block [a,d,e] [b] [f] [c]
        (List.Perm.cons a ((List.perm_middle (a:=d) (l₁:=[b,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[b,c]) (l₂:=[f])).trans (List.Perm.cons e (List.Perm.cons b (List.perm_middle (a:=f) (l₁:=[c]) (l₂:=[])))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h157]
      · linarith only [r.hu, r.ho0, r.hc2, r.hc4, h1, h143, h145, h158]
      · linarith only [r.ho0, r.ho1, r.ho4, r.hc2, r.hc4, h1, h145, h158]
      · linarith only [h158]
      · linarith only [r.hu, r.ho0, r.hc2, r.hc4, h1, h143, h145, h158]
    have h158 : 1932739/2000000 < 3*ν/2 + 3*v b/2 + 5*v c/2 + 2*v f := lt_of_not_ge h158
    by_cases h160 : m + v c + v d + v e + v f + 27/200000 ≤ ν
    · refine not_wide r.block [c,d,e,f] [a] [] [b]
        ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a,b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a,b]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a,b]) (l₂:=[])))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h160]
      · linarith only [r.hu, r.ho0, r.ho3, r.hc2, r.hc4, h1, h145]
      · linarith only [r.ho0, r.hc2, r.hc4, h1, h145]
      · linarith only [r.hu, r.ho0, r.ho3, r.hc2, r.hc4, h1, h145]
      · linarith only [r.hu, r.ho0, r.ho3, r.hc2, r.hc4, h1, h145]
    have h160 : ν < m + v c + v d + v e + v f + 27/200000 := lt_of_not_ge h160
    by_cases h162 : ν + v c + v f ≤ 49997/100000
    · refine not_wide r.block [a,d,e] [c,f] [] [b]
        (List.Perm.cons a ((List.perm_middle (a:=d) (l₁:=[b,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[b,c]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[f])).trans (List.Perm.cons c (List.perm_middle (a:=f) (l₁:=[b]) (l₂:=[]))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.ho0, r.ho1, r.ho4, r.hc2, r.hc4, h1, h145, h158]
      · linarith only [r.ho0, r.ho3, r.ho4, r.hc2, r.hc4, h1]
      · linarith only [r.ho0, r.hc2, r.hc4, h1, h145]
      · linarith only [r.ho0, r.ho1, r.ho4, r.hc2, r.hc4, h1, h145, h160]
      · linarith only [h162]
    have h162 : 49997/100000 < ν + v c + v f := lt_of_not_ge h162
    apply r.triple
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · linarith only [r.hu, r.ho0, r.ho3, r.ho4, r.hc4, h1, h158, h160]
    · linarith only [r.ho3, r.ho4, r.hc2, r.hc4, h1, h158, h160, h162]
    · linarith only [r.ho0, r.ho1, r.hc2, r.hc4, h1, h158, h160]
    · linarith only [r.ho0, r.ho1, r.ho4, r.hc2, r.hc4, h1, h158, h162]
    · linarith only [r.ho0, r.ho1, r.ho4, r.hc2, r.hc4, h1, h158, h162]
    · linarith only [r.ho0, r.ho1, h1, h162]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc4, h1, h158, h160, h162]
  have h157 : ν < m + v a + v d + v e + 27/200000 := lt_of_not_ge h157
  by_cases h165 : m + v c + v d + v f + 27/200000 ≤ ν
  · refine not_wide r.block [c,d,f] [a,e] [] [b]
      ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a,b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=f) (l₁:=[a,b,e]) (l₂:=[])).trans (List.Perm.cons f (List.Perm.cons a (List.perm_middle (a:=e) (l₁:=[b]) (l₂:=[]))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h165]
    · linarith only [r.hu, r.ho2, r.hc2, r.hc4, h1, h145, h157]
    · linarith only [r.ho2, r.hc2, r.hc4, h145, h157]
    · linarith only [r.hu, r.ho2, r.hc2, r.hc4, h1, h145, h157]
    · linarith only [r.hu, r.ho4, r.hc2, r.hc4, h1, h134, h145, h157]
  have h165 : ν < m + v c + v d + v f + 27/200000 := lt_of_not_ge h165
  apply r.double
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linarith only [r.ho0, r.ho2, r.ho4, r.hc4, h134, h145, h157, h165]
  · linarith only [r.ho1, r.ho4, r.hc2, r.hc4, h134, h145, h157, h165]
  · linarith only [r.ho0, r.ho1, r.ho2, r.hc2, r.hc4, h134, h165]
  · linarith only [r.ho1, r.ho2, r.ho4, r.hc4, h134, h145, h157]
  · linarith only [r.ho0, r.ho1, r.ho2, r.hc4, h134, h143, h145, h165]
  · linarith only [r.ho1, r.ho2, r.ho4, r.hc4, h134, h145, h157]
  · linarith only [r.ho0, r.ho2, r.ho4, r.hc4, h134, h157, h165]

set_option maxHeartbeats 1000000 in
theorem WideSix.case43 (r : WideSix v a b c d e f m ν)
    (h1 : ν < m + v b + v c + v e + 27/200000)
    (h134 : 1932739/2000000 < 3*ν/2 + 5*v b/2 + 3*v d/2 + 3*v e/2 + 2*v f)
    (h137 : 49997/100000 < ν + v c/2 + v d + v f)
    (h143 : 49997/100000 < ν + v d + v e + v f) : False := by
  by_cases h145 : ν + v c + v d/2 + v e/2 ≤ 49997/100000
  · exact r.case41 h1 h134 h137 h143 h145
  have h145 : 49997/100000 < ν + v c + v d/2 + v e/2 := lt_of_not_ge h145
  exact r.case42 h1 h134 h143 h145

set_option maxHeartbeats 1000000 in
theorem WideSix.case44 (r : WideSix v a b c d e f m ν)
    (h1 : ν < m + v b + v c + v e + 27/200000)
    (h134 : 1932739/2000000 < 3*ν/2 + 5*v b/2 + 3*v d/2 + 3*v e/2 + 2*v f)
    (h137 : 49997/100000 < ν + v c/2 + v d + v f) : False := by
  by_cases h143 : ν + v d + v e + v f ≤ 49997/100000
  · refine not_wide r.block [a,c] [d,e,f] [] [b]
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[b]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b]) (l₂:=[]))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ha, r.ho2, r.ho4, r.hc2, r.hc4, h134, h137]
    · linarith only [r.ho0, r.ho4, r.hc4, h1]
    · linarith only [r.ha, r.ho0]
    · linarith only [r.ha, r.ho0, r.ho4, r.hc4, h1]
    · linarith only [h143]
  have h143 : 49997/100000 < ν + v d + v e + v f := lt_of_not_ge h143
  exact r.case43 h1 h134 h137 h143

set_option maxHeartbeats 1000000 in
theorem WideSix.case45 (r : WideSix v a b c d e f m ν)
    (h1 : ν < m + v b + v c + v e + 27/200000)
    (h134 : 1932739/2000000 < 3*ν/2 + 5*v b/2 + 3*v d/2 + 3*v e/2 + 2*v f)
    (h136 : 3*ν/2 + 2*v c + 3*v d/2 + 5*v e/2 + 3*v f/2 ≤ 1932739/2000000) : False := by
  by_cases h137 : ν + v c/2 + v d + v f ≤ 49997/100000
  · by_cases h138 : m + v a + v b + 27/200000 ≤ ν
    · by_cases h139 : ν + v c + v f ≤ 49997/100000
      · refine not_wide r.block [a,b] [d,f] [c] [e]
          (List.Perm.cons a (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.perm_middle (a:=f) (l₁:=[c,e]) (l₂:=[])))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
        all_goals simp only [mass_cons,mass_nil]
        · linarith only [h138]
        · linarith only [r.ho0, r.ho1, r.ho4, r.hc4, h1]
        · linarith only [r.hn, r.ha, r.ho0, r.ho1, r.ho3, r.hc4, h1]
        · linarith only [h136]
        · linarith only [h137]
      have h139 : 49997/100000 < ν + v c + v f := lt_of_not_ge h139
      refine not_wide r.block [b,c] [d,e,f] [] [a]
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a]) (l₂:=[])))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.hu, r.ho0, r.ho3, r.ho4, r.hc2, r.hc4, h134, h139]
      · linarith only [r.ho4, r.hc4, h1]
      · linarith only [r.ho3, r.ho4, r.hc2, r.hc4, h1, h139]
      · linarith only [r.ho3, r.ho4, r.hc2, r.hc4, h1, h139]
      · linarith only [r.ho3, h137, h139]
    have h138 : ν < m + v a + v b + 27/200000 := lt_of_not_ge h138
    refine not_wide r.block [a,c] [e] [b,d,f] []
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c (List.perm_middle (a:=e) (l₁:=[b,d]) (l₂:=[f]))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ha, r.ho0, r.ho2, r.ho4, r.hc2, r.hc4, h134]
    · linarith only [r.ho0, r.ho4, r.hc4, h1]
    · linarith only [r.hn, r.ha, r.ho0, r.ho2, r.ho4, r.hc4, h134, h138]
    · linarith only [r.ha, r.ho0, r.ho2, r.ho4, r.hc4, h1, h138]
    · linarith only [r.hu, r.ha, r.ho0, r.ho3, r.ho4, r.hc4, h1, h138]
  have h137 : 49997/100000 < ν + v c/2 + v d + v f := lt_of_not_ge h137
  exact r.case44 h1 h134 h137

set_option maxHeartbeats 1000000 in
theorem WideSix.case46 (r : WideSix v a b c d e f m ν)
    (h1 : ν < m + v b + v c + v e + 27/200000)
    (h134 : 1932739/2000000 < 3*ν/2 + 5*v b/2 + 3*v d/2 + 3*v e/2 + 2*v f) : False := by
  by_cases h136 : 3*ν/2 + 2*v c + 3*v d/2 + 5*v e/2 + 3*v f/2 ≤ 1932739/2000000
  · exact r.case45 h1 h134 h136
  have h136 : 1932739/2000000 < 3*ν/2 + 2*v c + 3*v d/2 + 5*v e/2 + 3*v f/2 := lt_of_not_ge h136
  by_cases h168 : m + v b + v d + v f + 27/200000 ≤ ν
  · refine not_wide r.block [b,d,f] [e] [a,c] []
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[a,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=f) (l₁:=[a,c,e]) (l₂:=[])).trans (List.Perm.cons f (List.perm_middle (a:=e) (l₁:=[a,c]) (l₂:=[])))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h168]
    · linarith only [r.ha, r.ho0, r.ho1, r.ho3, r.ho4, r.hc4, h1, h136]
    · linarith only [r.ha, r.ho0, r.ho1]
    · linarith only [r.ha, r.ho0, r.ho1, r.ho3, r.ho4, r.hc4, h1, h136]
    · linarith only [r.ha, r.ho0, r.ho1, r.ho3, r.ho4, r.hc4, h1, h136]
  have h168 : ν < m + v b + v d + v f + 27/200000 := lt_of_not_ge h168
  by_cases h170 : 61/1000 ≤ v f
  · apply r.flat
    refine ⟨?_ ,?_ ⟩
    · linarith only [h170]
    · linarith only [r.hn, r.ho4, r.hc4, h1, h136, h168, h170]
  have h170 : v f < 61/1000 := lt_of_not_ge h170
  refine not_wide r.block [d,e,f] [a,c] [b] []
    ((List.perm_middle (a:=d) (l₁:=[a,b,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a,b,c]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[a,b,c]) (l₂:=[])).trans (List.Perm.cons f (List.Perm.cons a (List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[]))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho0, r.ho1, r.ho2, r.ho4, r.hc4, h1, h136, h170]
  · linarith only [r.hn, r.ho0, r.ho1, r.ho4, r.hc4, h1, h136, h168]
  · linarith only [r.hn, r.ho0, r.ho1, r.ho4, r.hc4, h1, h136, h168]
  · linarith only [r.hn, r.ho0, r.ho1, r.ho4, r.hc4, h1, h136, h168]
  · linarith only [r.hn, r.ho0, r.ho1, r.ho4, r.hc4, h1, h136, h168]

set_option maxHeartbeats 1000000 in
theorem WideSix.case47 (r : WideSix v a b c d e f m ν)
    (h1 : ν < m + v b + v c + v e + 27/200000)
    (h133 : m + v a + v c + 27/200000 ≤ ν) : False := by
  by_cases h134 : 3*ν/2 + 5*v b/2 + 3*v d/2 + 3*v e/2 + 2*v f ≤ 1932739/2000000
  · refine not_wide r.block [a,c] [d,e] [f] [b]
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[b]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b]) (l₂:=[]))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h133]
    · linarith only [r.ho0, r.ho4, r.hc4, h1]
    · linarith only [r.hn, r.ha, r.ho0, r.ho3, r.ho4, h134]
    · linarith only [h134]
    · linarith only [r.hu, r.ho0, r.ho1, r.ho2, r.ho3, r.ho4, r.hc4, h1]
  have h134 : 1932739/2000000 < 3*ν/2 + 5*v b/2 + 3*v d/2 + 3*v e/2 + 2*v f := lt_of_not_ge h134
  exact r.case46 h1 h134

set_option maxHeartbeats 1000000 in
theorem WideSix.case48 (r : WideSix v a b c d e f m ν)
    (h133 : ν < m + v a + v c + 27/200000)
    (h173 : ν < m + v b + v c + 27/200000)
    (h176 : ν < m + v b + v d + 27/200000)
    (h178 : ν + v b/2 + v c + v d/2 ≤ 49997/100000) : False := by
  by_cases h180 : ν + v b + v c + v d + v f ≤ 116527/200000
  · by_cases h181 : m + v d + v e + v f + 27/200000 ≤ ν
    · by_cases h182 : ν + v a + v b/2 + v c/2 ≤ 49997/100000
      · refine not_wide r.block [d,e,f] [a,c] [] [b]
          ((List.perm_middle (a:=d) (l₁:=[a,b,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a,b,c]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[a,b,c]) (l₂:=[])).trans (List.Perm.cons f (List.Perm.cons a (List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[]))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
        all_goals simp only [mass_cons,mass_nil]
        · linarith only [h181]
        · linarith only [r.hn, r.hi, r.ho0, r.hc2, r.hc4, h176, h180, h182]
        · linarith only [r.ha, r.ho0]
        · linarith only [r.hn, r.hi, r.ho0, r.hc2, r.hc4, h176, h180, h182]
        · linarith only [r.ho1, h182]
      have h182 : 49997/100000 < ν + v a + v b/2 + v c/2 := lt_of_not_ge h182
      by_cases h184 : 3*ν/2 + 2*v b + 3*v c/2 + 2*v d + 2*v f ≤ 1932739/2000000
      · refine not_wide r.block [a,e] [c] [b,d,f] []
          (List.Perm.cons a ((List.perm_middle (a:=e) (l₁:=[b,c,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d,f]))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
        all_goals simp only [mass_cons,mass_nil]
        · linarith only [r.hu, r.hn, r.ha, r.ho0, r.hc4, h176, h182]
        · linarith only [h180]
        · linarith only [r.ha, r.ho0, r.ho2, r.ho4, r.hc4, h133, h182, h184]
        · linarith only [h184]
        · linarith only [r.hu, r.ha, r.hi, r.ho1, r.hc2, r.hc4, h176, h180]
      have h184 : 1932739/2000000 < 3*ν/2 + 2*v b + 3*v c/2 + 2*v d + 2*v f := lt_of_not_ge h184
      refine not_wide r.block [c,d] [a] [b,e] [f]
        ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d,e,f])).trans (List.Perm.cons c (List.perm_middle (a:=d) (l₁:=[a,b]) (l₂:=[e,f])))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.hn, r.ha, r.ho0, r.ho2, r.ho4, r.hc4, h180, h184]
      · linarith only [r.ha, r.ho0, r.ho4, r.hc4, h133, h180, h184]
      · linarith only [r.ha, r.ho0, r.ho2, r.ho4, r.hc4, h176, h182, h184]
      · linarith only [r.ha, r.ho0, r.ho4, r.hc4, h133, h176, h180, h184]
      · linarith only [r.ha, r.ho0, r.ho2, r.ho4, r.hc4, h133, h180, h184]
    have h181 : ν < m + v d + v e + v f + 27/200000 := lt_of_not_ge h181
    refine not_wide r.block [a,e] [b,c] [f] [d]
      (List.Perm.cons a ((List.perm_middle (a:=e) (l₁:=[b,c,d]) (l₂:=[f])).trans (List.Perm.cons e (List.Perm.cons b (List.Perm.cons c (List.perm_middle (a:=f) (l₁:=[d]) (l₂:=[]))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.hn, r.ho4, r.hc4, h173, h181]
    · linarith only [h180]
    · linarith only [r.hn, r.ho0, r.ho1, r.ho2, r.ho4, r.hc4, h173, h180]
    · linarith only [r.hn, r.ho1, r.ho2, r.ho4, r.hc4, h133, h180]
    · linarith only [r.hu, r.ho0, r.ho1, r.ho4, r.hc4, h176, h180, h181]
  have h180 : 116527/200000 < ν + v b + v c + v d + v f := lt_of_not_ge h180
  refine not_wide r.block [b,e,f] [c,d] [] [a]
    ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[a,c,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[a,c,d]) (l₂:=[])).trans (List.Perm.cons f ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d])).trans (List.Perm.cons c (List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[])))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ho0, r.ho4, r.hc4, h180]
  · linarith only [r.ho2, r.hc2, h173]
  · linarith only [r.ha]
  · linarith only [r.ha, r.ho2, r.hc2, h173]
  · linarith only [r.ho1, r.ho2, h178]

set_option maxHeartbeats 1000000 in
theorem WideSix.case49 (r : WideSix v a b c d e f m ν)
    (h133 : ν < m + v a + v c + 27/200000)
    (h173 : ν < m + v b + v c + 27/200000)
    (h176 : ν < m + v b + v d + 27/200000)
    (h178 : ν + v b/2 + v c + v d/2 ≤ 49997/100000) : False := by
  by_cases h179 : v c ≤ 1661/20000
  · exact r.case48 h133 h173 h176 h178
  have h179 : 1661/20000 < v c := lt_of_not_ge h179
  refine not_wide r.block [a,e,f] [b,c] [] [d]
    (List.Perm.cons a ((List.perm_middle (a:=e) (l₁:=[b,c,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b,c,d]) (l₂:=[]))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hn, r.ho0, r.ho1, r.ho4, r.hc2, r.hc4, h176, h179]
  · linarith only [r.ho0, r.ho2, r.hc2, h173]
  · linarith only [r.hn, r.ho1, r.ho2, r.hc2, h133]
  · linarith only [r.hn, r.ho0, r.ho1, r.ho2, r.hc2, h176]
  · linarith only [r.ho0, r.ho2, r.hc2, h176, h179]

set_option maxHeartbeats 1000000 in
theorem WideSix.case50 (r : WideSix v a b c d e f m ν)
    (h133 : ν < m + v a + v c + 27/200000)
    (h173 : ν < m + v b + v c + 27/200000)
    (h176 : ν < m + v b + v d + 27/200000) : False := by
  by_cases h178 : ν + v b/2 + v c + v d/2 ≤ 49997/100000
  · exact r.case49 h133 h173 h176 h178
  have h178 : 49997/100000 < ν + v b/2 + v c + v d/2 := lt_of_not_ge h178
  by_cases h190 : 99967/200000 ≤ m + v b + v c + 2*v d
  · apply r.thin
    · linarith only [h190]
  have h190 : m + v b + v c + 2*v d < 99967/200000 := lt_of_not_ge h190
  by_cases h192 : m + v c + v d + 27/200000 ≤ ν
  · refine not_wide r.block [c,d] [a] [b] [e,f]
      ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d,e,f])).trans (List.Perm.cons c (List.perm_middle (a:=d) (l₁:=[a,b]) (l₂:=[e,f])))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h192]
    · linarith only [r.hu, r.ha, r.ho0, r.ho4, r.hc4, h173, h176, h178]
    · linarith only [r.ho0, r.ho4, r.hc2, r.hc4, h173, h176, h178, h192]
    · linarith only [r.hu, r.ha, r.ho0, r.ho4, r.hc4, h173, h176, h178]
    · linarith only [r.hu, r.ha, r.ho0, r.hc2, h133]
  have h192 : ν < m + v c + v d + 27/200000 := lt_of_not_ge h192
  refine not_wide r.block [a,e,f] [c,d] [] [b]
    (List.Perm.cons a ((List.perm_middle (a:=e) (l₁:=[b,c,d]) (l₂:=[f])).trans (List.Perm.cons e ((List.perm_middle (a:=f) (l₁:=[b,c,d]) (l₂:=[])).trans (List.Perm.cons f ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d])).trans (List.Perm.cons c (List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[]))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hu, r.ho4, r.hc2, r.hc4, h173, h178]
  · linarith only [r.ho2, r.hc2, h133]
  · linarith only [r.hc2, h133, h178, h190, h192]
  · linarith only [r.ho2, r.hc2, h133, h178, h190, h192]
  · linarith only [h176, h190]

set_option maxHeartbeats 1000000 in
theorem WideSix.case51 (r : WideSix v a b c d e f m ν)
    (h133 : ν < m + v a + v c + 27/200000)
    (h173 : ν < m + v b + v c + 27/200000)
    (h175 : 3*ν/2 + 3*v a/2 + 5*v c/2 + 3*v e/2 + 2*v f ≤ 1932739/2000000) : False := by
  by_cases h176 : m + v b + v d + 27/200000 ≤ ν
  · refine not_wide r.block [b,d] [a,e] [f] [c]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=d) (l₁:=[a,c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.Perm.cons a ((List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[c]) (l₂:=[]))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h176]
    · linarith only [r.ho3, r.ho4, r.hc2, r.hc4, h173]
    · linarith only [r.hn, r.ho0, r.ho1, r.ho4, r.hc2, h133, h175]
    · linarith only [h175]
    · linarith only [r.hu, r.ha, r.ho3, r.ho4, r.hc2, r.hc4, h133, h173]
  have h176 : ν < m + v b + v d + 27/200000 := lt_of_not_ge h176
  exact r.case50 h133 h173 h176

set_option maxHeartbeats 1000000 in
theorem WideSix.case52 (r : WideSix v a b c d e f m ν)
    (h133 : ν < m + v a + v c + 27/200000)
    (h173 : ν < m + v b + v c + 27/200000) : False := by
  by_cases h175 : 3*ν/2 + 3*v a/2 + 5*v c/2 + 3*v e/2 + 2*v f ≤ 1932739/2000000
  · exact r.case51 h133 h173 h175
  have h175 : 1932739/2000000 < 3*ν/2 + 3*v a/2 + 5*v c/2 + 3*v e/2 + 2*v f := lt_of_not_ge h175
  by_cases h195 : ν + v c + v e + v f ≤ 49997/100000
  · refine not_wide r.block [a,d] [c,e,f] [] [b]
      (List.Perm.cons a ((List.perm_middle (a:=d) (l₁:=[b,c]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[b]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[b]) (l₂:=[]))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ha, r.ho1, r.ho4, r.hc2, r.hc4, h173, h175]
    · linarith only [r.ho0, r.ho3, r.ho4, r.hc2, r.hc4, h173]
    · linarith only [r.ha, r.ho0]
    · linarith only [r.ha, r.ho0, r.ho3, r.ho4, r.hc2, r.hc4, h173]
    · linarith only [h195]
  have h195 : 49997/100000 < ν + v c + v e + v f := lt_of_not_ge h195
  by_cases h197 : m + v c + v e + v f + 27/200000 ≤ ν
  · refine not_wide r.block [c,e,f] [a] [b,d] []
      ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=e) (l₁:=[a,b,d]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a,b,d]) (l₂:=[])))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h197]
    · linarith only [r.hu, r.ho3, r.ho4, r.hc2, r.hc4, h133, h173, h195]
    · linarith only [r.ho1, r.ho4, r.hc2, r.hc4, h133, h195]
    · linarith only [r.hu, r.ho3, r.ho4, r.hc2, r.hc4, h133, h173, h195]
    · linarith only [r.hu, r.ho3, r.ho4, r.hc2, r.hc4, h133, h173, h195]
  have h197 : ν < m + v c + v e + v f + 27/200000 := lt_of_not_ge h197
  by_cases h199 : v a ≤ v c + 1/250
  · apply r.triple
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · linarith only [r.hu, r.ho3, r.ho4, r.hc4, h173, h175, h197, h199]
    · linarith only [h199]
    · linarith only [r.hu, r.ho1, r.ho3, r.hc2, r.hc4, h175, h197, h199]
    · linarith only [r.ho0, r.ho1, r.ho4, r.hc4, h133, h175, h195, h197]
    · linarith only [r.ho0, r.ho1, r.ho4, r.hc4, h133, h175, h195, h197]
    · linarith only [r.ho1, h133, h195]
    · linarith only [r.ho0, r.ho1, r.ho3, r.hc4, h133, h175, h195, h197]
  have h199 : v c + 1/250 < v a := lt_of_not_ge h199
  refine not_wide r.block [a,d] [b,e] [f] [c]
    (List.Perm.cons a ((List.perm_middle (a:=d) (l₁:=[b,c]) (l₂:=[e,f])).trans (List.Perm.cons d (List.Perm.cons b ((List.perm_middle (a:=e) (l₁:=[c]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[c]) (l₂:=[])))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hu, r.ho1, r.ho4, r.hc4, h173, h195, h197]
  · linarith only [r.ho3, r.ho4, r.hc4, h197, h199]
  · linarith only [r.ho1, r.ho3, r.ho4, r.hc4, h173, h195, h197, h199]
  · linarith only [r.ho3, r.ho4, r.hc2, r.hc4, h173, h195, h197, h199]
  · linarith only [r.hu, r.ho3, r.ho4, r.hc4, h173, h175, h197, h199]

set_option maxHeartbeats 1000000 in
theorem WideSix.case53 (r : WideSix v a b c d e f m ν)
    (h133 : ν < m + v a + v c + 27/200000) : False := by
  by_cases h173 : m + v b + v c + 27/200000 ≤ ν
  · refine not_wide r.block [b,c] [d,e,f] [] [a]
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d,e,f])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d,e,f])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[e,f])).trans (List.Perm.cons d ((List.perm_middle (a:=e) (l₁:=[a]) (l₂:=[f])).trans (List.Perm.cons e (List.perm_middle (a:=f) (l₁:=[a]) (l₂:=[])))))))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h173]
    · linarith only [r.hu, r.ha, r.ho1, r.ho2, r.ho4, r.hc4, h133]
    · linarith only [r.ha]
    · linarith only [r.hu, r.ha, r.ho1, r.ho2, r.ho4, r.hc4, h133]
    · linarith only [r.hu, r.ha, r.ho1, r.ho2, r.ho4, r.hc4, h133]
  have h173 : ν < m + v b + v c + 27/200000 := lt_of_not_ge h173
  exact r.case52 h133 h173

set_option maxHeartbeats 1000000 in
theorem WideSix.case54 (r : WideSix v a b c d e f m ν)
    (h1 : ν < m + v b + v c + v e + 27/200000) : False := by
  by_cases h133 : m + v a + v c + 27/200000 ≤ ν
  · exact r.case47 h1 h133
  have h133 : ν < m + v a + v c + 27/200000 := lt_of_not_ge h133
  exact r.case53 h133

set_option maxHeartbeats 1000000 in
theorem WideSix.impossible (r : WideSix v a b c d e f m ν) : False := by
  by_cases h1 : m + v b + v c + v e + 27/200000 ≤ ν
  · exact r.case39 h1
  have h1 : ν < m + v b + v c + v e + 27/200000 := lt_of_not_ge h1
  exact r.case54 h1

end WangS3.Geometry

end
end

section

/-! The fine upper correction covers all high four-term cells and
all ordinary six-term cells except three narrow ranges. -/

noncomputable section
namespace WangS3.Geometry
open WangS1.Split WangS4.Pack
variable {α : Type*} {v : α → ℝ} {m ν : ℝ} {xs : List α}

def slimMask (m a b c d e x : ℝ) (i : Fin 3) : Prop :=
  match i with
  | 0 => 61/1000 ≤ x ∧ a ≤ x + 1/125
  | 1 => 71/1000 ≤ d ∧ a ≤ d + 1/250 ∧ 3/125 ≤ x ∧ e ≤ 23/500 ∧ e ≤ x + 1/500 ∧
      99967/200000 ≤ m+a+b+c+d+x ∧ 1661/20000 ≤ d+x/2
  | 2 => 71/1000 ≤ c ∧ a ≤ c + 1/250 ∧ 7/200 ≤ x ∧ d ≤ 23/500 ∧ d ≤ x + 9/1000 ∧
      99967/200000 ≤ m+a+b+c+e+x ∧ e ≤ x + 1/500

def Slim (v : α → ℝ) (xs : List α) (m : ℝ) (i : Fin 3) : Prop :=
  slimMask m (term v xs 0) (term v xs 1) (term v xs 2) (term v xs 3)
    (term v xs 4) (term v xs 5) i

theorem wide_four (hm : 899/10000 ≤ m) (hu : m ≤ 25/128)
    (hn : 333/1000 ≤ ν) (hv : ν ≤ 1/2)
    (h : UpperData (5825/10000-m) v xs) (hi : 3 < xs.length)
    (ha : HighFour v xs m) :
    Wide v (xs.take 4) m ν := by
  obtain ⟨a,b,c,d,ys,rfl⟩ : ∃ a b c d ys, xs = a::b::c::d::ys := by
    cases xs with
    | nil => simp at hi
    | cons a xs =>
      cases xs with
      | nil => simp at hi
      | cons b xs =>
        cases xs with
        | nil => simp at hi
        | cons c xs =>
          cases xs with
          | nil => simp at hi
          | cons d ys => exact ⟨a,b,c,d,ys,rfl⟩
  have h₀ := h.cube 0 (by decide)
  have h₂ := h.cube 2 (by decide)
  have hd := ha.2
  simp [acc,term] at hd h₀ h₂
  by_contra hf
  apply WideFour.impossible (v:=v) (a:=a) (b:=b) (c:=c) (d:=d) (m:=m) (ν:=ν)
  exact ⟨hm,hu,hn,hv,by simpa [term] using h.cap 0,
    by simpa [term] using h.pos 3,by linarith only [hd],
    by simpa [term] using h.mono (show 0 ≤ 1 by decide),
    by simpa [term] using h.mono (show 1 ≤ 2 by decide),
    by simpa [term] using h.mono (show 2 ≤ 3 by decide),
    by linarith only [h₀],by linarith only [h₂],hf⟩

set_option maxHeartbeats 800000 in
theorem wide_six (hm : 899/10000 ≤ m) (hu : m ≤ 25/128)
    (hn : 333/1000 ≤ ν) (hv : ν ≤ 1/2)
    (h : UpperData (5825/10000-m) v xs) (hi : 5 < xs.length)
    (he : Obstruction v xs m 5)
    (hh : ¬ HighFour v xs m) (hl : ¬ LowFour v xs m)
    (hs : ∀ i, ¬ Slim v xs m i) :
    Wide v (xs.take 6) m ν := by
  obtain ⟨a,b,c,d,e,f,ys,rfl⟩ : ∃ a b c d e f ys, xs = a::b::c::d::e::f::ys := by
    cases xs with
    | nil => simp at hi
    | cons a xs =>
      cases xs with
      | nil => simp at hi
      | cons b xs =>
        cases xs with
        | nil => simp at hi
        | cons c xs =>
          cases xs with
          | nil => simp at hi
          | cons d xs =>
            cases xs with
            | nil => simp at hi
            | cons e xs =>
              cases xs with
              | nil => simp at hi
              | cons f ys => exact ⟨a,b,c,d,e,f,ys,rfl⟩
  have h₀ := h.cube 0 (by decide)
  have h₂ := h.cube 2 (by decide)
  have h₄ := h.cube 4 (by decide)
  simp only [Obstruction] at he
  simp [acc,term] at he h₀ h₂ h₄
  by_contra hf
  apply WideSix.impossible (v:=v) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) (f:=f) (m:=m) (ν:=ν)
  exact ⟨hm,hu,hn,hv,by simpa [term] using h.cap 0,
    by simpa [term] using h.pos 5,by linarith only [he],
    by simpa [term] using h.mono (show 0 ≤ 1 by decide),
    by simpa [term] using h.mono (show 1 ≤ 2 by decide),
    by simpa [term] using h.mono (show 2 ≤ 3 by decide),
    by simpa [term] using h.mono (show 3 ≤ 4 by decide),
    by simpa [term] using h.mono (show 4 ≤ 5 by decide),
    by linarith only [h₀],by linarith only [h₂],by linarith only [h₄],hf,
    fun h' => hh (high_four h (by simp [term]; linarith only [h'])),
    fun h' => hl (by simp [LowFour,term]; linarith only [h']),hs 0,hs 1,hs 2⟩

end WangS3.Geometry

end
end
