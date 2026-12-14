import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Allocation

section

/-! A whole prime can enter the main factor, enter either side of the
auxiliary pair, or contribute one half of its exponent to each side. -/

noncomputable section
namespace WangS3.Geometry
open WangS1.Split WangS4.Pack
variable {α : Type*} {v : α → ℝ} {xs : List α} {m ν : ℝ}

def Packed (v : α → ℝ) (xs : List α) (m ν : ℝ) : Prop :=
  ∃ q w t u : List α, xs.Perm (q ++ (w ++ (t ++ u))) ∧
    m + mass v q ≤ ν - 135/1000000 ∧
    mass v u + mass v t / 2 ≤ 8305/100000 ∧
    mass v w + mass v t / 2 ≤ max 0 (49997/100000 - ν)

def Obstruction (v : α → ℝ) (xs : List α) (m : ℝ) (i : ℕ) : Prop :=
  582885/1000000 < m + acc v xs i + 5/2 * term v xs i

theorem excluded (h : ¬ Packed v xs m ν)
    (q w t u : List α) (hp : xs.Perm (q ++ (w ++ (t ++ u))))
    (hq : m + mass v q ≤ ν - 135/1000000)
    (hg : mass v u + mass v t/2 ≤ 8305/100000)
    (hc : mass v w + mass v t/2 ≤ 49997/100000 - ν ∨ w=[] ∧ t=[]) : False := by
  refine h ⟨q,w,t,u,hp,hq,hg,?_⟩
  rcases hc with hc|⟨rfl,rfl⟩
  · exact hc.trans (le_max_right _ _)
  simpa only [mass_nil,zero_div,zero_add] using (le_max_left 0 (49997/100000 - ν))

theorem Packed.step {z : α} (h : Packed v xs m ν)
    (hy : m + mass v xs + 5/2 * v z ≤ 582885/1000000) :
    Packed v (xs ++ [z]) m ν := by
  obtain ⟨q,w,t,u,hp,hq,hg,hc⟩ := h
  have hsum : mass v xs = mass v q + (mass v w + (mass v t + mass v u)) := by
    have he : mass v xs = mass v (q ++ (w ++ (t ++ u))) := (hp.map v).sum_eq
    simpa only [mass_append] using he
  have hp' : (xs ++ [z]).Perm (z :: (q ++ (w ++ (t ++ u)))) :=
    (List.perm_append_comm.trans (hp.append_left [z]))
  have hx := le_max_right 0 (49997/100000 - ν)
  by_cases ha : m + mass v q + v z ≤ ν - 135/1000000
  · exact ⟨z::q,w,t,u,hp',by rw [mass_cons]; linarith only [ha],hg,hc⟩
  by_cases hb : mass v u + mass v t/2 + v z ≤ 8305/100000
  · refine ⟨q,w,t,z::u,?_,hq,by rw [mass_cons]; linarith only [hb],hc⟩
    apply hp'.trans
    simpa only [List.append_assoc] using
      (List.perm_middle (a:=z) (l₁:=q++w++t) (l₂:=u)).symm
  by_cases hd : mass v u + mass v t/2 + v z/2 ≤ 8305/100000
  · refine ⟨q,w,z::t,u,?_,hq,by rw [mass_cons]; linarith only [hd],?_⟩
    · apply hp'.trans
      simpa only [List.append_assoc,List.cons_append] using
        (List.perm_middle (a:=z) (l₁:=q++w) (l₂:=t++u)).symm
    rw [mass_cons]
    linarith only [hy,hsum,hx,ha,hb]
  exact ⟨q,z::w,t,u,hp'.trans List.perm_middle.symm,hq,hg,
    by rw [mass_cons]; linarith only [hy,hsum,hx,ha,hd]⟩

theorem pack_of_steps (hm : m ≤ 25/128) (hn : 333/1000 ≤ ν)
    (h : UpperData (5825/10000-m) v xs)
    (cover : ∀ i < xs.length, 3 ≤ i → Odd i → Obstruction v xs m i →
      Packed v (xs.take (i+1)) m ν) : Packed v xs m ν := by
  suffices hall : ∀ i ≤ xs.length, Packed v (xs.take i) m ν by
    simpa using hall xs.length le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    rw [List.take_zero]
    exact ⟨[],[],[],[],List.Perm.nil,by rw [mass_nil]; linarith only [hm,hn],
      by rw [mass_nil]; norm_num,by simp⟩
  | succ i ih =>
    intro hi
    have hi' : i < xs.length := hi
    by_cases hz : Obstruction v xs m i
    · refine cover i hi' ?_ ?_ hz
      · by_contra! hn
        unfold Obstruction at hz
        have h₂ := h.cube 2 (by decide)
        simp only [acc_succ,acc_zero] at h₂
        interval_cases i <;> simp only [acc_succ,acc_zero] at hz <;>
          linarith only [hz,hm,h.cap 0,h.cap 1,h.cap 2,h₂,h.pos 2]
      rw [← Nat.not_even_iff_odd]
      intro he
      unfold Obstruction at hz
      linarith only [hz,h.cube i he,h.pos i]
    rw [List.take_succ_eq_append_getElem hi']
    apply (ih hi'.le).step
    unfold Obstruction acc at hz
    rw [term_eq hi'] at hz
    exact le_of_not_gt hz

theorem last_lower (h : UpperData (5825/10000-m) v xs)
    {i : ℕ} (hi : Obstruction v xs m i) :
    77/100000 < term v xs i := by
  unfold Obstruction at hi
  linarith only [hi,h.square i]

end WangS3.Geometry

end
end

section

/-! Repair at the first obstructed position. A small extra factor can
be taken as a single bundle, or absorbed on the marked side. -/
noncomputable section
namespace WangS3.Geometry
open WangS1.Split

variable {α : Type*} {v : α → ℝ} {xs ys : List α} {m ν : ℝ} {x : α}

def Flexible (v : α → ℝ) (xs : List α) (m ν : ℝ) : Prop :=
  ∃ q w t u : List α, xs.Perm (q ++ (w ++ (t ++ u))) ∧
    m + mass v q ≤ ν - 135/1000000 ∧
    mass v w + mass v t/2 ≤ max 0 (49997/100000 - ν) ∧
    (mass v u + mass v t/2 ≤ 8305/100000 ∨
      (mass v u + mass v t/2 ≤ 12400/100000 ∧
        mass v w + mass v t + mass v u ≤ 582635/1000000-ν ∧
        mass v u + mass v t/2 + 2*(m+mass v xs) - 1 +
        3/2*(ν-(m+mass v q)) ≤ 24882/100000))

theorem Packed.flexible (hp : Packed v xs m ν) : Flexible v xs m ν := by
  obtain ⟨q,w,t,u,hp,hq,he,hc⟩ := hp
  exact ⟨q,w,t,u,hp,hq,hc,Or.inl he⟩

theorem Packed.bundle (hp : Packed v xs m ν)
    (hy : m + mass v xs + 5/2 * mass v ys ≤ 582885/1000000) :
    Packed v (xs ++ ys) m ν := by
  obtain ⟨q,w,t,u,hp,hq,hg,hc⟩ := hp
  have hsum : mass v xs = mass v q + (mass v w + (mass v t + mass v u)) := by
    have he : mass v xs = mass v (q ++ (w ++ (t ++ u))) := (hp.map v).sum_eq
    simpa only [mass_append] using he
  have hb := le_max_right 0 (49997/100000 - ν)
  by_cases hA : m + mass v q + mass v ys ≤ ν - 135/1000000
  · refine ⟨q++ys,w,t,u,?_,by rw [mass_append]; linarith only [hA],hg,hc⟩
    have h₁ := (List.perm_append_comm (l₁:=w ++ (t ++ u)) (l₂:=ys)).append_left q
    apply (hp.append_right ys).trans
    simpa only [List.append_assoc] using h₁
  by_cases hG : mass v u + mass v t/2 + mass v ys ≤ 8305/100000
  · refine ⟨q,w,t,u++ys,?_,hq,by rw [mass_append]; linarith only [hG],hc⟩
    simpa only [List.append_assoc] using hp.append_right ys
  by_cases hT : mass v u + mass v t/2 + mass v ys/2 ≤ 8305/100000
  · refine ⟨q,w,t++ys,u,?_,hq,by rw [mass_append]; linarith only [hT],?_⟩
    · have h₁ := (((List.perm_append_comm (l₁:=u) (l₂:=ys)).append_left t).append_left w).append_left q
      apply (hp.append_right ys).trans
      simpa only [List.append_assoc] using h₁
    rw [mass_append]
    linarith only [hy,hsum,hb,hA,hG]
  refine ⟨q,w++ys,t,u,?_,hq,hg,by rw [mass_append]; linarith only [hy,hsum,hb,hA,hT]⟩
  have h₁ := ((List.perm_append_comm (l₁:=t ++ u) (l₂:=ys)).append_left w).append_left q
  apply (hp.append_right ys).trans
  simpa only [List.append_assoc] using h₁

theorem repair_with_slack (hp : Packed v xs m ν)
    (hs : m + mass v xs + 2*v x ≤ 5825/10000)
    (hx : v x ≤ 82665/1000000)
    (ha : mass v ys ≤ 19/10000 + 6 * (5825/10000 - (m + mass v xs + 2*v x)))
    (hy : m + mass v xs + v x + 5/2*mass v ys ≤ 582885/1000000) :
    Flexible v ((xs ++ [x]) ++ ys) m ν := by
  by_cases h : Packed v (xs ++ [x]) m ν
  · apply Packed.flexible
    apply h.bundle
    rw [mass_append,mass_cons,mass_nil]
    linarith only [hs,hy]
  obtain ⟨q,w,t,u,hp,hq,hg,hc⟩ := hp
  have hsum : mass v xs = mass v q + (mass v w + (mass v t + mass v u)) := by
    have he : mass v xs = mass v (q ++ (w ++ (t ++ u))) := (hp.map v).sum_eq
    simpa only [mass_append] using he
  have hp' : (xs ++ [x]).Perm (x :: (q ++ (w ++ (t ++ u)))) :=
    List.perm_append_comm.trans (hp.append_left [x])
  have hb := le_max_right 0 (49997/100000 - ν)
  have hA : ν - 135/1000000 < m + mass v q + v x := by
    by_contra! hh
    exact h ⟨x::q,w,t,u,hp',by rw [mass_cons]; linarith only [hh],hg,hc⟩
  have hG : 8305/100000 < mass v u + mass v t/2 + v x := by
    by_contra! hh
    refine h ⟨q,w,t,x::u,?_,hq,by rw [mass_cons]; linarith only [hh],hc⟩
    apply hp'.trans
    simpa only [List.append_assoc] using
      (List.perm_middle (a:=x) (l₁:=q++w++t) (l₂:=u)).symm
  have hC : max 0 (49997/100000 - ν) < mass v w + mass v t/2 + v x := by
    by_contra! hh
    exact h ⟨q,x::w,t,u,hp'.trans List.perm_middle.symm,hq,hg,
      by rw [mass_cons]; linarith only [hh]⟩
  have join (b c : List α) (he : (xs ++ [x]).Perm (q ++ (w ++ (b ++ c)))) :
      ((xs ++ [x]) ++ ys).Perm ((q++ys) ++ (w ++ (b ++ c))) := by
    apply (he.append_right ys).trans
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁:=w ++ (b ++ c)) (l₂:=ys)).append_left q
  by_cases hT : mass v w + mass v t/2 + v x/2 ≤ max 0 (49997/100000 - ν)
  · have ht : (xs ++ [x]).Perm (q ++ (w ++ ((x::t) ++ u))) := by
      apply hp'.trans
      simpa only [List.append_assoc,List.cons_append] using
        (List.perm_middle (a:=x) (l₁:=q++w) (l₂:=t++u)).symm
    have hB : 8305/100000 < mass v u + mass v t/2 + v x/2 := by
      by_contra! hh
      exact h ⟨q,w,x::t,u,ht,hq,by rw [mass_cons]; linarith only [hh],
        by rw [mass_cons]; linarith only [hT]⟩
    refine ⟨q++ys,w,x::t,u,join _ _ ht,?_,by rw [mass_cons]; linarith only [hT],
      Or.inr ⟨?_,?_,?_⟩⟩
    · rw [mass_append]
      linarith only [hs,hy,hsum,hB,hC,hb,hg]
    · rw [mass_cons]
      linarith only [hs,hsum,hA,hC,hb,hx]
    · rw [mass_cons]
      linarith only [hs,hsum,hA]
    simp only [mass_append,mass_cons,mass_nil]
    linarith only [hs,hsum,hA,hC,hb,ha]
  have ht : (xs ++ [x]).Perm (q ++ (w ++ (t ++ (x::u)))) := by
    apply hp'.trans
    simpa only [List.append_assoc] using
      (List.perm_middle (a:=x) (l₁:=q++w++t) (l₂:=u)).symm
  refine ⟨q++ys,w,t,x::u,join _ _ ht,?_,hc,Or.inr ⟨?_,?_,?_⟩⟩
  · rw [mass_append]
    linarith only [hs,hy,hsum,hG,hT,hb,hg]
  · rw [mass_cons]
    linarith only [hs,hsum,hA,hT,hb,hx]
  · rw [mass_cons]
    linarith only [hs,hsum,hA]
  simp only [mass_append,mass_cons,mass_nil]
  linarith only [hs,hsum,hA,hT,hb,ha]

theorem repair (hp : Packed v xs m ν)
    (hs : m + mass v xs + 2*v x ≤ 5825/10000)
    (hx : v x ≤ 82665/1000000)
    (ha : mass v ys ≤ 19/10000)
    (hy : 5/2*mass v ys ≤ v x + 385/1000000) :
    Flexible v ((xs ++ [x]) ++ ys) m ν :=
  repair_with_slack hp hs hx (by linarith only [ha,hs]) (by linarith only [hs,hy])

end WangS3.Geometry

end
end

section

/-! Finite cases for the three capacity constraints. Each successful
placement is witnessed by a permutation of the original list. -/

noncomputable section
namespace WangS3.Geometry
open WangS1.Split

variable {α : Type*} {v : α → ℝ} {m ν : ℝ}

structure FourRange (v : α → ℝ) (a b c d : α) (m ν : ℝ) : Prop where
  hm : 899/10000 ≤ m
  hu : m ≤ 25/128
  hn : 333/1000 ≤ ν
  hv : ν ≤ 1/2
  ha : v a ≤ 9/100
  hx : 0 ≤ v d
  hi : 116577/200000 ≤ m + v a + v b + v c + 5*v d/2
  ho0 : v b ≤ v a
  ho1 : v c ≤ v b
  ho2 : v d ≤ v c
  hc0 : m + 3*v a ≤ 233/400
  hc2 : m + v a + v b + 3*v c ≤ 233/400
  block : ¬ Packed v [a,b,c,d] m ν
  upper : ¬ (1661/20000 ≤ v d ∧ 99967/200000 ≤ m + v a + v b + v c + 3*v d/2)
  lower : ¬ (99967/200000 ≤ m + v b + v c + 2*v d)

variable {a b c d : α}

set_option maxHeartbeats 1000000 in
theorem FourRange.case1 (r : FourRange v a b c d m ν)
    (h6 : 49997/100000 < ν + v b/2 + v d)
    (h8 : v d ≤ 1661/20000) : False := by
  by_cases h9 : ν + v c ≤ 49997/100000
  · refine excluded r.block [a,b] [c] [] [d]
      (List.Perm.refl _) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ha, r.ho0, r.ho2, r.hc2, h6]
    · linarith only [h8]
    · linarith only [h9]
  have h9 : 49997/100000 < ν + v c := lt_of_not_ge h9
  by_cases h11 : m + v a + v b + v c + 27/200000 ≤ ν
  · refine excluded r.block [a,b,c] [] [] [d]
      (List.Perm.refl _) ?_ ?_ (Or.inr ⟨rfl,rfl⟩)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h11]
    · linarith only [h8]
  have h11 : ν < m + v a + v b + v c + 27/200000 := lt_of_not_ge h11
  by_cases h13 : m + v b + v c + v d + 27/200000 ≤ ν
  · refine excluded r.block [b,c,d] [] [a] []
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d])).trans (List.Perm.cons c (List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[])))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h13]
    · linarith only [r.ha]
    · linarith only [r.hu, r.ha, r.ho0, r.hc2, h11]
  have h13 : ν < m + v b + v c + v d + 27/200000 := lt_of_not_ge h13
  by_cases h15 : 99967/200000 ≤ m + v b + v c + 2*v d
  · apply r.lower
    · linarith only [h15]
  have h15 : m + v b + v c + 2*v d < 99967/200000 := lt_of_not_ge h15
  refine excluded r.block [a,b] [d] [] [c]
    (List.Perm.cons a (List.Perm.cons b (List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[])))) ?_ ?_ (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hu, r.ho0, r.ho2, r.hc2, h9, h13]
  · linarith only [r.ho0, r.ho1, r.ho2, r.hc2, h9, h13]
  · linarith only [h13, h15]

set_option maxHeartbeats 1000000 in
theorem FourRange.case2 (r : FourRange v a b c d m ν)
    (h2 : ν < m + v a + v b + v c + v d + 27/200000)
    (h6 : 49997/100000 < ν + v b/2 + v d) : False := by
  by_cases h8 : v d ≤ 1661/20000
  · exact r.case1 h6 h8
  have h8 : 1661/20000 < v d := lt_of_not_ge h8
  by_cases h18 : 99967/200000 ≤ m + v a + v b + v c + 3*v d/2
  · apply r.upper
    refine ⟨?_ ,?_ ⟩
    · linarith only [h8]
    · linarith only [h18]
  have h18 : m + v a + v b + v c + 3*v d/2 < 99967/200000 := lt_of_not_ge h18
  by_cases h20 : ν + v b/2 ≤ 49997/100000
  · refine excluded r.block [a,c,d] [] [b] []
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d])).trans (List.Perm.cons c (List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[]))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.ho1, r.ho2, h6, h18]
    · linarith only [r.ha, r.ho0]
    · linarith only [h20]
  have h20 : 49997/100000 < ν + v b/2 := lt_of_not_ge h20
  refine excluded r.block [a,b,c] [] [d] []
    (List.Perm.refl _) ?_ ?_ (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.ha, r.ho0, h8, h18, h20]
  · linarith only [r.ha, r.ho0, r.ho1, r.ho2]
  · linarith only [h2, h18]

set_option maxHeartbeats 1000000 in
theorem FourRange.case3 (r : FourRange v a b c d m ν)
    (h2 : ν < m + v a + v b + v c + v d + 27/200000)
    (h4 : 49997/100000 < ν + v a/2 + v b) : False := by
  by_cases h6 : ν + v b/2 + v d ≤ 49997/100000
  · refine excluded r.block [a,c] [d] [b] []
      (List.Perm.cons a ((List.perm_middle (a:=c) (l₁:=[b]) (l₂:=[d])).trans (List.Perm.cons c (List.perm_middle (a:=d) (l₁:=[b]) (l₂:=[]))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hu, r.ha, r.ho0, r.hc2, h4]
    · linarith only [r.ha, r.ho0]
    · linarith only [h6]
  have h6 : 49997/100000 < ν + v b/2 + v d := lt_of_not_ge h6
  exact r.case2 h2 h6

set_option maxHeartbeats 1000000 in
theorem FourRange.case4 (r : FourRange v a b c d m ν)
    (h1 : m + v c + v d + 27/200000 ≤ ν)
    (h2 : ν < m + v a + v b + v c + v d + 27/200000) : False := by
  by_cases h4 : ν + v a/2 + v b ≤ 49997/100000
  · refine excluded r.block [c,d] [b] [a] []
      ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a,b]) (l₂:=[])).trans (List.Perm.cons d (List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[])))))) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h1]
    · linarith only [r.ha]
    · linarith only [h4]
  have h4 : 49997/100000 < ν + v a/2 + v b := lt_of_not_ge h4
  exact r.case3 h2 h4

set_option maxHeartbeats 1000000 in
theorem FourRange.case5 (r : FourRange v a b c d m ν)
    (h1 : m + v c + v d + 27/200000 ≤ ν) : False := by
  by_cases h2 : m + v a + v b + v c + v d + 27/200000 ≤ ν
  · refine excluded r.block [a,b,c,d] [] [] []
      (List.Perm.refl _) ?_ ?_ (Or.inr ⟨rfl,rfl⟩)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h2]
    · linarith only []
  have h2 : ν < m + v a + v b + v c + v d + 27/200000 := lt_of_not_ge h2
  exact r.case4 h1 h2

set_option maxHeartbeats 1000000 in
theorem FourRange.impossible (r : FourRange v a b c d m ν) : False := by
  by_cases h1 : m + v c + v d + 27/200000 ≤ ν
  · exact r.case5 h1
  have h1 : ν < m + v c + v d + 27/200000 := lt_of_not_ge h1
  by_cases h23 : v b/2 + v c/2 ≤ 1661/20000
  · by_cases h24 : ν + v b/2 + v c/2 + v d ≤ 49997/100000
    · refine excluded r.block [a] [d] [b,c] []
        (List.Perm.cons a (List.perm_middle (a:=d) (l₁:=[b,c]) (l₂:=[]))) ?_ ?_ (Or.inl ?_)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [r.hu, r.hn, r.ha]
      · linarith only [h23]
      · linarith only [h24]
    have h24 : 49997/100000 < ν + v b/2 + v c/2 + v d := lt_of_not_ge h24
    apply r.lower
    · linarith only [r.ho1, h1, h24]
  have h23 : 1661/20000 < v b/2 + v c/2 := lt_of_not_ge h23
  by_cases h27 : v d ≤ 1661/20000
  · refine excluded r.block [a] [b,c] [] [d]
      (List.Perm.refl _) ?_ ?_ (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hn, r.ho0, r.ho2, r.hc2, h1, h23]
    · linarith only [h27]
    · linarith only [r.ho0, r.hc2, h1, h23, h27]
  have h27 : 1661/20000 < v d := lt_of_not_ge h27
  apply r.upper
  refine ⟨?_ ,?_ ⟩
  · linarith only [h27]
  · linarith only [r.hn, r.ho0, r.ho1, r.ho2, h1, h27]

end WangS3.Geometry

end
end

section

/-! Later exceptional prefixes can be tested on the list of exponents.
Any partition of that list pulls back to a partition of the labels, even
when several labels give the same exponent. -/

noncomputable section
namespace WangS3.Geometry
open WangS1.Split WangS4.Pack

variable {α : Type*} {v : α → ℝ} {xs : List α} {m ν : ℝ} {r : ℕ}

def pieces (ys : List ℝ) (m : ℝ) (_r : ℕ) : Prop :=
  ∃ ν : ℝ, 333/1000 ≤ ν ∧ ν ≤ 1/2 ∧ ¬ Packed id ys m ν

def Tail (v : α → ℝ) (xs : List α) (m : ℝ) (r : ℕ) : Prop :=
  pieces ((xs.take r).map v) m r

theorem perm_pull {a b : List ℝ} (h : a.Perm b) (hv : xs.map v = a) :
    ∃ ys, xs.Perm ys ∧ ys.map v = b := by
  induction h generalizing xs with
  | nil =>
    have he : xs = [] := by simpa using hv
    exact ⟨xs,List.Perm.refl _,hv⟩
  | cons z h ih =>
    cases xs with
    | nil => simp at hv
    | cons a xs =>
      simp only [List.map_cons,List.cons.injEq] at hv
      obtain ⟨ys,hp,he⟩ := ih hv.2
      exact ⟨a::ys,hp.cons a,by rw [List.map_cons,hv.1,he]⟩
  | swap x y l =>
    cases xs with
    | nil => simp at hv
    | cons a xs =>
      cases xs with
      | nil => simp at hv
      | cons b xs =>
        simp only [List.map_cons,List.cons.injEq] at hv
        exact ⟨b::a::xs,List.Perm.swap _ _ _,by simp only [List.map_cons,hv.1,hv.2.1,hv.2.2]⟩
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨ys,hp,he⟩ := ih₁ hv
    obtain ⟨zs,hq,hh⟩ := ih₂ he
    exact ⟨zs,hp.trans hq,hh⟩

theorem packed_iff_map : Packed v xs m ν ↔ Packed id (xs.map v) m ν := by
  constructor
  · rintro ⟨q,w,t,u,hp,hq,hg,hc⟩
    refine ⟨q.map v,w.map v,t.map v,u.map v,?_,?_,?_,?_⟩
    · simpa only [List.map_append] using hp.map v
    · simpa [mass] using hq
    · simpa [mass] using hg
    · simpa [mass] using hc
  rintro ⟨q,w,t,u,hp,hq,hg,hc⟩
  obtain ⟨ys,hy,he⟩ := perm_pull hp (v:=v) (xs:=xs) rfl
  obtain ⟨q',ys',rfl,rfl,h1⟩ := List.map_eq_append_iff.mp he
  obtain ⟨w',ys'',rfl,rfl,h2⟩ := List.map_eq_append_iff.mp h1
  obtain ⟨t',u',rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp h2
  exact ⟨q',w',t',u',hy,by simpa [mass] using hq,
    by simpa [mass] using hg,by simpa [mass] using hc⟩

theorem tail_clear (_hm : 899/10000 ≤ m) (_hu : m ≤ 25/128)
    (hn : 333/1000 ≤ ν) (hv : ν ≤ 1/2)
    (_h : UpperData (5825/10000-m) v xs) (_hi : r ≤ xs.length)
    (_h8 : 8 ≤ r) (_hr : Even r)
    (_hb : Obstruction v xs m (r-1)) (ht : ¬ Tail v xs m r) :
    Packed v (xs.take r) m ν := by
  apply packed_iff_map.mpr
  exact of_not_not fun h => ht ⟨ν,hn,hv,h⟩

end WangS3.Geometry

end
end

section

/-! A certificate on the marked initial segment suffices for all the upper
sieve factors in its correction. The next factor can always be put in
the main term or in one of the two auxiliary terms. -/

noncomputable section
namespace WangS3.Geometry
open WangS1.Split

variable {α : Type*} {v : α → ℝ} {xs ys : List α} {m ν d : ℝ}

def Wide (v : α → ℝ) (xs : List α) (m ν : ℝ) : Prop :=
  ∃ q w t u : List α, xs.Perm (q ++ (w ++ (t ++ u))) ∧
    m + mass v q ≤ ν - 135/1000000 ∧
    (mass v u + mass v t/2 ≤ 8305/100000 ∨
      (mass v w + mass v t + mass v u ≤ 582635/1000000-ν ∧
        mass v u + mass v t/2 ≤ 118817/1000000 ∧
        mass v u + mass v t/2 +
          3/2*(ν + (mass v w + mass v t + mass v u) - 565035/1000000) ≤ 118817/1000000)) ∧
    mass v w + mass v t/2 ≤ max 0 (49997/100000 - ν)

theorem not_wide (h : ¬ Wide v xs m ν)
    (q w t u : List α) (hp : xs.Perm (q ++ (w ++ (t ++ u))))
    (hq : m + mass v q ≤ ν - 135/1000000)
    (hg : mass v u + mass v t/2 ≤ 8305/100000 ∨
      (mass v w + mass v t + mass v u ≤ 582635/1000000-ν ∧
        mass v u + mass v t/2 ≤ 118817/1000000 ∧
        mass v u + mass v t/2 +
          3/2*(ν + (mass v w + mass v t + mass v u) - 565035/1000000) ≤ 118817/1000000))
    (hc : mass v w + mass v t/2 ≤ 49997/100000 - ν ∨ w=[] ∧ t=[]) : False := by
  refine h ⟨q,w,t,u,hp,hq,hg,?_⟩
  rcases hc with hc|⟨rfl,rfl⟩
  · exact hc.trans (le_max_right _ _)
  simpa only [mass_nil,zero_div,zero_add] using (le_max_left 0 (49997/100000 - ν))

theorem Wide.step {x : α} (hw : Wide v xs m ν)
    (hs : m + mass v xs + 2*v x ≤ 56490/100000)
    (hx : v x ≤ 5/100) : Wide v (xs ++ [x]) m ν := by
  obtain ⟨q,w,t,u,hp,hq,hg,hc⟩ := hw
  have hsum : mass v xs = mass v q + (mass v w + (mass v t + mass v u)) := by
    have he : mass v xs = mass v (q ++ (w ++ (t ++ u))) := (hp.map v).sum_eq
    simpa only [mass_append] using he
  have hp' : (xs ++ [x]).Perm (x :: (q ++ (w ++ (t ++ u)))) :=
    List.perm_append_comm.trans (hp.append_left [x])
  by_cases ha : m + mass v q + v x ≤ ν - 135/1000000
  · exact ⟨x::q,w,t,u,hp',by rw [mass_cons]; linarith only [ha],hg,hc⟩
  have hr : ν + (mass v w + mass v t + mass v u + v x) ≤ 565035/1000000 :=
    by linarith only [hs,hsum,ha]
  by_cases hb : mass v w + mass v t/2 + v x ≤ max 0 (49997/100000 - ν)
  · have he : mass v u + mass v t/2 ≤ 118817/1000000 := by
      rcases hg with hg|hg
      · linarith only [hg]
      exact hg.2.1
    refine ⟨q,x::w,t,u,hp'.trans List.perm_middle.symm,hq,
      Or.inr ⟨?_,he,?_⟩,by rw [mass_cons]; linarith only [hb]⟩
    · rw [mass_cons]
      linarith only [hr]
    rw [mass_cons]
    linarith only [hr,he]
  have ht : (xs ++ [x]).Perm (q ++ (w ++ (t ++ (x::u)))) := by
    apply hp'.trans
    simpa only [List.append_assoc] using
      (List.perm_middle (a:=x) (l₁:=q++w++t) (l₂:=u)).symm
  have he : v x + mass v u + mass v t/2 ≤ 118817/1000000 := by
    linarith only [hr,hb,hx,le_max_right 0 (49997/100000 - ν)]
  refine ⟨q,w,t,x::u,ht,hq,Or.inr ⟨?_,by rw [mass_cons]; exact he,?_⟩,hc⟩
  · rw [mass_cons]
    linarith only [hr]
  rw [mass_cons]
  linarith only [hr,he]

theorem Wide.complete (hw : Wide v xs m ν) (hr : Room v d ys)
    (h : m + mass v xs + d ≤ 56490/100000)
    (hb : ∀ y ∈ ys, v y ≤ 5/100) : Wide v (xs ++ ys) m ν := by
  induction ys generalizing xs d with
  | nil => simpa
  | cons y ys ih =>
    rw [Room] at hr
    have hg := hw.step (x:=y) (by linarith only [h,hr.1]) (hb y List.mem_cons_self)
    simpa only [List.append_assoc,List.singleton_append] using
      ih hg hr.2 (by rw [mass_append,mass_cons,mass_nil]; linarith only [h])
        (fun z hz => hb z (List.mem_cons_of_mem _ hz))

theorem Wide.flexible (hw : Wide v xs m ν) (h : m + mass v xs ≤ 56490/100000) :
    Flexible v xs m ν := by
  obtain ⟨q,w,t,u,hp,hq,hg,hc⟩ := hw
  refine ⟨q,w,t,u,hp,hq,hc,?_⟩
  rcases hg with hg|⟨hr,he,hf⟩
  · exact Or.inl hg
  have hsum : mass v xs = mass v q + (mass v w + (mass v t + mass v u)) := by
    have he : mass v xs = mass v (q ++ (w ++ (t ++ u))) := (hp.map v).sum_eq
    simpa only [mass_append] using he
  exact Or.inr ⟨by linarith only [he],hr,by linarith only [h,hsum,hf]⟩

theorem Wide.attach (hw : Wide v xs m ν) (hr : WangS4.Pack.UpperData d v ys)
    (h : m + mass v xs + d ≤ 56490/100000)
    (hb : ∀ y ∈ ys, v y ≤ 5/100) : Flexible v (xs ++ ys) m ν := by
  apply (hw.complete hr.room h hb).flexible
  rw [mass_append]
  linarith only [h,hr.total]

end WangS3.Geometry

end
end

section

/-! A variable correction level. The corrected initial segment need not fit the
initial smaller auxiliary budget. Both inequalities below are preserved
when an additional prime is assigned using its square bound. -/

noncomputable section
namespace WangS3.Geometry
open WangS1.Split WangS4.Pack

variable {α : Type*} {v : α → ℝ} {xs ys : List α} {m ν d H : ℝ}

def Elastic (v : α → ℝ) (xs : List α) (m ν H : ℝ) : Prop :=
  ∃ q w t u : List α, xs.Perm (q ++ (w ++ (t ++ u))) ∧
    m + mass v q ≤ ν - 135/1000000 ∧
    mass v w + mass v t/2 ≤ max 0 (49997/100000 - ν) ∧
    (mass v u + mass v t/2 ≤ 8305/100000 ∨
      (mass v w + mass v t + mass v u ≤ 582635/1000000-ν ∧
        mass v u + mass v t/2 ≤ 124/1000 ∧
        mass v u + mass v t/2 + 2*H ≤ 1248617/1000000 ∧
        mass v u + mass v t/2 + H/2 +
          3/2*(ν + (mass v w + mass v t + mass v u)) ≤ 124882/100000))

theorem Packed.elastic (hp : Packed v xs m ν) (H : ℝ) : Elastic v xs m ν H := by
  obtain ⟨q,w,t,u,hp,hq,hg,hc⟩ := hp
  exact ⟨q,w,t,u,hp,hq,hc,Or.inl hg⟩

theorem Elastic.flexible (hw : Elastic v xs m ν H) (h : m + mass v xs ≤ H) :
    Flexible v xs m ν := by
  obtain ⟨q,w,t,u,hp,hq,hc,hg⟩ := hw
  refine ⟨q,w,t,u,hp,hq,hc,?_⟩
  rcases hg with hg|⟨hr,he,_,hf⟩
  · exact Or.inl hg
  have hsum : mass v xs = mass v q + (mass v w + (mass v t + mass v u)) := by
    have h' : mass v xs = mass v (q ++ (w ++ (t ++ u))) := (hp.map v).sum_eq
    simpa only [mass_append] using h'
  exact Or.inr ⟨by linarith only [he],hr,by linarith only [h,hsum,hf]⟩

theorem elastic_insert {x : α} {q w t u : List α}
    (hp : (xs ++ [x]).Perm (q ++ (w ++ (t ++ u))))
    (hq : m + mass v q ≤ ν - 135/1000000)
    (hc : mass v w + mass v t/2 ≤ max 0 (49997/100000 - ν))
    (hr : ν + (mass v w + mass v t + mass v u) ≤ H + 135/1000000)
    (hH : H ≤ 5825/10000)
    (hx : v x ≤ 5/100)
    (hh : 3*H + v x/2 ≤ 174845/100000)
    (he : mass v u + mass v t/2 ≤ H - 499835/1000000 + v x/2) :
    Elastic v (xs ++ [x]) m ν H :=
  ⟨q,w,t,u,hp,hq,hc,Or.inr ⟨by linarith only [hH,hr],
    by linarith only [hH,he,hx],by linarith only [hh,he],
    by linarith only [he,hh,hr]⟩⟩

theorem Elastic.step {x : α} (hw : Elastic v xs m ν H)
    (hs : m + mass v xs + 2*v x ≤ H)
    (hH : H ≤ 5825/10000)
    (hx : v x ≤ 5/100)
    (hh : 3*H + v x/2 ≤ 174845/100000) :
    Elastic v (xs ++ [x]) m ν H := by
  obtain ⟨q,w,t,u,hp,hq,hc,hg⟩ := hw
  have hsum : mass v xs = mass v q + (mass v w + (mass v t + mass v u)) := by
    have he : mass v xs = mass v (q ++ (w ++ (t ++ u))) := (hp.map v).sum_eq
    simpa only [mass_append] using he
  have hp' : (xs ++ [x]).Perm (x :: (q ++ (w ++ (t ++ u)))) :=
    List.perm_append_comm.trans (hp.append_left [x])
  by_cases ha : m + mass v q + v x ≤ ν - 135/1000000
  · exact ⟨x::q,w,t,u,hp',by rw [mass_cons]; linarith only [ha],hc,hg⟩
  have hr : ν + (mass v w + mass v t + mass v u + v x) ≤ H + 135/1000000 :=
    by linarith only [hs,hsum,ha]
  by_cases hb : mass v w + mass v t/2 + v x ≤ max 0 (49997/100000 - ν)
  · refine ⟨q,x::w,t,u,hp'.trans List.perm_middle.symm,hq,
      by rw [mass_cons]; linarith only [hb],?_⟩
    rcases hg with hg|⟨_,he,hh',_⟩
    · exact Or.inl hg
    refine Or.inr ⟨?_,he,hh',?_⟩
    · rw [mass_cons]
      linarith only [hr,hH]
    rw [mass_cons]
    linarith only [hr,hh']
  have hC := le_max_right 0 (49997/100000 - ν)
  by_cases ht : mass v w + mass v t/2 + v x/2 ≤ max 0 (49997/100000 - ν)
  · refine elastic_insert (q:=q) (w:=w) (t:=x::t) (u:=u) ?_ hq
      (by rw [mass_cons]; linarith only [ht]) ?_ hH hx hh ?_
    · apply hp'.trans
      simpa only [List.append_assoc,List.cons_append] using
        (List.perm_middle (a:=x) (l₁:=q++w) (l₂:=t++u)).symm
    · rw [mass_cons]
      linarith only [hr]
    rw [mass_cons]
    linarith only [hb,hr,hC]
  refine elastic_insert (q:=q) (w:=w) (t:=t) (u:=x::u) ?_ hq hc ?_ hH hx hh ?_
  · apply hp'.trans
    simpa only [List.append_assoc,List.cons_append] using
      (List.perm_middle (a:=x) (l₁:=q++w++t) (l₂:=u)).symm
  · rw [mass_cons]
    linarith only [hr]
  rw [mass_cons]
  linarith only [ht,hr,hC]

theorem Elastic.complete (hw : Elastic v xs m ν H) (hr : Room v d ys)
    (hH : H ≤ 5825/10000) (h : m + mass v xs + d ≤ H)
    (hb : ∀ y ∈ ys, v y ≤ 5/100)
    (hc : ∀ y ∈ ys, 3*H + v y/2 ≤ 174845/100000) :
    Elastic v (xs ++ ys) m ν H := by
  induction ys generalizing xs d with
  | nil => simpa
  | cons y ys ih =>
    rw [Room] at hr
    have hg := hw.step (x:=y) (by linarith only [h,hr.1]) hH
      (hb y List.mem_cons_self) (hc y List.mem_cons_self)
    simpa only [List.append_assoc,List.singleton_append] using
      ih hg hr.2 (by rw [mass_append,mass_cons,mass_nil]; linarith only [h])
        (fun z hz => hb z (List.mem_cons_of_mem _ hz))
        (fun z hz => hc z (List.mem_cons_of_mem _ hz))

theorem Elastic.attach (hw : Elastic v xs m ν H) (hr : UpperData d v ys)
    (hH : H ≤ 5825/10000) (h : m + mass v xs + d ≤ H)
    (hb : ∀ y ∈ ys, v y ≤ 5/100)
    (hc : 3*H + d/6 ≤ 174845/100000) :
    Flexible v (xs ++ ys) m ν := by
  have he (y : α) (hy : y ∈ ys) : 3*H + v y/2 ≤ 174845/100000 := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hy
    have ht := hr.mono (Nat.zero_le i)
    rw [term_eq hi] at ht
    have h₀ := hr.cube 0 (by decide)
    rw [acc_zero] at h₀
    linarith only [ht,h₀,hc]
  apply (hw.complete hr.room hH h hb he).flexible
  rw [mass_append]
  linarith only [h,hr.total]

end WangS3.Geometry

end
end

section

/-! The first exceptional cells are bounded by rectangular mark and prime ranges. -/

noncomputable section
namespace WangS3.Geometry
open WangS1.Split WangS4.Pack
variable {α : Type*} {v : α → ℝ} {m ν : ℝ} {xs : List α}

def HighFour (v : α → ℝ) (xs : List α) (m : ℝ) : Prop :=
  m ≤ 16725/100000 ∧ 8305/100000 ≤ term v xs 3

def LowFour (v : α → ℝ) (xs : List α) (m : ℝ) : Prop :=
  499835/1000000 ≤ m + term v xs 1 + term v xs 2 + 2*term v xs 3

def LowFourBox (v : α → ℝ) (xs : List α) (m : ℝ) : Prop :=
  16917/100000 ≤ m ∧ term v xs 0 ≤ 82665/1000000 ∧ 7395/100000 ≤ term v xs 3

theorem high_four (h : UpperData (5825/10000-m) v xs)
    (hd : 8305/100000 ≤ term v xs 3) : HighFour v xs m := by
  have h₂ := h.cube 2 (by decide)
  simp only [acc_succ,acc_zero] at h₂
  exact ⟨by linarith only [h₂,hd,h.mono (show 0 ≤ 3 by decide),h.mono (show 1 ≤ 3 by decide),h.mono (show 2 ≤ 3 by decide)],hd⟩

theorem low_four (h : UpperData (5825/10000-m) v xs) (hu : m ≤ 25/128)
    (hl : 499835/1000000 ≤ m + term v xs 1 + term v xs 2 + 2*term v xs 3) :
    LowFourBox v xs m := by
  have h₂ := h.cube 2 (by decide)
  simp only [acc_succ,acc_zero] at h₂
  have hab := h.mono (show 0 ≤ 1 by decide)
  have hac := h.mono (show 0 ≤ 2 by decide)
  have had := h.mono (show 0 ≤ 3 by decide)
  have hcd := h.mono (show 2 ≤ 3 by decide)
  have ha : term v xs 0 ≤ 82665/1000000 := by linarith only [h₂,hl,hcd]
  exact ⟨by linarith only [hl,ha,hab,hac,had],ha,by linarith only [hu,hl,ha,h₂,hab]⟩

theorem four (hm : 899/10000 ≤ m) (hu : m ≤ 25/128)
    (hn : 333/1000 ≤ ν) (hv : ν ≤ 1/2)
    (h : UpperData (5825/10000-m) v xs) (hi : 3 < xs.length)
    (he : Obstruction v xs m 3)
    (hh : ¬ HighFour v xs m) (hl : ¬ LowFour v xs m) :
    Packed v (xs.take 4) m ν := by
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
  simp only [Obstruction] at he
  simp [acc,term] at he h₀ h₂
  by_contra hf
  apply FourRange.impossible (v:=v) (a:=a) (b:=b) (c:=c) (d:=d) (m:=m) (ν:=ν)
  exact ⟨hm,hu,hn,hv,by simpa [term] using h.cap 0,
    by simpa [term] using h.pos 3,by linarith only [he],
    by simpa [term] using h.mono (show 0 ≤ 1 by decide),
    by simpa [term] using h.mono (show 1 ≤ 2 by decide),
    by simpa [term] using h.mono (show 2 ≤ 3 by decide),
    by linarith only [h₀],by linarith only [h₂],hf,
    fun h' => hh (high_four h (by simp [term]; linarith only [h'.1])),
    fun h' => hl (by simp [LowFour,term]; linarith only [h'])⟩

end WangS3.Geometry

end
end

section

/-! A depth schedule at an even obstructed step. Here the depth includes
the dyadic rounding allowance of the correction. -/

noncomputable section
namespace WangS3.Geometry
open WangS1.Split WangS4.Pack

variable {α : Type*} {v : α → ℝ} {xs ys : List α} {m ν d H : ℝ} {x : α}

def Allow (P x d : ℝ) : Prop :=
  let S := 5825/10000 - P
  let δ := S - x
  d ≤ S ∧ d ≤ 19/10000 + 6*δ ∧ d ≤ 47/100000 + 3/4*S + 3/4*δ ∧
    d ≤ 28/100000 + 947/1000*S

set_option maxHeartbeats 1000000 in
theorem adaptive_start (hp : Packed v xs m ν)
    (hs : m + mass v xs + 2*v x ≤ 5825/10000)
    (hx : v x ≤ 82665/1000000)
    (ha : Allow (m + mass v xs + v x) (v x) d) :
    Elastic v (xs ++ [x]) m ν (m + mass v xs + v x + d) := by
  by_cases h : Packed v (xs ++ [x]) m ν
  · exact h.elastic _
  unfold Allow at ha
  obtain ⟨_,hd,he,_⟩ := ha
  obtain ⟨q,w,t,u,hp,hq,hg,hc⟩ := hp
  have hsum : mass v xs = mass v q + (mass v w + (mass v t + mass v u)) := by
    have h' : mass v xs = mass v (q ++ (w ++ (t ++ u))) := (hp.map v).sum_eq
    simpa only [mass_append] using h'
  have hp' : (xs ++ [x]).Perm (x :: (q ++ (w ++ (t ++ u)))) :=
    List.perm_append_comm.trans (hp.append_left [x])
  have hb := le_max_right 0 (49997/100000 - ν)
  have hA : ν - 135/1000000 < m + mass v q + v x := by
    by_contra! hh
    exact h ⟨x::q,w,t,u,hp',by rw [mass_cons]; linarith only [hh],hg,hc⟩
  have hC : max 0 (49997/100000 - ν) < mass v w + mass v t/2 + v x := by
    by_contra! hh
    exact h ⟨q,x::w,t,u,hp'.trans List.perm_middle.symm,hq,hg,
      by rw [mass_cons]; linarith only [hh]⟩
  by_cases hT : mass v w + mass v t/2 + v x/2 ≤ max 0 (49997/100000 - ν)
  · have ht : (xs ++ [x]).Perm (q ++ (w ++ ((x::t) ++ u))) := by
      apply hp'.trans
      simpa only [List.append_assoc,List.cons_append] using
        (List.perm_middle (a:=x) (l₁:=q++w) (l₂:=t++u)).symm
    refine ⟨q,w,x::t,u,ht,hq,by rw [mass_cons]; linarith only [hT],Or.inr ⟨?_,?_,?_,?_⟩⟩
    · rw [mass_cons]
      linarith only [hs,hsum,hA]
    · rw [mass_cons]
      linarith only [hs,hsum,hA,hC,hb,hx]
    · rw [mass_cons]
      linarith only [hsum,hA,hC,hb,he]
    rw [mass_cons]
    linarith only [hsum,hA,hC,hb,hd]
  have ht : (xs ++ [x]).Perm (q ++ (w ++ (t ++ (x::u)))) := by
    apply hp'.trans
    simpa only [List.append_assoc] using
      (List.perm_middle (a:=x) (l₁:=q++w++t) (l₂:=u)).symm
  refine ⟨q,w,t,x::u,ht,hq,hc,Or.inr ⟨?_,?_,?_,?_⟩⟩
  · rw [mass_cons]
    linarith only [hs,hsum,hA]
  · rw [mass_cons]
    linarith only [hs,hsum,hA,hT,hb,hx]
  · rw [mass_cons]
    linarith only [hsum,hA,hT,hb,he]
  rw [mass_cons]
  linarith only [hsum,hA,hT,hb,hd]

theorem adaptive (hp : Packed v (xs.take (xs.length-1)) m ν)
    (h : UpperData (5825/10000-m) v xs)
    (hl : 8 ≤ xs.length) (hm : 9/100 ≤ m)
    (hy : UpperData d v ys) (hc : ∀ p ∈ ys, v p ≤ 5/100)
    (ha : Allow (m+mass v xs) (term v xs (xs.length-1)) d) :
    Flexible v (xs ++ ys) m ν := by
  let i := xs.length-1
  have hi : i < xs.length := by unfold i; omega
  have he : xs.take i ++ [xs[i]] = xs := by
    rw [← List.take_succ_eq_append_getElem hi,show i+1=xs.length by unfold i; omega,
      List.take_length]
  have hm' : mass v xs = mass v (xs.take i) + v xs[i] := by
    simpa only [mass_append,mass_cons,mass_nil,add_zero] using
      congrArg (mass v) he.symm
  have hs := h.square i
  have ht := term_eq (v:=v) hi
  have h₄ := h.cube 4 (by decide)
  simp only [acc_succ,acc_zero] at h₄
  have hx : v xs[i] ≤ 82665/1000000 := by
    linarith only [h₄,ht,hm,h.mono (show 0 ≤ i by omega),h.mono (show 1 ≤ i by unfold i; omega),
      h.mono (show 2 ≤ i by unfold i; omega),h.mono (show 3 ≤ i by unfold i; omega),
      h.mono (show 4 ≤ i by unfold i; omega)]
  have hh : Elastic v xs m ν (m + mass v xs + d) := by
    have hm₁ : m + mass v xs = m + mass v (xs.take i) + v xs[i] := by rw [hm',add_assoc]
    have hw : Allow (m + mass v (xs.take i) + v xs[i]) (v xs[i]) d := by
      rw [← hm₁,← ht]
      exact ha
    have hp' := adaptive_start hp (by unfold acc at hs; linarith only [hs,ht]) hx hw
    rw [← hm₁,he] at hp'
    exact hp'
  unfold Allow at ha
  obtain ⟨hlo,_,_,hhi⟩ := ha
  refine hh.attach hy (by linarith only [hlo]) le_rfl hc ?_
  linarith only [hhi,h.total]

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

structure WideFour (v : α → ℝ) (a b c d : α) (m ν : ℝ) : Prop where
  hm : 899/10000 ≤ m
  hu : m ≤ 25/128
  hn : 333/1000 ≤ ν
  hv : ν ≤ 1/2
  ha : v a ≤ 9/100
  hx : 0 ≤ v d
  hi : 1661/20000 ≤ v d
  ho0 : v b ≤ v a
  ho1 : v c ≤ v b
  ho2 : v d ≤ v c
  hc0 : m + 3*v a ≤ 233/400
  hc2 : m + v a + v b + 3*v c ≤ 233/400
  block : ¬ Wide v [a,b,c,d] m ν

variable {a b c d : α}

set_option maxHeartbeats 1000000 in
theorem WideFour.case1 (r : WideFour v a b c d m ν)
    (h1 : m + v a + v b + 27/200000 ≤ ν)
    (h2 : ν < m + v a + v b + v c + v d + 27/200000) : False := by
  by_cases h4 : ν + v c/2 + v d ≤ 49997/100000
  · refine not_wide r.block [a,b] [c] [] [d]
      (List.Perm.refl _) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h1]
    · linarith only [r.ha, r.ho0, r.ho1, h4]
    · linarith only [r.ha, r.ho0, r.ho1, r.ho2]
    · linarith only [r.ha, r.ho0, r.ho1, r.ho2, h4]
    · linarith only [r.ha, r.hi, r.ho0, r.ho1, h4]
  have h4 : 49997/100000 < ν + v c/2 + v d := lt_of_not_ge h4
  by_cases h6 : m + v b + v c + v d + 27/200000 ≤ ν
  · by_cases h7 : ν + v a ≤ 49997/100000
    · refine not_wide r.block [b,c,d] [] [] [a]
        ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d])).trans (List.Perm.cons c (List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[])))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inr ⟨rfl,rfl⟩)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h6]
      · linarith only [h7]
      · linarith only [r.ha]
      · linarith only [r.ha, h7]
    have h7 : 49997/100000 < ν + v a := lt_of_not_ge h7
    by_cases h9 : m + v a + v b + v d + 27/200000 ≤ ν
    · refine not_wide r.block [a,b,d] [] [] [c]
        (List.Perm.cons a (List.Perm.cons b (List.perm_middle (a:=d) (l₁:=[c]) (l₂:=[])))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inr ⟨rfl,rfl⟩)
      all_goals simp only [mass_cons,mass_nil]
      · linarith only [h9]
      · linarith only [r.ho2, r.hc2, h2]
      · linarith only [r.ha, r.ho0, r.ho1]
      · linarith only [r.ha, r.ho0, r.ho1, r.ho2, r.hc2, h2]
    have h9 : ν < m + v a + v b + v d + 27/200000 := lt_of_not_ge h9
    refine not_wide r.block [b,c,d] [] [a] []
      ((List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[c,d])).trans (List.Perm.cons b ((List.perm_middle (a:=c) (l₁:=[a]) (l₂:=[d])).trans (List.Perm.cons c (List.perm_middle (a:=d) (l₁:=[a]) (l₂:=[])))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [r.hi, r.ho2, r.hc2, h7]
    · linarith only [r.ha, r.hi, r.ho2, r.hc2, h9]
    · linarith only [r.ha]
    · linarith only [r.ha, r.hi, r.ho2, r.hc2, h9]
    · linarith only [r.ha, r.hi, r.ho2, r.hc2, h9]
  have h6 : ν < m + v b + v c + v d + 27/200000 := lt_of_not_ge h6
  refine not_wide r.block [a,b] [c] [] [d]
    (List.Perm.refl _) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hi, r.ho2, r.hc2, h4]
  · linarith only [r.ho0, r.ho1, r.ho2, r.hc2, h6]
  · linarith only [r.ha, r.ho0, r.ho1, r.ho2]
  · linarith only [r.ha, r.ho0, r.ho1, r.ho2, r.hc2, h6]
  · linarith only [r.hi, r.ho0, r.ho1, r.ho2, r.hc2, h6]

set_option maxHeartbeats 1000000 in
theorem WideFour.case2 (r : WideFour v a b c d m ν)
    (h1 : m + v a + v b + 27/200000 ≤ ν) : False := by
  by_cases h2 : m + v a + v b + v c + v d + 27/200000 ≤ ν
  · refine not_wide r.block [a,b,c,d] [] [] []
      (List.Perm.refl _) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inr ⟨rfl,rfl⟩)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h2]
    · linarith only [r.hv]
    · linarith only []
    · linarith only [r.hv]
  have h2 : ν < m + v a + v b + v c + v d + 27/200000 := lt_of_not_ge h2
  exact r.case1 h1 h2

set_option maxHeartbeats 1000000 in
theorem WideFour.impossible (r : WideFour v a b c d m ν) : False := by
  by_cases h1 : m + v a + v b + 27/200000 ≤ ν
  · exact r.case2 h1
  have h1 : ν < m + v a + v b + 27/200000 := lt_of_not_ge h1
  by_cases h13 : m + v c + v d + 27/200000 ≤ ν
  · refine not_wide r.block [c,d] [b] [a] []
      ((List.perm_middle (a:=c) (l₁:=[a,b]) (l₂:=[d])).trans (List.Perm.cons c ((List.perm_middle (a:=d) (l₁:=[a,b]) (l₂:=[])).trans (List.Perm.cons d (List.perm_middle (a:=b) (l₁:=[a]) (l₂:=[])))))) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
    all_goals simp only [mass_cons,mass_nil]
    · linarith only [h13]
    · linarith only [r.ha, r.hi, r.ho0, r.ho2, r.hc2, h1]
    · linarith only [r.ha]
    · linarith only [r.ha, r.hi, r.ho0, r.ho2, r.hc2, h1]
    · linarith only [r.ha, r.hi, r.ho0, r.ho2, r.hc2, h1]
  have h13 : ν < m + v c + v d + 27/200000 := lt_of_not_ge h13
  refine not_wide r.block [a] [b,c] [] [d]
    (List.Perm.refl _) ?_ (Or.inr ⟨?_,?_,?_⟩) (Or.inl ?_)
  all_goals simp only [mass_cons,mass_nil]
  · linarith only [r.hn, r.hi, r.ho1, r.ho2, r.hc2]
  · linarith only [r.ho0, r.ho2, r.hc2, h1, h13]
  · linarith only [r.hn, r.ho0, r.ho1, r.ho2, r.hc2, h13]
  · linarith only [r.hn, r.ho0, r.ho2, r.hc2, h1, h13]
  · linarith only [r.hi, r.ho0, r.ho2, r.hc2, h1, h13]

end WangS3.Geometry

end
end
