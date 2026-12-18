import Conjectures.ArxivProblems.KalaiTriangulations.KalaiMeagherPart02

noncomputable section
open Finset EarIntersectingTriangulations
open scoped Classical
namespace KalaiMeagher
open Finset
variable {n s : ℕ}

theorem gap_bound (e : Ends) (L : ℕ) (hL : 1 ≤ L)
    (R : ℕ → ℤ) (hR : GapData e L R) : GapBound e L R := by
  by_cases small : L ≤ 13
  · exact gap_base e L hL small R hR
  apply outer_ends e L (by omega) R hR
  apply middle_bound _ _ (by omega)
  apply rows_shorten (gap_rows (by omega) hR)
  cases e <;> simp [gapSteps,Ends.outsideMin,midSteps] <;> omega

def shape (s a L : ℕ) : Ends :=
  if L+1 = s then .whole else if a = 0 ∨ a+L+1 = s then .one
  else if s = L+5 then .tight else .inner

def localPos (s a L i : ℕ) :=
  if a ≠ 0 ∧ a+L+1 = s then a+(L+1-i) else a+i

theorem gap_profile_data (hs : 13 ≤ s) {S : Record} (hS : S ∈ records s) {a L : ℕ}
    (g : IsGap s S a L) {R : ℕ → ℤ} (hR : Rows (s-2) R)
    (hrow : S=∅ → ∀ j, R j = (walk (s-2) 0 j : ℤ)) :
    GapData (shape s a L) L R := by
  by_cases hw : L+1=s
  · simp only [shape,hw,ite_true,GapData]
    refine ⟨by omega,?_⟩
    funext j
    rw [hrow ((gap_empty_record hS g).mpr hw)]
    simp [row,show s-2=L-1 by omega]
  have hr (e : Ends) (he : e ≠ .whole) (hd : L+1+e.outsideMin ≤ s) : GapData e L R := by
    simp only [GapData,he,ite_false]
    apply rows_shorten hR
    exact max_le (by omega) (by have := g.1; omega)
  by_cases hleft : a=0
  · have hright := gap_right_border hS g (by omega)
    simp only [shape,hw,ite_false,hleft,true_or,ite_true]
    exact hr .one (by decide) (by have := hright.2.1; simp [Ends.outsideMin]; omega)
  by_cases hright : a+L+1=s
  · have hl := gap_left_border hS g hleft
    simp only [shape,hw,ite_false,hright,or_true,ite_true]
    exact hr .one (by decide) (by have := hl.2.1; simp [Ends.outsideMin]; omega)
  have hmin : L+5 ≤ s := by
    have := (gap_left_border hS g hleft).2.1
    have := (gap_right_border hS g hright).2.1
    omega
  simp only [shape,hw,hleft,hright,false_or,ite_false]
  split_ifs with he
  · exact hr .tight (by decide) (by simp [Ends.outsideMin]; omega)
  · exact hr .inner (by decide) (by simp [Ends.outsideMin]; omega)

theorem localPos_mem {S : Record} {a L i : ℕ} (g : IsGap s S a L)
    (hi : i ∈ Icc 1 L) : localPos s a L i ∈ positions s := by
  have hi' := mem_Icc.mp hi
  have hr := g.2.1
  rw [mem_positions,localPos]
  split_ifs <;> omega

theorem layers_symm {L i : ℕ} (hi : i ≤ L+1) (R : ℕ → ℤ) :
    layers L R (L+1-i) = layers L R i := by
  rw [layers,layers,show L+1-(L+1-i)=i by omega,min_comm]

theorem localPos_layers {a L i : ℕ} {S : Record} {R : ℕ → ℤ}
    (hv : ∀ k ∈ Icc 1 L, V s S (a+k) = layers L R k) (hi : i ∈ Icc 1 L) :
    V s S (localPos s a L i) = layers L R i := by
  have hi' := mem_Icc.mp hi
  rw [localPos]
  split_ifs
  · rw [hv _ (mem_Icc.mpr (by omega)),layers_symm (by omega)]
  · exact hv i hi

theorem localPos_weight {a L i : ℕ} (hu : a+L+1 ≤ s) (hi : i ∈ Icc 1 L) :
    p s (localPos s a L i) = (shape s a L).localWeight L i := by
  have hi' := mem_Icc.mp hi
  by_cases ha : a=0 <;> by_cases hr : a+L+1=s
  · subst a
    have hw : s=L+1 := by omega
    subst s
    simp [shape,localPos,p,Ends.localWeight]
  · subst a
    have hw : L+1≠s := by omega
    simp [shape,localPos,hw,p,Ends.localWeight,show i+1≠s by omega]
  · have hw : L+1≠s := by omega
    have h₁ : a+(L+1-i)≠1 := by omega
    have h₂ : a+(L+1-i)+1=s ↔ i=1 := by omega
    simp [shape,localPos,ha,hr,hw,p,Ends.localWeight,h₁,h₂]
  · have hw : L+1≠s := by omega
    have h₁ : a+i≠1 := by omega
    have h₂ : a+i+1≠s := by omega
    simp [shape,localPos,ha,hr,hw,p,Ends.localWeight,h₁,h₂]
    split_ifs <;> simp

theorem localPos_end_left {S : Record} (hS : S ∈ records s) {a L : ℕ}
    (g : IsGap s S a L) :
    if (shape s a L).leftFree then localPos s a L 0 ∉ positions s else
      localPos s a L 0 ∈ positions s ∧ p s (localPos s a L 0)=4 ∧ V s S (localPos s a L 0)=0 := by
  by_cases ha : a=0
  · have he : (shape s a L).leftFree = true := by
      unfold shape; split_ifs <;> simp_all [Ends.leftFree]
    rw [he,ite_eq_left rfl]
    simp [localPos,ha,mem_positions]
  · by_cases hr : a+L+1=s
    · have hw : L+1≠s := by omega
      have hpos : localPos s a L 0 = s := by simp [localPos,ha,hr]; omega
      simp [shape,hw,hr,Ends.leftFree,hpos,mem_positions]
    · have hw : L+1≠s := by have := g.2.1; omega
      have he : (shape s a L).leftFree = false := by simp [shape,hw,ha,hr]; split_ifs <;> decide
      simpa [localPos,hr,he] using (gap_left_border hS g ha).2.2

theorem localPos_end_right {S : Record} (hS : S ∈ records s) {a L : ℕ}
    (g : IsGap s S a L) :
    if (shape s a L).rightFree then localPos s a L (L+1) ∉ positions s else
      localPos s a L (L+1) ∈ positions s ∧ p s (localPos s a L (L+1))=4 ∧
        V s S (localPos s a L (L+1))=0 := by
  by_cases hw : L+1=s
  · have ha : a=0 := by have := g.2.1; omega
    simp [shape,hw,localPos,ha,Ends.rightFree,mem_positions]
  have he : (shape s a L).rightFree = false := by
    unfold shape; split_ifs <;> simp_all [Ends.rightFree]
  by_cases ha : a≠0 ∧ a+L+1=s
  · simpa [localPos,ha,he] using (gap_left_border hS g ha.1).2.2
  · have hn : a+L+1≠s := by omega
    have hj : localPos s a L (L+1) = a+L+1 := by
      rw [localPos,ite_eq_right ha]
      omega
    simpa only [he,Bool.false_eq_true,ite_false,hj] using (gap_right_border hS g hn).2.2

theorem localPos_inj {a L i k : ℕ} (hi : i ≤ L+1) (hk : k ≤ L+1)
    (h : localPos s a L i = localPos s a L k) : i=k := by
  simp only [localPos] at h
  split_ifs at h <;> omega

theorem localPos_near {a L i : ℕ} (hi : i ∈ Icc 1 L) :
    Adj (localPos s a L i) (localPos s a L (i-1)) ∧
      Adj (localPos s a L i) (localPos s a L (i+1)) := by
  have hi' := mem_Icc.mp hi
  simp only [localPos,Adj]
  split_ifs <;> omega

theorem localPos_neighbors {a L i : ℕ} (hi : i ∈ Icc 1 L) :
    (positions s).filter (Adj (localPos s a L i)) =
      ({localPos s a L (i-1),localPos s a L (i+1)} : Record).filter (· ∈ positions s) := by
  ext k
  simp only [mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hk,ha⟩
    refine ⟨?_,hk⟩
    have hi' := mem_Icc.mp hi
    simp only [localPos,Adj] at ha ⊢
    split_ifs at ha ⊢ <;> omega
  · rintro ⟨rfl | rfl,hk⟩
    · exact ⟨hk,(localPos_near (s := s) (a := a) hi).1⟩
    · exact ⟨hk,(localPos_near (s := s) (a := a) hi).2⟩

theorem gap_left_as_free (e : Ends) (v : ℕ → ℤ) :
    gapLeft e v = if e.leftFree then 0 else 8*v 1 := by
  cases e <;> simp [gapLeft,Ends.leftFree]

theorem gap_right_as_free (e : Ends) (L : ℕ) (v : ℕ → ℤ) :
    gapRight e L v = if e.rightFree then 0 else 8*v L := by
  cases e <;> simp [gapRight,Ends.rightFree]

set_option maxHeartbeats 1000000 in
theorem localPos_coefficient {S : Record} {a L : ℕ} (hS : S ∈ records s)
    (g : IsGap s S a L) (R : ℕ → ℤ) (hu : u s S = R (L+1))
    (hv : ∀ k ∈ Icc 1 L, V s S (a+k) = layers L R k)
    {i : ℕ} (hi : i ∈ Icc 1 L) :
    4*(X s S (localPos s a L i)-4*u s S) =
      gapCoefficient (shape s a L) L (layers L R) (R (L+1)) i := by
  let e := shape s a L
  let j := localPos s a L
  let v := layers L R
  let f := fun k => (p s (j i)-2)*V s S k-(p s k-2)*V s S (j i)
  have hi' := mem_Icc.mp hi
  have hV (k : ℕ) (hk : k ∈ Icc 1 L) : V s S (j k) = v k := localPos_layers hv hk
  have hp (k : ℕ) (hk : k ∈ Icc 1 L) : p s (j k) = e.localWeight L k :=
    localPos_weight g.2.1 hk
  have hn : j (i-1) ≠ j (i+1) := by
    intro h
    have := localPos_inj (by omega) (by omega) h
    omega
  have hl :
      4*(if j (i-1) ∈ positions s then f (j (i-1)) else 0) =
        -(if 1 < i then gapSlope e L v (i-1) else 0) - (if i=1 then gapLeft e v else 0) := by
    by_cases h : 1 < i
    · have him : i-1 ∈ Icc 1 L := mem_Icc.mpr (by omega)
      rw [ite_eq_left (localPos_mem g him),ite_eq_left h,ite_eq_right (by omega : i≠1),sub_zero]
      dsimp only [f,gapSlope]
      rw [hp i hi,hp _ him,hV i hi,hV _ him,show i-1+1=i by omega]
      ring
    · have he : i=1 := by omega
      subst i
      have hb : if e.leftFree then j 0 ∉ positions s
        else j 0 ∈ positions s ∧ p s (j 0)=4 ∧ V s S (j 0)=0 := localPos_end_left hS g
      rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl,gap_left_as_free]
      by_cases hf : e.leftFree
      · rw [ite_eq_left hf] at hb
        simp only [Nat.sub_self,ite_eq_right hb,ite_eq_left hf,mul_zero,neg_zero,sub_zero]
      · rw [ite_eq_right hf] at hb
        simp only [Nat.sub_self,ite_eq_left hb.1,ite_eq_right hf,neg_zero,zero_sub]
        dsimp only [f]
        rw [hb.2.1,hb.2.2,hV 1 hi]
        ring
  have hr :
      4*(if j (i+1) ∈ positions s then f (j (i+1)) else 0) =
        (if i < L then gapSlope e L v i else 0) - (if i=L then gapRight e L v else 0) := by
    by_cases h : i < L
    · have hip : i+1 ∈ Icc 1 L := mem_Icc.mpr (by omega)
      rw [ite_eq_left (localPos_mem g hip),ite_eq_left h,ite_eq_right (by omega : i≠L)]
      dsimp only [f,gapSlope]
      rw [hp i hi,hp _ hip,hV i hi,hV _ hip]
      ring
    · have he : i=L := by omega
      subst i
      have hb : if e.rightFree then j (L+1) ∉ positions s else
        j (L+1) ∈ positions s ∧ p s (j (L+1))=4 ∧ V s S (j (L+1))=0 := localPos_end_right hS g
      rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl,gap_right_as_free]
      by_cases hf : e.rightFree
      · rw [ite_eq_left hf] at hb
        simp only [ite_eq_right hb,ite_eq_left hf,mul_zero,sub_zero]
      · rw [ite_eq_right hf] at hb
        simp only [ite_eq_left hb.1,ite_eq_right hf,zero_sub]
        dsimp only [f]
        rw [hb.2.1,hb.2.2,hV L hi]
        ring
  have hs :
      (∑ k ∈ (positions s).filter (Adj (j i)), f k) =
        (if j (i-1) ∈ positions s then f (j (i-1)) else 0) +
        (if j (i+1) ∈ positions s then f (j (i+1)) else 0) := by
    rw [localPos_neighbors (s := s) (a := a) hi,sum_filter,
      sum_insert (by simpa only [mem_singleton] using hn),sum_singleton]
  unfold X
  change 4*(p s (j i)*u s S+(∑ k ∈ (positions s).filter (Adj (j i)), f k)-4*u s S) =
    gapCoefficient e L v (R (L+1)) i
  rw [hp i hi,hu,hs]
  unfold gapCoefficient adjacentDivergence
  linarith only [hl,hr]

def LocalBound (s : ℕ) : Prop :=
  ∀ S ∈ records s, ∀ a L, IsGap s S a L →
    ∀ z : ℕ → ℤ, BinaryOn L z →
      let e := shape s a L
      let j := localPos s a L
      |4 * ∑ i ∈ Icc 1 L, (X s S (j i) - 4*u s S) * z i| ≤ 
        (16-e.tau4)*u s S*(∑ i ∈ Icc 1 L, z i) + pairSum L e.pair4 (V s S ∘ j) z

theorem local_bound_of_profiles (hs : 13 ≤ s) (hprofiles : GapProfiles s)
    (hg : ∀ e L, 1 ≤ L → ∀ R, GapData e L R → GapBound e L R) :
    LocalBound s := by
  intro S hS a L g z hz
  obtain ⟨R,hR,hrow,hu,hv⟩ := hprofiles S hS a L g
  have hg' := hg _ L g.1 R (gap_profile_data hs hS g hR hrow) z hz
  have hlinear :
      4*(∑ i ∈ Icc 1 L, (X s S (localPos s a L i)-4*u s S)*z i) =
        gapLinear (shape s a L) L R z := by
    rw [gapLinear_as_sum _ g.1,Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [← localPos_coefficient hS g R hu hv hi]
    ring
  have hp : pairSum L (shape s a L).pair4 (V s S ∘ localPos s a L) z =
      pairSum L (shape s a L).pair4 (layers L R) z := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    have hj' : j ∈ Icc 1 L := by
      obtain ⟨_,_⟩ := mem_Icc.mp hi
      obtain ⟨_,_⟩ := mem_Icc.mp hj
      exact mem_Icc.mpr (by omega)
    rw [Function.comp_apply,Function.comp_apply,localPos_layers hv hi,localPos_layers hv hj']
  dsimp only
  rw [hlinear,hp,hu]
  exact hg'

theorem local_bound (hs : 13 ≤ s)
    (hg : ∀ e L, 1 ≤ L → ∀ R, GapData e L R → GapBound e L R) :
    LocalBound s :=
  local_bound_of_profiles hs (fun _ hS _ _ g => gap_profile (by omega) hS g) hg

theorem gap_of_move {S : Record} {i : ℕ} (hS : S ∈ records s)
    (hm : i ∈ moves s S) : ∃ a L, IsGap s S a L ∧ i ∈ Icc (a+1) (a+L) := by
  obtain ⟨hi,hi₁,hi₂⟩ := (moves_iff_unused hS).mp hm
  have hip := mem_positions.mp hi
  let left := insert 0 ((used S).filter (· < i))
  let right := insert (s+1) ((used S).filter (i+1 < ·))
  have hleft : left.Nonempty := ⟨0,mem_insert_self _ _⟩
  have hright : right.Nonempty := ⟨s+1,mem_insert_self _ _⟩
  let a := left.max' hleft
  let b := right.min' hright
  have ha : a=0 ∨ a ∈ used S ∧ a < i := by
    simpa only [left,mem_insert,mem_filter] using max'_mem left hleft
  have hb : b=s+1 ∨ b ∈ used S ∧ i+1 < b := by
    simpa only [right,mem_insert,mem_filter] using min'_mem right hright
  have hb' : b ≤ s+1 := min'_le right (s+1) (mem_insert_self _ _)
  have hal : a < i := by omega
  have hbr : i+1 < b := by omega
  let L := b-a-2
  have hab : a+L+2=b := by dsimp [L]; omega
  refine ⟨a,L,⟨by omega,by omega,?_,?_,?_⟩, mem_Icc.mpr (by omega)⟩
  · intro k hk hku
    have hk' := mem_Icc.mp hk
    by_cases h : k < i
    · have hka : k ≤ a := le_max' left k (mem_insert_of_mem (mem_filter.mpr ⟨hku,h⟩))
      omega
    by_cases h' : i+1 < k
    · have hkb : b ≤ k := min'_le right k (mem_insert_of_mem (mem_filter.mpr ⟨hku,h'⟩))
      omega
    rcases (show k=i ∨ k=i+1 by omega) with rfl | rfl
    · exact hi₁ hku
    · exact hi₂ hku
  · exact ha.imp_right And.left
  · rcases hb with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (hab.symm ▸ h.1)

theorem gap_unique_of_move {S : Record} {i a L b K : ℕ}
    (g : IsGap s S a L) (h : IsGap s S b K)
    (hi : i ∈ Icc (a+1) (a+L)) (hj : i ∈ Icc (b+1) (b+K)) :
    a=b ∧ L=K := by
  obtain ⟨_,_,hf,hl,hr⟩ := g
  obtain ⟨_,_,hf',hl',hr'⟩ := h
  have hi' := mem_Icc.mp hi
  have hj' := mem_Icc.mp hj
  have ha : a=b := by
    by_contra hab
    rcases (show a < b ∨ b < a by omega) with h₁ | h₁
    · exact hf b (mem_Icc.mpr (by omega)) (hl'.resolve_left (by omega))
    · exact hf' a (mem_Icc.mpr (by omega)) (hl.resolve_left (by omega))
  subst b
  refine ⟨rfl,?_⟩
  by_contra he
  rcases (show L < K ∨ K < L by omega) with h₁ | h₁
  · exact hf' (a+L+2) (mem_Icc.mpr (by omega)) (hr.resolve_left (by omega))
  · exact hf (a+K+2) (mem_Icc.mpr (by omega)) (hr'.resolve_left (by omega))

theorem localPos_mem_interval {a L i : ℕ} (hi : i ∈ Icc 1 L) :
    localPos s a L i ∈ Icc (a+1) (a+L) := by
  have hi' := mem_Icc.mp hi
  rw [localPos]
  split_ifs <;> exact mem_Icc.mpr (by omega)

theorem localPos_surj {a L k : ℕ} (hk : k ∈ Icc (a+1) (a+L)) :
    ∃ i ∈ Icc 1 L, localPos s a L i=k := by
  have hk' := mem_Icc.mp hk
  by_cases h : a≠0 ∧ a+L+1=s
  · exact ⟨L+1-(k-a),mem_Icc.mpr (by omega),by rw [localPos,ite_eq_left h]; omega⟩
  · exact ⟨k-a,mem_Icc.mpr (by omega),by rw [localPos,ite_eq_right h]; omega⟩

def gaps (s : ℕ) (S : Record) : Finset (ℕ × ℕ) :=
  ((range s) ×ˢ (range s)).filter (fun aL => IsGap s S aL.1 aL.2)

theorem mem_gaps {S : Record} {a L : ℕ} :
    (a,L) ∈ gaps s S ↔ IsGap s S a L := by
  simp only [gaps,mem_filter,mem_product,mem_range]
  constructor
  · exact And.right
  · intro h
    have := h.2.1
    exact ⟨⟨by omega,by omega⟩,h⟩

theorem sum_by_gap {S : Record} (hS : S ∈ records s) (f : ℕ → ℤ) :
    (∑ g ∈ gaps s S, ∑ i ∈ Icc 1 g.2, f (localPos s g.1 g.2 i)) =
      ∑ i ∈ moves s S, f i := by
  rw [sum_sigma' (gaps s S) (fun g => Icc 1 g.2)
    (fun g i => f (localPos s g.1 g.2 i))]
  apply sum_bij (fun g _ => localPos s g.1.1 g.1.2 g.2)
  · rintro ⟨⟨a,L⟩,i⟩ hi
    obtain ⟨hg,hi⟩ := mem_sigma.mp hi
    exact gap_move hS (mem_gaps.mp hg) (localPos_mem_interval hi)
  · rintro ⟨⟨a,L⟩,i⟩ hi ⟨⟨b,K⟩,j⟩ hj he
    obtain ⟨hg,hiLoc⟩ := mem_sigma.mp hi
    obtain ⟨hh,hjLoc⟩ := mem_sigma.mp hj
    change i ∈ Icc 1 L at hiLoc
    change j ∈ Icc 1 K at hjLoc
    change localPos s a L i=localPos s b K j at he
    have hb := localPos_mem_interval (s := s) (a := b) hjLoc
    rw [← he] at hb
    obtain ⟨rfl,rfl⟩ := gap_unique_of_move (mem_gaps.mp hg) (mem_gaps.mp hh)
      (localPos_mem_interval hiLoc) hb
    have hi' := mem_Icc.mp hiLoc
    have hj' := mem_Icc.mp hjLoc
    obtain rfl := localPos_inj (by omega) (by omega) he
    rfl
  · intro k hk
    obtain ⟨a,L,hg,hk'⟩ := gap_of_move hS hk
    obtain ⟨i,hi,he⟩ := localPos_surj (s := s) hk'
    exact ⟨⟨(a,L),i⟩,mem_sigma.mpr ⟨mem_gaps.mpr hg,hi⟩,he⟩
  · exact fun _ _ => rfl

theorem used_insert (S : Record) (i : ℕ) :
    used (insert i S) = insert i (insert (i+1) (used S)) := by
  ext k
  simp [used,or_left_comm]

theorem gap_after_insert_right {S : Record} {a L x y : ℕ}
    (g : IsGap s S a L) (hx : x ∈ Icc (a+1) (a+L)) (hy : y ∈ Icc (a+1) (a+L))
    (hxy : x+2 ≤ y) :
    IsGap s (insert x S) (x+1) (a+L-x-1) ∧
      y ∈ Icc (x+2) (x+1+(a+L-x-1)) := by
  obtain ⟨hL,hr,hf,_,hb⟩ := g
  have h₁ := mem_Icc.mp hx
  have h₂ := mem_Icc.mp hy
  have hend : x+1+(a+L-x-1)=a+L := by omega
  refine ⟨⟨by omega,by omega,?_,?_,?_⟩,mem_Icc.mpr (by omega)⟩
  · intro k hk
    have hk' := mem_Icc.mp hk
    rw [used_insert]
    simp only [mem_insert,not_or]
    exact ⟨by omega,by omega,hf k (mem_Icc.mpr (by omega))⟩
  · exact Or.inr (succ_mem_used (mem_insert_self _ _))
  · rw [hend]
    exact hb.imp_right (fun h => by rw [used_insert]; exact mem_insert_of_mem (mem_insert_of_mem h))

theorem gap_after_insert_left {S : Record} {a L x y : ℕ}
    (g : IsGap s S a L) (hx : x ∈ Icc (a+1) (a+L)) (hy : y ∈ Icc (a+1) (a+L))
    (hxy : y+2 ≤ x) :
    IsGap s (insert x S) a (x-a-2) ∧ y ∈ Icc (a+1) (a+(x-a-2)) := by
  obtain ⟨hL,hr,hf,hl,_⟩ := g
  have h₁ := mem_Icc.mp hx
  have h₂ := mem_Icc.mp hy
  have hend : a+(x-a-2)+2=x := by omega
  refine ⟨⟨by omega,by omega,?_,?_,?_⟩,mem_Icc.mpr (by omega)⟩
  · intro k hk
    have hk' := mem_Icc.mp hk
    rw [used_insert]
    simp only [mem_insert,not_or]
    exact ⟨by omega,by omega,hf k (mem_Icc.mpr (by omega))⟩
  · exact hl.imp_right (fun h => by rw [used_insert]; exact mem_insert_of_mem (mem_insert_of_mem h))
  · rw [hend]
    exact Or.inr (mem_used_of_mem (mem_insert_self _ _))

def gapBorders (s a L : ℕ) : Record :=
  (if a=0 then ∅ else {a-1}) ∪ (if a+L+1=s then ∅ else {a+L+2})

def borderCapacity4 : Ends → ℤ
  | .tight => 3
  | .inner => 4
  | _ => 6

theorem pair4_le_six (e : Ends) (i j : ℕ) : e.pair4 i j ≤ 6 := by
  cases e <;> simp [Ends.pair4]
  split_ifs <;> decide

theorem pair4_le_four {e : Ends} (he : e ≠ .whole) (i j : ℕ) :
    e.pair4 i j ≤ 4 := by
  cases e <;> simp_all [Ends.pair4]
  split_ifs <;> decide

theorem gap_borders_capacity {a L : ℕ} (ha : a+L+1 ≤ s) :
    (∑ _ ∈ gapBorders s a L, borderCapacity4 (shape s a L)) ≤ (shape s a L).tau4 := by
  by_cases hl : a=0 <;> by_cases hr : a+L+1=s
  · have hw : L+1=s := by omega
    simp [gapBorders,shape,hw,hl,Ends.tau4]
  · have hw : L+1≠s := by omega
    simp [gapBorders,shape,hw,hl,Ends.tau4,borderCapacity4]
  · have hw : L+1≠s := by omega
    simp [gapBorders,shape,hw,hl,hr,Ends.tau4,borderCapacity4]
  · have hw : L+1≠s := by omega
    have hd : a+L+2 ≠ a-1 := by omega
    have hcard : ({a-1,a+L+2} : Record).card=2 := by
      rw [card_insert_of_notMem (by simp [Ne.symm hd]),card_singleton]
    simp [gapBorders,shape,hw,hl,hr,hcard,Ends.tau4,borderCapacity4]
    split_ifs <;> decide

theorem localPos_gap_distance {a L i j : ℕ} (hi : i ∈ Icc 1 L) (hj : j ∈ Icc 1 L)
    (hsep : i+2 ≤ j ∨ j+2 ≤ i) :
    localPos s a L i+2 ≤ localPos s a L j ∨ localPos s a L j+2 ≤ localPos s a L i := by
  have hi' := mem_Icc.mp hi
  have hj' := mem_Icc.mp hj
  simp only [localPos]
  split_ifs <;> omega

def gapAfter (a L x y : ℕ) : ℕ × ℕ :=
  if x < y then (x+1,a+L-x-1) else (a,x-a-2)

theorem gap_after_data {S : Record} {a L x y : ℕ}
    (g : IsGap s S a L) (hx : x ∈ Icc (a+1) (a+L)) (hy : y ∈ Icc (a+1) (a+L))
    (hxy : x+2 ≤ y ∨ y+2 ≤ x) :
    let G := gapAfter a L x y
    IsGap s (insert x S) G.1 G.2 ∧ y ∈ Icc (G.1+1) (G.1+G.2) ∧ x ∈ gapBorders s G.1 G.2 := by
  dsimp only [gapAfter]
  rcases hxy with hxy | hxy
  · rw [ite_eq_left (by omega : x < y)]
    obtain ⟨hg,hy'⟩ := gap_after_insert_right g hx hy hxy
    refine ⟨hg,hy',mem_union_left _ ?_⟩
    simp
  · rw [ite_eq_right (by omega : ¬ x < y)]
    obtain ⟨hg,hy'⟩ := gap_after_insert_left g hx hy hxy
    have hx' := mem_Icc.mp hx
    have hy'₀ := mem_Icc.mp hy
    have hs := g.2.1
    have hb : a+(x-a-2)+2=x := by omega
    have he : a+(x-a-2)+1≠s := by omega
    refine ⟨hg,hy',mem_union_right _ ?_⟩
    simp [he,hb]

theorem gap_after_capacity {S : Record} {a L i j : ℕ} (hS : S ∈ records s)
    (g : IsGap s S a L) (hi : i ∈ Icc 1 L) (hj : j ∈ Icc 1 L)
    (hsep : i+2 ≤ j ∨ j+2 ≤ i) :
    let G := gapAfter a L (localPos s a L i) (localPos s a L j)
    (shape s a L).pair4 i j ≤ borderCapacity4 (shape s G.1 G.2) := by
  let x := localPos s a L i
  let y := localPos s a L j
  have hx : x ∈ Icc (a+1) (a+L) := localPos_mem_interval hi
  have hy : y ∈ Icc (a+1) (a+L) := localPos_mem_interval hj
  have hxy := localPos_gap_distance (s := s) (a := a) hi hj hsep
  have hT := move_record hS (gap_move hS g hx)
  have hx' := mem_Icc.mp hx
  have hy' := mem_Icc.mp hy
  have hi' := mem_Icc.mp hi
  have hs := g.2.1
  change (shape s a L).pair4 i j ≤ 
    borderCapacity4 (shape s (gapAfter a L x y).1 (gapAfter a L x y).2)
  rcases hxy with hxy | hxy
  · let K := a+L-x-1
    have hg : IsGap s (insert x S) (x+1) K := (gap_after_insert_right g hx hy hxy).1
    have he : x+1+K=a+L := by dsimp [K]; omega
    have hshape : shape s (x+1) K =
        if a+L+1=s then .one else if s=K+5 then .tight else .inner := by
      have hnot : K+1≠s := by omega
      simp [shape,hnot,he]
    rw [gapAfter,ite_eq_left (by omega : x < y),hshape]
    split_ifs with hfree ht
    · exact pair4_le_six _ _ _
    · have hr := (gap_right_border hT hg (by omega)).2.1
      have hx₀ : x=1 := by omega
      have ha : a=0 := by omega
      have hlocal : i=1 := by simpa [x,localPos,ha] using hx₀
      have hbefore : shape s a L = .one := by
        have hw : L+1≠s := by omega
        simp [shape,hw,ha]
      rw [hbefore,hlocal]
      simp [Ends.pair4,borderCapacity4]
    · apply pair4_le_four
      have hw : L+1≠s := by omega
      simp [shape,hw]
      split_ifs <;> decide
  · let K := x-a-2
    have hg : IsGap s (insert x S) a K := (gap_after_insert_left g hx hy hxy).1
    have he : a+K+2=x := by dsimp [K]; omega
    have hshape : shape s a K = if a=0 then .one else if s=K+5 then .tight else .inner := by
      have hnot : K+1≠s := by omega
      have hright : a+K+1≠s := by omega
      simp [shape,hnot,hright]
    rw [gapAfter,ite_eq_right (by omega : ¬ x < y),hshape]
    split_ifs with hfree ht
    · exact pair4_le_six _ _ _
    · have hl := (gap_left_border hT hg hfree).2.1
      have hx₀ : x+1=s := by omega
      have ha : a+L+1=s := by omega
      have hlocal : i=1 := by
        have he' : x=a+(L+1-i) := by simp [x,localPos,hfree,ha]
        omega
      have hbefore : shape s a L = .one := by
        have hw : L+1≠s := by omega
        simp [shape,hw,ha]
      rw [hbefore,hlocal]
      simp [Ends.pair4,borderCapacity4]
    · apply pair4_le_four
      have hw : L+1≠s := by omega
      simp [shape,hw,hfree]
      split_ifs <;> decide

def directedPairs (L : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 L ×ˢ Icc 1 L).filter (fun ij => ij.1+2 ≤ ij.2 ∨ ij.2+2 ≤ ij.1)

theorem mem_directedPairs {L i j : ℕ} :
    (i,j) ∈ directedPairs L ↔ i ∈ Icc 1 L ∧ j ∈ Icc 1 L ∧ (i+2 ≤ j ∨ j+2 ≤ i) := by
  simp only [directedPairs,mem_filter,mem_product,and_assoc]

theorem directedPairs_sum (L : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ ij ∈ directedPairs L, f ij.1 ij.2) =
      ∑ ij ∈ comparisonPairs L, (f ij.1 ij.2 + f ij.2 ij.1) := by
  have h : directedPairs L = comparisonPairs L ∪ (comparisonPairs L).image Prod.swap := by
    ext ⟨i,j⟩
    simp only [mem_directedPairs,mem_Icc,mem_union,mem_comparisonPairs,mem_image]
    constructor
    · rintro ⟨hi,hj,h | h⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨(j,i), (mem_comparisonPairs L j i).mpr (by omega),rfl⟩
    · rintro (h | ⟨⟨a,b⟩,h,he⟩)
      · omega
      · change (b,a)=(i,j) at he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        have := (mem_comparisonPairs L a b).mp h
        omega
  have hd : Disjoint (comparisonPairs L) ((comparisonPairs L).image Prod.swap) := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ hi hj
    obtain ⟨⟨a,b⟩,hab,he⟩ := mem_image.mp hj
    change (b,a)=(i,j) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have h₁ := (mem_comparisonPairs L a b).mp hab
    have h₂ := (mem_comparisonPairs L b a).mp hi
    omega
  rw [h,sum_union hd,sum_image Prod.swap_injective.injOn,sum_add_distrib]
  rfl

abbrev ChargeEntry := Σ _ : Record, Σ _ : ℕ×ℕ, ℕ×ℕ

def chargeSources (s : ℕ) : Finset ChargeEntry :=
  (records s).sigma fun S => (gaps s S).sigma (fun g => directedPairs g.2)

def chargeTargets (s : ℕ) : Finset ChargeEntry :=
  (records s).sigma fun T =>
    (gaps s T).sigma (fun g => Icc (g.1+1) (g.1+g.2) ×ˢ gapBorders s g.1 g.2)

def chargeMap (s : ℕ) (q : ChargeEntry) : ChargeEntry :=
  let a := q.2.1.1
  let L := q.2.1.2
  let x := localPos s a L q.2.2.1
  let y := localPos s a L q.2.2.2
  ⟨insert x q.1,gapAfter a L x y,(y,x)⟩

theorem chargeMap_mem {q : ChargeEntry} (hq : q ∈ chargeSources s) :
    chargeMap s q ∈ chargeTargets s := by
  rcases q with ⟨S,⟨a,L⟩,i,j⟩
  obtain ⟨hS,hq'⟩ := mem_sigma.mp hq
  obtain ⟨hg,hij⟩ := mem_sigma.mp hq'
  obtain ⟨hi,hj,hsep⟩ := mem_directedPairs.mp hij
  have g := mem_gaps.mp hg
  have hx := localPos_mem_interval (s := s) (a := a) hi
  have hy := localPos_mem_interval (s := s) (a := a) hj
  have hxy := localPos_gap_distance (s := s) (a := a) hi hj hsep
  obtain ⟨hT,hy',hx'⟩ := gap_after_data g hx hy hxy
  exact mem_sigma.mpr ⟨move_record hS (gap_move hS g hx),
    mem_sigma.mpr ⟨mem_gaps.mpr hT,mem_product.mpr ⟨hy',hx'⟩⟩⟩

theorem chargeMap_injOn : Set.InjOn (chargeMap s) ↑(chargeSources s) := by
  rintro ⟨S,⟨a,L⟩,i,j⟩ h₁ ⟨T,⟨b,K⟩,k,l⟩ h₂ he
  let x := localPos s a L i
  let y := localPos s a L j
  let x' := localPos s b K k
  let y' := localPos s b K l
  obtain ⟨hS,h₁'⟩ := mem_sigma.mp (mem_coe.mp h₁)
  obtain ⟨hT,h₂'⟩ := mem_sigma.mp (mem_coe.mp h₂)
  obtain ⟨hg,hij⟩ := mem_sigma.mp h₁'
  obtain ⟨hh,hkl⟩ := mem_sigma.mp h₂'
  obtain ⟨hi,hj,_⟩ := mem_directedPairs.mp hij
  obtain ⟨hk,hl,_⟩ := mem_directedPairs.mp hkl
  change i ∈ Icc 1 L at hi
  change j ∈ Icc 1 L at hj
  change k ∈ Icc 1 K at hk
  change l ∈ Icc 1 K at hl
  have hx : x ∈ Icc (a+1) (a+L) := localPos_mem_interval hi
  have hx' : x' ∈ Icc (b+1) (b+K) := localPos_mem_interval hk
  have hx₀ : x = x' := congrArg (fun q : ChargeEntry => q.2.2.2) he
  have hy₀ : y = y' := congrArg (fun q : ChargeEntry => q.2.2.1) he
  have hST : insert x S = insert x' T := congrArg Sigma.fst he
  have hSn : x ∉ S := (mem_filter.mp (gap_move hS (mem_gaps.mp hg) hx)).2.1
  have hTn : x' ∉ T := (mem_filter.mp (gap_move hT (mem_gaps.mp hh) hx')).2.1
  have hST' : S=T := by
    have h := congrArg (fun A : Record => A.erase x) hST
    rwa [← hx₀,erase_insert hSn,erase_insert (hx₀.symm ▸ hTn)] at h
  subst T
  rw [← hx₀] at hx'
  obtain ⟨rfl,rfl⟩ := gap_unique_of_move (mem_gaps.mp hg) (mem_gaps.mp hh) hx hx'
  have hi' := mem_Icc.mp hi
  have hj' := mem_Icc.mp hj
  have hk' := mem_Icc.mp hk
  have hl' := mem_Icc.mp hl
  have hik : i=k := localPos_inj (by omega) (by omega) hx₀
  have hjl : j=l := localPos_inj (by omega) (by omega) hy₀
  subst k l
  rfl

def chargeSourceCost (s : ℕ) (h : Record → ℤ) (q : ChargeEntry) : ℤ :=
  let a := q.2.1.1
  let L := q.2.1.2
  let x := localPos s a L q.2.2.1
  let y := localPos s a L q.2.2.2
  let T := insert x q.1
  (shape s a L).pair4 q.2.2.1 q.2.2.2 * u s T * |edgeDifference h T y|

def chargeTargetCost (s : ℕ) (h : Record → ℤ) (q : ChargeEntry) : ℤ :=
  borderCapacity4 (shape s q.2.1.1 q.2.1.2) * u s q.1 * |edgeDifference h q.1 q.2.2.1|

theorem chargeCost_le {q : ChargeEntry} (hq : q ∈ chargeSources s) (h : Record → ℤ) :
    chargeSourceCost s h q ≤ chargeTargetCost s h (chargeMap s q) := by
  rcases q with ⟨S,⟨a,L⟩,i,j⟩
  obtain ⟨hS,hq'⟩ := mem_sigma.mp hq
  obtain ⟨hg,hij⟩ := mem_sigma.mp hq'
  obtain ⟨hi,hj,hsep⟩ := mem_directedPairs.mp hij
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (gap_after_capacity hS (mem_gaps.mp hg) hi hj hsep)
      (Int.natCast_nonneg _)) (abs_nonneg _)

theorem chargeSum_le (s : ℕ) (h : Record → ℤ) :
    (∑ q ∈ chargeSources s, chargeSourceCost s h q) ≤ 
      ∑ q ∈ chargeTargets s, chargeTargetCost s h q := by
  apply (sum_le_sum (fun _ hq => chargeCost_le hq h)).trans
  rw [← sum_image chargeMap_injOn]
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    exact chargeMap_mem ha
  · intro q _ _
    have h : 0 ≤ borderCapacity4 (shape s q.2.1.1 q.2.1.2) := by
      cases shape s q.2.1.1 q.2.1.2 <;> decide
    exact mul_nonneg (mul_nonneg h (Int.natCast_nonneg _)) (abs_nonneg _)

theorem pair4_symm (e : Ends) (i j : ℕ) : e.pair4 i j=e.pair4 j i := by
  cases e <;> simp [Ends.pair4,or_comm]

theorem V_localPos {S : Record} {a L i : ℕ} (hS : S ∈ records s)
    (g : IsGap s S a L) (hi : i ∈ Icc 1 L) :
    V s S (localPos s a L i) = u s (insert (localPos s a L i) S) :=
  ite_eq_left (gap_move hS g (localPos_mem_interval hi))

theorem comparison_cost_le {S : Record} (hS : S ∈ records s) {a L : ℕ}
    (g : IsGap s S a L) (h : Record → ℤ) :
    pairSum L (shape s a L).pair4 (V s S ∘ localPos s a L)
        (fun i => |edgeDifference h S (localPos s a L i)|) ≤ 
      ∑ ij ∈ directedPairs L, chargeSourceCost s h ⟨S,(a,L),ij⟩ := by
  let e := shape s a L
  let j := localPos s a L
  let z := fun i => |edgeDifference h S (j i)|
  rw [directedPairs_sum L (fun i k => chargeSourceCost s h ⟨S,(a,L),(i,k)⟩)]
  change (∑ i ∈ Icc 1 L, ∑ k ∈ Icc (i+2) L,
    e.pair4 i k*min (V s S (j i)) (V s S (j k))*|z i-z k|) ≤ _
  rw [← comparisonPairs_sum L (fun i k => e.pair4 i k*min (V s S (j i)) (V s S (j k))*|z i-z k|)]
  apply sum_le_sum
  rintro ⟨i,k⟩ hik
  obtain ⟨hi,hik,hk⟩ := (mem_comparisonPairs L i k).mp hik
  have hi' : i ∈ Icc 1 L := mem_Icc.mpr (by omega)
  have hk' : k ∈ Icc 1 L := mem_Icc.mpr (by omega)
  let A := insert (j i) S
  let B := insert (j k) S
  let C := insert (j k) A
  have hc : insert (j i) B = C := by dsimp [B,C,A]; rw [insert_comm]
  have hz : |z i-z k| ≤ |h A-h C| + |h B-h C| := by
    have he : edgeDifference h S (j i)-edgeDifference h S (j k) = h B-h A := by
      dsimp [edgeDifference,A,B]; ring
    have hr := abs_abs_sub_abs_le_abs_sub (edgeDifference h S (j i)) (edgeDifference h S (j k))
    rw [he,abs_sub_comm (h B) (h A)] at hr
    exact hr.trans ((show |h A-h B| = |(h A-h C)-(h B-h C)| by congr 1; ring).le.trans (abs_sub _ _))
  change e.pair4 i k*min (V s S (j i)) (V s S (j k))*|z i-z k| ≤ _
  rw [V_localPos hS g hi',V_localPos hS g hk']
  change e.pair4 i k*min (u s A) (u s B)*|z i-z k| ≤ 
    e.pair4 i k*u s A*|h A-h C| + e.pair4 k i*u s B*|h B-h (insert (j i) B)|
  rw [hc,pair4_symm e k i]
  refine (mul_le_mul_of_nonneg_left hz (mul_nonneg (pair4_nonneg e i k)
    (le_min (Int.natCast_nonneg _) (Int.natCast_nonneg _)))).trans ?_
  rw [mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (pair4_nonneg e i k))
      (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (pair4_nonneg e i k))
      (abs_nonneg _))

theorem sum_localPos {a L : ℕ} (f : ℕ → ℤ) :
    (∑ i ∈ Icc 1 L, f (localPos s a L i)) = ∑ k ∈ Icc (a+1) (a+L), f k := by
  apply sum_bij (fun i _ => localPos s a L i)
  · exact fun i hi => localPos_mem_interval hi
  · intro i hi j hj he
    exact localPos_inj (by have := mem_Icc.mp hi; omega) (by have := mem_Icc.mp hj; omega) he
  · intro k hk
    obtain ⟨i,hi,he⟩ := localPos_surj (s := s) hk
    exact ⟨i,hi,he⟩
  · exact fun _ _ => rfl

theorem gap_comparison_total (s : ℕ) (h : Record → ℤ) :
    (∑ S ∈ records s, ∑ g ∈ gaps s S,
      pairSum g.2 (shape s g.1 g.2).pair4 (V s S ∘ localPos s g.1 g.2)
        (fun i => |edgeDifference h S (localPos s g.1 g.2 i)|)) ≤ 
      ∑ S ∈ records s, ∑ g ∈ gaps s S, (shape s g.1 g.2).tau4 * u s S *
        (∑ i ∈ Icc 1 g.2, |edgeDifference h S (localPos s g.1 g.2 i)|) := by
  calc
    _ ≤ ∑ q ∈ chargeSources s, chargeSourceCost s h q := by
      rw [chargeSources,Finset.sum_sigma]
      apply sum_le_sum
      intro S hS
      rw [Finset.sum_sigma]
      apply sum_le_sum
      rintro ⟨a,L⟩ hg
      exact comparison_cost_le hS (mem_gaps.mp hg) h
    _ ≤ ∑ q ∈ chargeTargets s, chargeTargetCost s h q := chargeSum_le s h
    _ ≤ _ := by
      rw [chargeTargets,Finset.sum_sigma]
      apply sum_le_sum
      intro S hS
      rw [Finset.sum_sigma]
      apply sum_le_sum
      rintro ⟨a,L⟩ hg
      simp only [sum_product, chargeTargetCost]
      rw [sum_localPos (s := s) (a := a) (L := L) (fun k => |edgeDifference h S k|),Finset.mul_sum]
      apply sum_le_sum
      intro k hk
      have hn : 0 ≤ u s S * |edgeDifference h S k| :=
        mul_nonneg (Int.natCast_nonneg _) (abs_nonneg _)
      have hc := mul_le_mul_of_nonneg_right
        (gap_borders_capacity (s := s) (mem_gaps.mp hg).2.1) hn
      simp only [Finset.sum_mul,mul_assoc] at hc ⊢
      exact hc

theorem gap_signed_bound {S : Record} {a L : ℕ}
    (hS : S ∈ records s) (g : IsGap s S a L) (hl : LocalBound s)
    (h : Record → ℤ) (hb : ∀ T, h T=0 ∨ h T=1) :
    4*(∑ i ∈ Icc 1 L, X s S (localPos s a L i)*edgeDifference h S (localPos s a L i)) +
      (shape s a L).tau4 * u s S * (∑ i ∈ Icc 1 L, |edgeDifference h S (localPos s a L i)|) ≤ 
      32*h S*u s S*(∑ i ∈ Icc 1 L, |edgeDifference h S (localPos s a L i)|) +
      pairSum L (shape s a L).pair4 (V s S ∘ localPos s a L)
        (fun i => |edgeDifference h S (localPos s a L i)|) := by
  let j := localPos s a L
  let z := fun i => |edgeDifference h S (j i)|
  let e := shape s a L
  let A := 4*(∑ i ∈ Icc 1 L, (X s S (j i)-4*u s S)*z i)
  let E := ∑ i ∈ Icc 1 L, z i
  let ε := 2*h S-1
  have hz : BinaryOn L z := by
    intro i _
    rcases hb S with hs | hs <;> rcases hb (insert (j i) S) with ha | ha <;>
      simp [z,edgeDifference,hs,ha]
  have hA : |A| ≤ (16-e.tau4)*u s S*E + pairSum L e.pair4 (V s S ∘ j) z := hl S hS a L g z hz
  have hd (i : ℕ) : edgeDifference h S (j i)=ε*z i := by
    rcases hb S with hs | hs <;> rcases hb (insert (j i) S) with ha | ha <;>
      simp [z,ε,edgeDifference,hs,ha]
  have hsum : 4*(∑ i ∈ Icc 1 L, X s S (j i)*edgeDifference h S (j i)) =
      ε*A+16*ε*u s S*E := by
    dsimp only [A,E]
    simp only [Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [hd i]
    ring
  have he : ε*A ≤ |A| := by
    rcases hb S with hs | hs <;> simp [ε,hs,le_abs_self,neg_le_abs]
  rw [hsum]
  change ε*A+16*ε*u s S*E+e.tau4*u s S*E ≤ 32*h S*u s S*E+_
  dsimp only [ε] at *
  linarith only [he,hA]

theorem charge_borders (hs : 13 ≤ s) (hl : LocalBound s)
    (M : Finset Record) (hM : M ⊆ records s) :
    (∑ S ∈ M, excess s S) ≤ 8 * ∑ S ∈ M, ∑ _i ∈ exits s M S, u s S := by
  let h : Record → ℤ := fun S => if S ∈ M then 1 else 0
  have hb (S : Record) : h S=0 ∨ h S=1 := by
    by_cases he : S ∈ M <;> simp [h,he]
  have hweight (S : Record) :
      h S*(∑ i ∈ moves s S, |edgeDifference h S i|) =
        if S ∈ M then ((exits s M S).card : ℤ) else 0 := by
    by_cases hs : S ∈ M
    · rw [show h S=1 by simp [h,hs],one_mul,ite_eq_left hs]
      rw [exits,← Finset.sum_boole (fun i => insert i S ∉ M) (moves s S)]
      apply sum_congr rfl
      intro i hi
      by_cases he : insert i S ∈ M <;> simp [edgeDifference,h,hs,he]
    · simp [h,hs]
  let A := ∑ S ∈ records s, ∑ g ∈ gaps s S, ∑ i ∈ Icc 1 g.2,
    X s S (localPos s g.1 g.2 i) * edgeDifference h S (localPos s g.1 g.2 i)
  let B := ∑ S ∈ records s, ∑ g ∈ gaps s S, (shape s g.1 g.2).tau4*u s S*
    (∑ i ∈ Icc 1 g.2, |edgeDifference h S (localPos s g.1 g.2 i)|)
  let P := ∑ S ∈ records s, ∑ g ∈ gaps s S, pairSum g.2 (shape s g.1 g.2).pair4
    (V s S ∘ localPos s g.1 g.2) (fun i => |edgeDifference h S (localPos s g.1 g.2 i)|)
  let D := ∑ S ∈ records s, ∑ g ∈ gaps s S, 32*h S*u s S*
    (∑ i ∈ Icc 1 g.2, |edgeDifference h S (localPos s g.1 g.2 i)|)
  have hbudget : 4*A+B ≤ D+P := by
    dsimp only [A,B,D,P]
    simp only [Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro S hS
    apply sum_le_sum
    intro g hg
    simpa only [Finset.mul_sum,← sum_add_distrib] using gap_signed_bound hS (mem_gaps.mp hg) hl h hb
  have hp : P ≤ B := gap_comparison_total s h
  have hA : A = ∑ S ∈ M, excess s S := by
    dsimp only [A]
    have hcan := cancellation (s := s) (by omega) h
    change (∑ S ∈ records s, excess s S*h S) =
      ∑ S ∈ records s, ∑ i ∈ moves s S, X s S i*edgeDifference h S i at hcan
    have he :
        (∑ S ∈ records s, ∑ g ∈ gaps s S, ∑ i ∈ Icc 1 g.2,
          X s S (localPos s g.1 g.2 i)*edgeDifference h S (localPos s g.1 g.2 i)) =
          ∑ S ∈ records s, ∑ i ∈ moves s S, X s S i*edgeDifference h S i :=
      sum_congr rfl fun S hS => sum_by_gap hS (fun i => X s S i*edgeDifference h S i)
    rw [he,← hcan]
    simp only [h,mul_ite,mul_one,mul_zero,← sum_filter]
    congr 1
    ext S
    exact ⟨fun hs => (mem_filter.mp hs).2,fun hs => mem_filter.mpr ⟨hM hs,hs⟩⟩
  have hD : D=32*(∑ S ∈ M, ∑ _i ∈ exits s M S, u s S) := by
    dsimp only [D]
    rw [Finset.mul_sum]
    have he :
        (∑ S ∈ records s, ∑ g ∈ gaps s S, 32*h S*u s S*
          ∑ i ∈ Icc 1 g.2, |edgeDifference h S (localPos s g.1 g.2 i)|) =
          ∑ S ∈ records s, if S ∈ M then 32*(∑ _i ∈ exits s M S, u s S) else 0 := by
      apply sum_congr rfl
      intro S hS
      rw [← Finset.mul_sum,sum_by_gap hS (fun i => |edgeDifference h S i|)]
      have hw := hweight S
      by_cases hs : S ∈ M
      · rw [ite_eq_left hs] at hw ⊢
        simp only [sum_const,nsmul_eq_mul]
        nlinarith only [congrArg (fun a : ℤ => 32*u s S*a) hw]
      · simp [h,hs]
    rw [he,← sum_filter]
    congr 1
    ext S
    exact ⟨fun hs => (mem_filter.mp hs).2,fun hs => mem_filter.mpr ⟨hM hs,hs⟩⟩
  rw [hA,hD] at hbudget
  omega

theorem path_long_of_profiles (hs : 13 ≤ s) (hgap : GapProfiles s)
    (hexpansion : ∀ S ∈ records s, ExpansionProfile s S) : PathBound s := by
  intro M hM
  have h := charge_borders hs (local_bound_of_profiles hs hgap gap_bound) M hM
  have hw : 3 * (∑ S ∈ M, ∑ _i ∈ exits s M S, u s S) ≤ 
      ∑ S ∈ M, ∑ _i ∈ exits s M S, w s S := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S hS
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => expansion_factor_of_profile hs (hexpansion S (hM hS))
  rw [ite_eq_right (by omega : ¬ s ≤ 12)]
  omega

theorem path_long (hs : 13 ≤ s) : PathBound s :=
  path_long_of_profiles hs (fun _ hS _ _ g => gap_profile (by omega) hS g)
    (fun _ hS => expansion_profile hs hS)

def Transfers (s : ℕ) (x : Record → ℕ → ℤ) : Prop :=
  (∀ S ∈ records s, ∀ i ∈ moves s S, 0 ≤ x S i ∧ x S i ≤ 2*w s S) ∧
  ∀ S ∈ records s, (∑ i ∈ moves s S, x S i) - (∑ i ∈ S, x (S.erase i) i) = excess s S

def recordKey (S : Record) : ℕ := ∑ i ∈ S, 2^(i-1)

def candidateU (s : ℕ) (S : Record) : ℤ :=
  ((shortData s).lookup (recordKey S)).1
def candidateW (s : ℕ) (S : Record) : ℤ :=
  ((shortData s).lookup (recordKey S)).2.1
def candidateX (s : ℕ) (S : Record) (i : ℕ) : ℤ :=
  (((shortData s).lookup (recordKey S)).2.2)[i-1]?.getD 0

def fastCatalan : ℕ → ℕ
  | 0 => 1
  | k+1 => ((4*k+2)*fastCatalan k)/(k+2)

theorem fastCatalan_eq (k : ℕ) : fastCatalan k = catalan k := by
  induction k with
  | zero => exact catalan_zero.symm
  | succ k ih =>
    rw [fastCatalan, ih, ← catalan_recurrence]
    simp

def ValidShortData (s : ℕ) : Prop :=
  ∀ S ∈ records s,
    (∑ T ∈ (records s).filter (S ⊆ ·), candidateU s T) = (fastCatalan (s-1-S.card) : ℤ) ∧
    (∑ T ∈ (records s).filter (S ⊆ ·), candidateW s T) = (fastCatalan (s-S.card) : ℤ) ∧
    (∀ i ∈ moves s S, 0 ≤ candidateX s S i ∧ candidateX s S i ≤ 2*candidateW s S) ∧
    (∑ i ∈ moves s S, candidateX s S i) - (∑ i ∈ S, candidateX s (S.erase i) i) =
      total s * candidateU s S - mass s S * candidateW s S

instance (s : ℕ) : Decidable (ValidShortData s) := decidableDforallFinset

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem validShortData (hs : 3 ≤ s) (ht : s ≤ 12) : ValidShortData s := by
  have h : s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem short_certificates (hs : 3 ≤ s) (ht : s ≤ 12) :
    ∃ x : Record → ℕ → ℤ, Transfers s x := by
  have h := validShortData hs ht
  have hu : ∀ S ∈ records s, candidateU s S = u s S :=
    exact_of_upper fun D hD => by
      rw [(h D hD).1, fastCatalan_eq, (prescribed hs hD).1]
  have hw : ∀ S ∈ records s, candidateW s S = w s S :=
    exact_of_upper fun D hD => by
      rw [(h D hD).2.1, fastCatalan_eq, (prescribed hs hD).2]
  refine ⟨candidateX s, fun S hS i hi => ?_, fun S hS => ?_⟩
  · simpa only [hw S hS] using (h S hS).2.2.1 i hi
  · simpa only [hu S hS, hw S hS, excess] using (h S hS).2.2.2

def label (M : Finset Record) (S : Record) : ℤ := if S ∈ M then 1 else 0

theorem sum_label {M C : Finset Record} (hM : M ⊆ C) (f : Record → ℤ) :
    (∑ S ∈ C, f S * label M S) = ∑ S ∈ M, f S := by
  simp only [label, mul_ite, mul_one, mul_zero, ← sum_filter]
  congr 1
  ext S
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hM h, h⟩⟩

theorem transfer_boundary {s : ℕ} {M : Finset Record} (hM : M ⊆ records s)
    (x : Record → ℕ → ℤ) :
    (∑ S ∈ M, ((∑ i ∈ moves s S, x S i) - (∑ i ∈ S, x (S.erase i) i))) =
      ∑ S ∈ records s, ∑ i ∈ moves s S, x S i * (label M S - label M (insert i S)) := by
  rw [← sum_label hM]
  simp only [sub_mul, mul_sub, sum_sub_distrib, Finset.sum_mul]
  congr 1
  rw [sum_insert_as_erase]
  exact sum_congr rfl fun S _ => sum_congr rfl fun i hi => by rw [insert_erase hi]

theorem short_cut (_hs : 3 ≤ s) (ht : s ≤ 12)
    (hx : ∃ x : Record → ℕ → ℤ, Transfers s x) : PathBound s := by
  obtain ⟨x, hcap, hnet⟩ := hx
  intro M hM
  rw [ite_eq_left ht]
  have h := calc
    (∑ S ∈ M, excess s S) =
        ∑ S ∈ records s, ∑ i ∈ moves s S, x S i * (label M S - label M (insert i S)) := by
      rw [← transfer_boundary hM]
      exact sum_congr rfl fun S hS => (hnet S (hM hS)).symm
    _ ≤ ∑ S ∈ records s, ∑ i ∈ moves s S,
        (if S ∈ M then label M S - label M (insert i S) else 0) * (2*w s S) := by
      apply sum_le_sum
      intro S hS
      apply sum_le_sum
      intro i hi
      obtain ⟨h0, h1⟩ := hcap S hS i hi
      by_cases hS' : S ∈ M <;> by_cases hi' : insert i S ∈ M <;>
        simp [label, hS', hi'] <;> omega
    _ = 2 * ∑ S ∈ M, ∑ _i ∈ exits s M S, w s S := by
      rw [Finset.mul_sum]
      calc
        _ = ∑ S ∈ records s, (∑ _i ∈ exits s M S, 2*w s S) * label M S := by
          apply sum_congr rfl
          intro S hS
          by_cases hS' : S ∈ M
          · simp only [hS', ite_true, label, mul_one, exits, sum_filter]
            apply sum_congr rfl
            intro i _
            by_cases hi : insert i S ∈ M <;> simp [hi]
          · simp [hS', label]
        _ = _ := by simp only [sum_label hM, Finset.mul_sum]
  omega

theorem path_short (hs : 3 ≤ s) (ht : s ≤ 12) : PathBound s :=
  short_cut hs ht (short_certificates hs ht)

theorem path_bound_of_profiles (hs : 3 ≤ s) (hgap : 13 ≤ s → GapProfiles s)
    (hexpansion : 13 ≤ s → ∀ S ∈ records s, ExpansionProfile s S) : PathBound s := by
  by_cases ht : s ≤ 12
  · exact path_short hs ht
  have hl : 13 ≤ s := by omega
  exact path_long_of_profiles hl (hgap hl) (hexpansion hl)

theorem path_bound (hs : 3 ≤ s) : PathBound s := by
  by_cases ht : s ≤ 12
  · exact path_short hs ht
  exact path_long (by omega)

def span (f : Chord n) : ℕ := min (f.hi.val - f.lo.val) (n + f.lo.val - f.hi.val)

theorem span_eq_two (f : Chord n) : span f = 2 ↔ IsEar f := by
  have h1 := f.lo_add_pair_le
  have h2 := f.hi_add_succ_lt
  unfold span IsEar
  omega

theorem shift_span (k : ℕ) (f : Chord n) : span (shiftChord k f) = span f := by
  induction k with
  | zero => rw [shiftChord_base]
  | succ k ih =>
    rw [← shiftChord_add 1 k f, ← ih]
    have hlt := (shiftChord k f).hi.isLt
    have h1 := (shiftChord k f).lo_add_pair_le
    rcases shiftChord_succ_vals (shiftChord k f) with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · unfold span
      rw [hb,hc]
      omega
    · unfold span
      rw [hb,hc]
      omega

theorem rotate_span (k : ℕ) (f : Chord n) : span (rotateChord n k f) = span f :=
  shift_span k f

def Maximum (E : Finset (Chord n)) (F : Family n) : Prop :=
  MeetsOn E F ∧ ∀ G : Family n, MeetsOn E G → G.card ≤ F.card

theorem largest_exists (E : Finset (Chord n)) : ∃ F, Maximum E F := by
  let fs := univ.filter (fun F : Family n => MeetsOn E F)
  have h : fs.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro A ha
    exact (Finset.notMem_empty A ha).elim
  obtain ⟨F, hF, hmax⟩ := fs.exists_max_image Finset.card h
  exact ⟨F, (mem_filter.mp hF).2, fun G hG => hmax G (mem_filter.mpr ⟨mem_univ _, hG⟩)⟩

def start (f : Chord n) : Fin n :=
  if f.hi.val - f.lo.val ≤ n + f.lo.val - f.hi.val then f.lo else f.hi

def offset (f : Chord n) (v : Fin n) : ℕ := (v.val + n - (start f).val) % n
def shortInterior (f : Chord n) (v : Fin n) : Prop :=
  0 < offset f v ∧ offset f v < span f

def exterior (f : Chord n) (T : Triangulation n) : Finset (Chord n) :=
  T.val.filter fun d => d ≠ f ∧ ¬ shortInterior f d.lo ∧ ¬ shortInterior f d.hi

def recOf (f : Chord n) (T : Triangulation n) := tips (span f) (start f) T

def Shortest (E : Finset (Chord n)) (f : Chord n) : Prop :=
  f ∈ E ∧ ¬ IsEar f ∧ ∀ d ∈ E, ¬ IsEar d → span f ≤ span d

def arcRotation (f : Chord n) : ℕ := n-(start f).val

theorem arcRotation_vertex (f : Chord n) (v : Fin n) :
    (rotateVertex n (arcRotation f) v).val = offset f v := by
  rw [rotateVertex_apply, cyclicShift_val, arcRotation, offset,
    show v.val + (n-(start f).val) = v.val+n-(start f).val by
      have h := (start f).isLt
      omega]

theorem rotate_ordered_ends (k : ℕ) (d : Chord n) :
    ((rotateChord n k d).lo = rotateVertex n k d.lo ∧
      (rotateChord n k d).hi = rotateVertex n k d.hi) ∨
    ((rotateChord n k d).lo = rotateVertex n k d.hi ∧
      (rotateChord n k d).hi = rotateVertex n k d.lo) := by
  have hends : ({(rotateChord n k d).lo, (rotateChord n k d).hi} : Finset (Fin n)) =
      {rotateVertex n k d.lo, rotateVertex n k d.hi} := shiftChord_endpoints _ _
  have hlo : (rotateChord n k d).lo ∈ ({rotateVertex n k d.lo, rotateVertex n k d.hi} : Finset (Fin n)) :=
    hends ▸ mem_insert_self _ _
  have hhi : (rotateChord n k d).hi ∈ ({rotateVertex n k d.lo, rotateVertex n k d.hi} : Finset (Fin n)) :=
    hends ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert, mem_singleton] at hlo hhi
  rcases hlo with hlo | hlo <;> rcases hhi with hhi | hhi
  · exact (chord_lo_ne_hi _ (hlo.trans hhi.symm)).elim
  · exact Or.inl ⟨hlo, hhi⟩
  · exact Or.inr ⟨hlo, hhi⟩
  · exact (chord_lo_ne_hi _ (hlo.trans hhi.symm)).elim

theorem arcRotation_ends (f d : Chord n) :
    ((rotateChord n (arcRotation f) d).lo.val = offset f d.lo ∧
      (rotateChord n (arcRotation f) d).hi.val = offset f d.hi) ∨
    ((rotateChord n (arcRotation f) d).lo.val = offset f d.hi ∧
      (rotateChord n (arcRotation f) d).hi.val = offset f d.lo) := by
  rcases rotate_ordered_ends (arcRotation f) d with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · left
    rw [ha, hb, arcRotation_vertex, arcRotation_vertex]
    exact ⟨rfl, rfl⟩
  · right
    rw [ha, hb, arcRotation_vertex, arcRotation_vertex]
    exact ⟨rfl, rfl⟩

theorem offset_cut_ends (f : Chord n) :
    (offset f f.lo = 0 ∧ offset f f.hi = span f) ∨
    (offset f f.hi = 0 ∧ offset f f.lo = span f) := by
  have hlo := f.lo.isLt
  have hhi := f.hi.isLt
  have hlt := f.lo_add_pair_le
  by_cases he : f.hi.val - f.lo.val ≤ n + f.lo.val - f.hi.val
  · left
    simp only [offset, start, ite_eq_left he, span, min_eq_left he]
    rw [show f.lo.val + n - f.lo.val = n by omega, Nat.mod_self,
      show f.hi.val + n - f.lo.val = n + (f.hi.val - f.lo.val) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl,rfl⟩
  · right
    simp only [offset, start, ite_eq_right he, span, min_eq_right (show n + f.lo.val-f.hi.val ≤ 
      f.hi.val-f.lo.val by omega)]
    rw [show f.hi.val + n - f.hi.val = n by omega, Nat.mod_self,
      Nat.mod_eq_of_lt (by omega : f.lo.val+n-f.hi.val < n)]
    exact ⟨rfl, by omega⟩

theorem arcRotation_cut (f : Chord n) :
    (rotateChord n (arcRotation f) f).lo.val = 0 ∧
      (rotateChord n (arcRotation f) f).hi.val = span f := by
  have h := (rotateChord n (arcRotation f) f).lo_add_pair_le
  rcases arcRotation_ends f f with he | he <;> rcases offset_cut_ends f with hs | hs <;> omega

theorem cross_iff_opposite (f d : Chord n) :
    ChordsCross d f ↔
      (shortInterior f d.lo ∧ span f < offset f d.hi) ∨
      (shortInterior f d.hi ∧ span f < offset f d.lo) := by
  rw [← chordsCross_rotateChord_iff n (arcRotation f)]
  have ⟨ha,hb⟩ := arcRotation_cut f
  have h := (rotateChord n (arcRotation f) d).lo_add_pair_le
  unfold ChordsCross shortInterior
  rw [ha, hb]
  rcases arcRotation_ends f d with ⟨hc,hd⟩ | ⟨hc,hd⟩ <;> omega

theorem span_double_le (f : Chord n) : span f + span f ≤ n := by
  have h := f.lo_add_pair_le
  have hl := min_le_left (f.hi.val - f.lo.val) (n + f.lo.val - f.hi.val)
  have hr := min_le_right (f.hi.val - f.lo.val) (n + f.lo.val - f.hi.val)
  have hn := f.hi.isLt
  unfold span
  omega

theorem ends_on_short_side {f d : Chord n} (hnc : ¬ ChordsCross d f)
    (hint : shortInterior f d.lo ∨ shortInterior f d.hi) :
    offset f d.lo ≤ span f ∧ offset f d.hi ≤ span f := by
  rw [cross_iff_opposite] at hnc
  unfold shortInterior at *
  omega

theorem not_cross_by_side {f d c : Chord n}
    (hdlo : offset f d.lo ≤ span f) (hdhi : offset f d.hi ≤ span f)
    (hclo : ¬ shortInterior f c.lo) (hchi : ¬ shortInterior f c.hi) :
    ¬ ChordsCross c d := by
  rw [← chordsCross_rotateChord_iff n (arcRotation f)]
  unfold shortInterior at hclo hchi
  unfold ChordsCross
  rcases arcRotation_ends f d with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    rcases arcRotation_ends f c with ⟨hc,he⟩ | ⟨hc,he⟩ <;>
    rw [ha,hb,hc,he] <;> omega

theorem ear_mem_record {f : Chord n} (hn : 4 ≤ n) {T : Triangulation n} {i : ℕ}
    (hi : i ∈ positions (span f)) (hd : earChord n hn (cyclicShift i (start f)) ∈ T.val) :
    i ∈ recOf f T :=
  mem_filter.mpr ⟨hi,hn,hd⟩

theorem short_side_ear (hn : 4 ≤ n) {E : Finset (Chord n)} {f d : Chord n}
    (hf : Shortest E f) (hd : d ∈ E) (hnc : ¬ ChordsCross d f)
    (hint : shortInterior f d.lo ∨ shortInterior f d.hi) :
    ∃ i ∈ positions (span f), earChord n hn (cyclicShift i (start f)) = d := by
  let e := rotateChord n (arcRotation f) d
  have hb := ends_on_short_side hnc hint
  have hshort : e.hi.val ≤ span f ∧ e.hi.val - e.lo.val < span f := by
    unfold shortInterior at hint
    rcases arcRotation_ends f d with h | h <;> dsimp only [e] <;> omega
  have hsp := rotate_span (arcRotation f) d
  change span e = span d at hsp
  have hfge : 3 ≤ span f := by
    have ha := f.lo_add_pair_le
    have hb := f.hi_add_succ_lt
    have hnone := hf.2.1
    unfold IsEar at hnone
    unfold span
    omega
  have hdear : IsEar d := by
    by_contra h
    have hle := hf.2.2 d hd h
    rw [← hsp] at hle
    exact (not_lt_of_ge hle) ((min_le_left _ _).trans_lt hshort.2)
  have he : span e = 2 := hsp.trans ((span_eq_two d).mpr hdear)
  have hlen := span_double_le f
  have hlen' : e.hi.val = e.lo.val+2 := by
    unfold span at he
    omega
  refine ⟨e.lo.val+1, mem_positions.mpr ⟨by omega, by omega⟩, ?_⟩
  apply (rotateChord n (arcRotation f)).injective
  rw [rotateChord_earChord]
  change earChord n hn (rotateVertex n (arcRotation f) (cyclicShift (e.lo.val+1) (start f))) = e
  have ha := (start f).isLt
  have hn' := e.hi.isLt
  have hv : (rotateVertex n (arcRotation f) (cyclicShift (e.lo.val+1) (start f))).val =
      e.lo.val+1 := by
    simp only [rotateVertex_apply, cyclicShift_val, Nat.mod_add_mod, arcRotation]
    rw [show (start f).val+(e.lo.val+1)+(n-(start f).val) = n+(e.lo.val+1) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hlo, hhi⟩ := earChord_interior_vals hn
    (rotateVertex n (arcRotation f) (cyclicShift (e.lo.val+1) (start f))) (by omega) (by omega)
  exact Chord.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem exterior_chord_determined (hn : 3 ≤ n) {f : Chord n} {A B : Triangulation n}
    (hW : exterior f A ⊆ B.val) {d : Chord n} (hd : d ∈ B.val) (_hdn : d ≠ f)
    (hl : ¬ shortInterior f d.lo) (hr : ¬ shortInterior f d.hi) (hf : f ∈ A.val) :
    d ∈ A.val := by
  apply triangulation_maximal hn
  intro c hc hcross
  by_cases he : c = f
  · subst c
    rcases (cross_iff_opposite f d).mp hcross with h | h
    · exact hl h.1
    · exact hr h.1
  by_cases hi : shortInterior f c.lo ∨ shortInterior f c.hi
  · have hh := ends_on_short_side (A.property.2 c hc f hf) hi
    exact not_cross_by_side hh.1 hh.2 hl hr hcross
  · apply B.property.2 d hd _ _ hcross
    exact hW (mem_filter.mpr ⟨hc,he,fun h => hi (Or.inl h),fun h => hi (Or.inr h)⟩)

theorem exterior_eq_of_contains (hn : 3 ≤ n) {f : Chord n} {A B : Triangulation n}
    (hW : exterior f A ⊆ B.val) (hf : f ∈ A.val) :
    exterior f B = exterior f A := by
  apply Subset.antisymm
  · intro d hd
    obtain ⟨hd,hne,hl,hr⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨exterior_chord_determined hn hW hd hne hl hr hf,hne,hl,hr⟩
  · intro d hd
    exact mem_filter.mpr ⟨hW hd,(mem_filter.mp hd).2⟩

def embedChord {m n : ℕ} (e : Fin m ↪o Fin n) : Chord m ↪ Chord n where
  toFun d :=
    { lo := e d.lo
      hi := e d.hi
      lo_add_pair_le := by
        let a : Fin m := ⟨d.lo.val+1, by have := d.lo_add_pair_le; have := d.hi.isLt; omega⟩
        have h₁ : (e d.lo).val < (e a).val := e.strictMono (show d.lo.val < a.val by simp [a])
        have h₂ : (e a).val < (e d.hi).val :=
          e.strictMono (show a.val < d.hi.val by have := d.lo_add_pair_le; dsimp [a]; omega)
        omega
      hi_add_succ_lt := by
        have hh := (e d.hi).isLt
        by_cases hl : (e d.lo).val = 0
        swap
        · omega
        have h0 : d.lo.val = 0 := by
          by_contra h
          have hpos : 0 < d.lo.val := by omega
          have hlt : (e ⟨0,by have := d.lo.isLt; omega⟩).val < (e d.lo).val :=
            e.strictMono (show (⟨0,by have := d.lo.isLt; omega⟩ : Fin m) < d.lo from hpos)
          omega
        let b : Fin m := ⟨d.hi.val+1, by have := d.hi_add_succ_lt; omega⟩
        have hlt : (e d.hi).val < (e b).val := e.strictMono (show d.hi.val < b.val by simp [b])
        have hb := (e b).isLt
        omega }
  inj' := by
    intro a b h
    exact Chord.ext (e.injective (congrArg Chord.lo h)) (e.injective (congrArg Chord.hi h))

theorem embed_cross {m n : ℕ} (e : Fin m ↪o Fin n) (a b : Chord m) :
    ChordsCross (embedChord e a) (embedChord e b) ↔ ChordsCross a b := by
  change ((_ < _ ∧ _ < _ ∧ _ < _) ∨ (_ < _ ∧ _ < _ ∧ _ < _)) ↔ _
  unfold ChordsCross
  change ((e a.lo < e b.lo ∧ e b.lo < e a.hi ∧ e a.hi < e b.hi) ∨
    (e b.lo < e a.lo ∧ e a.lo < e b.hi ∧ e b.hi < e a.hi)) ↔ _
  simp only [OrderEmbedding.lt_iff_lt, Fin.lt_def]

def interiorChords {m n : ℕ} (P : Chord m ↪ Chord n) : Finset (Chord n) :=
  univ.map P

def restrictChords {m n : ℕ} (P : Chord m ↪ Chord n) (T : Finset (Chord n)) :
    Finset (Chord m) := univ.filter (fun c => P c ∈ T)

theorem restrictChords_map {m n : ℕ} (P : Chord m ↪ Chord n) (T : Finset (Chord n)) :
    (restrictChords P T).map P = T ∩ interiorChords P := by
  ext c
  simp only [interiorChords, restrictChords, mem_map, mem_filter, mem_univ, true_and, mem_inter]
  exact ⟨fun ⟨a,ha,he⟩ => ⟨he ▸ ha, a, he⟩,
    fun ⟨hc,a,he⟩ => ⟨a,he.symm ▸ hc,he⟩⟩

theorem triangulation_nonempty {m : ℕ} (hm : 2 ≤ m) : Nonempty (Triangulation m) := by
  apply Fintype.card_pos_iff.mp
  rw [card_triangulation_eq m hm, polyTriangCount]
  exact catalan_pos _

theorem filling_equiv {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (P : Chord m ↪ Chord n) (hcross : ∀ c d, ChordsCross (P c) (P d) ↔ ChordsCross c d)
    (A : Triangulation n) {W : Finset (Chord n)} (hW : W = A.val \ interiorChords P)
    (hcompatible : ∀ c ∉ interiorChords P,
      (∀ d ∈ W, ¬ ChordsCross c d) → ∀ d, ¬ ChordsCross c (P d)) :
    ∃ E : Triangulation m ≃ {T : Triangulation n // W ⊆ T.val},
      ∀ T, (E T).val.val = W ∪ T.val.map P := by
  have hsub : W ⊆ A.val := hW ▸ sdiff_subset
  have hdis (C : Finset (Chord m)) : Disjoint W (C.map P) := by
    apply disjoint_left.mpr
    intro d hd hc
    exact (mem_sdiff.mp (hW ▸ hd)).2 (map_subset_map.mpr (subset_univ C) hc)
  have hnc (T : Triangulation n) (c : Chord m) (hc : c ∈ restrictChords P T.val)
      (d : Chord m) (hd : d ∈ restrictChords P T.val) : ¬ ChordsCross c d :=
    fun h => T.property.2 _ (mem_filter.mp hc).2 _ (mem_filter.mp hd).2 ((hcross _ _).mpr h)
  have hjoin (T : Triangulation m) : ∀ c ∈ W ∪ T.val.map P, ∀ d ∈ W ∪ T.val.map P,
      ¬ ChordsCross c d := by
    have hsep (c : Chord n) (hc : c ∈ W) (d : Chord m) : ¬ ChordsCross c (P d) :=
      hcompatible c (mem_sdiff.mp (hW ▸ hc)).2 (fun a ha => A.property.2 c (hsub hc) a (hsub ha)) d
    intro c hc d hd
    rcases mem_union.mp hc with hc | hc <;> rcases mem_union.mp hd with hd | hd
    · exact A.property.2 c (hsub hc) d (hsub hd)
    · obtain ⟨d,hd,rfl⟩ := mem_map.mp hd
      exact hsep c hc d
    · obtain ⟨c,hc,rfl⟩ := mem_map.mp hc
      exact fun h => hsep d hd c (chordsCross_symm h)
    · obtain ⟨c',hc',rfl⟩ := mem_map.mp hc
      obtain ⟨d',hd',rfl⟩ := mem_map.mp hd
      exact fun h => T.property.2 c' hc' d' hd' ((hcross _ _).mp h)
  have hwcard : W.card = n-m := by
    have hAp : A.val = W ∪ (restrictChords P A.val).map P := by
      rw [hW, restrictChords_map]
      ext d
      simp only [mem_union, mem_sdiff, mem_inter]
      tauto
    have hAcard := A.property.1
    have ha := card_noncrossing_le m hm _ (hnc A)
    obtain ⟨T⟩ := triangulation_nonempty (by omega : 2 ≤ m)
    have hb := card_noncrossing_le n (by omega) _ (hjoin T)
    rw [hAp,card_union_of_disjoint (hdis _),card_map] at hAcard
    rw [card_union_of_disjoint (hdis _),card_map,T.property.1] at hb
    omega
  have hsplit (T : Triangulation n) (hTW : W ⊆ T.val) :
      T.val = W ∪ (restrictChords P T.val).map P := by
    rw [restrictChords_map]
    ext d
    simp only [mem_union, mem_inter]
    constructor
    · intro hd
      by_cases hI : d ∈ interiorChords P
      · exact Or.inr ⟨hd,hI⟩
      · left
        have hcomp (c : Chord n) (hc : c ∈ W) : ¬ ChordsCross d c :=
          T.property.2 d hd c (hTW hc)
        have hdA : d ∈ A.val := triangulation_maximal (by omega) A d (fun c hc => by
          by_cases hi : c ∈ interiorChords P
          · obtain ⟨a,_,rfl⟩ := mem_map.mp hi
            exact hcompatible d hI hcomp a
          · exact hcomp c (hW.symm ▸ mem_sdiff.mpr ⟨hc,hi⟩))
        exact hW.symm ▸ mem_sdiff.mpr ⟨hdA,hI⟩
    · rintro (hd | ⟨hd,_⟩)
      · exact hTW hd
      · exact hd
  let addFill : Triangulation m → {T : Triangulation n // W ⊆ T.val} := fun T =>
    ⟨⟨W ∪ T.val.map P, by
      rw [card_union_of_disjoint (hdis _),card_map, T.property.1, hwcard]; omega,
      hjoin T⟩, subset_union_left⟩
  let removeFill : {T : Triangulation n // W ⊆ T.val} → Triangulation m := fun T =>
    ⟨restrictChords P T.val.val, by
      have he := T.val.property.1
      rw [hsplit T.val T.property,card_union_of_disjoint (hdis _),card_map,hwcard] at he
      omega, hnc T.val⟩
  refine ⟨⟨addFill,removeFill,?_ ,?_⟩, fun _ => rfl⟩
  · intro T
    apply Triangulation.ext
    ext c
    change c ∈ restrictChords P (W ∪ T.val.map P) ↔ c ∈ T.val
    have hc : P c ∉ W := fun h => (mem_sdiff.mp (hW ▸ h)).2
      (mem_map.mpr ⟨c,mem_univ _,rfl⟩)
    simp only [restrictChords, mem_filter, mem_univ, true_and, mem_union, hc, false_or,
      mem_map, P.injective.eq_iff, exists_eq_right]
  · intro T
    apply Subtype.ext
    apply Triangulation.ext
    exact (hsplit T.val T.property).symm

def arcEmbedding {m n a : ℕ} (hm : m-1 ≤ a) (ha : a < n) : Fin m ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i => ⟨if i.val+1 = m then a else i.val, by
    have hi := i.isLt
    split_ifs <;> omega⟩) (by
      intro i j hij
      have hi := i.isLt
      have hj := j.isLt
      change i.val < j.val at hij
      change (if i.val+1 = m then a else i.val) < (if j.val+1 = m then a else j.val)
      split_ifs <;> omega)

theorem arcEmbedding_val {m n a : ℕ} (hm : m-1 ≤ a) (ha : a < n) (i : Fin m) :
    (arcEmbedding hm ha i).val = if i.val+1 = m then a else i.val := rfl

theorem mem_arcChords {m n a : ℕ} (hm : m-1 ≤ a) (ha : a < n) (d : Chord n) :
    d ∈ interiorChords (embedChord (arcEmbedding hm ha)) ↔
      d.hi.val+1 < m ∨ (d.hi.val = a ∧ 0 < d.lo.val ∧ d.lo.val+2 < m) := by
  constructor
  · intro hd
    obtain ⟨c,_,rfl⟩ := mem_map.mp hd
    change (arcEmbedding hm ha c.hi).val+1 < m ∨
      ((arcEmbedding hm ha c.hi).val = a ∧ 0 < (arcEmbedding hm ha c.lo).val ∧
        (arcEmbedding hm ha c.lo).val+2 < m)
    have hc := c.lo_add_pair_le
    have hc' := c.hi_add_succ_lt
    have hhi := c.hi.isLt
    rw [arcEmbedding_val,arcEmbedding_val]
    split_ifs <;> omega
  · intro hd
    have hlo := d.lo_add_pair_le
    rcases hd with h | ⟨hh,hl,h⟩
    · let c : Chord m := ⟨⟨d.lo.val,by omega⟩,⟨d.hi.val,by omega⟩,hlo,by dsimp; omega⟩
      apply mem_map.mpr
      refine ⟨c,mem_univ _,Chord.ext (Fin.ext ?_) (Fin.ext ?_)⟩
      · change (arcEmbedding hm ha c.lo).val = _
        simp [c,arcEmbedding_val,show d.lo.val+1 ≠ m by omega]
      · change (arcEmbedding hm ha c.hi).val = _
        simp [c,arcEmbedding_val,show d.hi.val+1 ≠ m by omega]
    · let c : Chord m := ⟨⟨d.lo.val,by omega⟩,⟨m-1,by omega⟩,by dsimp; omega,by dsimp; omega⟩
      apply mem_map.mpr
      refine ⟨c,mem_univ _,Chord.ext (Fin.ext ?_) (Fin.ext ?_)⟩
      · change (arcEmbedding hm ha c.lo).val = _
        simp [c,arcEmbedding_val,show d.lo.val+1 ≠ m by omega]
      · change (arcEmbedding hm ha c.hi).val = _
        simp [c,arcEmbedding_val,hh,show m-1+1 = m by omega]

def cutExterior {n : ℕ} (f : Chord n) (T : Triangulation n) : Finset (Chord n) :=
  T.val.filter fun d => d ≠ f ∧ (d.lo.val = 0 ∨ f.hi.val ≤ d.lo.val) ∧ f.hi.val ≤ d.hi.val

theorem cut_chord_eq {f d : Chord n} (h0 : f.lo.val = 0) :
    d = f ↔ d.lo.val = 0 ∧ d.hi = f.hi := by
  constructor
  · rintro rfl
    exact ⟨h0,rfl⟩
  · rintro ⟨hl,hh⟩
    exact Chord.ext (Fin.ext (hl.trans h0.symm)) hh

theorem cut_inside_complement {f : Chord n} (h0 : f.lo.val = 0)
    {T : Triangulation n} (hf : f ∈ T.val) :
    insert f (cutExterior f T) =
      T.val \ interiorChords (embedChord (arcEmbedding (m := f.hi.val+1)
        (by omega : (f.hi.val+1)-1 ≤ f.hi.val) f.hi.isLt)) := by
  ext d
  have hd0 := d.lo_add_pair_le
  rw [mem_sdiff,mem_arcChords]
  simp only [cutExterior,mem_insert,mem_filter]
  constructor
  · rintro (h | ⟨hT,hne,hl,hh⟩)
    · subst d
      exact ⟨hf,by omega⟩
    · exact ⟨hT,by omega⟩
  · rintro ⟨hd,hn⟩
    have hnc := T.property.2 d hd f hf
    unfold ChordsCross at hnc
    rw [h0] at hnc
    by_cases he : d = f
    · subst d
      exact Or.inl rfl
    · have he' : ¬ (d.lo.val = 0 ∧ d.hi.val = f.hi.val) :=
        fun h => he (Chord.ext (Fin.ext (h.1.trans h0.symm)) (Fin.ext h.2))
      exact Or.inr ⟨hd,he,by omega,by omega⟩

theorem inside_fill_equiv {f : Chord n} (h0 : f.lo.val = 0)
    {T : Triangulation n} (hf : f ∈ T.val) :
    ∃ E : Triangulation (f.hi.val+1) ≃ {U : Triangulation n // insert f (cutExterior f T) ⊆ U.val},
      ∀ U, (E U).val.val = insert f (cutExterior f T) ∪
        U.val.map (embedChord (arcEmbedding (by omega : (f.hi.val+1)-1 ≤ f.hi.val) f.hi.isLt)) := by
  have hgap := f.lo_add_pair_le
  have hn := f.hi.isLt
  apply filling_equiv (by omega) (by omega) _ (embed_cross _) T (cut_inside_complement h0 hf)
  intro c hc hnc d
  have hc1 := c.lo_add_pair_le
  have hncf := hnc f (mem_insert_self _ _)
  rw [mem_arcChords] at hc
  have hs : (c.lo.val = 0 ∨ f.hi.val ≤ c.lo.val) ∧ f.hi.val ≤ c.hi.val := by
    unfold ChordsCross at hncf
    rw [h0] at hncf
    omega
  have hd : embedChord (arcEmbedding (by omega : (f.hi.val+1)-1 ≤ f.hi.val) f.hi.isLt) d ∈
      interiorChords (embedChord (arcEmbedding (by omega : (f.hi.val+1)-1 ≤ f.hi.val) f.hi.isLt)) :=
    mem_map.mpr ⟨d,mem_univ _,rfl⟩
  rw [mem_arcChords] at hd
  unfold ChordsCross
  have hld := (embedChord (arcEmbedding (by omega : (f.hi.val+1)-1 ≤ f.hi.val) f.hi.isLt) d).lo_add_pair_le
  omega

theorem outside_apex {f : Chord n} (h0 : f.lo.val = 0) {T : Triangulation n}
    (hf : f ∈ T.val) :
    ∃ a : ℕ, f.hi.val < a ∧ a < n ∧
      (a+1 < n → ∃ c ∈ cutExterior f T, c.lo.val = 0 ∧ c.hi.val = a) ∧
      (f.hi.val+1 < a → ∃ c ∈ cutExterior f T, c.lo = f.hi ∧ c.hi.val = a) := by
  let candidates := insert (n-1) ((T.val.filter fun d => d.lo.val = 0 ∧ f.hi.val < d.hi.val).image
    (fun d => d.hi.val))
  let a := candidates.min' ⟨n-1,mem_insert_self _ _⟩
  have ha : a ∈ candidates := min'_mem _ _
  have hfar : f.hi.val < a ∧ a < n := by
    rcases mem_insert.mp ha with he | h
    · have hhi := f.hi_add_succ_lt
      omega
    · obtain ⟨d,hd,he⟩ := mem_image.mp h
      exact ⟨he ▸ (mem_filter.mp hd).2.2,he ▸ d.hi.isLt⟩
  have hzero (h : a+1 < n) : ∃ c ∈ cutExterior f T, c.lo.val = 0 ∧ c.hi.val = a := by
    rcases mem_insert.mp ha with he | he
    · omega
    · obtain ⟨c,hc,hce⟩ := mem_image.mp he
      obtain ⟨hc,hcl,hch⟩ := mem_filter.mp hc
      exact ⟨c,mem_filter.mpr ⟨hc,fun h => (ne_of_gt hch) (congrArg (fun d => d.hi.val) h),Or.inl hcl,hch.le⟩,hcl,hce⟩
  refine ⟨a,hfar.1,hfar.2,hzero,?_⟩
  intro h
  have hge : 2 ≤ f.hi.val := by have := f.lo_add_pair_le; omega
  let d : Chord n := ⟨f.hi,⟨a,hfar.2⟩,by dsimp; omega,by dsimp; omega⟩
  have hd : d ∈ T.val := by
    apply triangulation_maximal (by have := f.hi_add_succ_lt; omega)
    intro c hc hcross
    unfold ChordsCross at hcross
    dsimp [d] at hcross
    rcases hcross with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
    · obtain ⟨b,hb,hbl,hbh⟩ := hzero (by have := c.hi.isLt; omega)
      have hcb := T.property.2 c (hc) b (mem_filter.mp hb).1
      unfold ChordsCross at hcb
      exact hcb (Or.inr ⟨by omega,by omega,by omega⟩)
    · by_cases hl : c.lo.val = 0
      · have hc' : c.hi.val ∈ candidates := mem_insert_of_mem
          (mem_image_of_mem _ (mem_filter.mpr ⟨hc,hl,h2⟩))
        exact (not_lt_of_ge (min'_le _ _ hc')) h3
      · have hf' := T.property.2 f hf c hc
        unfold ChordsCross at hf'
        exact hf' (Or.inl ⟨by omega,h1,h2⟩)
  have hne : d ≠ f := fun he => by
    have h := congrArg (fun c : Chord n => c.hi.val) he
    dsimp [d] at h
    omega
  exact ⟨d,mem_filter.mpr ⟨hd,hne,Or.inr le_rfl,hfar.1.le⟩,rfl,rfl⟩

theorem exterior_apex_constraints {f : Chord n} {T : Triangulation n} {a : ℕ}
    (hz : a+1 < n → ∃ c ∈ cutExterior f T, c.lo.val = 0 ∧ c.hi.val = a)
    (hs : f.hi.val+1 < a → ∃ c ∈ cutExterior f T, c.lo = f.hi ∧ c.hi.val = a)
    {d : Chord n} (hd : ∀ c ∈ cutExterior f T, ¬ ChordsCross d c) :
    ¬ (0 < d.lo.val ∧ d.lo.val < a ∧ a < d.hi.val) ∧
    ¬ (d.lo.val < f.hi.val ∧ f.hi.val < d.hi.val ∧ d.hi.val < a) := by
  constructor
  · rintro ⟨hl,hm,hh⟩
    obtain ⟨c,hc,hcl,hch⟩ := hz (by have := d.hi.isLt; omega)
    exact hd c hc (Or.inr ⟨by omega,by omega,by omega⟩)
  · rintro ⟨hl,hm,hh⟩
    obtain ⟨c,hc,hcl,hch⟩ := hs (by omega)
    exact hd c hc (Or.inl ⟨by simpa only [hcl] using hl,by simpa only [hcl] using hm,by omega⟩)

theorem enlarged_fill_equiv {f : Chord n} (h0 : f.lo.val = 0) {T : Triangulation n}
    (hf : f ∈ T.val) {a : ℕ} (ha : f.hi.val < a) (han : a < n)
    (hz : a+1 < n → ∃ c ∈ cutExterior f T, c.lo.val = 0 ∧ c.hi.val = a)
    (hs : f.hi.val+1 < a → ∃ c ∈ cutExterior f T, c.lo = f.hi ∧ c.hi.val = a) :
    ∃ E : Triangulation (f.hi.val+2) ≃ {U : Triangulation n // cutExterior f T ⊆ U.val},
      ∀ U, (E U).val.val = cutExterior f T ∪
        U.val.map (embedChord (arcEmbedding (by omega : (f.hi.val+2)-1 ≤ a) han)) := by
  have hgap := f.lo_add_pair_le
  apply filling_equiv (by omega) (by omega) _ (embed_cross _) T
  · ext d
    rw [mem_sdiff,mem_arcChords]
    simp only [cutExterior,mem_filter,ne_eq]
    have he : d = f ↔ d.lo.val = 0 ∧ d.hi.val = f.hi.val :=
      (cut_chord_eq h0).trans (by simp [Fin.ext_iff])
    rw [he]
    have hdl := d.lo_add_pair_le
    constructor
    · rintro ⟨hd,hne,hl,hh⟩
      exact ⟨hd,by omega⟩
    · rintro ⟨ht,hn⟩
      have hncf := T.property.2 d ht f hf
      unfold ChordsCross at hncf
      rw [h0] at hncf
      exact ⟨ht,by omega,by omega,by omega⟩
  · intro c hc hnc d
    rw [mem_arcChords] at hc
    obtain ⟨h1,h2⟩ := exterior_apex_constraints hz hs hnc
    have hdc : embedChord (arcEmbedding (by omega : (f.hi.val+2)-1 ≤ a) han) d ∈
        interiorChords (embedChord (arcEmbedding (by omega : (f.hi.val+2)-1 ≤ a) han)) :=
      mem_map.mpr ⟨d,mem_univ _,rfl⟩
    rw [mem_arcChords] at hdc
    have hdl := (embedChord (arcEmbedding (by omega : (f.hi.val+2)-1 ≤ a) han) d).lo_add_pair_le
    have hcl := c.lo_add_pair_le
    unfold ChordsCross
    omega

def origin {n : ℕ} (hn : 0 < n) : Fin n := ⟨0,hn⟩

theorem tips_rotation {n : ℕ} (hn : 4 ≤ n) (f : Chord n) (T : Triangulation n) :
    tips (span f) (origin (by omega)) (rotateTriangulation n (arcRotation f) T) = recOf f T := by
  ext i
  have hR : rotateVertex n (arcRotation f) (cyclicShift i (start f)) =
      cyclicShift i (origin (by omega)) := by
    apply Fin.ext
    simp only [rotateVertex_apply,cyclicShift_val,origin,Nat.mod_add_mod,arcRotation]
    have h := (start f).isLt
    rw [show (start f).val+i+(n-(start f).val) = n+i by omega,Nat.add_mod_left,Nat.zero_add]
  have hm : earChord n hn (cyclicShift i (origin (by omega))) ∈
      (rotateTriangulation n (arcRotation f) T).val ↔
      earChord n hn (cyclicShift i (start f)) ∈ T.val := by
    rw [← hR,← rotateChord_earChord]
    exact mem_rotateTriangulation_iff _ _ _ _
  simp only [recOf,tips,mem_filter]
  exact ⟨fun ⟨hi,_,he⟩ => ⟨hi,hn,hm.mp he⟩,fun ⟨hi,_,he⟩ => ⟨hi,hn,hm.mpr he⟩⟩

theorem cutExterior_rotation (f : Chord n) (T : Triangulation n) :
    (exterior f T).map (rotateChord n (arcRotation f)).toEmbedding =
      cutExterior (rotateChord n (arcRotation f) f) (rotateTriangulation n (arcRotation f) T) := by
  ext d'
  obtain ⟨d,rfl⟩ := (rotateChord n (arcRotation f)).surjective d'
  have hr := arcRotation_ends f d
  have hf := (arcRotation_cut f).2
  have hd := (rotateChord n (arcRotation f) d).lo_add_pair_le
  have hm : rotateChord n (arcRotation f) d ∈ (rotateTriangulation n (arcRotation f) T).val ↔
    d ∈ T.val := mem_rotateTriangulation_iff _ _ _ _
  have hmem : rotateChord n (arcRotation f) d ∈
      (exterior f T).map (rotateChord n (arcRotation f)).toEmbedding ↔ d ∈ exterior f T := by
    simp only [mem_map,Equiv.coe_toEmbedding,(rotateChord n (arcRotation f)).injective.eq_iff,
      exists_eq_right]
  rw [hmem]
  unfold exterior cutExterior
  simp only [mem_filter,hm,hf,ne_eq,(rotateChord n (arcRotation f)).injective.eq_iff]
  have hnon (v : Fin n) : ¬ shortInterior f v ↔ offset f v = 0 ∨ span f ≤ offset f v := by
    unfold shortInterior
    omega
  have hpos : 0 < (rotateChord n (arcRotation f) d).hi.val := by omega
  have nozero : (↑((rotateChord n (arcRotation f)) d).hi : ℕ) ≠ 0 := by omega
  have hiff : (((rotateChord n (arcRotation f)) d).hi.val = 0 ∨
        span f ≤ ((rotateChord n (arcRotation f)) d).hi.val) ↔
      span f ≤ ((rotateChord n (arcRotation f)) d).hi.val := or_iff_right nozero
  rw [hnon,hnon,← hiff]
  rcases hr with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [h₁,h₂]
  · rw [h₁,h₂]
    exact ⟨fun ⟨ht,hn,hl,hh⟩ => ⟨ht,hn,hh,hl⟩,
      fun ⟨ht,hn,hl,hh⟩ => ⟨ht,hn,hh,hl⟩⟩

theorem card_filter_transport {α β : Type*} [Fintype α] [Fintype β]
    (E : α ≃ β) (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (hE : ∀ a, P a ↔ Q (E a)) :
    (univ.filter P).card = (univ.filter Q).card := by
  apply card_bij (fun a _ => E a)
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _,(hE a).mp (mem_filter.mp ha).2⟩
  · intro a ha b hb he
    exact E.injective he
  · intro b hb
    refine ⟨E.symm b,mem_filter.mpr ⟨mem_univ _,(hE _).mpr ?_⟩,E.apply_symm_apply b⟩
    rw [Equiv.apply_symm_apply]
    exact (mem_filter.mp hb).2

theorem count_embedded_fillings {r n a : ℕ} (hm : 4 ≤ r+1) (hn : 4 ≤ n)
    (ha : r ≤ a) (han : a < n) (hs : s ≤ r) (hfix : s = r → a = r)
    (W : Finset (Chord n)) (S : Record)
    (E : Triangulation (r+1) ≃ {T : Triangulation n // W ⊆ T.val})
    (hE : ∀ U, (E U).val.val = W ∪ U.val.map
      (embedChord (arcEmbedding (by simpa using ha : (r+1)-1 ≤ a) han)))
    (hdis : Disjoint W (interiorChords (embedChord
      (arcEmbedding (by simpa using ha : (r+1)-1 ≤ a) han)))) :
    (univ.filter fun U : Triangulation n => W ⊆ U.val ∧ tips s (origin (by omega)) U = S).card =
      countAt s r S := by
  let e : Fin (r+1) ↪o Fin n := arcEmbedding (by simpa using ha : (r+1)-1 ≤ a) han
  have he : ∀ i ∈ positions s,
      embedChord e (earChord (r+1) hm (cyclicShift i 0)) =
        earChord n hn (cyclicShift i (origin (by omega))) := by
    intro i hi
    have hp := mem_positions.mp hi
    obtain ⟨hlo,hhi⟩ := offset_ear_vals hm hp.1 (by omega : i+1 < r+1)
    change (earChord (r+1) hm (cyclicShift i (0 : Fin (r+1)))).lo.val = i-1 at hlo
    change (earChord (r+1) hm (cyclicShift i (0 : Fin (r+1)))).hi.val = i+1 at hhi
    obtain ⟨hlo',hhi'⟩ := offset_ear_vals hn hp.1 (by omega : i+1 < n)
    have hfix' (j : Fin (r+1)) (hj : j.val ≤ s) : (e j).val = j.val := by
      simp only [e,arcEmbedding_val]
      split_ifs with h
      · have heq : s = r := by omega
        have := hfix heq
        omega
      · rfl
    apply Chord.ext <;> apply Fin.ext
    · change (e (earChord (r+1) hm (cyclicShift i 0)).lo).val = _
      rw [hfix' _ (hlo.symm ▸ (show i-1 ≤ s by omega))]
      exact hlo.trans hlo'.symm
    · change (e (earChord (r+1) hm (cyclicShift i 0)).hi).val = _
      rw [hfix' _ (hhi.symm ▸ (show i+1 ≤ s by omega))]
      exact hhi.trans hhi'.symm
  have ht (U : Triangulation (r+1)) : tips s (origin (by omega)) (E U).val = tips s 0 U := by
    ext i
    simp only [tips,mem_filter]
    constructor
    · rintro ⟨hi,_,hch⟩
      refine ⟨hi,hm,?_⟩
      rw [← he i hi, hE U] at hch
      rcases mem_union.mp hch with hw | hu
      · exact (disjoint_left.mp hdis hw (mem_map.mpr ⟨_,mem_univ _,rfl⟩)).elim
      · obtain ⟨c,hc,hce⟩ := mem_map.mp hu
        rwa [← (embedChord e).injective hce]
    · rintro ⟨hi,_,hch⟩
      refine ⟨hi,hn,?_⟩
      rw [← he i hi, hE U]
      exact mem_union_right _ (mem_map.mpr ⟨_,hch,rfl⟩)
  unfold countAt
  symm
  apply card_bij (fun U _ => (E U).val)
  · intro U hu
    exact mem_filter.mpr ⟨mem_univ _,(E U).property,(ht U).trans (mem_filter.mp hu).2⟩
  · intro U hu V hv heq
    exact E.injective (Subtype.ext heq)
  · intro T htT
    obtain ⟨hW,hS⟩ := (mem_filter.mp htT).2
    let U := E.symm ⟨T,hW⟩
    have hU : (E U).val = T := congrArg Subtype.val (E.apply_symm_apply _)
    exact ⟨U,mem_filter.mpr ⟨mem_univ _,(ht U).symm.trans (hU ▸ hS)⟩,hU⟩

theorem cut_counts {f : Chord n} (h0 : f.lo.val = 0) (hn : 4 ≤ n)
    (hs : 3 ≤ f.hi.val) {T : Triangulation n} (hf : f ∈ T.val) (S : Record) :
    ((univ.filter fun U : Triangulation n => insert f (cutExterior f T) ⊆ U.val ∧
        tips f.hi.val (origin (by omega)) U = S).card : ℤ) = u f.hi.val S ∧
    ((univ.filter fun U : Triangulation n => cutExterior f T ⊆ U.val ∧
        tips f.hi.val (origin (by omega)) U = S).card : ℤ) = w f.hi.val S := by
  have hdis {m : ℕ} {P : Chord m ↪ Chord n}
      (hW : insert f (cutExterior f T) = T.val \ interiorChords P) :
      Disjoint (cutExterior f T) (interiorChords P) := by
    apply disjoint_left.mpr
    intro c hc hh
    exact (mem_sdiff.mp (hW ▸ mem_insert_of_mem hc)).2 hh
  constructor
  · obtain ⟨E,hE⟩ := inside_fill_equiv h0 hf
    unfold u
    congr 1
    exact count_embedded_fillings (by omega) hn le_rfl f.hi.isLt le_rfl (fun _ => rfl) _ _ E hE
      (cut_inside_complement h0 hf ▸ sdiff_disjoint)
  · obtain ⟨a,ha,han,hz,hh⟩ := outside_apex h0 hf
    obtain ⟨E,hE⟩ := enlarged_fill_equiv h0 hf ha han hz hh
    unfold w
    congr 1
    have hcomp : cutExterior f T = T.val \ interiorChords
        (embedChord (arcEmbedding (by omega : ((f.hi.val+1)+1)-1 ≤ a) han)) := by
      ext d
      rw [mem_sdiff,mem_arcChords]
      simp only [cutExterior,mem_filter]
      have hdl := d.lo_add_pair_le
      have he : d = f ↔ d.lo.val = 0 ∧ d.hi.val = f.hi.val :=
        (cut_chord_eq h0).trans (by simp [Fin.ext_iff])
      simp only [ne_eq,he]
      constructor
      · rintro ⟨ht,hne,hl,hh⟩
        exact ⟨ht,by omega⟩
      · rintro ⟨ht,hn'⟩
        have hnc := T.property.2 d ht f hf
        unfold ChordsCross at hnc
        rw [h0] at hnc
        exact ⟨ht,by omega,by omega,by omega⟩
    exact count_embedded_fillings (by omega) hn (by omega) han (by omega) (by omega) _ _ E hE
      (hcomp ▸ sdiff_disjoint)

theorem turn_vertex {s : ℕ} (hs : s < n) (v : Fin n) :
    (rotateVertex n (n-s) v).val = if s ≤ v.val then v.val-s else v.val+(n-s) := by
  rw [rotateVertex_apply,cyclicShift_val]
  split_ifs with h
  · rw [show v.val+(n-s) = n+(v.val-s) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by have := v.isLt; omega)]
  · exact Nat.mod_eq_of_lt (by omega)


end KalaiMeagher
