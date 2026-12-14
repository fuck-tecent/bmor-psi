import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPackFour

/- First-obstruction policy for the upper Rosser tree.
   Only the ordered prime tags enter the decision to stop a branch.
   The short-side parameter is chosen afterwards.
   Goldbach-Proofs contributors, Apache-2.0. -/

noncomputable section
namespace WuChen.Pack

variable {α : Type*} {v : α → ℝ} {xs ys : List α} {D ν R B : ℝ}
  {x y z t : α}

structure Frame (v : α → ℝ) (D : ℝ) (xs : List α) : Prop where
  limit : D ≤ ceiling
  pos : ∀ x ∈ xs, 0 < v x
  down : xs.Pairwise (fun x y => v y ≤ v x)
  first : ∀ x us, xs = x :: us → v x ≤ 244501/1000000
  second : ∀ x y us, xs = x :: y :: us → v y ≤ 152001/1000000
  cube : ∀ us x ws, xs = us ++ (x :: ws) → 2 ≤ us.length → Even us.length →
    mass v us + 3*v x ≤ D

/-- Delete the negative branch before the next exceptional transition. -/
def Drop (v : α → ℝ) (D : ℝ) (xs : List α) (x : α) : Prop :=
  (∃ a b, xs = [a,b] ∧ CutThree D (v a+v b) (v x)) ∨
  (4 ≤ xs.length ∧ Even xs.length ∧ 8/10000 < v x ∧
    D ≤ mass v xs + 3065/1000*v x)

/-- The two correction regions are disjoint. -/
def PayHigh (v : α → ℝ) (xs : List α) (x : α) : Prop :=
  Hard (mass v (xs ++ [x])) (v x) ∧
    ∃ a b c, xs = [a,b,c] ∧ HighFour (mass v (xs ++ [x])) (v c) (v x)

def PayLow (v : α → ℝ) (xs : List α) (x : α) : Prop :=
  Hard (mass v (xs ++ [x])) (v x) ∧
    ((∃ a b c, xs = [a,b,c] ∧ LowFour (mass v (xs ++ [x])) (v c)) ∨
      (5 ≤ xs.length ∧ Odd xs.length))

def Charge (v : α → ℝ) (xs : List α) (x : α) : Prop :=
  PayHigh v xs x ∨ PayLow v xs x

def Clear (v : α → ℝ) (D : ℝ) (xs : List α) : Prop :=
  ∀ us x ws, xs = us ++ (x :: ws) → ¬ Drop v D us x ∧ ¬ Charge v us x

theorem Frame.left (h : Frame v D (xs ++ ys)) : Frame v D xs := by
  refine ⟨h.limit,fun a ha => h.pos a (List.mem_append_left _ ha),
    (List.pairwise_append.mp h.down).1,?_,?_,?_⟩
  · rintro a us rfl
    exact h.first _ (us ++ ys) rfl
  · rintro a b us rfl
    exact h.second a b (us ++ ys) rfl
  · rintro us a ws rfl hn he
    exact h.cube us a (ws ++ ys) (by rw [List.append_assoc]; rfl) hn he

theorem Clear.left (h : Clear v D (xs ++ ys)) : Clear v D xs := by
  rintro us a ws rfl
  exact h us a (ws ++ ys) (by rw [List.append_assoc]; rfl)

theorem Clear.last (h : Clear v D (xs ++ [x])) : ¬ Drop v D xs x ∧ ¬ Charge v xs x :=
  h xs x [] rfl

theorem Frame.last_pos (h : Frame v D (xs ++ [x])) : 0 < v x := h.pos x (by simp)

theorem Frame.last_min (h : Frame v D (xs ++ [x])) (a : α) (ha : a ∈ xs) : v x ≤ v a :=
  (List.pairwise_append.mp h.down).2.2 a ha x (by simp)

theorem Frame.last_cube (h : Frame v D (xs ++ [x])) (hn : 2 ≤ xs.length)
    (he : Even xs.length) : mass v xs + 3*v x ≤ D := h.cube xs x [] rfl hn he

theorem Frame.four (h : Frame v D [x,y,z,t]) : FourData (v x) (v y) (v z) (v t) D := by
  have ho := h.down
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,forall_eq_or_imp,
    IsEmpty.forall_iff,or_false,forall_eq] at ho
  refine ⟨h.limit,h.first _ _ rfl,h.second _ _ _ rfl,ho.1.1,ho.2.1.1,ho.2.2.1,
    h.pos t (by simp),?_⟩
  have hc := h.cube [x,y] z [t] rfl (show (2:ℕ) ≤ 2 from le_rfl) (show Even (2:ℕ) from ⟨1,rfl⟩)
  simpa only [mass_cons,mass_nil,add_zero] using hc

theorem Frame.after_cube (h : Frame v D (xs ++ [x])) (hn : 2 ≤ xs.length)
    (he : Even xs.length) (hp : Packed v xs ν) : Packed v (xs ++ [x]) ν := by
  have hd := h.limit
  unfold ceiling at hd
  exact hp.step (by linarith only [h.last_cube hn he,h.last_pos,hd])

theorem failed_charge (h : Frame v D (xs ++ [x])) (hν : 333/1000 ≤ ν)
    (hp : Packed v xs ν) (hf : ¬ Packed v (xs ++ [x]) ν) : Charge v xs x := by
  have hh := failed_step hp hf
  by_cases hn : xs.length < 4
  · match xs with
    | [] => exact False.elim (hf (packed_one hν (h.first x [] rfl)))
    | [a] => exact False.elim (hf (packed_two hν (h.first a [x] rfl)
        (h.second a x [] rfl)))
    | [a,b] => exact False.elim (hf (h.after_cube (show (2:ℕ) ≤ 2 from le_rfl) (show Even (2:ℕ) from ⟨1,rfl⟩) hp))
    | [a,b,c] =>
      rcases failed_four (Frame.four h) hν hf with hu | hl
      · exact Or.inl ⟨hh,a,b,c,rfl,hu⟩
      · exact Or.inr ⟨hh,Or.inl ⟨a,b,c,rfl,hl⟩⟩
    | _::_::_::_::_ => simp only [List.length_cons] at hn; omega
  have ho : Odd xs.length := Nat.not_even_iff_odd.mp
    (fun he => hf (h.after_cube (by omega) he hp))
  exact Or.inr ⟨hh,Or.inr ⟨by have hodd := Nat.odd_iff.mp ho; omega,ho⟩⟩

theorem Clear.packed (hc : Clear v D xs) (h : Frame v D xs) (hν : 333/1000 ≤ ν) :
    Packed v xs ν := by
  induction xs using List.reverseRecOn with
  | nil =>
    apply packed_all
    rw [mass_nil]
    linarith
  | append_singleton xs x ih =>
    exact Classical.byContradiction fun hf =>
      hc.last.2 (failed_charge h hν (ih hc.left h.left) hf)

theorem mass_bound {t : ℝ} (h : ∀ x ∈ xs, t ≤ v x) :
    (xs.length : ℝ)*t ≤ mass v xs := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hy := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [mass_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith only [hy,h a (by simp)]

theorem long_bounds (h : Frame v D ((ys ++ [y]) ++ [x]))
    (hn : 4 ≤ ys.length) (he : Even ys.length)
    (hc : Clear v D (ys ++ [y])) (hh : Hard (mass v ((ys ++ [y]) ++ [x])) (v x))
    (hr : R = D - mass v ((ys ++ [y]) ++ [x])) :
    1065/1000*v x ≤ R ∧ v x ≤ 8321/100000 ∧ 8/10000 < v x := by
  have hl := h.limit
  have hd := hl
  unfold ceiling at hd
  have hxy : v x ≤ v y := h.last_min y (by simp)
  have hpy : Frame v D (ys ++ [y]) := h.left
  have hcube := hpy.last_cube (by omega) he
  have hs : mass v ((ys ++ [y]) ++ [x])+v x ≤ D := by
    simp only [mass_append,mass_cons,mass_nil]
    linarith only [hcube,hxy]
  have hsmall := failed_small hl hs hh
  have hcut : mass v ys + 3065/1000*v y < D := by
    by_contra! hu
    exact hc.last.1 (Or.inr ⟨hn,he,hsmall.trans_le hxy,hu⟩)
  have hlen : (4:ℝ) ≤ ys.length := by exact_mod_cast hn
  have h4 := (mul_le_mul_of_nonneg_right hlen hpy.last_pos.le).trans
    (mass_bound hpy.last_min)
  refine ⟨?_,?_,hsmall⟩
  · simp only [mass_append,mass_cons,mass_nil] at hr
    linarith only [hr,hcut,hxy]
  · linarith only [h4,hcube,hxy,hd]

theorem low_bounds (h : Frame v D (xs ++ [x]))
    (hc : Clear v D xs) (hp : PayLow v xs x)
    (hr : R = D - mass v (xs ++ [x])) :
    1065/1000*v x ≤ R ∧ v x ≤ 8321/100000 ∧ 8/10000 < v x := by
  rcases hp with ⟨hh,⟨a,b,c,rfl,hl⟩|⟨hn,ho⟩⟩
  · have h4 : FourData (v a) (v b) (v c) (v x) D := Frame.four h
    have hc' : ¬ CutThree D (v a+v b) (v c) :=
      fun hcut => (Clear.last (xs := [a,b]) (x := c) hc).1 (Or.inl ⟨a,b,rfl,hcut⟩)
    have hcut : v a+v b+3065/1000*v c < D := by
      by_contra! hf
      refine hc' ⟨hl.1,?_,hf⟩
      have hp := hl.2
      change 499835/1000000 < mass v [a,b,c,x] at hp
      rw [mass_four] at hp
      linarith only [hp,h4.zt]
    have hr' : 1065/1000*v x ≤ R := by
      change R = D - mass v [a,b,c,x] at hr
      rw [mass_four] at hr
      linarith only [hcut,h4.zt,hr]
    refine ⟨hr',by linarith only [h4.zt,hl.1],failed_small h.limit ?_ hh⟩
    linarith only [hr,hr',h4.pos]
  induction xs using List.reverseRecOn with
  | nil => simp at hn
  | append_singleton ys y _ =>
    rw [List.length_append,List.length_singleton] at hn ho
    exact long_bounds h (by omega) (by rw [Nat.even_iff]; have he := Nat.odd_iff.mp ho; omega) hc hh hr

theorem pay_low_ready (h : Frame v D (xs ++ [x]))
    (hc : Clear v D xs) (hp : PayLow v xs x)
    (hν : 333/1000 ≤ ν) (hr : R = D - mass v (xs ++ [x]))
    (hb : B ≤ lowLevel R (v x)) : Ready v (xs ++ [x]) ν B := by
  obtain ⟨ha,ht,_⟩ := low_bounds h hc hp hr
  exact low_repair (hc.packed h.left hν) h.limit hr ha h.last_pos.le ht hp.1 hb

theorem pay_high_ready (h : Frame v D (xs ++ [x]))
    (hp : PayHigh v xs x) (hν : 333/1000 ≤ ν) (hr : R = D - mass v (xs ++ [x]))
    (hb : ∀ a b c, xs = [a,b,c] → B ≤ highLevel R (v c) (v x)) :
    Ready v (xs ++ [x]) ν B := by
  obtain ⟨_,a,b,c,rfl,ha⟩ := hp
  exact high_repair (Frame.four h) hν hr ha (hb a b c rfl)

theorem pay_disjoint (h : Frame v D (xs ++ [x])) (hp : PayHigh v xs x) :
    ¬ PayLow v xs x := by
  obtain ⟨_,a,b,c,rfl,ha⟩ := hp
  rintro ⟨_,⟨d,e,f,hdf,hf⟩|⟨hn,_⟩⟩
  · simp only [List.cons.injEq] at hdf
    obtain ⟨_,_,heq,_⟩ := hdf
    subst f
    have h4 : FourData (v a) (v b) (v c) (v x) D := Frame.four h
    exact (not_lt_of_ge (h4.zt.trans hf.1)) ha.1
  · simp at hn

open scoped Classical in
def level (v : α → ℝ) (xs : List α) (x : α) (R : ℝ) : ℝ :=
  match xs with
  | [a,b,c] =>
      if HighFour (mass v [a,b,c,x]) (v c) (v x) then highLevel R (v c) (v x)
      else lowLevel R (v x)
  | _ => lowLevel R (v x)

theorem level_high (hp : HighFour (mass v [x,y,z,t]) (v z) (v t)) :
    level v [x,y,z] t R = highLevel R (v z) (v t) := by
  simp only [level,ite_eq_left hp]

theorem level_low (h : Frame v D (xs ++ [x])) (hp : PayLow v xs x) :
    level v xs x R = lowLevel R (v x) := by
  unfold level
  split
  · rename_i a b c
    exact ite_eq_right (fun hh => pay_disjoint h ⟨hp.1,a,b,c,rfl,hh⟩ hp)
  · rfl

theorem Charge.ready (hp : Charge v xs x) (h : Frame v D (xs ++ [x]))
    (hc : Clear v D xs) (hν : 333/1000 ≤ ν) (hr : R = D - mass v (xs ++ [x]))
    (hb : B ≤ level v xs x R) : Ready v (xs ++ [x]) ν B := by
  rcases hp with hu|hl
  · obtain ⟨_,a,b,c,rfl,ha⟩ := hu
    change HighFour (mass v [a,b,c,x]) (v c) (v x) at ha
    rw [level_high ha] at hb
    exact high_repair (Frame.four h) hν hr ha hb
  rw [level_low h hl] at hb
  exact pay_low_ready h hc hl hν hr hb

theorem Charge.pos (hp : Charge v xs x) (h : Frame v D (xs ++ [x]))
    (hc : Clear v D xs) (hr : R = D - mass v (xs ++ [x])) :
    0 < level v xs x R := by
  rcases hp with hu|hl
  · obtain ⟨_,a,b,c,rfl,ha⟩ := hu
    change HighFour (mass v [a,b,c,x]) (v c) (v x) at ha
    rw [level_high ha]
    have h4 : FourData (v a) (v b) (v c) (v x) D := Frame.four h
    refine highLevel_pos ?_ h4.zt h4.pos h4.third
    change R = D - mass v [a,b,c,x] at hr
    rw [mass_four] at hr
    linarith only [hr,h4.zt,h4.cube]
  rw [level_low h hl]
  exact lowLevel_pos h.last_pos (by linarith only [(low_bounds h hc hl hr).1,h.last_pos])


/-- Level before the current choice divided by its size. -/
def ratio (v : α → ℝ) (D : ℝ) (xs : List α) (x : α) : ℝ :=
  (D - mass v xs) / v x

theorem ratio_residual (h : Frame v D (xs ++ [x]))
    (hr : R = D - mass v (xs ++ [x])) :
    (ratio v D xs x - 1)*v x = R := by
  rw [ratio,sub_mul,div_mul_cancel₀ _ h.last_pos.ne',one_mul]
  rw [hr,mass_append,mass_cons,mass_nil]
  ring

theorem ratio_step (h : Frame v D ((ys ++ [y]) ++ [x]))
    (hs : mass v (ys ++ [y]) ≤ D) :
    ratio v D ys y - 1 ≤ ratio v D (ys ++ [y]) x := by
  have hy := h.left.last_pos
  have hxy : v x ≤ v y := h.last_min y (by simp)
  calc
    ratio v D ys y - 1 = (D - mass v (ys ++ [y]))/v y :=
      (eq_div_iff hy.ne').mpr (ratio_residual h.left rfl)
    _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr hs) h.last_pos hxy

theorem Drop.ratio_bounds (hp : Drop v D xs x) (h : Frame v D (xs ++ [x])) :
    3 ≤ ratio v D xs x ∧ ratio v D xs x ≤ 3065/1000 := by
  rw [ratio,le_div_iff₀ h.last_pos,div_le_iff₀ h.last_pos]
  rcases hp with ⟨a,b,rfl,hc⟩|⟨hn,he,_,hc⟩
  · have hcu := h.last_cube (show (2:ℕ) ≤ 2 from le_rfl) (show Even (2:ℕ) from ⟨1,rfl⟩)
    simp only [mass_cons,mass_nil,add_zero] at hcu ⊢
    exact ⟨by linarith only [hcu],by linarith only [hc.2.2]⟩
  · exact ⟨by linarith only [h.last_cube (by omega) he],by linarith only [hc]⟩

theorem Drop.min_bound (hp : Drop v D xs x) (h : Frame v D (xs ++ [x])) :
    8/10000 < v x := by
  rcases hp with ⟨a,b,rfl,hc⟩|⟨_,_,hu,_⟩
  · linarith only [hc.2.1,h.first a [b,x] rfl,h.second a b [x] rfl]
  · exact hu

theorem ratio_lt (hh : Hard (mass v (xs ++ [x])) (v x)) (h : Frame v D (xs ++ [x])) :
    ratio v D xs x < 5/2 := by
  have hd := h.limit
  unfold ceiling at hd
  unfold Hard at hh
  simp only [mass_append,mass_cons,mass_nil] at hh
  rw [ratio,div_lt_iff₀ h.last_pos]
  linarith only [hd,hh]

theorem PayHigh.ratio_bounds (hp : PayHigh v xs x) (h : Frame v D (xs ++ [x])) :
    2 ≤ ratio v D xs x ∧ ratio v D xs x < 5/2 := by
  refine ⟨?_,ratio_lt hp.1 h⟩
  obtain ⟨_,a,b,c,rfl,_⟩ := hp
  have h4 : FourData (v a) (v b) (v c) (v x) D := Frame.four h
  rw [ratio,le_div_iff₀ h.last_pos]
  simp only [mass_cons,mass_nil]
  linarith only [h4.cube,h4.zt]

theorem PayLow.ratio_bounds (hp : PayLow v xs x) (h : Frame v D (xs ++ [x]))
    (hc : Clear v D xs) :
    2065/1000 ≤ ratio v D xs x ∧ ratio v D xs x < 5/2 := by
  refine ⟨?_,ratio_lt hp.1 h⟩
  rw [ratio,le_div_iff₀ h.last_pos]
  have hu := (low_bounds h hc hp rfl).1
  simp only [mass_append,mass_cons,mass_nil] at hu
  linarith only [hu]

theorem PayLow.prev_bound (hp : PayLow v (ys ++ [y]) x)
    (h : Frame v D ((ys ++ [y]) ++ [x])) (hc : Clear v D (ys ++ [y])) :
    3065/1000 ≤ ratio v D ys y ∧
      ratio v D ys y - 1 ≤ ratio v D (ys ++ [y]) x := by
  have hxy : v x ≤ v y := h.last_min y (by simp)
  have hu := low_bounds h hc hp rfl
  have hs : mass v (ys ++ [y]) ≤ D := by
    have hi := hu.1
    rw [mass_append,mass_cons,mass_nil] at hi
    linarith only [hi,h.last_pos]
  refine ⟨?_,ratio_step h hs⟩
  rw [ratio,le_div_iff₀ h.left.last_pos]
  by_contra! hbad
  apply hc.last.1
  rcases hp.2 with ⟨a,b,c,he,hl⟩|⟨hn,ho⟩
  · have hh : ys ++ [y] = [a,b] ++ [c] := he
    have hlen := congrArg List.length hh
    simp only [List.length_append,List.length_singleton] at hlen
    obtain ⟨hys,hy⟩ := List.append_inj hh (by omega)
    have hy' : y = c := List.cons.inj hy |>.1
    subst ys
    subst c
    have h₁ := hl.2
    change 499835/1000000 < mass v [a,b,y,x] at h₁
    rw [mass_four] at h₁
    simp only [mass_cons,mass_nil] at hbad
    exact Or.inl ⟨a,b,rfl,hl.1,by linarith only [h₁,hxy],by linarith only [hbad]⟩
  rw [List.length_append,List.length_singleton] at hn ho
  exact Or.inr ⟨by omega,by rw [Nat.even_iff]; have he := Nat.odd_iff.mp ho; omega,hu.2.2.trans_le hxy,by linarith only [hbad]⟩

theorem level_le (v : α → ℝ) (xs : List α) (x : α) (R : ℝ) :
    level v xs x R ≤ R := by
  have h₀ : baseLevel R ≤ R := min_le_left _ _
  have h₁ : lowLevel R (v x) ≤ R := (min_le_left _ _).trans h₀
  unfold level
  split
  · split
    · exact (min_le_left _ _).trans h₀
    · exact h₁
  · exact h₁

theorem level_total (h : Frame v D (xs ++ [x]))
    (hr : R = D - mass v (xs ++ [x])) (hb : B ≤ level v xs x R) :
    mass v (xs ++ [x]) + B ≤ 58249/100000 := by
  have hd := h.limit
  unfold ceiling at hd
  linarith only [hd,hr,hb.trans (level_le v xs x R)]

theorem Drop.even (hp : Drop v D xs x) : Even xs.length := by
  rcases hp with ⟨_,_,rfl,_⟩ | hh
  · exact ⟨1,rfl⟩
  exact hh.2.1

theorem Charge.odd (hp : Charge v xs x) : Odd xs.length := by
  rcases hp with ⟨_,_,_,_,rfl,_⟩ | ⟨_,⟨_,_,_,rfl,_⟩|⟨_,h⟩⟩
  · exact ⟨1,rfl⟩
  · exact ⟨1,rfl⟩
  · exact h

end WuChen.Pack
end
