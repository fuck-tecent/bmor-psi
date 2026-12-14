import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.FeePriceSum

/- AllocProfile -/
section

/-! Greedy allocation for sorted labels. -/

namespace BB.Alloc
open WangS1.Split

variable {α : Type*} {v : α → ℝ} {s t : α} {xs : List α}

theorem Profile.square (p : Profile v s t xs) (i : ℕ) (hi : i < xs.length) :
    acc v xs i + 2 * term v xs i ≤ 0.59495 - v s - v t := by
  cases i with
  | zero =>
    rw [acc_zero]
    linarith [p.cap 0,p.st,p.hi]
  | succ i =>
    by_cases he : Even (i + 1)
    · have hc := p.cube i (by omega) he
      rw [acc_succ]
      linarith [p.mono (Nat.le_succ i)]
    · have ho : Even (i + 1 + 1) := by simp [Nat.even_add_one,he]
      linarith [p.cube (i+1) hi ho,p.pos (i+1)]

private lemma room_of_bounds {A : ℝ}
    (h : ∀ i, i < xs.length → acc v xs i + 2 * term v xs i ≤ A) : Room v A xs := by
  induction xs generalizing A with
  | nil => trivial
  | cons x xs ih =>
    rw [Room]
    refine ⟨by simpa [term] using h 0 (by simp), ih ?_⟩
    intro i hi
    have hs := h (i+1) (by simpa)
    have he : term v (x::xs) (i+1) = term v xs i := by simp [term]
    rw [he, acc, List.take_succ_cons, mass_cons] at hs
    unfold acc
    linarith

theorem Profile.room (p : Profile v s t xs) :
    Room v (0.59495 - v s - v t) xs :=
  room_of_bounds p.square

theorem Profile.full_room (p : Profile v s t xs) : Room v 0.59495 (s :: t :: xs) := by
  rw [Room, Room]
  exact ⟨by linarith [p.st,p.hi], by linarith [p.st,p.hi], p.room⟩

theorem Profile.nonneg (p : Profile v s t xs) : ∀ x ∈ s :: t :: xs, 0 ≤ v x := by
  intro x hx
  rcases List.mem_cons.mp hx with h | h
  · subst x; linarith [p.lo]
  rcases List.mem_cons.mp h with h | h
  · subst x; linarith [p.lo,p.st]
  obtain ⟨i,hi,hx⟩ := List.mem_iff_getElem.mp h
  simpa [term_eq hi,hx] using p.pos i

theorem Profile.room_large (p : Profile v s t xs) (ht : v t < 0.1901)
    (i : ℕ) (hi : i < xs.length) (hx : 0.2469 < v s + 1.5 * term v xs i) :
    acc v xs i + 2 * term v xs i + (0.1901 - v s) ≤ 0.59495 - v s - v t := by
  have hs := p.st
  have hl := p.lo
  have h₁ : 0.1901 - v s ≤ term v xs i := by linarith
  have hc : i ≤ 3 := by
    by_contra! he
    have ha : acc v xs 4 ≤ acc v xs i := by
      have hm : Monotone (acc v xs) := monotone_nat_of_le_succ fun j => by
        rw [acc_succ]
        linarith [p.pos j]
      exact hm (by omega)
    rw [show 4 = 3 + 1 from rfl, acc_succ, acc_succ 2, acc_succ 1, acc_succ 0,
      acc_zero] at ha
    linarith [p.square i hi, p.mono (show 0 ≤ i by omega), p.mono (show 1 ≤ i by omega),
      p.mono (show 2 ≤ i by omega), p.mono (show 3 ≤ i by omega)]
  interval_cases i
  · rw [acc_zero]
    linarith [p.cap 0]
  · linarith [p.cube 1 hi (by decide)]
  · have hpass := p.pass (by omega)
    have hm := p.mono (show 1 ≤ 2 by decide)
    have hg : 0.1901 - v s ≤ 0.59495 - v s - v t - term v xs 0 - 3 * term v xs 1 :=
      le_of_not_gt fun hn => hpass ⟨ht,by linarith,hn⟩
    rw [show 2 = 1 + 1 from rfl, acc_succ, acc_succ 0, acc_zero]
    linarith
  · linarith [p.cube 3 hi (by decide)]

end BB.Alloc

end

/- AllocGreedy -/
section

/-! Split a sequence by placing each label on the left when possible.
Retain the first affordable right label, together with a short initial
segment of subsequent right labels if necessary.

Uses the allocation lemmas of PortWangSieveS1BaseCountLowerPremise/
Allocation.lean, goldbach-proofs at 5612b251809fbc85ad69ce026046599dcc768c52
(Apache-2.0). -/

noncomputable section
namespace BB.Alloc
open WangS1.Split

variable {α : Type*} {v : α → ℝ} {x : α} {xs : List α} {A B b L : ℝ}

theorem perm_mass {ys : List α} (h : xs.Perm ys) (v : α → ℝ) :
    mass v xs = mass v ys := (h.map v).sum_eq

private theorem hit (hB : L ≤ B)
    (hs : b + 5 * L / 2 ≤ 0.2469) (hx : 0 ≤ v x)
    (hsmall : b + 1.5 * v x ≤ 0.2469)
    (hm : ∀ y ∈ xs, 0 ≤ v y ∧ v y ≤ v x)
    (hxs : v x + mass v xs ≤ B) :
    ∃ w d : List α, (x::xs).Perm (w ++ d) ∧
      2 * mass v w + mass v d ≤ 2*B - L ∧
      b + mass v d + v x / 2 ≤ 0.2469 := by
  by_cases hh : L ≤ v x
  · refine ⟨xs, [x], List.perm_append_comm (l₁ := [x]), ?_, ?_⟩
    · rw [mass_cons,mass_nil]; linarith
    · rw [mass_cons,mass_nil]; linarith
  obtain ⟨d,w,hperm,hd,hfull⟩ := small_prefix_aux (B := L - v x) hm hx (by linarith)
  rw [hperm, mass_append] at hxs
  refine ⟨w,x::d,?_,?_,?_⟩
  · rw [hperm,← List.cons_append]
    exact List.perm_append_comm
  · rw [mass_cons]
    rcases hfull with hfull|rfl
    · linarith
    · rw [mass_nil] at hxs ⊢
      linarith
  · rw [mass_cons]; linarith

structure Free (v : α → ℝ) (b L R : ℝ) (xs : List α) : Prop where
  room : Room v R xs
  pos : ∀ i : ℕ, 0 ≤ term v xs i
  mono : Antitone (term v xs)
  wide : ∀ i : ℕ, i < xs.length → 0.2469 < b + 1.5 * term v xs i →
    acc v xs i + 2 * term v xs i + L ≤ R

variable {R : ℝ}

private lemma term_next (i : ℕ) : term v (x::xs) (i+1) = term v xs i := by
  simp [term]

private lemma term_head : term v (x::xs) 0 = v x := by simp [term]

lemma Free.tail (p : Free v b L R (x::xs)) {R' : ℝ} (he : R' = R - v x) :
    Free v b L R' xs := by
  subst R'
  have hr := p.room
  rw [Room] at hr
  refine ⟨hr.2, fun i => by simpa only [term_next] using p.pos (i+1), ?_, ?_⟩
  · intro i j hij
    simpa only [term_next] using p.mono (Nat.succ_le_succ hij)
  · intro i hi hg
    have h := p.wide (i+1) (by simpa) (by rwa [term_next])
    rw [term_next,acc,List.take_succ_cons,mass_cons] at h
    unfold acc
    linarith

theorem Free.pack (p : Free v b L (A+B) xs)
    (ha : 0 ≤ A) (hb : L ≤ B) (hL : 0 ≤ L) (hs : b + 5*L/2 ≤ 0.2469) :
    ∃ l w d : List α, xs.Perm (l ++ w ++ d) ∧
      mass v l ≤ A ∧ mass v w + mass v d ≤ B ∧
      2*mass v w + mass v d ≤ 2*B - L ∧
      (d = [] ∨ b + mass v d + (A - mass v l)/2 ≤ 0.2469) := by
  induction xs generalizing A B with
  | nil =>
    refine ⟨[],[],[],List.Perm.nil,by simpa,?_,?_,Or.inl rfl⟩ <;>
      rw [mass_nil] <;> linarith
  | cons x xs ih =>
    have hx := p.pos 0
    rw [term_head] at hx
    by_cases hleft : v x ≤ A
    · obtain ⟨l,w,d,he,hl,hr,hd,hg⟩ := ih (A := A - v x) (B := B)
        (p.tail (by ring)) (by linarith) hb
      refine ⟨x::l,w,d,he.cons x,by rw [mass_cons]; linarith,hr,hd,?_⟩
      rw [mass_cons, ← sub_sub]
      exact hg
    by_cases hwide : 0.2469 < b + 1.5 * v x
    · have h := p.wide 0 (by simp) (by rwa [term_head])
      rw [acc_zero, term_head] at h
      obtain ⟨l,w,d,he,hl,hr,hd,hg⟩ := ih (A := A) (B := B - v x)
        (p.tail (by ring)) ha (by linarith)
      refine ⟨l,x::w,d,?_,hl,by rw [mass_cons]; linarith,by rw [mass_cons]; linarith,hg⟩
      rw [List.append_assoc] at he
      rw [List.append_assoc,List.cons_append]
      exact (he.cons x).trans List.perm_middle.symm
    have hr := p.room
    rw [Room] at hr
    obtain ⟨l,r,he,hl,hr'⟩ := Room.pack
      (hr.2.mono (show _ ≤ A + (B - v x) by linarith)) ha (by linarith [hr.1])
    have hmr : ∀ y ∈ r, 0 ≤ v y ∧ v y ≤ v x := by
      intro y hy
      have hmem : y ∈ xs := he.mem_iff.mpr (List.mem_append_right l hy)
      obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hmem
      have hm := p.mono (show 0 ≤ i+1 by omega)
      have hn := p.pos (i+1)
      rw [term_head, term_next, term_eq hi, e] at hm
      rw [term_next, term_eq hi, e] at hn
      exact ⟨hn,hm⟩
    obtain ⟨w,d,hep,hd,hg⟩ := hit hb hs hx (le_of_not_gt hwide) hmr (by linarith)
    have hn : 0 ≤ mass v l := by
      unfold mass
      apply List.sum_nonneg
      intro u hu
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
      have hmem : y ∈ xs := he.mem_iff.mpr (List.mem_append_left r hy)
      obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hmem
      simpa only [term_next,term_eq hi,e] using p.pos (i+1)
    have heq := perm_mass hep v
    rw [mass_cons,mass_append] at heq
    refine ⟨l,w,d,?_,hl,by linarith,hd,Or.inr (by linarith)⟩
    rw [List.append_assoc]
    exact (he.cons x).trans (List.perm_middle.symm.trans (hep.append_left l))

end BB.Alloc
end

end

/- Alloc -/
section

/-! Allocate both marks and the Rosser factors between the three blocks. -/

noncomputable section
namespace BB.Alloc
open WangS1.Split

variable {α : Type*} {v : α → ℝ} {s t : α} {xs : List α} {A B : ℝ}

private def Fits (v : α → ℝ) (xs : List α) (A B : ℝ) : Prop :=
  ∃ l w d : List α, xs.Perm (l ++ w ++ d) ∧
    mass v l ≤ A ∧ mass v w + mass v d ≤ B ∧
    2*mass v w + mass v d ≤ 2*B - 0.1901 ∧
    (mass v d ≤ 0.196 ∨ mass v d + (A - mass v l)/2 ≤ 0.2469)

private lemma free_right (p : Profile v s t xs) (ht : v t < 0.1901)
    (he : A + B = 0.59495 - v s - v t) (ha : 0 ≤ A) (hb : 0.1901 - v s ≤ B) :
    ∃ l w d : List α, xs.Perm (l ++ w ++ d) ∧
      mass v l ≤ A ∧ mass v w + mass v d ≤ B ∧
      2*mass v w + mass v d ≤ 2*B - (0.1901 - v s) ∧
      (d = [] ∨ v s + mass v d + (A - mass v l)/2 ≤ 0.2469) := by
  have h : Free v (v s) (0.1901 - v s) (A+B) xs := by
    rw [he]
    exact ⟨p.room,p.pos,p.mono,p.room_large ht⟩
  exact h.pack ha hb (by linarith [p.st]) (by linarith [p.lo])

private lemma fits_main (p : Profile v s t xs) (ha : 0 ≤ A) (hb : 0.1901 ≤ B)
    (he : A + B = 0.59495) : Fits v (s::t::xs) A B := by
  by_cases h₀ : B ≤ 0.196
  · obtain ⟨l,d,hp,hl,hd⟩ := Room.pack (p.full_room.mono he.ge) ha (by linarith : 0 ≤ B)
    exact ⟨l,[],d,by simpa,hl,by simpa,by rw [mass_nil];linarith,Or.inl (hd.trans h₀)⟩
  by_cases ht : 0.1901 ≤ v t
  · have h : Room v (A + (B - v t)) (s::xs) := by
      rw [Room]
      exact ⟨by linarith [p.st,p.hi],p.room.mono (by linarith)⟩
    obtain ⟨l,w,hp,hl,hw⟩ := h.pack ha (by linarith [p.hi])
    refine ⟨l,w,[t],?_,hl,?_,?_,Or.inl ?_⟩
    · exact (List.Perm.swap t s xs).trans
        ((hp.cons t).trans (List.perm_append_comm (l₁ := [t])))
    · rw [mass_cons,mass_nil]; linarith
    · rw [mass_cons,mass_nil]; linarith
    · rw [mass_cons,mass_nil]; linarith [p.hi]
  by_cases hleft : v t ≤ A
  · obtain ⟨l,w,d,hp,hl,hw,hd,hg⟩ := free_right p (lt_of_not_ge ht)
      (A:= A-v t) (B:= B-v s) (by linarith) (by linarith) (by linarith)
    refine ⟨t::l,w,s::d,?_,?_,?_,?_,?_⟩
    · exact ((hp.cons t).cons s).trans (List.perm_middle (l₁:= (t::l) ++ w)).symm
    · rw [mass_cons]; linarith
    · rw [mass_cons]; linarith
    · rw [mass_cons]; linarith
    · rw [mass_cons, mass_cons]
      rcases hg with rfl|hg
      · left; rw [mass_nil];linarith [p.st,p.hi]
      · right; linarith
  obtain ⟨l,w,d,hp,hl,hw,hd,hg⟩ := free_right p (lt_of_not_ge ht)
    (A:= A) (B:= B-v s-v t) (by linarith) ha (by linarith)
  refine ⟨l,t::w,s::d,?_,hl,?_,?_,?_⟩
  · have hp' : (t::xs).Perm (l ++ (t::w) ++ d) := by
      rw [List.append_assoc] at hp ⊢
      rw [List.cons_append]
      exact (hp.cons t).trans List.perm_middle.symm
    exact (hp'.cons s).trans List.perm_middle.symm
  · rw [mass_cons,mass_cons]; linarith
  · rw [mass_cons,mass_cons]; linarith
  · rw [mass_cons]
    rcases hg with rfl|hg
    · left; rw [mass_nil]; linarith [p.st,p.hi]
    · right; linarith
theorem allocate_sharp {α : Type*} (v : α → ℝ) (s t : α) (xs : List α) (ν : ℝ)
    (hlo : 0.024 ≤ ν) (hhi : ν ≤ 0.4045)
    (p : Profile v s t xs) (htotal : 0.495 ≤ mass v (s :: t :: xs)) :
    ∃ l w d : List α, (s :: t :: xs).Perm (l ++ w ++ d) ∧
      mass v l ≤ ν - 0.00002 ∧
      mass v w + mass v d ≤ 0.59497 - ν ∧
      2*mass v w + mass v d ≤ 0.99984 - 2*ν ∧
      mass v d + (ν - mass v l)/2 ≤ 0.24691 := by
  obtain ⟨l,w,d,he,hl,hr,hd,hg⟩ := fits_main (A:=ν-0.00002) (B:=0.59497-ν) p
    (by linarith) (by linarith) (by ring)
  refine ⟨l,w,d,he,hl,hr,by linarith,?_⟩
  rw [perm_mass he v, mass_append,mass_append] at htotal
  rcases hg with hg|hg <;> linarith

theorem allocate {α : Type*} (v : α → ℝ) (s t : α) (xs : List α) (ν : ℝ)
    (hlo : 0.024 ≤ ν) (hhi : ν ≤ 0.4045)
    (p : Profile v s t xs) (htotal : 0.495 ≤ mass v (s :: t :: xs)) :
    ∃ l w d : List α, (s :: t :: xs).Perm (l ++ w ++ d) ∧
      mass v l ≤ ν - 0.00002 ∧
      mass v w + mass v d ≤ 0.59497 - ν ∧
      2*mass v w + mass v d ≤ 0.99984 - 2*ν ∧
      mass v d + (ν - mass v l)/2 ≤ 0.24692 := by
  obtain ⟨l,w,d,hperm,hl,hr,hd,hx⟩ := allocate_sharp v s t xs ν hlo hhi p htotal
  exact ⟨l,w,d,hperm,hl,hr,hd,by linarith⟩

end BB.Alloc
end

end

/- AllocFin -/
section

/-! The first two coordinates are the marked primes. The remaining
coordinates carry the decreasing sieve labels. -/

namespace BB.Alloc
open WangS1.Split

theorem allocate_fin_sharp {r : ℕ} (v : Fin (r+2) → ℝ) (ν : ℝ)
    (hlo : 0.024 ≤ ν) (hhi : ν ≤ 0.4045)
    (hs : 0.155 ≤ v 0) (hst : v 0 ≤ v 1) (ht : v 1 ≤ 0.19532)
    (hp : ∀ i : Fin r, 0 ≤ v i.succ.succ)
    (hc : ∀ i : Fin r, v i.succ.succ ≤ 0.09001)
    (hm : Antitone fun i : Fin r => v i.succ.succ)
    (hcube : ∀ i : Fin r, Even (i.val + 1) →
      acc (fun j : Fin r => v j.succ.succ) (List.finRange r) i.val + 3 * v i.succ.succ ≤
        0.59495 - v 0 - v 1)
    (hg : ∀ i : Fin r, Even (i.val + 1) →
      Fee.pass (v 0) (v 1) ((Finset.Iic i).val.map (fun j => v j.succ.succ)))
    (htotal : 0.495 ≤ mass v (List.finRange (r+2))) :
    ∃ l w d : List (Fin (r+2)), (List.finRange (r+2)).Perm (l ++ w ++ d) ∧
      mass v l ≤ ν - 0.00002 ∧
      mass v w + mass v d ≤ 0.59497 - ν ∧
      2*mass v w + mass v d ≤ 0.99984 - 2*ν ∧
      mass v d + (ν - mass v l)/2 ≤ 0.24691 := by
  let xs := (List.finRange r).map (fun i : Fin r => i.succ.succ)
  have he : List.finRange (r+2) = 0 :: 1 :: xs := by
    rw [List.finRange_succ, List.finRange_succ,List.map_cons,List.map_map]
    have h1 : (0 : Fin (r+1)).succ = 1 := by ext; simp
    rw [h1]
    rfl
  have hx : xs.length = r := by simp [xs]
  have heq (i : ℕ) (hi : i < r) :
      term v xs i = v (⟨i,hi⟩ : Fin r).succ.succ := by
    rw [term_eq (by omega)]
    simp [xs]
  have hpos (i : ℕ) : 0 ≤ term v xs i := by
    by_cases hi : i < r
    · rw [heq i hi]
      exact hp _
    rw [term_nil (by omega)]
  rw [he] at htotal ⊢
  refine allocate_sharp v 0 1 xs ν hlo hhi ⟨hs,hst,ht,hpos,?_,?_,?_,?_⟩ htotal
  · intro i
    by_cases hi : i < r
    · rw [heq i hi]
      exact hc _
    rw [term_nil (by omega)]
    norm_num
  · intro i j hij
    by_cases hj : j < r
    · rw [heq j hj, heq i (by omega)]
      exact hm hij
    rw [term_nil (show xs.length ≤ j by omega)]
    exact hpos _
  · intro i hi hpar
    have hi' : i < r := by omega
    have he' : acc v xs i =
        acc (fun j : Fin r => v j.succ.succ) (List.finRange r) i := by
      simp [xs, acc, mass,Function.comp_def]
    rw [he',heq i hi']
    exact hcube ⟨i,hi'⟩ hpar
  · intro hr
    let a : Fin r := ⟨0,by omega⟩
    let b : Fin r := ⟨1,by omega⟩
    have hab : a < b := by exact (show 0 < (1 : ℕ) by decide)
    have hf : Finset.Iic b = {a,b} := by
      ext i
      simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
        Fin.le_def]
      simp only [a,b]
      omega
    rw [heq 0 (by omega),heq 1 (by omega)]
    refine hg b (show Even (1+1:ℕ) by decide) _ _ (hm hab.le) ?_
    rw [hf,Finset.insert_val_of_notMem (by simpa using hab.ne)]
    simp [a,b]

theorem allocate_fin {r : ℕ} (v : Fin (r+2) → ℝ) (ν : ℝ)
    (hlo : 0.024 ≤ ν) (hhi : ν ≤ 0.4045)
    (hs : 0.155 ≤ v 0) (hst : v 0 ≤ v 1) (ht : v 1 ≤ 0.19532)
    (hp : ∀ i : Fin r, 0 ≤ v i.succ.succ)
    (hc : ∀ i : Fin r, v i.succ.succ ≤ 0.09001)
    (hm : Antitone fun i : Fin r => v i.succ.succ)
    (hcube : ∀ i : Fin r, Even (i.val + 1) →
      acc (fun j : Fin r => v j.succ.succ) (List.finRange r) i.val + 3 * v i.succ.succ ≤
        0.59495 - v 0 - v 1)
    (hg : ∀ i : Fin r, Even (i.val + 1) →
      Fee.pass (v 0) (v 1) ((Finset.Iic i).val.map (fun j => v j.succ.succ)))
    (htotal : 0.495 ≤ mass v (List.finRange (r+2))) :
    ∃ l w d : List (Fin (r+2)), (List.finRange (r+2)).Perm (l ++ w ++ d) ∧
      mass v l ≤ ν - 0.00002 ∧
      mass v w + mass v d ≤ 0.59497 - ν ∧
      2*mass v w + mass v d ≤ 0.99984 - 2*ν ∧
      mass v d + (ν - mass v l)/2 ≤ 0.24692 := by
  obtain ⟨l,w,d,hperm,hl,hr,hd,hx⟩ := allocate_fin_sharp v ν hlo hhi hs hst ht hp hc hm hcube hg htotal
  exact ⟨l,w,d,hperm,hl,hr,hd,by linarith⟩

end BB.Alloc

end
