import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchDispMoments
import Mathlib

section PartSievePacking

namespace ChenTriangle

def SieveColumns (δ t q r s : ℝ) : Prop :=
  q + δ ≤ t ∧ 2*t+r+2*s+δ ≤ 1 ∧ 2*t+5*r+2*s+δ ≤ 2

theorem SieveColumns.toShape {δ t q r s : ℝ} (h : SieveColumns δ t q r s)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) : TripleShape δ t q s r := by
  exact ⟨hq,hs,hr,h.1,by linarith [h.2.1],by linarith [h.2.2]⟩

private theorem place2 {B C b c x : ℝ}
    (h : 2*x ≤ (B-b)+(C-c)) : b+x ≤ B ∨ c+x ≤ C := by
  by_contra! hc
  linarith

/-- A nonincreasing sieve tail fits into two columns of sufficient combined capacity. -/
theorem place_tail (L : List ℝ) (B C b c : ℝ) (hB : b ≤ B) (hC : c ≤ C)
    (hL : ∀ k : ℕ, k < L.length →
      2*(L[k]?.getD 0) + ((L.take k).sum) ≤ (B-b)+(C-c))
    (h0 : ∀ x ∈ L, 0 ≤ x) :
    ∃ A D : List ℝ, L.Perm (A ++ D) ∧ b+A.sum ≤ B ∧ c+D.sum ≤ C := by
  induction L generalizing b c with
  | nil =>
    exact ⟨[],[],by simp,by simpa using hB,by simpa using hC⟩
  | cons x L ih =>
    have h0' (y : ℝ) (hy : y ∈ L) : 0 ≤ y := h0 y (by simp [hy])
    have hhead := hL 0 (by simp)
    simp only [List.getElem?_cons_zero, Option.getD_some, List.take_zero,
      List.sum_nil, add_zero] at hhead
    have hrest (k : ℕ) (hk : k < L.length) :
        2*(L[k]?.getD 0) + (L.take k).sum + x ≤ (B-b)+(C-c) := by
      have hh := hL (k+1) (by simp; omega)
      simp only [List.getElem?_cons_succ, List.take_succ_cons, List.sum_cons] at hh
      linarith
    rcases place2 hhead with h | h
    · obtain ⟨A,D,hp,hA,hD⟩ := ih (b+x) c h hC
        (fun _ hk => by linarith [hrest _ hk]) h0'
      exact ⟨x::A,D,by simpa using hp.cons x,by simpa [add_assoc,add_left_comm] using hA,hD⟩
    · obtain ⟨A,D,hp,hA,hD⟩ := ih b (c+x) hB h
        (fun _ hk => by linarith [hrest _ hk]) h0'
      refine ⟨A,x::D,(hp.cons x).trans ?_,hA,by simpa [add_assoc,add_left_comm] using hD⟩
      exact List.perm_middle.symm

theorem left_columns {δ t q r s : ℝ} {Q R S : ℝ}
    (h : SieveColumns δ t Q R S) (hq : q ≤ Q) (hr : r ≤ R) (hs : s ≤ S) :
    SieveColumns δ t q r s := by
  unfold SieveColumns at *
  rcases h with ⟨h₁,h₂,h₃⟩
  exact ⟨by linarith,by linarith,by linarith⟩

theorem capacity_fix_middle {δ t q r s L : ℝ} (h : SieveColumns δ t q r s) (hδ : 0 ≤ δ)
    (hL : L ≤ min (1+r) (2-3*r)/2 - 2*δ) :
    ∃ Q S : ℝ, q ≤ Q ∧ s ≤ S ∧ L ≤ Q+r+S ∧ SieveColumns δ t Q r S := by
  refine ⟨t-δ, min (1-2*t-r-δ) (2-2*t-5*r-δ)/2, ?_, ?_, ?_, ?_⟩
  · exact le_sub_iff_add_le.mpr h.1
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), le_min_iff]
    exact ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
  · have hL₁ := hL.trans (sub_le_sub_right
      (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 2)) _)
    have hL₂ := hL.trans (sub_le_sub_right
      (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 2)) _)
    rcases le_total (1-2*t-r-δ) (2-2*t-5*r-δ) with hh|hh
    · rw [min_eq_left hh]; linarith
    · rw [min_eq_right hh]; linarith
  · unfold SieveColumns
    have h₁ := min_le_left (1-2*t-r-δ) (2-2*t-5*r-δ)
    have h₂ := min_le_right (1-2*t-r-δ) (2-2*t-5*r-δ)
    exact ⟨by linarith, by linarith, by linarith⟩

/-- If a fixed column meets the analytic region, the two other columns
absorb an entire tail satisfying the squared-factor bounds. -/
theorem place_tail_fix_middle {δ t q r s L : ℝ} (h : SieveColumns δ t q r s) (hδ : 0 ≤ δ)
    (hL : L ≤ min (1+r) (2-3*r)/2 - 2*δ) (T : List ℝ)
    (hT : ∀ k : ℕ, k < T.length →
      2*(T[k]?.getD 0) + (T.take k).sum ≤ L - (q+r+s))
    (h0 : ∀ x ∈ T, 0 ≤ x) :
    ∃ A B : List ℝ, T.Perm (A ++ B) ∧ SieveColumns δ t (q+A.sum) r (s+B.sum) := by
  obtain ⟨Q,S,hq,hs,hL,hshape⟩ := capacity_fix_middle h hδ hL
  obtain ⟨A,B,hperm,hA,hB⟩ := place_tail T Q S q s hq hs
    (fun k hk => by linarith [hT k hk]) h0
  exact ⟨A,B,hperm,left_columns hshape hA le_rfl hB⟩

theorem capacity_fix_last {δ t q r s L : ℝ} (h : SieveColumns δ t q r s) (hδ : 0 ≤ δ)
    (hL : L ≤ min (1-t-s) ((2+3*t+3*s)/5) - 2*δ) :
    ∃ Q R : ℝ, q ≤ Q ∧ r ≤ R ∧ L ≤ Q+R+s ∧ SieveColumns δ t Q R s := by
  refine ⟨t-δ, min (1-2*t-2*s-δ) ((2-2*t-2*s-δ)/5), ?_, ?_, ?_, ?_⟩
  · exact le_sub_iff_add_le.mpr h.1
  · rw [le_min_iff]
    exact ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
  · have h₁ := hL.trans (sub_le_sub_right (min_le_left _ _) _)
    have h₂ := hL.trans (sub_le_sub_right (min_le_right _ _) _)
    rcases le_total (1-2*t-2*s-δ) ((2-2*t-2*s-δ)/5) with h'|h'
    · rw [min_eq_left h']; linarith
    · rw [min_eq_right h']; linarith
  · have h₁ := min_le_left (1-2*t-2*s-δ) ((2-2*t-2*s-δ)/5)
    have h₂ := min_le_right (1-2*t-2*s-δ) ((2-2*t-2*s-δ)/5)
    exact ⟨by linarith,by linarith,by linarith⟩

theorem capacity_fix_first {δ t q r s L : ℝ} (h : SieveColumns δ t q r s) (hδ : 0 ≤ δ)
    (hL : L ≤ q + min ((1+r)/2-t) ((2-2*t+3*s)/5) - 2*δ) :
    ∃ R S : ℝ, r ≤ R ∧ s ≤ S ∧ L ≤ q+R+S ∧
      ∀ r' s', r ≤ r' → s ≤ s' → r'+s' ≤ R+S → SieveColumns δ t q r' s' := by
  let e := min ((1-2*t-r-2*s-δ)/2) ((2-2*t-5*r-2*s-δ)/5)
  have he : 0 ≤ e := le_min (by linarith [h.2.1]) (by linarith [h.2.2])
  have h₁ := min_le_left ((1-2*t-r-2*s-δ)/2) ((2-2*t-5*r-2*s-δ)/5)
  have h₂ := min_le_right ((1-2*t-r-2*s-δ)/2) ((2-2*t-5*r-2*s-δ)/5)
  refine ⟨r+e,s,by linarith,le_rfl,?_,?_⟩
  · have hprice₁ := hL.trans (sub_le_sub_right (add_le_add_right (min_le_left _ _) q) _)
    have hprice₂ := hL.trans (sub_le_sub_right (add_le_add_right (min_le_right _ _) q) _)
    dsimp [e]
    rcases le_total ((1-2*t-r-2*s-δ)/2) ((2-2*t-5*r-2*s-δ)/5) with h'|h'
    · rw [min_eq_left h']; linarith
    · rw [min_eq_right h']; linarith
  · intro r' s' hr' hs' ht'
    dsimp [e] at ht'
    exact ⟨h.1,by linarith,by linarith⟩

/-- The first and middle columns absorb all prime factors when the
short column is near exponent three eighths. -/
theorem place_tail_two_near_three_eighths {δ t L : ℝ} (hδ : 0 ≤ δ)
    (hQ : δ ≤ t) (hR : t ≤ L)
    (hL₁ : L ≤ 1-t-2*δ) (hL₂ : L ≤ (2+3*t)/5-2*δ)
    (T : List ℝ)
    (hT : ∀ k : ℕ, k < T.length →
      2*(T[k]?.getD 0) + (T.take k).sum ≤ L)
    (h0 : ∀ x ∈ T, 0 ≤ x) :
    ∃ A B : List ℝ, T.Perm (A ++ B) ∧ SieveColumns δ t A.sum B.sum 0 := by
  let Q := t-δ
  let R := L-t+δ
  obtain ⟨A,B,hperm,hA,hB⟩ := place_tail T Q R 0 0
    (by dsimp [Q]; linarith) (by dsimp [R]; linarith)
    (fun k hk => by dsimp [Q,R]; linarith [hT k hk]) h0
  refine ⟨A,B,hperm,left_columns (Q := Q) (R := R) ?_ ?_ ?_ le_rfl⟩
  · unfold SieveColumns
    dsimp [Q,R]
    exact ⟨by linarith,by linarith,by linarith⟩
  · simpa using hA
  · simpa using hB

end ChenTriangle

end PartSievePacking

section PartSieveCapacityFirst

namespace ChenTriangle
noncomputable section

/-- Optimized total capacity when the first column has its final value. -/
def firstCapacity (δ t q r s : ℝ) : ℝ :=
  q + min (5/8-t-δ/2) (min (1-t-3*r/2-δ/2) (1-2*t-s-δ))

/-- An exact test for extending the last two columns to level L.
The middle column can be taken at its smallest feasible value. -/
theorem first_capacity_iff {δ t q r s L : ℝ} (h : SieveColumns δ t q r s) :
    L ≤ firstCapacity δ t q r s ↔
    ∃ R S, r ≤ R ∧ s ≤ S ∧ L ≤ q+R+S ∧ SieveColumns δ t q R S := by
  unfold firstCapacity
  rw [← sub_le_iff_le_add',le_min_iff,le_min_iff]
  obtain ⟨hq,hu,hv⟩ := h
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    let R := max r (2*(L-q)-(1-2*t-δ))
    have hr : r ≤ R := le_max_left _ _
    have hR : 2*(L-q)-(1-2*t-δ) ≤ R := le_max_right _ _
    have h₄ : 2*t+R+2*s+δ ≤ 1 := by
      dsimp [R]
      rcases le_total r (2*(L-q)-(1-2*t-δ)) with h|h
      · rw [max_eq_right h]
        linarith
      rw [max_eq_left h]
      linarith
    have h₅ : 2*t+5*R+2*s+δ ≤ 2 := by
      dsimp [R]
      rcases le_total r (2*(L-q)-(1-2*t-δ)) with h|h
      · rw [max_eq_right h]
        linarith
      rw [max_eq_left h]
      linarith
    have h₆ : 2*t+5*R+2*(L-q-R)+δ ≤ 2 := by
      dsimp [R]
      rcases le_total r (2*(L-q)-(1-2*t-δ)) with h|h
      · rw [max_eq_right h]
        linarith
      rw [max_eq_left h]
      linarith
    refine ⟨R,max s (L-q-R),hr,le_max_left _ _,?_,hq,?_,?_⟩
    · linarith [le_max_right s (L-q-R)]
    · rcases le_total s (L-q-R) with h|h
      · rw [max_eq_right h]
        linarith
      rw [max_eq_left h]
      exact h₄
    · rcases le_total s (L-q-R) with h|h
      · rw [max_eq_right h]
        exact h₆
      rw [max_eq_left h]
      exact h₅
  · rintro ⟨R,S,hr,hs,hL,_,hR,hS⟩
    exact ⟨by linarith,by linarith,by linarith⟩

/-- A Rosser tail attaining that level can be put into the two free columns. -/
theorem place_tail_fix_first {δ t q r s L : ℝ} (h : SieveColumns δ t q r s)
    (hL : L ≤ firstCapacity δ t q r s) (T : List ℝ)
    (hT : ∀ k : ℕ, k < T.length →
      2*(T[k]?.getD 0) + (T.take k).sum ≤ L-(q+r+s))
    (h0 : ∀ x ∈ T, 0 ≤ x) :
    ∃ A B : List ℝ, T.Perm (A ++ B) ∧ SieveColumns δ t q (r+A.sum) (s+B.sum) := by
  obtain ⟨R,S,hr,hs,hsum,hfit⟩ := (first_capacity_iff h).mp hL
  obtain ⟨A,B,hperm,hA,hB⟩ := place_tail T R S r s hr hs
    (fun k hk => (hT k hk).trans (by linarith)) h0
  exact ⟨A,B,hperm,left_columns hfit le_rfl hA hB⟩

end
end ChenTriangle

end PartSieveCapacityFirst

section PartSieveFinPartition

open Finset

namespace ChenTriangle

private theorem lift_perm_map {α β : Type*} [DecidableEq α] (f : α → β)
    {l : List α} {u : List β} (h : (l.map f).Perm u) :
    ∃ v : List α, l.Perm v ∧ v.map f = u := by
  induction u generalizing l with
  | nil =>
    have hl : l.length = 0 := by simpa only [List.length_map,List.length_nil] using h.length_eq
    rw [List.eq_nil_of_length_eq_zero hl]
    exact ⟨[],List.Perm.nil,rfl⟩
  | cons y u ih =>
    have hymem : y ∈ l.map f := h.mem_iff.mpr (List.mem_cons_self)
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hymem
    have hd := List.perm_cons_erase ha
    have hp := (hd.map f).symm.trans h
    have hp' : ((l.erase a).map f).Perm u := by
      rw [List.map_cons,he] at hp
      exact hp.cons_inv
    obtain ⟨v,hv,hv'⟩ := ih hp'
    exact ⟨a::v,hd.trans (hv.cons a),by rw [List.map_cons,he,hv']⟩

/-- Lift a permutation of exponent values to a partition of their distinct
source indices. Repeated values in the list remain distinct indices. -/
theorem list_perm_fin_partition {n : ℕ} {f : Fin n → ℝ} {a b c : List ℝ}
    (h : (List.ofFn f).Perm (a++b++c)) :
    ∃ L R S : Finset (Fin n),
      L ∪ (R ∪ S) = univ ∧ Disjoint L (R ∪ S) ∧ Disjoint R S ∧
      (∑ j ∈ L, f j) = a.sum ∧ (∑ j ∈ R, f j) = b.sum ∧ (∑ j ∈ S, f j) = c.sum := by
  classical
  have hp : ((List.finRange n).map f).Perm (a++b++c) := by
    simpa only [← List.ofFn_id,List.map_ofFn,Function.comp_id] using h
  obtain ⟨v,hv,hm⟩ := lift_perm_map f hp
  have hm' : v.map f = a++(b++c) := by simpa only [List.append_assoc] using hm
  obtain ⟨p,w,rfl,hp,hw⟩ := List.map_eq_append_iff.mp hm'
  obtain ⟨q,r,rfl,hq,hr⟩ := List.map_eq_append_iff.mp hw
  have hnodup : (p++(q++r)).Nodup := hv.nodup_iff.mp (List.nodup_finRange n)
  obtain ⟨hnp,hnqr,hpqr⟩ := List.nodup_append'.mp hnodup
  obtain ⟨hnq,hnr,hqr⟩ := List.nodup_append'.mp hnqr
  refine ⟨p.toFinset,q.toFinset,r.toFinset,?_,?_,?_,?_,?_,?_⟩
  · rw [← List.toFinset_append,← List.toFinset_append,← List.toFinset_eq_of_perm _ _ hv,List.toFinset_finRange]
  · rw [← List.toFinset_append,List.disjoint_toFinset_iff_disjoint]
    exact hpqr
  · exact List.disjoint_toFinset_iff_disjoint.mpr hqr
  · rw [List.sum_toFinset _ hnp,hp]
  · rw [List.sum_toFinset _ hnq,hq]
  · rw [List.sum_toFinset _ hnr,hr]

end ChenTriangle

end PartSieveFinPartition

section PartSieveLayerShape

namespace ChenTriangle

/-- The interval of middle column sizes giving total capacity at least L. -/
def LayerR (L r : ℝ) : Prop :=
  2*L-1 ≤ r ∧ r ≤ 2*(1-L)/3

/-- Tests that depend on the first three sieve exponents alone. -/
def LayerX (L x y z : ℝ) : Prop :=
  LayerR L x ∨ LayerR L (x+y) ∨ LayerR L (x+z) ∨
    LayerR L (y+z) ∨ LayerR L (x+y+z)

/-- The short source interval when the first column is fixed at q. -/
def LayerQ (L q t : ℝ) : Prop :=
  q ≤ t ∧ t ≤ min (q+(5/8-L)) ((q+1-L)/2)

/-- Source tests depending only on p = x+y and z. -/
def LayerT (L p z t : ℝ) : Prop :=
  ((5*L-2)/3 ≤ t ∧ t ≤ min (1-L) (1/2-p/4)) ∨
  (max p ((5*L-2)/3) ≤ t ∧ t ≤ 1-L) ∨
  ((5*L-2)/3 ≤ t+z ∧ t+z ≤ min (1-L) (1/2-p/4)) ∨
  LayerQ L p t ∨ LayerQ L (p+z) t

/-- A successful assignment identifies the three subproducts and a column
which can stay fixed while the other two receive the remaining factors. -/
def LayerSeed (L t : ℝ) (F : List ℝ) : Prop :=
  ∃ A B C : List ℝ, F.Perm (A++B++C) ∧ SieveColumns 0 t A.sum B.sum C.sum ∧
    (L ≤ min (1+B.sum) (2-3*B.sum)/2 ∨
      L ≤ min (1-t-C.sum) ((2+3*t+3*C.sum)/5) ∨
      L ≤ firstCapacity 0 t A.sum B.sum C.sum)

def LayerAssignment (L x y z t : ℝ) : Prop := LayerSeed L t [x,y,z]

/-- The common domain of the three sieve factors. -/
structure LayerDomain (L x y z : ℝ) : Prop where
  lo : 4/7 ≤ L
  hi : L ≤ 5/8
  order₁ : y ≤ x
  order₂ : z ≤ y
  nonneg : 0 ≤ z
  first : x ≤ 5/24
  third : x+y+3*z ≤ L

namespace LayerDomain

variable {L x y z t q r : ℝ}

theorem place_last {F A B C : List ℝ}
    (hp : F.Perm (A++B++C)) (h : SieveColumns 0 t A.sum B.sum C.sum)
    (hl : (5*L-2)/3 ≤ t+C.sum) (hr : t+C.sum ≤ 1-L) :
    LayerSeed L t F :=
  ⟨A,B,C,hp,h,Or.inr (Or.inl (le_min (by linarith) (by linarith)))⟩

private theorem place_flat (h : LayerDomain L x y z) (ht : 2/7 ≤ t)
    (hl : (5*L-2)/3 ≤ t) (hr : t ≤ min (1-L) (1/2-(x+y)/4)) :
    LayerAssignment L x y z t := by
  obtain ⟨_,hd,hxy,hyz,_,hx,hz⟩ := h
  obtain ⟨hr,hp⟩ := le_min_iff.mp hr
  rcases le_total (x+z) t with hxz|hxz
  · apply place_last (F := [x,y,z]) (A := [x,z]) (B := [y]) (C := []) ((List.Perm.swap z y []).cons x)
    · simp only [List.sum_cons,List.sum_nil,add_zero]
      exact ⟨by simpa,by linarith,by linarith⟩
    · simpa using hl
    · simpa using hr
  · apply place_last (F := [x,y,z]) (A := [y,z]) (B := [x]) (C := []) (List.perm_append_singleton x [y,z]).symm
    · simp only [List.sum_cons,List.sum_nil,add_zero]
      exact ⟨by linarith,by linarith,by linarith⟩
    · simpa using hl
    · simpa using hr

theorem place_first {F A B : List ℝ}
    (hp : F.Perm (A++B)) (h : LayerQ L A.sum t)
    (hr : B.sum ≤ 1/4) (hs : A.sum+B.sum ≤ L) :
    LayerSeed L t F := by
  obtain ⟨hq,ht⟩ := h
  obtain ⟨ht,ht'⟩ := le_min_iff.mp ht
  refine ⟨A,B,[],by simpa using hp,?_,Or.inr (Or.inr ?_)⟩
  · simp only [List.sum_nil]
    exact ⟨by linarith,by linarith,by linarith⟩
  · rw [firstCapacity, List.sum_nil, ← sub_le_iff_le_add', le_min_iff, le_min_iff]
    exact ⟨by linarith,by linarith,by linarith⟩

/-- The same first-column criterion covers all four candidate subproducts. -/
theorem of_q (h : LayerDomain L x y z)
    (ht : LayerQ L (x+y) t ∨ LayerQ L (x+y+z) t ∨
      LayerQ L (x+z) t ∨ LayerQ L (y+z) t) :
    LayerAssignment L x y z t := by
  obtain ⟨_,_,hxy,hyz,hz,hx,hxyz⟩ := h
  rcases ht with ht|ht|ht|ht
  · apply place_first (F := [x,y,z]) (A := [x,y]) (B := [z]) (List.Perm.refl _)
    · simpa using ht
    · simp only [List.sum_cons,List.sum_nil,add_zero]; linarith
    · simp only [List.sum_cons,List.sum_nil,add_zero]; linarith
  · apply place_first (F := [x,y,z]) (A := [x,y,z]) (B := []) (List.Perm.refl _)
    · simpa [add_assoc] using ht
    · norm_num
    · simp only [List.sum_cons,List.sum_nil,add_zero]; linarith
  · apply place_first (F := [x,y,z]) (A := [x,z]) (B := [y]) ((List.Perm.swap z y []).cons x)
    · simpa using ht
    · simp only [List.sum_cons,List.sum_nil,add_zero]; linarith
    · simp only [List.sum_cons,List.sum_nil,add_zero]; linarith
  · apply place_first (F := [x,y,z]) (A := [y,z]) (B := [x]) (List.perm_append_singleton x [y,z]).symm
    · simpa using ht
    · simp only [List.sum_cons,List.sum_nil,add_zero]; linarith
    · simp only [List.sum_cons,List.sum_nil,add_zero]; linarith

/-- The five source intervals in the reduced three-dimensional integral. -/
theorem of_t (h : LayerDomain L x y z) (ht : 2/7 ≤ t) (hc : LayerT L (x+y) z t) :
    LayerAssignment L x y z t := by
  rcases hc with ⟨hl,hr⟩|⟨hl,hr⟩|⟨hl,hr⟩|hq|hq
  · exact h.place_flat ht hl hr
  · obtain ⟨hl,hℓ⟩ := max_le_iff.mp hl
    obtain ⟨hd,hd',hxy,hyz,_,_,hz⟩ := h
    apply place_last (F := [x,y,z]) (A := [x,y]) (B := [z]) (C := []) (List.Perm.refl _)
    · simp only [List.sum_cons,List.sum_nil,add_zero]
      exact ⟨by simpa,by linarith,by linarith⟩
    · simpa using hℓ
    · simpa using hr
  · obtain ⟨hr,hp⟩ := le_min_iff.mp hr
    obtain ⟨_,_,hxy,_,_,hx,_⟩ := h
    apply place_last (F := [x,y,z]) (A := [x]) (B := [y]) (C := [z]) (List.Perm.refl _)
    · simp only [List.sum_cons,List.sum_nil,add_zero]
      exact ⟨by linarith,by linarith,by linarith⟩
    · simpa using hl
    · simpa using hr
  · exact h.of_q (Or.inl hq)
  · exact h.of_q (Or.inr (Or.inl hq))

private theorem place_middle (h : LayerDomain L x y z) (ht : 2/7 ≤ t) (ht' : t ≤ 1/3)
    {A B : List ℝ} (hp : [x,y,z].Perm (A++B))
    (hq : A.sum ≤ 2/7) (hb : LayerR L B.sum) :
    LayerAssignment L x y z t := by
  obtain ⟨hl,hr⟩ := hb
  by_cases hv : 2*t+5*B.sum ≤ 2
  · refine ⟨A,B,[],by simpa using hp,?_,Or.inl ?_⟩
    · simp only [List.sum_nil]
      exact ⟨by linarith,by linarith [h.lo],by linarith⟩
    · rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), le_min_iff]
      exact ⟨by linarith,by linarith⟩
  · exact h.place_flat ht (by linarith)
      (le_min (by linarith [h.hi]) (by linarith [h.order₁,h.first]))

/-- Either the chosen middle column fits, or the same source works
with the last column empty. Only the smallest source is needed. -/
theorem of_x (h : LayerDomain L x y z) (ht : 2/7 ≤ t) (ht' : t ≤ 1/3)
    (hc : LayerX L x y z) : LayerAssignment L x y z t := by
  have hd := h.hi
  have hxy := h.order₁
  have hyz := h.order₂
  have hx := h.first
  have hz := h.third
  rcases hc with hc|hc|hc|hc|hc
  · apply h.place_middle ht ht' (A := [y,z]) (B := [x]) (List.perm_append_singleton x [y,z]).symm
    · simp only [List.sum_cons,List.sum_nil,add_zero]; linarith
    · simpa using hc
  · apply h.place_middle ht ht' (A := [z]) (B := [x,y]) (List.perm_append_singleton z [x,y])
    · simp only [List.sum_cons,List.sum_nil,add_zero]; linarith
    · simpa using hc
  · apply h.place_middle ht ht' (A := [y]) (B := [x,z]) (List.Perm.swap y x [z])
    · simp only [List.sum_cons,List.sum_nil,add_zero]; linarith
    · simpa using hc
  · apply h.place_middle ht ht' (A := [x]) (B := [y,z]) (List.Perm.refl _)
    · simp only [List.sum_cons,List.sum_nil,add_zero]; linarith
    · simpa using hc
  · apply h.place_middle ht ht' (A := []) (B := [x,y,z]) (List.Perm.refl _)
    · norm_num
    · simpa [add_assoc] using hc

end LayerDomain

/-- The separable tests together with the two mixed tests. -/
def LayerTest (L x y z a b c : ℝ) : Prop :=
  LayerX L x y z ∨ ∃ t, (t=a ∨ t=b ∨ t=c) ∧
    (LayerT L (x+y) z t ∨ LayerQ L (x+z) t ∨ LayerQ L (y+z) t)

private theorem layer_interleave (A B C U V W : List ℝ) :
    (A++B++C++(U++V++W)).Perm ((A++U)++(B++V)++(C++W)) := by
  have h₁ := (List.perm_append_comm_assoc (B++C) U (V++W)).append_left A
  have h₂ := (List.perm_append_comm_assoc C V W).append_left (A++U++B)
  simp only [List.append_assoc] at h₁ h₂ ⊢
  exact h₁.trans h₂

/-- Extend a initial product certificate through every tail satisfying the square bounds. -/
theorem LayerSeed.place {L t : ℝ} {F : List ℝ} (h : LayerSeed L t F)
    (T : List ℝ) (hT : ∀ k : ℕ, k < T.length →
      2*(T[k]?.getD 0) + (T.take k).sum ≤ L-F.sum)
    (h0 : ∀ w ∈ T, 0 ≤ w) :
    ∃ A B C : List ℝ, (F++T).Perm (A++B++C) ∧ SieveColumns 0 t A.sum B.sum C.sum := by
  obtain ⟨A,B,C,hp,hfit,hcap⟩ := h
  have hsum := hp.sum_eq
  simp only [List.sum_append] at hsum
  have ht (k : ℕ) (hk : k < T.length) :
      2*(T[k]?.getD 0) + (T.take k).sum ≤ L-(A.sum+B.sum+C.sum) := by
    linarith [hT k hk]
  suffices ∃ U V W : List ℝ, T.Perm (U++V++W) ∧
      SieveColumns 0 t (A.sum+U.sum) (B.sum+V.sum) (C.sum+W.sum) by
    obtain ⟨U,V,W,hw,hs⟩ := this
    exact ⟨A++U,B++V,C++W,(hp.append hw).trans (layer_interleave A B C U V W),
      by simpa only [List.sum_append] using hs⟩
  rcases hcap with hm|hl|hf
  · obtain ⟨U,W,hu,hs⟩ := place_tail_fix_middle hfit le_rfl
      (L := L) (by simpa using hm) T ht h0
    exact ⟨U,[],W,by simpa using hu,by simpa using hs⟩
  · obtain ⟨Q,R,hq,hr,hsum',hfit'⟩ := capacity_fix_last hfit le_rfl
      (L := L) (by simpa using hl)
    obtain ⟨U,V,hu,hU,hV⟩ := place_tail T Q R A.sum B.sum hq hr
      (fun k hk => by linarith [ht k hk]) h0
    exact ⟨U,V,[],by simpa using hu,by simpa using left_columns hfit' hU hV le_rfl⟩
  · obtain ⟨V,W,hv,hs⟩ := place_tail_fix_first hfit hf T ht h0
    exact ⟨[],V,W,by simpa using hv,by simpa using hs⟩

theorem LayerAssignment.place {L x y z t : ℝ} (h : LayerAssignment L x y z t)
    (T : List ℝ) (hT : ∀ k : ℕ, k < T.length →
      2*(T[k]?.getD 0) + (T.take k).sum ≤ L-(x+y+z))
    (h0 : ∀ w ∈ T, 0 ≤ w) :
    ∃ A B C : List ℝ, (x::y::z::T).Perm (A++B++C) ∧ SieveColumns 0 t A.sum B.sum C.sum := by
  apply LayerSeed.place (F := [x,y,z]) h T _ h0
  simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using hT

/-- Closed endpoints suffice. A common dilation of the sieve exponents
gives strictly positive margins even when the source stays fixed. -/
theorem SieveColumns.contract {ρ t q r s : ℝ} (h : SieveColumns 0 t q r s)
    (hlo : 2/7 ≤ t) (hhi : t ≤ 3/7) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    SieveColumns (ρ/7) t ((1-ρ)*q) ((1-ρ)*r) ((1-ρ)*s) := by
  have hρ₀ := sub_nonneg.mpr hρ'
  refine ⟨?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left h.1 hρ₀,mul_le_mul_of_nonneg_left hlo hρ]
  · linarith [mul_le_mul_of_nonneg_left h.2.1 hρ₀,mul_le_mul_of_nonneg_left hhi hρ]
  · linarith [mul_le_mul_of_nonneg_left h.2.2 hρ₀,mul_le_mul_of_nonneg_left hhi hρ]

/-- Choose a source and a initial product assignment. No ordering on the three
source exponents is required. -/
theorem LayerTest.assignment {L x y z a b c : ℝ} (h : LayerTest L x y z a b c)
    (hd : LayerDomain L x y z) (ha : 2/7 ≤ a) (hb : 2/7 ≤ b) (hc : 2/7 ≤ c)
    (hs : a+b+c = 1) :
    ∃ t, (t=a ∨ t=b ∨ t=c) ∧ 2/7 ≤ t ∧ t ≤ 3/7 ∧ LayerAssignment L x y z t := by
  rcases h with h|⟨t,ht,htest⟩
  · rcases le_total a (1/3) with h₁|h₁
    · exact ⟨a,Or.inl rfl,ha,by linarith,hd.of_x ha h₁ h⟩
    rcases le_total b (1/3) with h₂|h₂
    · exact ⟨b,Or.inr (Or.inl rfl),hb,by linarith,hd.of_x hb h₂ h⟩
    exact ⟨c,Or.inr (Or.inr rfl),hc,by linarith,hd.of_x hc (by linarith) h⟩
  · have hlo : 2/7 ≤ t := by rcases ht with rfl|rfl|rfl <;> linarith
    have hhi : t ≤ 3/7 := by rcases ht with rfl|rfl|rfl <;> linarith
    refine ⟨t,ht,hlo,hhi,?_⟩
    rcases htest with hu|hu
    · exact hd.of_t hlo hu
    exact hd.of_q (Or.inr (Or.inr hu))

theorem LayerSeed.partition {L t ρ : ℝ} {F : List ℝ} (hfit : LayerSeed L t F)
    (hlo : 2/7 ≤ t) (hhi : t ≤ 3/7) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (T : List ℝ) (hT : ∀ k : ℕ, k < T.length →
      2*(T[k]?.getD 0) + (T.take k).sum ≤ L-F.sum)
    (h0 : ∀ w ∈ T, 0 ≤ w) {n : ℕ} {f : Fin n → ℝ}
    (hp : (List.ofFn f).Perm (F++T)) :
    ∃ A B C : Finset (Fin n),
      A ∪ (B ∪ C) = Finset.univ ∧ Disjoint A (B ∪ C) ∧ Disjoint B C ∧
      SieveColumns (ρ/7) t (∑ i ∈ A, (1-ρ)*f i) (∑ i ∈ B, (1-ρ)*f i)
        (∑ i ∈ C, (1-ρ)*f i) := by
  obtain ⟨U,V,W,hw,hcol⟩ := hfit.place T hT h0
  obtain ⟨A,B,C,hA,hB,hC,he₁,he₂,he₃⟩ := list_perm_fin_partition (hp.trans hw)
  refine ⟨A,B,C,hA,hB,hC,?_⟩
  rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,he₁,he₂,he₃]
  exact hcol.contract hlo hhi hρ hρ'

/-- A certificate on normalized sieve exponents yields a disjoint partition
of the original indices, with a uniform margin on the contracted weights. -/
theorem LayerTest.partition {L x y z a b c ρ : ℝ} (h : LayerTest L x y z a b c)
    (hd : LayerDomain L x y z) (ha : 2/7 ≤ a) (hb : 2/7 ≤ b) (hc : 2/7 ≤ c)
    (hs : a+b+c = 1) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (T : List ℝ) (hT : ∀ k : ℕ, k < T.length →
      2*(T[k]?.getD 0) + (T.take k).sum ≤ L-(x+y+z))
    (h0 : ∀ w ∈ T, 0 ≤ w) {n : ℕ} {f : Fin n → ℝ}
    (hp : (List.ofFn f).Perm (x::y::z::T)) :
    ∃ (t : ℝ) (A B C : Finset (Fin n)), (t=a ∨ t=b ∨ t=c) ∧
      A ∪ (B ∪ C) = Finset.univ ∧ Disjoint A (B ∪ C) ∧ Disjoint B C ∧
      SieveColumns (ρ/7) t (∑ i ∈ A, (1-ρ)*f i) (∑ i ∈ B, (1-ρ)*f i)
        (∑ i ∈ C, (1-ρ)*f i) := by
  obtain ⟨t,ht,hlo,hhi,hfit⟩ := h.assignment hd ha hb hc hs
  have ht' : ∀ k : ℕ, k < T.length →
      2*(T[k]?.getD 0) + (T.take k).sum ≤ L-[x,y,z].sum := by
    simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using hT
  obtain ⟨A,B,C,hres⟩ := LayerSeed.partition hfit hlo hhi hρ hρ' T ht' h0 hp
  exact ⟨t,A,B,C,ht,hres⟩

end ChenTriangle

end PartSieveLayerShape

section PartSieveFourthShape

namespace ChenTriangle

/-- The fourth middle-column test retains room for the full complement
in the smallest source column. The argument P includes the fourth factor. -/
def FourthR (L P r : ℝ) : Prop :=
  max (2*L-1) (P-2/7) ≤ r ∧ r ≤ 2*(1-L)/3

/-- The seven new middle columns contain the fourth factor. -/
def FourthX (L x y z w : ℝ) : Prop :=
  let P := x+y+z+w
  FourthR L P (x+w) ∨ FourthR L P (y+w) ∨ FourthR L P (z+w) ∨
    FourthR L P (x+y+w) ∨ FourthR L P (x+z+w) ∨
    FourthR L P (y+z+w) ∨ FourthR L P P

/-- Four new source intervals independent of x and y at fixed p = x+y. -/
def FourthT (L p z w t : ℝ) : Prop :=
  ((5*L-2)/3 ≤ t+w ∧ t+w ≤ min (1-L) (1/2-p/4)) ∨
  ((5*L-2)/3 ≤ t+(z+w) ∧ t+(z+w) ≤ min (1-L) (1/2-p/4)) ∨
  LayerQ L (p+w) t ∨ LayerQ L (p+z+w) t

def FourthTest (L x y z w a b c : ℝ) : Prop :=
  FourthX L x y z w ∨ ∃ t, (t=a ∨ t=b ∨ t=c) ∧ FourthT L (x+y) z w t

namespace LayerDomain

variable {L x y z w t : ℝ}

private theorem fourth_fix_x (h : LayerDomain L x y z)
    (ht' : t ≤ 1/3) (hx : 2*L-1 ≤ x) (hq : y+z+w ≤ t) :
    LayerSeed L t [x,y,z,w] := by
  refine ⟨[y,z,w],[x],[],(List.perm_append_singleton x [y,z,w]).symm,?_,Or.inl ?_⟩
  · simp only [List.sum_cons,List.sum_nil,add_zero]
    exact ⟨by linarith,by linarith [h.first],by linarith [h.first]⟩
  · simp only [List.sum_cons,List.sum_nil,add_zero]
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), le_min_iff]
    exact ⟨by linarith,by linarith [h.first,h.hi]⟩

/-- If the middle column fails the last dispersion constraint, exchange the
two occupied columns. If both fail, x alone works as middle column. -/
private theorem fourth_middle (h : LayerDomain L x y z) (hw : w ≤ z)
    (ht : 2/7 ≤ t) (ht' : t ≤ 1/3) {A B : List ℝ}
    (hp : [x,y,z,w].Perm (A++B)) (hr : FourthR L (x+y+z+w) B.sum) :
    LayerSeed L t [x,y,z,w] := by
  have hsum := hp.sum_eq
  simp only [List.sum_cons,List.sum_nil,add_zero,List.sum_append] at hsum
  obtain ⟨hl,hu⟩ := hr
  obtain ⟨hl,hq⟩ := max_le_iff.mp hl
  by_cases hB : 2*t+5*B.sum ≤ 2
  · refine ⟨A,B,[],by simpa using hp,?_,Or.inl ?_⟩
    · simp only [List.sum_nil]
      exact ⟨by linarith,by linarith [h.lo],by linarith⟩
    · rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), le_min_iff]
      exact ⟨by linarith,by linarith⟩
  by_cases hA : 2*t+5*A.sum ≤ 2
  · apply place_last (A := B) (B := A) (C := []) (by simpa using hp.trans List.perm_append_comm)
    · simp only [List.sum_nil]
      exact ⟨by linarith [h.lo],by linarith,by linarith⟩
    · simp only [List.sum_nil]; linarith
    · simp only [List.sum_nil]; linarith [h.hi]
  · have hx := h.order₁
    have hz := h.third
    exact h.fourth_fix_x ht' (by linarith) (by linarith)

/-- All seven middle-column placements. -/
theorem fourth_of_x (h : LayerDomain L x y z) (hw : w ≤ z)
    (ht : 2/7 ≤ t) (ht' : t ≤ 1/3) (hc : FourthX L x y z w) :
    LayerSeed L t [x,y,z,w] := by
  rcases hc with hc|hc|hc|hc|hc|hc|hc
  · apply h.fourth_middle hw ht ht' (A := [y,z]) (B := [x,w])
      ((List.perm_append_singleton x [y,z]).symm.append_right [w])
    simpa using hc
  · apply h.fourth_middle hw ht ht' (A := [x,z]) (B := [y,w])
      ((List.Perm.swap z y [w]).cons x)
    simpa using hc
  · apply h.fourth_middle hw ht ht' (A := [x,y]) (B := [z,w]) (List.Perm.refl _)
    simpa using hc
  · apply h.fourth_middle hw ht ht' (A := [z]) (B := [x,y,w])
      ((List.perm_append_singleton z [x,y]).append_right [w])
    simpa [add_assoc] using hc
  · apply h.fourth_middle hw ht ht' (A := [y]) (B := [x,z,w]) (List.Perm.swap y x [z,w])
    simpa [add_assoc] using hc
  · apply h.fourth_middle hw ht ht' (A := [x]) (B := [y,z,w]) (List.Perm.refl _)
    simpa [add_assoc] using hc
  · apply h.fourth_middle hw ht ht' (A := []) (B := [x,y,z,w]) (List.Perm.refl _)
    simpa [add_assoc] using hc

private theorem fourth_last (h : LayerDomain L x y z) (hw : w ≤ z) (ht : 2/7 ≤ t)
    (hl : (5*L-2)/3 ≤ t+w) (hu : t+w ≤ min (1-L) (1/2-(x+y)/4)) :
    LayerSeed L t [x,y,z,w] := by
  obtain ⟨hu,hp⟩ := le_min_iff.mp hu
  have hxy := h.order₁
  have hyz := h.order₂
  have hx := h.first
  have hz := h.third
  have hd := h.hi
  rcases le_total (x+z) t with hxz|hxz
  · apply place_last (A := [x,z]) (B := [y]) (C := [w]) ((List.Perm.swap z y [w]).cons x)
    · simp only [List.sum_cons,List.sum_nil,add_zero]
      exact ⟨by linarith,by linarith,by linarith⟩
    · simpa using hl
    · simpa using hu
  rcases le_total (2*(t+w)+x) 1 with htx|htx
  · apply place_last (A := [y,z]) (B := [x]) (C := [w])
      ((List.perm_append_singleton x [y,z]).symm.append_right [w])
    · simp only [List.sum_cons,List.sum_nil,add_zero]
      exact ⟨by linarith,by linarith,by linarith⟩
    · simpa using hl
    · simpa using hu
  · exact h.fourth_fix_x (by linarith) (by linarith) (by linarith)

/-- All new source intervals can be used with their closed endpoints. -/
theorem fourth_of_t (h : LayerDomain L x y z) (hw : w ≤ z) (ht : 2/7 ≤ t)
    (hc : FourthT L (x+y) z w t) : LayerSeed L t [x,y,z,w] := by
  have hxy := h.order₁
  have hyz := h.order₂
  have hx := h.first
  have hz := h.third
  have hz₀ := h.nonneg
  rcases hc with ⟨hl,hu⟩|⟨hl,hu⟩|hc|hc
  · exact h.fourth_last hw ht hl hu
  · obtain ⟨hu,hp⟩ := le_min_iff.mp hu
    apply place_last (A := [x]) (B := [y]) (C := [z,w]) (List.Perm.refl _)
    · simp only [List.sum_cons,List.sum_nil,add_zero]
      exact ⟨by linarith,by linarith,by linarith⟩
    · simpa using hl
    · simpa using hu
  · apply place_first (A := [x,y,w]) (B := [z]) (((List.Perm.swap w z []).cons y).cons x)
    · simpa [add_assoc] using hc
    · simp only [List.sum_cons,List.sum_nil,add_zero]; linarith
    · simp only [List.sum_cons,List.sum_nil,add_zero]; linarith
  · apply place_first (A := [x,y,z,w]) (B := []) (List.Perm.refl _)
    · simpa [add_assoc] using hc
    · norm_num
    · simp only [List.sum_cons,List.sum_nil,add_zero]; linarith

end LayerDomain

theorem FourthTest.assignment {L x y z w a b c : ℝ} (h : FourthTest L x y z w a b c)
    (hd : LayerDomain L x y z) (hw : w ≤ z)
    (ha : 2/7 ≤ a) (hb : 2/7 ≤ b) (hc : 2/7 ≤ c) (hs : a+b+c = 1) :
    ∃ t, (t=a ∨ t=b ∨ t=c) ∧ 2/7 ≤ t ∧ t ≤ 3/7 ∧ LayerSeed L t [x,y,z,w] := by
  rcases h with h|⟨t,ht,htest⟩
  · rcases le_total a (1/3) with h₁|h₁
    · exact ⟨a,Or.inl rfl,ha,by linarith,hd.fourth_of_x hw ha h₁ h⟩
    rcases le_total b (1/3) with h₂|h₂
    · exact ⟨b,Or.inr (Or.inl rfl),hb,by linarith,hd.fourth_of_x hw hb h₂ h⟩
    exact ⟨c,Or.inr (Or.inr rfl),hc,by linarith,hd.fourth_of_x hw hc (by linarith) h⟩
  · have hlo : 2/7 ≤ t := by rcases ht with rfl|rfl|rfl <;> linarith
    have hhi : t ≤ 3/7 := by rcases ht with rfl|rfl|rfl <;> linarith
    exact ⟨t,ht,hlo,hhi,hd.fourth_of_t hw hlo htest⟩

/-- A certificate on normalized sieve exponents yields a disjoint partition
of the original indices, with a uniform margin on the contracted weights. -/
theorem FourthTest.partition {L x y z w a b c ρ : ℝ} (h : FourthTest L x y z w a b c)
    (hd : LayerDomain L x y z) (hw : w ≤ z)
    (ha : 2/7 ≤ a) (hb : 2/7 ≤ b) (hc : 2/7 ≤ c)
    (hs : a+b+c = 1) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (T : List ℝ) (hT : ∀ k : ℕ, k < T.length →
      2*(T[k]?.getD 0) + (T.take k).sum ≤ L-(x+y+z+w))
    (h0 : ∀ w ∈ T, 0 ≤ w) {n : ℕ} {f : Fin n → ℝ}
    (hp : (List.ofFn f).Perm (x::y::z::w::T)) :
    ∃ (t : ℝ) (A B C : Finset (Fin n)), (t=a ∨ t=b ∨ t=c) ∧
      A ∪ (B ∪ C) = Finset.univ ∧ Disjoint A (B ∪ C) ∧ Disjoint B C ∧
      SieveColumns (ρ/7) t (∑ i ∈ A, (1-ρ)*f i) (∑ i ∈ B, (1-ρ)*f i)
        (∑ i ∈ C, (1-ρ)*f i) := by
  obtain ⟨t,ht,hlo,hhi,hfit⟩ := h.assignment hd hw ha hb hc hs
  have ht' : ∀ k : ℕ, k < T.length →
      2*(T[k]?.getD 0) + (T.take k).sum ≤ L-[x,y,z,w].sum := by
    simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using hT
  obtain ⟨A,B,C,hres⟩ := LayerSeed.partition hfit hlo hhi hρ hρ' T ht' h0 hp
  exact ⟨t,A,B,C,ht,hres⟩

end ChenTriangle

end PartSieveFourthShape

section PartSieveLayerLevel

namespace ChenTriangle

variable {L M x y z w a b c p q t : ℝ}

theorem LayerR.lower (h : LayerR L x) (hm : M ≤ L) : LayerR M x :=
  ⟨by linarith [h.1],by linarith [h.2]⟩

theorem LayerQ.lower (h : LayerQ L q t) (hm : M ≤ L) : LayerQ M q t := by
  obtain ⟨hq,ht⟩ := h
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ht
  exact ⟨hq,le_min (by linarith) (by linarith)⟩

theorem LayerX.lower (h : LayerX L x y z) (hm : M ≤ L) : LayerX M x y z := by
  rcases h with h|h|h|h|h
  · exact Or.inl (h.lower hm)
  · exact Or.inr (Or.inl (h.lower hm))
  · exact Or.inr (Or.inr (Or.inl (h.lower hm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (h.lower hm))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (h.lower hm))))

private theorem layer_last_lower (hm : M ≤ L)
    (h : (5*L-2)/3 ≤ t ∧ t ≤ min (1-L) (1/2-p/4)) :
    (5*M-2)/3 ≤ t ∧ t ≤ min (1-M) (1/2-p/4) := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h.2
  exact ⟨by linarith [h.1],le_min (by linarith) h₂⟩

theorem LayerT.lower (h : LayerT L p z t) (hm : M ≤ L) : LayerT M p z t := by
  rcases h with h|⟨h,h'⟩|h|h|h
  · exact Or.inl (layer_last_lower hm h)
  · obtain ⟨ht,hp⟩ := max_le_iff.mp h
    exact Or.inr (Or.inl ⟨max_le ht (by linarith),by linarith⟩)
  · exact Or.inr (Or.inr (Or.inl (layer_last_lower hm h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (h.lower hm))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (h.lower hm))))

theorem LayerTest.lower (h : LayerTest L x y z a b c) (hm : M ≤ L) :
    LayerTest M x y z a b c := by
  rcases h with h|⟨t,ht,h⟩
  · exact Or.inl (h.lower hm)
  refine Or.inr ⟨t,ht,?_⟩
  rcases h with h|h|h
  · exact Or.inl (h.lower hm)
  · exact Or.inr (Or.inl (h.lower hm))
  · exact Or.inr (Or.inr (h.lower hm))

/-- The first source interval covers a source of exponent at most a third. -/
theorem LayerTest.base (hx : x ≤ 5/24) (hy : y ≤ x)
    (ha : 2/7 ≤ a) (hb : 2/7 ≤ b) (hc : 2/7 ≤ c) (hs : a+b+c=1) :
    LayerTest (4/7) x y z a b c := by
  have h : ∃ t, (t=a ∨ t=b ∨ t=c) ∧ 2/7 ≤ t ∧ t ≤ 1/3 := by
    rcases le_total a (1/3) with h₁|h₁
    · exact ⟨a,Or.inl rfl,ha,h₁⟩
    rcases le_total b (1/3) with h₂|h₂
    · exact ⟨b,Or.inr (Or.inl rfl),hb,h₂⟩
    exact ⟨c,Or.inr (Or.inr rfl),hc,by linarith⟩
  obtain ⟨t,ht,h₁,h₂⟩ := h
  exact Or.inr ⟨t,ht,Or.inl (Or.inl ⟨by linarith,le_min (by linarith) (by linarith)⟩)⟩

theorem FourthR.lower (h : FourthR L p x) (hm : M ≤ L) : FourthR M p x := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h.1
  exact ⟨max_le (by linarith) h₂,by linarith [h.2]⟩

theorem FourthX.lower (h : FourthX L x y z w) (hm : M ≤ L) : FourthX M x y z w := by
  rcases h with h|h|h|h|h|h|h
  · exact Or.inl (h.lower hm)
  · exact Or.inr (Or.inl (h.lower hm))
  · exact Or.inr (Or.inr (Or.inl (h.lower hm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (h.lower hm))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.lower hm)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.lower hm))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h.lower hm))))))

theorem FourthT.lower (h : FourthT L p z w t) (hm : M ≤ L) : FourthT M p z w t := by
  rcases h with h|h|h|h
  · exact Or.inl (layer_last_lower hm h)
  · exact Or.inr (Or.inl (layer_last_lower hm h))
  · exact Or.inr (Or.inr (Or.inl (h.lower hm)))
  · exact Or.inr (Or.inr (Or.inr (h.lower hm)))

theorem FourthTest.lower (h : FourthTest L x y z w a b c) (hm : M ≤ L) :
    FourthTest M x y z w a b c := by
  rcases h with h|⟨t,ht,h⟩
  · exact Or.inl (h.lower hm)
  exact Or.inr ⟨t,ht,h.lower hm⟩

/-- Lowering the level retains the same partition and the same fixed column. -/
theorem LayerSeed.lower {F : List ℝ} (h : LayerSeed L t F) (hm : M ≤ L) :
    LayerSeed M t F := by
  obtain ⟨A,B,C,hp,hf,hr⟩ := h
  refine ⟨A,B,C,hp,hf,?_⟩
  rcases hr with hr|hr|hr
  · exact Or.inl (hm.trans hr)
  · exact Or.inr (Or.inl (hm.trans hr))
  · exact Or.inr (Or.inr (hm.trans hr))

/-- A single further factor extends the certificate without losing level.
The same column stays fixed, so the argument can be iterated. -/
theorem LayerSeed.extend {F : List ℝ} (h : LayerSeed L t F)
    (hw : 2*w ≤ L-F.sum) : LayerSeed L t (F++[w]) := by
  obtain ⟨A,B,C,hp,hf,hr⟩ := h
  have hsum := hp.sum_eq
  simp only [List.sum_append] at hsum
  have ha : (F++[w]).Perm ((w::A)++B++C) :=
    (List.perm_append_singleton w F).trans (hp.cons w)
  have hb : (F++[w]).Perm (A++(w::B)++C) :=
    ha.trans ((List.perm_middle (a := w) (l₁ := A) (l₂ := B)).symm.append_right C)
  have hc : (F++[w]).Perm (A++B++(w::C)) :=
    ha.trans (List.perm_middle (a := w) (l₁ := A++B) (l₂ := C)).symm
  rcases hr with hr|hr|hr
  · obtain ⟨Q,S,hq,hs,hsum',hf'⟩ := capacity_fix_middle hf le_rfl (L := L) (by simpa using hr)
    rcases le_total (w+A.sum) Q with hQ|hQ
    · exact ⟨_,_,_,ha,left_columns hf' (by simpa using hQ) le_rfl hs,Or.inl hr⟩
    · exact ⟨_,_,_,hc,left_columns hf' hq le_rfl (by rw [List.sum_cons]; linarith),Or.inl hr⟩
  · obtain ⟨Q,R,hq,hr',hsum',hf'⟩ := capacity_fix_last hf le_rfl (L := L) (by simpa using hr)
    rcases le_total (w+A.sum) Q with hQ|hQ
    · exact ⟨_,_,_,ha,left_columns hf' (by simpa using hQ) hr' le_rfl,Or.inr (Or.inl hr)⟩
    · exact ⟨_,_,_,hb,left_columns hf' hq (by rw [List.sum_cons]; linarith) le_rfl,
        Or.inr (Or.inl hr)⟩
  · obtain ⟨R,S,hr',hs,hsum',hf'⟩ := (first_capacity_iff hf).mp hr
    rcases le_total (w+B.sum) R with hR|hR
    · have he : (w::B).sum ≤ R := by simpa using hR
      have hfit := left_columns hf' le_rfl he hs
      exact ⟨_,_,_,hb,hfit,Or.inr (Or.inr ((first_capacity_iff hfit).mpr
        ⟨R,S,he,hs,hsum',hf'⟩))⟩
    · have he : (w::C).sum ≤ S := by rw [List.sum_cons]; linarith
      have hfit := left_columns hf' le_rfl hr' he
      exact ⟨_,_,_,hc,hfit,Or.inr (Or.inr ((first_capacity_iff hfit).mpr
        ⟨R,S,hr',he,hsum',hf'⟩))⟩

/-- A live third leaf admits the unmodified upper weight at every fourth child. -/
theorem LayerAssignment.fourth (h : LayerAssignment L x y z t)
    (hL : x+y+3*z ≤ L) (hw : w ≤ z) : LayerSeed L t [x,y,z,w] := by
  apply LayerSeed.extend (F := [x,y,z]) h (w := w)
  simp only [List.sum_cons,List.sum_nil,add_zero]
  linarith

end ChenTriangle

end PartSieveLayerLevel

section PartSieveLayerRect

namespace ChenTriangle

/-- Separated three-factor test. For fixed p=x+y and z, the source tests
depend on the source alone and the middle test depends on x alone. -/
def LayerRect (L x y z a b c : ℝ) : Prop :=
  LayerX L x y z ∨ ∃ t, (t=a ∨ t=b ∨ t=c) ∧ LayerT L (x+y) z t

variable {L M x y z w a b c : ℝ}

theorem LayerRect.toTest (h : LayerRect L x y z a b c) : LayerTest L x y z a b c := by
  rcases h with h|⟨t,ht,h⟩
  · exact Or.inl h
  exact Or.inr ⟨t,ht,Or.inl h⟩

theorem LayerRect.lower (h : LayerRect L x y z a b c) (hm : M ≤ L) :
    LayerRect M x y z a b c := by
  rcases h with h|⟨t,ht,h⟩
  · exact Or.inl (h.lower hm)
  exact Or.inr ⟨t,ht,h.lower hm⟩

theorem LayerRect.base (hx : x ≤ 5/24) (hy : y ≤ x)
    (ha : 2/7 ≤ a) (hb : 2/7 ≤ b) (hc : 2/7 ≤ c) (hs : a+b+c=1) :
    LayerRect (4/7) x y z a b c := by
  have h : ∃ t, (t=a ∨ t=b ∨ t=c) ∧ 2/7 ≤ t ∧ t ≤ 1/3 := by
    rcases le_total a (1/3) with h₁|h₁
    · exact ⟨a,Or.inl rfl,ha,h₁⟩
    rcases le_total b (1/3) with h₂|h₂
    · exact ⟨b,Or.inr (Or.inl rfl),hb,h₂⟩
    exact ⟨c,Or.inr (Or.inr rfl),hc,by linarith⟩
  obtain ⟨t,ht,h₁,h₂⟩ := h
  exact Or.inr ⟨t,ht,Or.inl ⟨by linarith,le_min (by linarith) (by linarith)⟩⟩

theorem LayerRect.fail_iff :
    ¬ LayerRect L x y z a b c ↔
    ¬ LayerX L x y z ∧ ¬ LayerT L (x+y) z a ∧
      ¬ LayerT L (x+y) z b ∧ ¬ LayerT L (x+y) z c := by
  rw [LayerRect,not_or]
  refine and_congr_right fun _ => ⟨fun h => ?_,?_⟩
  · exact ⟨fun h₁ => h ⟨a,Or.inl rfl,h₁⟩,fun h₂ => h ⟨b,Or.inr (Or.inl rfl),h₂⟩,
      fun h₃ => h ⟨c,Or.inr (Or.inr rfl),h₃⟩⟩
  · rintro ⟨h₁,h₂,h₃⟩ ⟨t,ht,h⟩
    rcases ht with rfl|rfl|rfl <;> contradiction

theorem FourthTest.fail_iff :
    ¬ FourthTest L x y z w a b c ↔
    ¬ FourthX L x y z w ∧ ¬ FourthT L (x+y) z w a ∧
      ¬ FourthT L (x+y) z w b ∧ ¬ FourthT L (x+y) z w c := by
  rw [FourthTest,not_or]
  refine and_congr_right fun _ => ⟨fun h => ?_,?_⟩
  · exact ⟨fun h₁ => h ⟨a,Or.inl rfl,h₁⟩,fun h₂ => h ⟨b,Or.inr (Or.inl rfl),h₂⟩,
      fun h₃ => h ⟨c,Or.inr (Or.inr rfl),h₃⟩⟩
  · rintro ⟨h₁,h₂,h₃⟩ ⟨t,ht,h⟩
    rcases ht with rfl|rfl|rfl <;> contradiction

/-- A valid third-level test at the first live level suffices to keep
the fourth child at that level. -/
theorem LayerRect.fourth (h : LayerRect L x y z a b c)
    (hd : LayerDomain L x y z) (hw : w ≤ z)
    (ha : 2/7 ≤ a) (hb : 2/7 ≤ b) (hc : 2/7 ≤ c) (hs : a+b+c = 1) :
    ∃ t, (t=a ∨ t=b ∨ t=c) ∧ 2/7 ≤ t ∧ t ≤ 3/7 ∧ LayerSeed L t [x,y,z,w] := by
  obtain ⟨t,ht,hlo,hhi,hseed⟩ := h.toTest.assignment hd ha hb hc hs
  exact ⟨t,ht,hlo,hhi,hseed.fourth hd.third hw⟩

end ChenTriangle

end PartSieveLayerRect
