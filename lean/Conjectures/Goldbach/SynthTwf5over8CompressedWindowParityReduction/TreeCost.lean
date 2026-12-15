import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Uniform
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Switching
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.RootGap

section

/-! Only at the third mark can the packing constraint introduce an
additional loss beyond the regular grid. The quantities below are
evaluated at upper endpoints of the prime intervals. -/

noncomputable section
open Finset Filter
open WuChen.Mesh
open WuChen.Ideal (plus minus plus_small minus_first)
open scoped Classical
namespace Compressed.Price
open Compressed.Switch (Marked cost)
variable {g : Grid} {m n j k i d : ℕ} {xs : List ℕ} {R z l ε δ C E K : ℝ}
  {f : Mode} {F : ℕ → ℝ}

variable {a b c r u : ℝ} {s t : ℕ}

def allowance (a : ℝ) := min ((0.99965-a)/2) (0.9943-3*a)

def full (a b c : ℝ) := 0.62459-a-b-c

def short (a b c : ℝ) := 0.99965-a-2*b-3*c

def trimCost (a b c : ℝ) :=
  max 0 (4.196*(b+2*c-0.37506)/(full a b c * short a b c))

def flipCost (a b c : ℝ) :=
  max 0 (3.862/c - 4.18/full a b c)

def extra (a b c : ℝ) :=
  if allowance a < b+2*c then flipCost a b c
  else if 0.37506 < b+2*c then trimCost a b c else 0

lemma extra_nn (a b c : ℝ) : 0 ≤ extra a b c := by
  unfold extra flipCost trimCost
  split
  · exact le_max_left _ _
  split
  · exact le_max_left _ _
  exact le_rfl

structure Triangle (a b c : ℝ) : Prop where
  a₁ : a ≤ 0.21
  ba : b ≤ a
  room : 3*b ≤ 0.62459-a
  cb : c ≤ b
  cp : 0 < c

lemma allowance_min (ha : a ≤ 0.21) : 0.3643 ≤ allowance a := by
  apply le_min <;> linarith

lemma allowance_anti (hab : a ≤ b) : allowance b ≤ allowance a :=
  min_le_min (by linarith) (by linarith)

namespace Triangle
variable (h : Triangle a b c)

include h

lemma bp : 0 < b := h.cp.trans_le h.cb

lemma b₁ : b ≤ 0.1561475 := by linarith only [h.room,h.ba]

lemma free : c ≤ full a b c := by
  unfold full
  linarith only [h.room,h.cb]

lemma fp : 0 < full a b c := h.cp.trans_le h.free

omit h in
lemma tail (hg : b+2*c ≤ allowance a) : c ≤ short a b c := by
  unfold short
  linarith only [(le_min_iff.mp hg).1]

lemma band (he : allowance a < b+2*c ∨ 0.37506 < b+2*c) :
    0.103 ≤ c ∧ 0.12 < b ∧ 0.62459-a-b < 3*c := by
  rcases he with he|he
  · have hs := (allowance_min h.a₁).trans_lt he
    refine ⟨by linarith only [hs,h.b₁],by linarith only [hs,h.cb],?_⟩
    rcases min_lt_iff.mp he with h'|h'
    · linarith only [h',h.ba,h.b₁]
    · linarith only [h',h.a₁,h.b₁]
  · exact ⟨by linarith only [he,h.b₁],by linarith only [he,h.cb],
      by linarith only [he,h.ba,h.cb]⟩

lemma can_pack (hg : b+2*c ≤ allowance a) (h₁ : r ≤ full a b c)
    (h₂ : r ≤ short a b c) : Can id [a,b,c] r := by
  have hu := le_min_iff.mp hg
  unfold full at h₁
  unfold short at h₂
  refine Can.three (M := max 0.3345 (b+2*c)) ?_ ?_ (le_max_right _ _)
    (le_max_left _ _) ?_ ?_ ?_ ?_ <;> simp only [id_eq]
  · linarith only [h.a₁]
  · exact le_max_of_le_left (by linarith only [h.b₁])
  · rcases max_choice (0.3345:ℝ) (b+2*c) with he|he <;> rw [he] <;>
      linarith only [hu.1,h.a₁]
  · rcases max_choice (0.3345:ℝ) (b+2*c) with he|he <;> rw [he] <;>
      linarith only [hu.2,h.a₁]
  · linarith only [h₁]
  · rcases max_choice (0.3345:ℝ) (b+2*c) with he|he <;> rw [he] <;>
      linarith only [h₁,h₂]

lemma trimmed_cost (hg : b+2*c ≤ allowance a) (he : 0.37506 < b+2*c)
    (hk : u ≤ 0.049) :
    4/short a b c + 4/short a b c*u ≤
    4/full a b c + 4/full a b c*u + trimCost a b c := by
  have hp := h.cp.trans_le (tail hg)
  have hf := h.fp
  have hd : full a b c - short a b c = b+2*c-0.37506 := by unfold full short; ring
  rw [← sub_le_iff_le_add']
  refine le_max_of_le_right ?_
  calc
    _ = (4+4*u)*(full a b c - short a b c)/(full a b c*short a b c) := by
      field_simp
    _ ≤ _ := by
      rw [hd]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hk]) (by linarith only [he]))
        (by positivity)

lemma switched_cost (hk : 0.045 ≤ u) :
    3.862/c ≤ 4/full a b c + 4/full a b c*u + flipCost a b c := by
  have hf := h.fp
  refine le_trans ?_ (add_le_add_right (le_max_right _ _) _)
  have hc : 4.18/full a b c ≤ 4/full a b c + 4/full a b c*u := by
    field_simp
    linarith
  linarith only [hc]

end Triangle

lemma Sound.below (hg : Sound g m) : 0.045 ≤ charge g .laterUpper 0 := by
  have h : (4500000000000:ℝ) ≤ (g 0).b := by exact_mod_cast hg.b₀
  simp only [charge,value]
  linarith

lemma Sound.above (hg : Sound g m) : charge g .laterUpper 0 ≤ 0.049 := by
  have h : ((g 0).b:ℝ) ≤ 4900000000000 := by exact_mod_cast hg.b₁
  simp only [charge,value]
  linarith

end Compressed.Price

end
end

section

/-! The upper bound after the third choice of a prime, at the
ordinary charge plus the correction supported on the exceptional band. -/

noncomputable section
open Finset Filter
open WuChen.Mesh
open WuChen.Ideal (plus minus plus_small minus_first)
open scoped Classical
namespace Compressed.Price
open Compressed.Switch (Marked cost)
variable {g : Grid} {m n j k i d : ℕ} {xs : List ℕ} {R z l ε δ C E K : ℝ}
  {f : Mode} {F : ℕ → ℝ}

variable {a b c r u : ℝ} {s t : ℕ}

lemma Later.third (q : Later g m n 20000 C ε) (hg : Sound g m) (hc : 0 ≤ C) (he : 0 ≤ ε)
    (p : Node n [s,t] R z)
    (h : Located g k n i R) (hk : k < m) (hi : 0 < i) (ht : top n i ≤ z)
    (ha : a = top n s) (hb : b = top n t) (hci : c = top n i)
    (hR : R = 0.62459-a-b) (tr : Triangle a b c) :
    Bound n ([s,t]++[i]) true (bot n i) C
      (plusCharge g .laterUpper (g k).back (R-top n i) (bot n i) + extra a b c + ε) := by
  have hr : R-top n i = full a b c := by rw [hR,← hci]; rfl
  have hnext (r : ℝ) (hr₀ : c ≤ r) (hr₁ : r ≤ full a b c) (hr₂ : r ≤ short a b c)
      (hallow : b+2*c ≤ allowance a) (hv : level g (g k).back ≤ max 3 (r/bot n i)) :
      Bound n ([s,t]++[i]) true (bot n i) C
        (plusCharge g .laterUpper (g k).back r (bot n i) + ε) := by
    have h₀ : bottom ≤ c := by rw [hci]; exact h.low.trans (bot_lt n i).le
    have hp := p.next hi h.low ht (h₀.trans hr₀) (hr.symm ▸ hr₁) (by
      change Can id [top n s,top n t,top n i] r
      rw [← ha,← hb,← hci]
      exact tr.can_pack hallow hr₁ hr₂)
    exact q.up hp (hp.cap.trans (by norm_num [bottom])) (h.row.back.trans hk.le) hv
  have hband (hbad : allowance a < b+2*c ∨ 0.37506 < b+2*c) :
      (g k).back = 0 ∧ full a b c ≤ 3*bot n i := by
    have hl : R < 3*top n i := by rw [hR,← hci]; exact (tr.band hbad).2.2
    have hr' := (div_le_iff₀ h.bp).mp h.rat
    exact ⟨h.row.at_zero (lt_of_not_ge fun h₁ => hl.not_ge (h.three h₁)),
      by linarith only [hr,hl,hr',h.bp]⟩
  rw [hr]
  rcases lt_or_ge (allowance a) (b+2*c) with hsw|hallow
  · obtain ⟨hzero,hsmall⟩ := hband (.inl hsw)
    have hh : 3.861/bot n i ≤ 3.862/c := by
      rw [hci]
      have hp := h.bp
      have ht' := h.tp
      field_simp
      linarith only [hp,(div_le_iff₀ hp).mp h.rat]
    refine (p.flip h.low ht h.lower).relax (p.extend h.low ht).hx hc ?_
    rw [extra,ite_eq_left hsw,plusCharge,hzero,plus_small hsmall]
    exact le_add_of_le_of_nonneg (hh.trans (tr.switched_cost hg.below)) he
  rcases lt_or_ge 0.37506 (b+2*c) with hcut|hfree
  · obtain ⟨hzero,hsmall⟩ := hband (.inr hcut)
    have hle : short a b c ≤ full a b c := by unfold short full; linarith
    have hq := hnext _ (Triangle.tail hallow) hle le_rfl hallow (by
      rw [hzero,hg.zero]
      exact le_max_of_le_left (by norm_num))
    refine hq.relax (p.extend h.low ht).hx le_rfl ?_
    rw [extra,ite_eq_right hallow.not_gt,ite_eq_left hcut,plusCharge,plusCharge,hzero,
      plus_small hsmall,plus_small (hle.trans hsmall)]
    exact add_le_add_left (tr.trimmed_cost hallow hcut hg.above) ε
  · rw [extra,ite_eq_right hallow.not_gt,ite_eq_right hfree.not_gt,add_zero]
    exact hnext _ tr.free le_rfl (by unfold short full; linarith) hallow
      (by rw [← hr]; exact h.child_upper hg)

end Compressed.Price

end
end

section

/-! Ranges of the first three marked prime factors. -/

noncomputable section
open Finset Filter
open WuChen.Mesh
open WuChen.Ideal (plus minus plus_small minus_first)
open scoped Classical
namespace Compressed.Price
open Compressed.Switch (Marked cost)
variable {g : Grid} {m n j k i d : ℕ} {xs : List ℕ} {R z l ε δ C E K : ℝ}
  {f : Mode} {F : ℕ → ℝ}

variable {a b c r u : ℝ} {s t : ℕ}

def outer (n : ℕ) := cells n 0.0801 0.21
def middle (n s : ℕ) := cells n bottom (min (bot n s) ((0.62459-top n s)/3))
def inner (n t : ℕ) := cells n bottom (bot n t)

def thirdFee (n s t : ℕ) :=
  ∑ i ∈ inner n t, wt n i * extra (top n s) (top n t) (top n i)
def secondFee (n s : ℕ) :=
  ∑ t ∈ middle n s, wt n t * thirdFee n s t
def totalFee (n : ℕ) := ∑ s ∈ outer n, wt n s * secondFee n s

lemma third_nn (n s t : ℕ) : 0 ≤ thirdFee n s t :=
  sum_nonneg fun _ hi => mul_nonneg (wt_pos bottom_pos (edge_bottom n) hi).le (extra_nn ..)

lemma second_nn (n s : ℕ) : 0 ≤ secondFee n s :=
  sum_nonneg fun _ ht => mul_nonneg (wt_pos bottom_pos (edge_bottom n) ht).le (third_nn ..)

lemma outer_node (hs : s ∈ outer n) :
    Node n [s] (0.62459 - top n s) (bot n s) := by
  obtain ⟨hs',_,hl,hu⟩ := mem_cells.mp hs
  have hb := bot_ge (Switch.edge_start n) hs
  have hp : bottom ≤ bot n s := (by norm_num [bottom] : bottom ≤ 0.0801).trans hb
  refine ⟨⟨by simp,?_,?_,⟨s,by simp,hb⟩⟩,edge_bot hs',hp,(bot_lt n s).le.trans hu,
    ?_,?_,?_,?_,?_⟩
  · simpa using hp
  · simp only [List.mem_singleton,forall_eq]
    linarith
  · simp
  · unfold bottom
    linarith
  · linarith
  · simp [cost]
  · exact Can.one (by simp; linarith) (by simp)

lemma middle_constraints (hs : s ∈ outer n) (ht : t ∈ middle n s) :
    top n s ≤ 0.21 ∧ top n t ≤ top n s ∧ 3*top n t ≤ 0.62459-top n s := by
  obtain ⟨ha,hb⟩ := le_min_iff.mp (mem_cells.mp ht).2.2.2
  exact ⟨(mem_cells.mp hs).2.2.2,ha.trans (bot_lt n s).le,by linarith⟩

lemma middle_node (hs : s ∈ outer n) (ht : t ∈ middle n s) :
    Node n [s,t] (0.62459 - top n s - top n t) (bot n t) := by
  obtain ⟨ha,hba,hb⟩ := middle_constraints hs ht
  have hp := bot_ge (edge_bottom n) ht
  have hh := (mem_cells.mp ht).2.2.1
  refine (outer_node hs).next (mem_cells.mp ht).1 hp
    (le_min_iff.mp (mem_cells.mp ht).2.2.2).1
    (by linarith only [hb,hh,bottom_pos]) le_rfl ?_
  change Can id [top n s,top n t] _
  exact Can.two (by simp; linarith) (by simp; linarith) (by simp)

lemma triangle (hs : s ∈ outer n) (ht : t ∈ middle n s) (hi : i ∈ inner n t) :
    Triangle (top n s) (top n t) (top n i) := by
  obtain ⟨ha,hba,hb⟩ := middle_constraints hs ht
  exact ⟨ha,hba,hb,(mem_cells.mp hi).2.2.2.trans (bot_lt n t).le,
    bottom_pos.trans (mem_cells.mp hi).2.2.1⟩

end Compressed.Price

end
end

section

/-! Summation at the first two levels and the initial cutoff. -/

noncomputable section
open Finset Filter
open WuChen.Mesh
open WuChen.Ideal (plus minus plus_small minus_first)
open scoped Classical
namespace Compressed.Price
open Compressed.Switch (Marked cost)
variable {g : Grid} {m n j k i d : ℕ} {xs : List ℕ} {R z l ε δ C E K : ℝ}
  {f : Mode} {F : ℕ → ℝ}

variable {a b c r u : ℝ} {s t : ℕ}

lemma Later.second (q : Later g m n 20000 C ε) (hg : Sound g m) (hc : 0 ≤ C)
    (hn : Fit n ε) (hs : s ∈ outer n) (ht : t ∈ middle n s)
    (hj : j ≤ m) (hv : level g j ≤ (0.62459-top n s-top n t)/bot n t) :
    Bound n [s,t] false (bot n t) (20000*C+1)
      (minusCharge g .second j (0.62459-top n s-top n t) (bot n t) +
        thirdFee n s t + 20001*ε) := by
  have p := middle_node hs ht
  have hr : 2*bot n t ≤ 0.62459-top n s-top n t := by
    linarith only [bot_lt n t,(middle_constraints hs ht).2.2]
  have hb := (p.at_bottom hn.thin (by linarith [p.low])).down
  have ha := hn.lower (f := .second) (E := 0)
    (F := fun i => extra (top n s) (top n t) (top n i)) hg p.marks.hx
    (edge_bottom n) p.hz le_rfl p.low p.up hr p.cap hj hv hc (by rwa [add_zero])
  simp only [add_zero] at ha
  apply ha
  intro i hi
  obtain ⟨hh,hl⟩ := lower_cell hn.thin (edge_bottom n) le_rfl hr p.cap hv hi
  obtain ⟨hk,h⟩ := hh.locate hg hj hl
  have h₁ := (mem_cells.mp hi).1
  have h₂ := (mem_cells.mp hi).2.2.2
  have hq := q.third hg hc hn.pos.le p h (mem_Ico.mp hk).2 h₁ h₂ rfl rfl rfl rfl
    (triangle hs ht hi)
  rw [add_assoc] at hq ⊢
  exact h.credit (.inl rfl) (p.extend h.low h₂).hx hq

lemma Later.first (q : Later g m n 20000 C ε) (hg : Sound g m) (hc : 0 ≤ C)
    (hn : Fit n ε) (hn' : Fit n (20001*ε)) (hs : s ∈ outer n)
    (hj : j ≤ m) (hv : level g j ≤ max 3 ((0.62459-top n s)/bot n s)) :
    Bound n [s] true (bot n s) (20000*(20000*C+1)+1)
      (plusCharge g .first j (0.62459-top n s) (bot n s) +
        secondFee n s + 20001*(20001*ε)) := by
  have p := outer_node hs
  have hr : 3*bottom ≤ 0.62459-top n s := by
    unfold bottom
    linarith only [(mem_cells.mp hs).2.2.2]
  have hb := (p.at_bottom hn.thin (by linarith [bottom_pos])).up
  have hc' : 0 ≤ 20000*C+1 := by positivity
  apply hn'.upper (f := .first) (F := thirdFee n s) hg p.marks.hx
    p.low p.up hr p.cap hj hv hc' hb
  intro t ht
  obtain ⟨hh,hl⟩ := upper_cell hn.thin p.cap hv ht
  obtain ⟨hk,h⟩ := hh.locate hg hj hl
  have h₃ : 3*top n t ≤ 0.62459-top n s := (middle_constraints hs ht).2.2
  have hq := q.second hg hc hn hs ht (h.back_lt hk) (h.child_index h₃)
  rw [add_assoc] at hq ⊢
  exact h.debit h₃ (.inr rfl) (middle_node hs ht).marks.hx hc'
    (add_nonneg (third_nn ..) hn'.pos.le) hq

def errorScale (C : ℝ) := 20000*(20000*(20000*C+1)+1)+1

lemma Later.start (q : Later g m n 20000 C ε) (hg : Sound g m) (hc : 0 ≤ C)
    (hn : Fit n ε) (hn' : Fit n (20001*ε)) (hn'' : Fit n (20001*(20001*ε))) :
    Bound n [] false 0.21 (errorScale C)
      (minusCharge g .initial 311 0.62459 0.21 + 0.00202 +
        totalFee n + 20001*(20001*(20001*ε))) := by
  have p : Leaf n [] 0.4949 0.0801 := by
    refine ⟨hn.thin.fine,?_,by simp,by simp,by simp,by norm_num,by norm_num,by norm_num,by norm_num⟩
    norm_num [Allows]
  have hb := p.down.relax (by simp) le_rfl Gap.root
  have hr : (2:ℝ)*0.21 ≤ 0.62459 := by norm_num
  have hp : bottom ≤ 0.0801 := by norm_num [bottom]
  have hv : level g 311 ≤ 0.62459/0.21 := by norm_num [level,pt,hg.root]
  have hc' : 0 ≤ 20000*(20000*C+1)+1 := by positivity
  apply hn''.lower (f := .initial) (F := secondFee n) hg (by simp)
    (Switch.edge_start n) (Switch.edge_low n) hp (by norm_num) le_rfl hr
    (by norm_num) hg.init hv hc' hb
  intro s hs
  obtain ⟨hh,hl⟩ := lower_cell hn.thin (Switch.edge_start n) hp hr (by norm_num) hv hs
  obtain ⟨hk,h⟩ := hh.locate hg hg.init hl
  have hq := q.first hg hc hn hn' hs (h.back_lt hk) (h.child_upper hg)
  rw [add_assoc] at hq ⊢
  exact h.credit (.inr (.inl rfl)) (outer_node hs).marks.hx hq

end Compressed.Price

end
end
