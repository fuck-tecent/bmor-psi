import Conjectures.Goldbach.BwSphereMeanSquare.Grid
namespace Sphere
open Finset Real
noncomputable section
variable {b m n N : ℕ} {C X H o l r a d : ℝ}

def Encloses (o C H : ℝ) (m : ℕ) :=
  ∀ x ∈ domain m H, o ≤ x ∧ x ≤ o+4*C*H
def origin (m₀ : ℤ) (C H : ℝ) := (m₀:ℝ)/2 - 2*C*H

lemma digit_sum {m₀ : ℤ} {u : ℕ → ℤ} {A : F} (v : Scale b C X H)
    (hu : (b:ℝ)^n ≤ H) (hd : digits b n u) (hs : A ⊆ spots n) :
    |(target b m₀ u A:ℝ)-m₀| ≤ C*H := by
  have hp : 0 ≤ (b:ℝ)-1 := by linarith [v.b2]
  unfold target
  rw [Int.cast_add,Int.cast_sum,add_sub_cancel_left]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i ∈ A, (b:ℝ)^i*(b-1) := by
      apply sum_le_sum
      intro i hi
      have h : |(u i:ℝ)| ≤ (b:ℝ)-1 := by
        have hh := (Nat.cast_le (α:=ℝ)).mpr (hd i (hs hi)).2
        rw [Nat.cast_sub (by have := v.hb; omega),Nat.cast_one] at hh
        simpa using hh
      rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^i),mul_comm]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ ∑ i ∈ range (n+1), (b:ℝ)^i*(b-1) := by
      exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr
        (Nat.lt_succ_of_le (mem_Icc.mp (hs hi)).2)) (by intros; positivity)
    _ ≤ C*H := by
      rw [← sum_mul,geom_sum_mul,pow_succ]
      nlinarith [mul_le_mul (show (b:ℝ) ≤ C by nlinarith [v.hc,v.b2]) hu
        (by positivity) v.cp.le]

lemma encloses {m₀ : ℤ} {u : ℕ → ℤ} {A : F} (v : Scale b C X H)
    (hu : (b:ℝ)^n ≤ H) (hd : digits b n u) (hs : A ⊆ spots n)
    (hv : Valid C X (target b m₀ u A)) :
    Encloses (origin m₀ C H) C H (target b m₀ u A).natAbs := by
  intro x hx
  have h := (mem_domain.mp hx).2.2
  rw [hv.abs v.xp,abs_le] at h
  have h' := abs_le.mp (digit_sum (m₀:=m₀) v hu hd hs)
  unfold origin
  constructor <;> nlinarith [v.c4,v.hp]

lemma matched (g : Good C X m) (ho : Encloses o C H m) {p : ℕ}
    (hp : (p:ℝ) ∈ domain m H) (ha : a ≤ (p:ℝ)) (hd : (p:ℝ) ≤ d) :
    p ∈ matchP m (clip C X a d) (refBox C X H o) := by
  obtain ⟨h1,h2,_⟩ := mem_domain.mp hp
  have hpm : p ≤ m := by exact_mod_cast (show (p:ℝ) ≤ m by linarith)
  rw [matchP,mem_filter,mem_clip,refBox,mem_clip,Nat.cast_sub hpm]
  exact ⟨⟨h1,by linarith [g.hi],ha,hd⟩,hpm,by linarith,by linarith [g.hi],ho _ (mem_reflect hp)⟩

lemma outer (g : Good C X m) (ho : Encloses o C H m)
    (hl : left m H ≤ l) (hr : r ≤ right m H) (hlr : l ≤ r)
    (ha : a ≤ l) (hd : r ≤ d) :
    let T := matchP m (clip C X a d) (refBox C X H o)
    mass m (pts l r) ≤ mass m T ∧ (T.card:ℝ) ≤ d-a+1 := by
  have hr0 : 0 ≤ r := by linarith [left2 m H]
  constructor
  · apply mass_mono
    intro p hp
    obtain ⟨h1,h2⟩ := (mem_pts hr0).mp hp
    exact matched g ho ⟨hl.trans h1,h2.trans hr⟩ (ha.trans h1) (h2.trans hd)
  · exact (Nat.cast_le.mpr (card_filter_le ..)).trans
      (clip_size (by linarith) le_rfl)

lemma inner (g : Good C X m) (ho : Encloses o C H m)
    (hl : left m H ≤ l) (hr : r ≤ right m H) (hlr : l ≤ r)
    (ha : l ≤ a) (hd : d ≤ r) :
    let T := matchP m (clip C X a d) (refBox C X H o)
    mass m T ≤ mass m (pts l r) ∧ d-a-1 ≤ (T.card:ℝ) := by
  intro T
  have hl0 : 0 ≤ l := by linarith [left2 m H]
  constructor
  · apply mass_mono
    intro p hp
    obtain ⟨h1,h2⟩ := (mem_clip.mp (mem_filter.mp hp).1).2.2
    exact (mem_pts (hl0.trans hlr)).mpr ⟨ha.trans h1,h2.trans hd⟩
  · by_cases had : a ≤ d
    · apply (pts_lo (b:=d) (hl0.trans ha)).trans
      apply Nat.cast_le.mpr
      apply card_le_card
      intro p hp
      obtain ⟨h1,h2⟩ := (mem_pts ((hl0.trans ha).trans had)).mp hp
      exact matched g ho ⟨(hl.trans ha).trans h1,(h2.trans hd).trans hr⟩ h1 h2
    linarith [Nat.cast_nonneg (α:=ℝ) T.card]

def gridLoss (C X H o : ℝ) (N m : ℕ) :=
  √(energy C X H o N m) + 8*C*delta H m + 2*(2*step C H N+1)/H

lemma gridLoss_nn (v : Scale b C X H) (hN : 0 < N) :
    0 ≤ gridLoss C X H o N m := by
  have := v.cp
  have := v.hp
  have := step_pos v hN
  unfold gridLoss delta
  positivity

set_option maxHeartbeats 600000 in
lemma grid_control (v : Scale b C X H) (g : Good C X m) (ho : Encloses o C H m)
    (hN : 0 < N) :
    Control (left m H) (right m H) (H*D m*gridLoss C X H o N m) (wt m) (fun _ => S m) := by
  intro l r hl hr hlr
  rw [int_const hlr]
  obtain ⟨⟨i,hi,hi1,hi2⟩,⟨j,hj,hj1,hj2⟩⟩ :=
    node_round v hN (ho l ⟨hl,hlr.trans hr⟩).1 (ho l ⟨hl,hlr.trans hr⟩).2
  obtain ⟨⟨k,hk,hk1,hk2⟩,⟨q,hq,hq1,hq2⟩⟩ :=
    node_round v hN (ho r ⟨hl.trans hlr,hr⟩).1 (ho r ⟨hl.trans hlr,hr⟩).2
  let Z := H*√(energy C X H o N m)+8*C*H*delta H m
  let W := 2*step C H N+1
  have hp := v.hp
  have cp := v.cp
  have hn := step_pos v hN
  have hW : 0 ≤ W := by unfold W; positivity
  have hZ : 0 ≤ Z := by unfold Z delta; positivity
  have hd := D1 m
  have hbound : Z + W*S m ≤ H*D m*gridLoss C X H o N m := by
    calc
      _ ≤ D m*Z+W*(2*D m) := add_le_add (le_mul_of_one_le_left hZ hd)
        (mul_le_mul_of_nonneg_left (SD m) hW)
      _ = _ := by unfold gridLoss Z W; field_simp
  apply le_trans _ hbound
  change |mass m (pts l r) - (r-l)*S m| ≤ _
  have hs := S0 m
  rw [abs_le]
  constructor
  · let T := matchP m (subBox C X H o N (j,k)) (refBox C X H o)
    have h1 : mass m T ≤ mass m (pts l r) ∧ _ := inner g ho hl hr hlr hj1 hk1
    have h2 : -Z ≤ mass m T - T.card*S m :=
      (abs_le.mp (obs_est (o:=o) (m:=m) v hN (mem_product.mpr ⟨hj,hk⟩))).1
    have h3 : r-l-W ≤ (T.card:ℝ) := by unfold W; exact le_trans (by linarith) h1.2
    linarith [h1.1,mul_le_mul_of_nonneg_right h3 hs]
  · let T := matchP m (subBox C X H o N (i,q)) (refBox C X H o)
    have h1 : mass m (pts l r) ≤ mass m T ∧ _ := outer g ho hl hr hlr hi1 hq1
    have h2 : mass m T - T.card*S m ≤ Z :=
      (abs_le.mp (obs_est (o:=o) (m:=m) v hN (mem_product.mpr ⟨hi,hq⟩))).2
    have h3 : (T.card:ℝ) ≤ r-l+W := by unfold W; exact h1.2.trans (by linarith)
    linarith [h1.1,mul_le_mul_of_nonneg_right h3 hs]
end
end Sphere
