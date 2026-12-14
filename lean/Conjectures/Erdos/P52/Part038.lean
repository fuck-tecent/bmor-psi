import Mathlib

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace FiniteInformation
noncomputable section
open Classical Finset
variable {Ω A B C D : Type}

def cell (s : Finset Ω) (f : Ω → A) (a : A) : Finset Ω :=
  s.filter fun i => f i = a

def pair (f : Ω → A) (g : Ω → B) : Ω → A × B := fun i => (f i,g i)

def det (s : Finset Ω) (p : Ω → A) (f : Ω → B) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, p i = p j → f i = f j

def co (s : Finset Ω) (p : Ω → A) (i : Ω) : ℝ := (cell s p (p i)).card

def vol (s : Finset Ω) (p : Ω → A) : ℝ := ∑ i ∈ s, Real.log (co s p i)

def info (s : Finset Ω) (f : Ω → B) (p : Ω → A) : ℝ :=
  vol s p - vol s (pair p f)

def null (Ω : Type) : Ω → Unit := fun _ => ()

def ent (s : Finset Ω) (f : Ω → A) : ℝ := info s f (null Ω)

variable {s : Finset Ω} {p : Ω → A} {f : Ω → B} {g : Ω → C} {i : Ω}

@[simp] lemma cell_iff {a : A} : i ∈ cell s p a ↔ i ∈ s ∧ p i = a :=
  mem_filter

set_option maxHeartbeats 4000000 in
lemma co_pos (h : i ∈ s) (p : Ω → A) : 0 < co s p i := by
  unfold co
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨i,cell_iff.mpr ⟨h,rfl⟩⟩)

set_option maxHeartbeats 4000000 in
lemma det.trans (h : det s p f) (k : det s f g) : det s p g :=
  fun i hi j hj he => k i hi j hj (h i hi j hj he)

set_option maxHeartbeats 4000000 in
lemma first_det : det s (pair p f) p :=
  fun _ _ _ _ e => (Prod.mk.inj e).1

set_option maxHeartbeats 4000000 in
lemma second_det : det s (pair p f) f :=
  fun _ _ _ _ e => (Prod.mk.inj e).2

set_option maxHeartbeats 4000000 in
lemma pair_det (h : det s p f) (k : det s p g) : det s p (pair f g) :=
  fun i hi j hj e => Prod.ext (h i hi j hj e) (k i hi j hj e)

set_option maxHeartbeats 4000000 in
lemma det.le_co (h : det s p f) (hi : i ∈ s) : co s p i ≤ co s f i := by
  apply Nat.cast_le.mpr
  refine card_le_card ?_
  intro j hj
  obtain ⟨hj,e⟩ := cell_iff.mp hj
  exact cell_iff.mpr ⟨hj,h j hj i hi e⟩

set_option maxHeartbeats 4000000 in
lemma det.le_vol (h : det s p f) : vol s p ≤ vol s f :=
  sum_le_sum fun i hi => Real.log_le_log (co_pos hi p) (h.le_co hi)

set_option maxHeartbeats 4000000 in
lemma nonneg (s : Finset Ω) (f : Ω → B) (p : Ω → A) : 0 ≤ info s f p :=
  sub_nonneg.mpr first_det.le_vol

set_option maxHeartbeats 4000000 in
lemma zero (h : det s p f) : info s f p = 0 := by
  refine sub_eq_zero.mpr (le_antisymm ?_ first_det.le_vol)
  exact (pair_det (fun _ _ _ _ h => h) h).le_vol

set_option maxHeartbeats 4000000 in
lemma chain (s : Finset Ω) (f : Ω → B) (g : Ω → C) (p : Ω → A) :
    info s (pair f g) p = info s f p + info s g (pair p f) := by
  have e : vol s (pair p (pair f g)) = vol s (pair (pair p f) g) := by
    apply le_antisymm
    all_goals
      apply det.le_vol
      intro i _ j _
      simp [pair, and_assoc]
  unfold info
  rw [e]
  ring

set_option maxHeartbeats 4000000 in
lemma obs_self (s : Finset Ω) (p : Ω → A) : det s p p :=
  fun _ _ _ _ e => e

set_option maxHeartbeats 4000000 in
lemma same_vol (h : det s p f) (k : det s f p) : vol s p = vol s f :=
  le_antisymm h.le_vol k.le_vol

set_option maxHeartbeats 4000000 in
lemma switch (s : Finset Ω) (f : Ω → B) (g : Ω → C) (p : Ω → A) :
    info s (pair f g) p = info s (pair g f) p := by
  unfold info
  congr 1
  apply same_vol
  all_goals
    intro i _ j _
    simp [pair, and_comm]

set_option maxHeartbeats 4000000 in
lemma sub_info (s : Finset Ω) (f : Ω → B) (g : Ω → C) (p : Ω → A) :
    info s f p ≤ info s g p + info s f (pair p g) := by
  rw [← chain, switch, chain]
  exact le_add_of_nonneg_right (nonneg ..)

set_option maxHeartbeats 4000000 in
lemma decode (h : det s (pair p g) f) : info s f p ≤ info s g p := by
  simpa only [zero h,add_zero] using sub_info s f g p

set_option maxHeartbeats 4000000 in
lemma co_pair (s : Finset Ω) (p : Ω → A) (f : Ω → B) (i : Ω) :
    co s (pair p f) i = co (cell s p (p i)) f i := by
  have h : cell s (pair p f) (pair p f i) = cell (cell s p (p i)) f (f i) := by
    ext j
    simp [pair, and_assoc]
  simp only [co,h]

set_option maxHeartbeats 4000000 in
lemma by_cells (s : Finset Ω) (f : Ω → B) (h : Ω → ℝ) :
    ∑ a ∈ s.image f, ∑ i ∈ cell s f a, h i = ∑ i ∈ s, h i :=
  sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi) _

set_option maxHeartbeats 4000000 in
lemma cells_vol (s : Finset Ω) (p : Ω → A) (f : Ω → B) :
    ∑ a ∈ s.image p, vol (cell s p a) f = vol s (pair p f) := by
  unfold vol
  rw [← by_cells s p (fun i => Real.log (co s (pair p f) i))]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro i hi
  rw [co_pair, (cell_iff.mp hi).2]

set_option maxHeartbeats 4000000 in
lemma cells_info (s : Finset Ω) (p : Ω → A) (f : Ω → B) (g : Ω → C) :
    ∑ a ∈ s.image p, info (cell s p a) f g = info s f (pair p g) := by
  unfold info
  rw [sum_sub_distrib,cells_vol,cells_vol]
  congr 1
  apply same_vol
  all_goals
    intro i _ j _
    simp [pair,and_assoc]

set_option maxHeartbeats 4000000 in
lemma cells_ent (s : Finset Ω) (p : Ω → A) (f : Ω → B) :
    ∑ a ∈ s.image p, ent (cell s p a) f = info s f p := by
  unfold ent
  rw [cells_info]
  unfold info
  congr 1
  all_goals
    apply same_vol
    all_goals
      intro i _ j _
      simp [pair,null]

set_option maxHeartbeats 4000000 in
lemma ent_value (s : Finset Ω) (f : Ω → B) :
    ent s f = ∑ i ∈ s, Real.log ((s.card:ℝ) / co s f i) := by
  unfold ent info vol
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have u : (s.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩) : (0:ℝ) < _).ne'
  rw [Real.log_div u (co_pos hi f).ne',co_pair]
  simp [co,cell,null]

 
set_option maxHeartbeats 4000000 in
theorem coding (s : Finset Ω) (f : Ω → B) (q : B → ℝ)
    (hq : ∀ i ∈ s, 0 < q (f i))
    (hs : ∑ b ∈ s.image f, q b ≤ 1) :
    ent s f ≤ ∑ i ∈ s, -Real.log (q (f i)) := by
  have mass : ∑ i ∈ s, q (f i)/co s f i ≤ 1 := by
    rw [← by_cells s f]
    refine le_trans (sum_le_sum ?_) hs
    intro b hb
    have e : (∑ i ∈ cell s f b, q (f i)/co s f i) =
        ∑ _i ∈ cell s f b, q b/((cell s f b).card:ℝ) := by
      refine sum_congr rfl ?_
      intro i hi
      rw [co,(cell_iff.mp hi).2]
    rw [e,sum_const,nsmul_eq_mul]
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    have a := co_pos hx f
    unfold co at a
    exact le_of_eq (by field_simp)
  rw [ent_value]
  rw [← sub_nonpos,← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, ((s.card:ℝ)*(q (f i)/co s f i)-1) := by
        apply sum_le_sum
        intro i hi
        have a := co_pos hi f
        have b := hq i hi
        have c : (0:ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩)
        have h := Real.log_le_sub_one_of_pos (mul_pos c (div_pos b a))
        rw [Real.log_mul c.ne' (div_pos b a).ne',Real.log_div b.ne' a.ne'] at h
        rw [Real.log_div c.ne' a.ne']
        linarith
    _ ≤ 0 := by
      rw [sum_sub_distrib, ← mul_sum,sum_const,nsmul_eq_mul,mul_one]
      exact sub_nonpos.mpr (by simpa using mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg (α := ℝ) s.card))

set_option maxHeartbeats 4000000 in
theorem conditioning (s : Finset Ω) (f : Ω → B) (p : Ω → A) :
    info s f p ≤ ent s f := by
  rcases eq_empty_or_nonempty s with h|h
  · simp [h,ent,info,vol]
  have pos : (0:ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr h)
  rw [← cells_ent,ent_value,← by_cells s p]
  apply sum_le_sum
  intro a _
  let q := fun b => ((cell s f b).card:ℝ)/s.card
  have hp : ∀ i ∈ cell s p a, 0 < q (f i) := by
    intro i hi
    exact div_pos (co_pos (cell_iff.mp hi).1 f) pos
  have hm : ∑ b ∈ (cell s p a).image f, q b ≤ 1 := by
    have k : (∑ b ∈ s.image f, q b) = 1 := by
      unfold q
      rw [← sum_div]
      have u := card_eq_sum_card_fiberwise
        (f:=f) (s:=s) (t:=s.image f) (fun i hi => mem_image_of_mem f hi)
      have r : (∑ b ∈ s.image f, ((cell s f b).card:ℝ)) = s.card := by
        unfold cell
        exact_mod_cast u.symm
      rw [r,div_self pos.ne']
    exact le_trans (sum_le_sum_of_subset_of_nonneg (image_mono f (filter_subset _ _))
      (fun _ _ _ => by unfold q; positivity)) (le_of_eq k)
  apply le_trans (coding _ _ _ hp hm)
  apply le_of_eq
  refine sum_congr rfl ?_
  intro i hi
  rw [← Real.log_inv]
  simp [q,co]

set_option maxHeartbeats 4000000 in
theorem more (s : Finset Ω) (f : Ω → B) (p : Ω → A) (g : Ω → C) :
    info s f (pair p g) ≤ info s f p := by
  rw [← cells_info,← cells_ent s p f]
  exact sum_le_sum (fun _ _ => conditioning ..)

set_option maxHeartbeats 4000000 in
theorem monotone (h : det s p g) : info s f p ≤ info s f g := by
  have e : info s f p = info s f (pair g p) := by
    unfold info
    rw [same_vol (pair_det h (obs_self s p)) second_det,
      same_vol (pair_det (first_det.trans (pair_det h (obs_self s p))) second_det)
      (pair_det (first_det.trans second_det) second_det)]
  rw [e]
  exact more ..

set_option maxHeartbeats 4000000 in
lemma pair_lt (s : Finset Ω) (p : Ω → A) (f : Ω → B) (g : Ω → C) :
    info s (pair f g) p ≤ info s f p + info s g p := by
  rw [chain]
  gcongr
  exact more ..

set_option maxHeartbeats 4000000 in
lemma ent_size (s : Finset Ω) (f : Ω → B) :
    ent s f ≤ (s.card:ℝ)*Real.log ((s.image f).card) := by
  rcases eq_empty_or_nonempty s with h|h
  · simp [h,ent,info,vol]
  have pos : (0:ℝ) < (s.image f).card := Nat.cast_pos.mpr (card_pos.mpr (h.image _))
  have t := coding s f (fun _ => ((s.image f).card:ℝ)⁻¹)
    (fun _ _ => inv_pos.mpr pos) (by
      rw [sum_const,nsmul_eq_mul]
      exact le_of_eq (mul_inv_cancel₀ pos.ne'))
  simpa [Real.log_inv,nsmul_eq_mul] using t

set_option maxHeartbeats 4000000 in
lemma ent_lo (s : Finset Ω) (p : Ω → A) (K : ℝ) (k : 0 < K)
    (h : ∀ i ∈ s, co s p i * K ≤ (s.card:ℝ)) :
    (s.card:ℝ)*Real.log K ≤ ent s p := by
  rw [ent_value, ← nsmul_eq_mul,← sum_const]
  refine sum_le_sum ?_
  intro i hi
  apply Real.log_le_log k
  exact (le_div_iff₀ (co_pos hi p)).mpr (by rw [mul_comm];exact h i hi)

set_option maxHeartbeats 4000000 in
lemma ent_chain (s : Finset Ω) (f : Ω → B) (g : Ω → C) :
    ent s (pair f g) = ent s f + info s g f := by
  unfold ent
  rw [chain]
  congr 1
  exact le_antisymm (monotone second_det)
    (monotone (pair_det (fun _ _ _ _ _ => rfl) (obs_self s f)))

set_option maxHeartbeats 4000000 in
theorem information_drop (s : Finset Ω) (f : Ω → B) (g : Ω → C) (p : Ω → A) :
    info s f p - info s f (pair p g) ≤ info s g p := by
  exact sub_le_iff_le_add.mpr (sub_info ..)

set_option maxHeartbeats 4000000 in
theorem compose_charge (s : Finset Ω) (z : Ω → D) (p : Ω → A)
    {I J : Type} (u : Ω → I) (w : Ω → J) (f : Ω → B) (g : Ω → C)
    (e : ℝ)
    (h : info s (pair f g) p ≤ e*(info s f u + info s g w)) :
    info s z p + e*(ent s u + ent s w) ≤
      info s z (pair p (pair f g)) + e*(ent s (pair u f) + ent s (pair w g)) := by
  rw [ent_chain,ent_chain s w]
  linarith [information_drop s z (pair f g) p]

set_option maxHeartbeats 4000000 in
lemma sub_cost {p : Ω → A} {g : Ω → C} (hd : det s (pair p g) f)
    (K : ℝ) (hk : (s.image g).card ≤ K) (hs : s.Nonempty) :
    info s f p ≤ (s.card:ℝ)*Real.log K := by
  have h : (0:ℝ) < (s.image g).card := Nat.cast_pos.mpr (card_pos.mpr (hs.image _))
  exact (decode hd).trans ((conditioning ..).trans ((ent_size ..).trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log h hk) (Nat.cast_nonneg _))))

 
def potential (s : Finset Ω) (u : Ω → A) (w : Ω → B) (e : ℝ) : ℝ :=
  vol s u + vol s w - e * ((s.card:ℝ)*Real.log s.card)

set_option maxHeartbeats 4000000 in
lemma node_balance (s : Finset Ω) (u : Ω → A) (w : Ω → B)
    (b : Ω → C) (e : ℝ) :
    potential s u w e =
        info s b u + info s b w - e*ent s b +
        ∑ c ∈ s.image b, potential (cell s b c) u w e := by
  have q (p' : Ω → A) : vol s (pair b p') = vol s (pair p' b) := by
    apply same_vol <;> intro i _ j _ <;> simp [pair,and_comm]
  have q' : vol s (pair b w) = vol s (pair w b) := by
    apply same_vol <;> intro i _ j _ <;> simp [pair,and_comm]
  have vnull (t : Finset Ω) : vol t (null Ω) = (t.card:ℝ)*Real.log t.card := by
    simp [vol,co,cell,null,nsmul_eq_mul]
  have vn : vol s (pair (null Ω) b) = vol s (pair b (null Ω)) := by
    apply same_vol <;> intro i _ j _ <;> simp [pair,null]
  unfold potential
  simp_rw [← vnull]
  rw [sum_sub_distrib,sum_add_distrib, ← mul_sum,cells_vol,cells_vol,cells_vol, q u,q']
  unfold ent info
  rw [vn]
  ring

def blocks (s : Finset Ω) (b : Ω → C) (i : Ω) : Finset Ω := cell s b (b i)

set_option maxHeartbeats 4000000 in
lemma blocks_eq {j : Ω} (hi : i ∈ s) (p : Ω → A) :
    blocks s p i = blocks s p j ↔ p i = p j := by
  constructor
  · intro h
    have k : i ∈ blocks s p i := cell_iff.mpr ⟨hi,rfl⟩
    rw [h] at k
    exact (cell_iff.mp k).2
  · intro h
    simp [blocks,h]

set_option maxHeartbeats 4000000 in
lemma eq_cell_of_det (h : det s p f) (k : det s f p) (hi : i ∈ s) :
    blocks s p i = blocks s f i := by
  ext j
  exact cell_iff.trans ((and_congr_right (fun hj =>
    ⟨h _ hj _ hi,k _ hj _ hi⟩)).trans cell_iff.symm)

set_option maxHeartbeats 4000000 in
lemma blocks_to : det s (blocks s p) p :=
  fun _ h _ _ e => (blocks_eq h _).mp e

set_option maxHeartbeats 4000000 in
lemma to_blocks : det s p (blocks s p) :=
  fun _ h _ _ e => (blocks_eq h _).mpr e

set_option maxHeartbeats 4000000 in
lemma info_equiv (h : det s f g) (k : det s g f) (p : Ω → A) :
    info s f p = info s g p :=
  le_antisymm (decode (second_det.trans k)) (decode (second_det.trans h))

set_option maxHeartbeats 4000000 in
lemma block_info (s : Finset Ω) (f : Ω → B) (p : Ω → A) :
    info s (blocks s f) p = info s f p :=
  info_equiv blocks_to to_blocks _

set_option maxHeartbeats 4000000 in
lemma block_ent (s : Finset Ω) (f : Ω → B) :
    ent s (blocks s f) = ent s f := block_info ..

def branch (f : Ω → B) (l : B → Ω → C) : Ω → B × C :=
  pair f (fun i => l (f i) i)

set_option maxHeartbeats 4000000 in
lemma in_branch (s : Finset Ω) (f : Ω → B) (l : B → Ω → C) (i : Ω) :
    blocks s (branch f l) i = blocks (cell s f (f i)) (l (f i)) i := by
  ext j
  simp only [blocks,cell_iff,branch,pair,Prod.mk.injEq,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun he => by rw [he]

set_option maxHeartbeats 4000000 in
lemma branch_info (s : Finset Ω) (f : Ω → B) (l : B → Ω → C) (p : Ω → A) :
    info s (branch f l) p = info s f p +
      ∑ b ∈ s.image f, info (cell s f b) (l b) p := by
  unfold branch
  rw [chain]
  congr 1
  have h : det s (pair p f) (pair f p) := pair_det second_det first_det
  have k : det s (pair f p) (pair p f) := pair_det second_det first_det
  rw [le_antisymm (monotone (f:=fun i => l (f i) i) h) (monotone k),← cells_info]
  apply sum_congr rfl
  intro b _
  apply info_equiv
  all_goals
    intro i hi j hj
    simp only [(cell_iff.mp hi).2,(cell_iff.mp hj).2,imp_self]

set_option maxHeartbeats 4000000 in
lemma branch_ent (s : Finset Ω) (f : Ω → B) (l : B → Ω → C) :
    ent s (branch f l) = ent s f + ∑ b ∈ s.image f, ent (cell s f b) (l b) :=
  branch_info ..

def credit (cost : Finset Ω → ℝ) (s : Finset Ω) (f : Ω → B) : ℝ :=
  ∑ i ∈ s, cost (blocks s f i)

set_option maxHeartbeats 4000000 in
lemma credit_branch (cost : Finset Ω → ℝ) (s : Finset Ω) (f : Ω → B)
    (l : B → Ω → C) :
    credit cost s (branch f l) =
    ∑ b ∈ s.image f, credit cost (cell s f b) (l b) := by
  unfold credit
  rw [← by_cells s f]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro i hi
  rw [in_branch,(cell_iff.mp hi).2]

 
def Step (u : Ω → A) (w : Ω → B) (e : ℝ) (cost : Finset Ω → ℝ)
    (t : Finset Ω) (f : Ω → C) : Prop :=
    info t f u + info t f w - e*ent t f + t.card*cost t ≤ credit cost t f

def valid (s : Finset Ω) (good : Finset Ω → Prop) (f : Ω → C) : Prop :=
  ∀ i ∈ s, good (blocks s f i)

set_option maxHeartbeats 4000000 in
theorem branch_step (u : Ω → A) (w : Ω → B) (e : ℝ) (cost : Finset Ω → ℝ)
    (t : Finset Ω) (f : Ω → C) (l : C → Ω → D)
    (hq : Step u w e cost t f)
    (hl : ∀ a ∈ t.image f, Step u w e cost (cell t f a) (l a)) :
    Step u w e cost t (branch f l) := by
  unfold Step at *
  have q := sum_le_sum hl
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum] at q
  have m : (∑ c ∈ t.image f, ((cell t f c).card:ℝ)*cost (cell t f c)) =
      credit cost t f := by
    unfold credit
    rw [← by_cells t f]
    apply sum_congr rfl
    intro c _
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro i hi
    rw [blocks,(cell_iff.mp hi).2]
  rw [m] at q
  rw [branch_info,branch_info,branch_ent,credit_branch]
  linarith

set_option maxHeartbeats 4000000 in
theorem block_step (u : Ω → A) (w : Ω → B) (e : ℝ) (cost : Finset Ω → ℝ)
    (t : Finset Ω) (f : Ω → C) (hq : Step u w e cost t f) :
    Step u w e cost t (blocks t f) := by
  have he : credit cost t (blocks t f) = credit cost t f := by
    exact sum_congr rfl fun _ hi => congrArg cost (eq_cell_of_det blocks_to to_blocks hi)
  unfold Step
  rw [he,block_info,block_info,block_ent]
  exact hq

set_option maxHeartbeats 4000000 in
theorem affordable_partition (u : Ω → A) (w : Ω → B) (e : ℝ)
    (cost : Finset Ω → ℝ) (domain leaf : Finset Ω → Prop) (s : Finset Ω)
    (hs : domain s)
    (move : ∀ t, domain t → leaf t ∨
        ∃ (D : Type) (f : Ω → D), Step u w e cost t f ∧
         ∀ a ∈ t.image f, cell t f a ⊂ t ∧ domain (cell t f a)) :
    ∃ label : Ω → Finset Ω, Step u w e cost s label ∧ valid s leaf label := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases move s hs with stop|⟨D,f,q,d⟩
    · refine ⟨fun _ => s, ?_, ?_⟩
      · have k : ∀ p : Ω → A, det s p (fun _ => s) := fun _ _ _ _ _ _ => rfl
        have k' : det s w (fun _ => s) := fun _ _ _ _ _ => rfl
        have k'' : det s (null Ω) (fun _ => s) := fun _ _ _ _ _ => rfl
        unfold Step ent
        rw [zero (k u),zero k',zero k'']
        simp [credit,blocks,cell,nsmul_eq_mul]
      · intro i hi
        simpa [blocks,cell] using stop
    · have work : ∀ a : D, ∃ l : Ω → Finset Ω, a ∈ s.image f →
          Step u w e cost (cell s f a) l ∧ valid (cell s f a) leaf l := by
        intro a
        by_cases h : a ∈ s.image f
        · obtain ⟨l,hl⟩ := ih _ (d a h).1 (d a h).2
          exact ⟨l,fun _ => hl⟩
        · exact ⟨fun _ => ∅,fun t => (h t).elim⟩
      choose l hl using work
      refine ⟨blocks s (branch f l), block_step _ _ _ _ _ _
        (branch_step _ _ _ _ _ _ l q fun a h => (hl a h).1), ?_⟩
      intro i hi
      rw [eq_cell_of_det blocks_to to_blocks hi,in_branch]
      exact (hl (f i) (mem_image_of_mem f hi)).2 i (cell_iff.mpr ⟨hi,rfl⟩)

set_option maxHeartbeats 4000000 in
lemma marginal_le (s : Finset Ω) (f : Ω → B) :
    ent s f ≤ s.card * Real.log (s.card:ℝ) := by
  rcases eq_empty_or_nonempty s with h|h
  · simp [h,ent,info,vol]
  have hp : (0:ℝ) < (s.image f).card := Nat.cast_pos.mpr (card_pos.mpr (h.image _))
  exact (ent_size s f).trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log hp (by exact_mod_cast card_image_le)) (Nat.cast_nonneg _))

set_option maxHeartbeats 4000000 in
theorem total_cost (s : Finset Ω) (f : Ω → C) (u : Ω → A) (w : Ω → B)
    {cost : Finset Ω → ℝ} {e K : ℝ} (h : Step u w e cost s f) (he : 0 ≤ e)
    (hl : 0 ≤ cost s) (hh : ∀ i ∈ s, cost (blocks s f i) ≤ K) :
    info s f u + info s f w ≤ e*(s.card*Real.log (s.card:ℝ)) + s.card*K := by
  have c : credit cost s f ≤ s.card*K := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hh
  unfold Step at h
  linarith [mul_le_mul_of_nonneg_left (marginal_le s f) he,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) s.card) hl]

 
set_option maxHeartbeats 4000000 in
lemma branch_budget (s : Finset Ω) (f : Ω → C) (l : C → Ω → D)
    (u : Ω → A) (w : Ω → B) (a : C) (ha : a ∈ s.image f)
    (hd : ∀ b ∈ s.image f, b ≠ a → det (cell s f b) (null Ω) (l b))
    (hw : det (cell s f a) w (l a))
    (hlog : ent s f ≤ s.card*4) (R H : ℝ)
    (hr : info (cell s f a) (l a) u ≤ (cell s f a).card * R)
    (hh : (cell s f a).card * H ≤ ent (cell s f a) (l a))
    (e : ℝ) (he : 0 ≤ e)
    (hgap : 8*s.card + (cell s f a).card*R ≤ e*((cell s f a).card*H)) :
    info s (branch f l) u + info s (branch f l) w ≤ e*ent s (branch f l) := by
  have q {I : Type} (v : Ω → I) :
      (∑ b ∈ s.image f, info (cell s f b) (l b) v) =
        info (cell s f a) (l a) v := by
    apply sum_eq_single_of_mem a ha
    intro b hb hba
    exact zero ((show det (cell s f b) v (null Ω) from
      fun _ _ _ _ _ => rfl).trans (hd b hb hba))
  rw [branch_info,branch_info,q,q,zero hw,branch_ent]
  have u1 := (conditioning s f u).trans hlog
  have u2 := (conditioning s f w).trans hlog
  have u3 : (cell s f a).card * H ≤ ent s f +
      ∑ b ∈ s.image f, ent (cell s f b) (l b) := by
    refine hh.trans (le_trans ?_ (le_add_of_nonneg_left (nonneg ..)))
    exact single_le_sum (f:=fun b => ent (cell s f b) (l b)) (fun _ _ => nonneg ..) ha
  linarith [mul_le_mul_of_nonneg_left u3 he]

 

def keep (s : Finset Ω) (B : ℝ) (p : Ω → A) (i : Ω) : A × Option Ω :=
  (p i, if Real.log (co s p i) < B then some i else none)

def remnant (s : Finset Ω) (B : ℝ) (p : Ω → A) : ℝ :=
  ∑ i ∈ s, max 0 (Real.log (co s p i) - B)

set_option maxHeartbeats 4000000 in
lemma keep_prior (s : Finset Ω) (B : ℝ) (p : Ω → A) : det s (keep s B p) p :=
  fun _ _ _ _ e => (Prod.mk.inj e).1

set_option maxHeartbeats 4000000 in
lemma fixed_co {s : Finset Ω} {p : Ω → A} {i : Ω} (hi : i ∈ s)
    (h : ∀ j ∈ s, p j = p i → j = i) : co s p i = 1 := by
  have q : cell s p (p i) = {i} := by
    ext j
    rw [cell_iff,mem_singleton]
    exact ⟨fun k => h j k.1 k.2, fun k => by subst j;exact ⟨hi,rfl⟩⟩
  simp [co,q]

set_option maxHeartbeats 4000000 in
lemma co_one (hi : i ∈ s) (p : Ω → A) : 1 ≤ co s p i := by
  have a : 0 < (cell s p (p i)).card := card_pos.mpr ⟨i,cell_iff.mpr ⟨hi,rfl⟩⟩
  unfold co
  exact_mod_cast Nat.succ_le_of_lt a

set_option maxHeartbeats 4000000 in
lemma keep_small {b : ℝ} (hi : i ∈ s) (h : Real.log (co s p i) < b) :
    co s (keep s b p) i = 1 := by
  apply fixed_co hi
  intro j hj he
  have e := keep_prior s b p j hj i hi he
  have k : co s p j = co s p i := by rw [co,co,e]
  have r := (Prod.mk.inj he).2
  simpa [k,h] using r

set_option maxHeartbeats 4000000 in
lemma keep_large {b : ℝ} (h : b ≤ Real.log (co s p i)) :
    blocks s (keep s b p) i = blocks s p i := by
  ext j
  rw [blocks,blocks,cell_iff,cell_iff]
  refine and_congr_right fun hj => ⟨fun he => (Prod.mk.inj he).1, fun he => ?_⟩
  have k : co s p j = co s p i := by rw [co,co,he]
  simp [keep,he,k,h.not_gt]

set_option maxHeartbeats 4000000 in
lemma keep_code {b : ℝ} (hi : i ∈ s) :
    co s (keep s b p) i = 1 ∨ b ≤ Real.log (co s (keep s b p) i) := by
  by_cases h : Real.log (co s p i) < b
  · exact Or.inl (keep_small hi h)
  right
  change b ≤ Real.log ((blocks s (keep s b p) i).card:ℝ)
  rw [keep_large (not_lt.mp h)]
  exact not_lt.mp h

set_option maxHeartbeats 4000000 in
lemma injective_info (s : Finset Ω) (z : Ω → B) (p : Ω → A)
    (hinj : det s (pair p z) id) : info s z p = vol s p := by
  have v : vol s (pair p z) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [fixed_co hi (fun j hj he => hinj _ hj _ hi he),Real.log_one]
  rw [info,v,sub_zero]

set_option maxHeartbeats 4000000 in
lemma remnant_low (s : Finset Ω) (b : ℝ) (p : Ω → A) :
    vol s p - s.card*b ≤ remnant s b p := by
  rw [← nsmul_eq_mul,← sum_const,vol,← sum_sub_distrib]
  exact sum_le_sum fun _ _ => le_max_right .. 

set_option maxHeartbeats 4000000 in
lemma remnant_high (s : Finset Ω) {b : ℝ} (hb : 0 ≤ b) (p : Ω → A) :
    remnant s b p ≤ vol s (keep s b p) := by
  apply sum_le_sum
  intro i hi
  apply max_le (Real.log_nonneg (co_one hi _))
  by_cases h : Real.log (co s p i) < b
  · exact (sub_nonpos.mpr h.le).trans (Real.log_nonneg (co_one hi _))
  change _ ≤ Real.log ((blocks s (keep s b p) i).card:ℝ)
  rw [keep_large (not_lt.mp h)]
  exact sub_le_self _ hb

set_option maxHeartbeats 4000000 in
lemma remnant_eq {b : ℝ} (h : det s p f) (k : det s f p) :
    remnant s b p = remnant s b f := by
  apply sum_congr rfl
  intro i hi
  rw [le_antisymm (h.le_co hi) (k.le_co hi)]

set_option maxHeartbeats 4000000 in
lemma remnant_cut (s : Finset Ω) (b : ℝ) (p : Ω → A) (f : Ω → B) :
    remnant s b p - remnant s b (pair p f) ≤ info s f (keep s b p) := by
  unfold remnant info vol
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  by_cases h : Real.log (co s p i) < b
  · rw [max_eq_left (sub_nonpos.mpr h.le)]
    exact (sub_nonpos.mpr (le_max_left ..)).trans (sub_nonneg.mpr
       (Real.log_le_log (co_pos hi _) (first_det.le_co hi)))
  have q := keep_large (not_lt.mp h)
  unfold blocks at q
  rw [max_eq_right (sub_nonneg.mpr (not_lt.mp h)),co_pair,co_pair s (keep s b p),q]
  have r : co s (keep s b p) i = co s p i := by rw [co,q,co]
  rw [r]
  linarith [le_max_right (0:ℝ) (Real.log (co (cell s p (p i)) f i) - b)]

def score (s : Finset Ω) (p : Ω → A) (b e : ℝ) (u : Ω → B) (w : Ω → C) : ℝ :=
  remnant s b (pair p (pair u w)) + e*(ent s u + ent s w)

set_option maxHeartbeats 4000000 in
lemma block_score (s : Finset Ω) (p : Ω → A) (b e : ℝ) (u : Ω → B) (w : Ω → C) :
    score s p b e (blocks s u) (blocks s w) = score s p b e u w := by
  unfold score
  rw [block_ent,block_ent]
  congr 1
  apply remnant_eq
  · exact pair_det first_det (second_det.trans
      (pair_det (first_det.trans blocks_to) (second_det.trans blocks_to)))
  · exact pair_det first_det (second_det.trans
      (pair_det (first_det.trans to_blocks) (second_det.trans to_blocks)))

set_option maxHeartbeats 4000000 in
lemma cut_score (s : Finset Ω) (p : Ω → A) (b e : ℝ) (u : Ω → B) (w : Ω → C)
    {I J : Type} (f : Ω → I) (g : Ω → J)
    (h : score s p b e (pair u f) (pair w g) ≤ score s p b e u w) :
    e*(info s f u + info s g w) ≤ info s (pair f g) (keep s b (pair p (pair u w))) := by
  have he : remnant s b (pair p (pair (pair u f) (pair w g))) =
      remnant s b (pair (pair p (pair u w)) (pair f g)) := by
    apply remnant_eq
    all_goals
      intro i _ j _
      simp only [pair,Prod.mk.injEq]
      tauto
  unfold score at h
  rw [he,ent_chain,ent_chain s w] at h
  linarith [remnant_cut s b (pair p (pair u w)) (pair f g)]

set_option maxHeartbeats 4000000 in
theorem separate_max [Fintype Ω] (s : Finset Ω) (p : Ω → A)
    (x : Ω → B) (z : Ω → C) (b e : ℝ) :
    ∃ u w : Ω → Finset Ω, det s x u ∧ det s z w ∧
      (∀ {I J : Type} (f : Ω → I) (g : Ω → J), det s x f → det s z g →
        score s p b e f g ≤ score s p b e u w) := by
  let candidates := (univ : Finset ((Ω → Finset Ω) × (Ω → Finset Ω))).filter
    (fun a => det s x a.1 ∧ det s z a.2)
  have h : candidates.Nonempty := by
    exact ⟨(fun _ => ∅,fun _ => ∅),mem_filter.mpr
      ⟨mem_univ _,fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩
  obtain ⟨⟨u,w⟩,hw,he⟩ := exists_max_image candidates
    (fun a => score s p b e a.1 a.2) h
  exact ⟨u,w,(mem_filter.mp hw).2.1,(mem_filter.mp hw).2.2,
    fun f g hf hg => (block_score s p b e f g).symm.le.trans
      (he (blocks s f,blocks s g) (mem_filter.mpr
        ⟨mem_univ _,hf.trans to_blocks,hg.trans to_blocks⟩))⟩

def publicLabel (s : Finset Ω) (b : ℝ) (p : Ω → A) (u w : Ω → Finset Ω) :=
  keep s b (pair p (pair u w))

 
set_option maxHeartbeats 4000000 in
theorem separate_histories [Fintype Ω] (s : Finset Ω) (p : Ω → A)
    (x : Ω → B) (z : Ω → C) (hinj : det s (pair p z) id)
    {b e : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e) :
    ∃ u w : Ω → Finset Ω, det s x u ∧ det s z w ∧
    let P := publicLabel s b p u w
    det s P (pair p (pair u w)) ∧
    (∀ i ∈ s, co s P i = 1 ∨ b ≤ Real.log (co s P i)) ∧
    info s z p - s.card*b - e*(ent s x + ent s z) ≤ info s z P ∧
    (∀ {I J : Type} (f : Ω → I) (g : Ω → J), det s x f → det s z g →
        e*(info s f u + info s g w) ≤ info s (pair f g) P) := by
  obtain ⟨u,w,hu,hw,hm⟩ := separate_max s p x z b e
  let P := publicLabel s b p u w
  have hP : det s P (pair p (pair u w)) := keep_prior _ _ _
  refine ⟨u,w,hu,hw,hP,fun _ hi => keep_code hi,?_,?_⟩
  · have h0 := hm (null Ω) (null Ω) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    have q0 : remnant s b (pair p (pair (null Ω) (null Ω))) = remnant s b p :=
      remnant_eq first_det (pair_det (obs_self s p) (fun _ _ _ _ _ => rfl))
    unfold score at h0
    rw [q0,show ent s (null Ω) = 0 from zero (obs_self s _)] at h0
    have h1 : ent s u ≤ ent s x :=
      decode (second_det.trans hu)
    have h2 : ent s w ≤ ent s z :=
      decode (second_det.trans hw)
    have h3 : det s (pair P z) id :=
      (pair_det (first_det.trans (hP.trans first_det)) second_det).trans hinj
    change _ ≤ info s z P
    rw [injective_info s z p hinj,injective_info s z P h3]
    have h4 : remnant s b (pair p (pair u w)) ≤ vol s P := remnant_high _ hb _
    linarith [remnant_low s b p,mul_le_mul_of_nonneg_left (add_le_add h1 h2) he]
  · intro I J f g hf hg
    exact cut_score _ _ _ _ _ _ f g (hm _ _ (pair_det hu hf) (pair_det hw hg))

end
end FiniteInformation
end

section
namespace TailWeights
noncomputable section
open Classical Finset FiniteInformation

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
variable {b c : Ω → Prop} {f : Ω → ℝ}

def weight (b : Ω → Prop) (g : Ω → ℝ) (i : Ω) : ℝ := if b i then g i else 0
def bit (b : Ω → Prop) (i : Ω) : ℝ := weight b (fun _ => 1) i
def mass (s : Finset Ω) (b : Ω → Prop) : ℝ := ∑ i ∈ s, bit b i
def prob (s : Finset Ω) (p : Ω → A) (b : Ω → Prop) (i : Ω) : ℝ :=
  mass (blocks s p i) b / co s p i

def price (q : ℝ) : ℝ := 1 - Real.log q
def rate (q : ℝ) : ℝ := q * price q
def fee (s : Finset Ω) (p : Ω → A) (b : Ω → Prop) (i : Ω) : ℝ :=
  weight b (fun j => price (prob s p b j)) i
def cost (s : Finset Ω) (p : Ω → A) (b : Ω → Prop) : ℝ := ∑ i ∈ s, fee s p b i

set_option maxHeartbeats 4000000 in
lemma bit_nonneg (b : Ω → Prop) (i : Ω) : 0 ≤ bit b i := by
  unfold bit weight
  split <;> simp

set_option maxHeartbeats 4000000 in
lemma bit_le_one (b : Ω → Prop) (i : Ω) : bit b i ≤ 1 := by
  unfold bit weight
  split <;> simp

@[simp] lemma bit_true (h : b i) : bit b i = 1 := by simp [bit, weight, h]
@[simp] lemma bit_false (h : ¬ b i) : bit b i = 0 := by simp [bit, weight, h]

set_option maxHeartbeats 4000000 in
lemma mass_card (s : Finset Ω) (b : Ω → Prop) : mass s b = ((s.filter b).card : ℝ) := by
  simp [mass, bit, weight]

set_option maxHeartbeats 4000000 in
lemma mass_nonneg (s : Finset Ω) (b : Ω → Prop) : 0 ≤ mass s b := by
  rw [mass_card]
  positivity

set_option maxHeartbeats 4000000 in
lemma mass_le (s : Finset Ω) (b : Ω → Prop) : mass s b ≤ s.card := by
  rw [mass_card]
  exact_mod_cast card_filter_le s b

set_option maxHeartbeats 4000000 in
lemma mass_pos (hi : i ∈ s) (h : b i) : 0 < mass s b := by
  rw [mass_card]
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩⟩)

set_option maxHeartbeats 4000000 in
lemma mass_mono (h : ∀ i ∈ s, b i → c i) : mass s b ≤ mass s c := by
  rw [mass_card, mass_card]
  exact Nat.cast_le.mpr (card_le_card (fun i hi =>
    mem_filter.mpr ⟨(mem_filter.mp hi).1, h i (mem_filter.mp hi).1 (mem_filter.mp hi).2⟩))

set_option maxHeartbeats 4000000 in
lemma prob_nonneg (s : Finset Ω) (p : Ω → A) (b : Ω → Prop) (i : Ω) :
    0 ≤ prob s p b i := div_nonneg (mass_nonneg _ _) (Nat.cast_nonneg _)

set_option maxHeartbeats 4000000 in
lemma prob_le_one (hi : i ∈ s) (p : Ω → A) (b : Ω → Prop) :
    prob s p b i ≤ 1 := (div_le_one (co_pos hi p)).mpr (mass_le _ _)

set_option maxHeartbeats 4000000 in
lemma prob_pos (hi : i ∈ s) (h : b i) (p : Ω → A) :
    0 < prob s p b i :=
  div_pos (mass_pos (cell_iff.mpr ⟨hi,rfl⟩) h) (co_pos hi p)

set_option maxHeartbeats 4000000 in
lemma prob_mono (h : ∀ i ∈ s, b i → c i) (p : Ω → A) (i : Ω) :
    prob s p b i ≤ prob s p c i :=
  div_le_div_of_nonneg_right (mass_mono fun j hj => h j (cell_iff.mp hj).1)
    (Nat.cast_nonneg _)

set_option maxHeartbeats 4000000 in
lemma prob_det (s : Finset Ω) (p : Ω → A) (b : Ω → Prop) :
    det s p (prob s p b) := by
  intro i _ j _ h
  simp only [prob, blocks, co, h]

set_option maxHeartbeats 4000000 in
lemma mean_prob (hf : det s p f) (b : Ω → Prop) :
    ∑ i ∈ s, prob s p b i * f i = ∑ i ∈ s, weight b f i := by
  rw [← by_cells s p, ← by_cells s p]
  apply sum_congr rfl
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  let T := cell s p (p x)
  have hconst : ∀ i ∈ T, f i = f x :=
    fun i hi => hf i (cell_iff.mp hi).1 x hx (cell_iff.mp hi).2
  calc
    _ = ∑ _i ∈ T, prob s p b x * f x := by
      apply sum_congr rfl
      intro i hi
      rw [hconst i hi,prob_det s p b i (cell_iff.mp hi).1 x hx (cell_iff.mp hi).2]
    _ = mass T b * f x := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      change co s p x * (mass T b / co s p x) * f x = _
      rw [mul_div_cancel₀ _ (co_pos hx p).ne']
    _ = _ := by
      unfold mass
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      simp [bit,weight,hconst i hi]

set_option maxHeartbeats 4000000 in
lemma sum_prob (s : Finset Ω) (p : Ω → A) (b : Ω → Prop) :
    ∑ i ∈ s, prob s p b i = mass s b := by
  simpa only [mul_one, mass, bit] using mean_prob (s := s) (p := p) (f := fun _ => 1)
    (fun _ _ _ _ _ => rfl) b

set_option maxHeartbeats 4000000 in
lemma price_lower {q : ℝ} (hq : 0 ≤ q) (h : q ≤ 1) : 1 ≤ price q :=
  (le_sub_self_iff _).mpr (Real.log_nonpos hq h)

set_option maxHeartbeats 4000000 in
lemma price_prob (hi : i ∈ s) (p : Ω → A) (b : Ω → Prop) :
    1 ≤ price (prob s p b i) := price_lower (prob_nonneg ..) (prob_le_one hi p b)

set_option maxHeartbeats 4000000 in
lemma rate_mono {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) (hv : v ≤ 1) :
    rate u ≤ rate v := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [rate, zero_mul]
    exact mul_nonneg h (le_trans zero_le_one (price_lower h hv))
  have hp := hu.trans_le h
  have hq := Real.log_le_sub_one_of_pos (div_pos hp hu)
  rw [Real.log_div hp.ne' hu.ne'] at hq
  have hq' := mul_le_mul_of_nonneg_right hq hu.le
  rw [sub_mul (v/u), div_mul_cancel₀ _ hu.ne'] at hq'
  have hlog := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (Real.log_nonpos hp.le hv)
  unfold rate price
  linarith

set_option maxHeartbeats 4000000 in
lemma bit_le_fee (hi : i ∈ s) (p : Ω → A) (b : Ω → Prop) :
    bit b i ≤ fee s p b i := by
  unfold bit fee weight
  split
  · exact price_prob hi p b
  · rfl

set_option maxHeartbeats 4000000 in
lemma fee_nonneg (hi : i ∈ s) (p : Ω → A) (b : Ω → Prop) :
    0 ≤ fee s p b i := (bit_nonneg _ _).trans (bit_le_fee hi p b)

set_option maxHeartbeats 4000000 in
lemma mass_le_cost (s : Finset Ω) (p : Ω → A) (b : Ω → Prop) :
    mass s b ≤ cost s p b := sum_le_sum fun _ hi => bit_le_fee hi p b

set_option maxHeartbeats 4000000 in
lemma cost_nonneg (s : Finset Ω) (p : Ω → A) (b : Ω → Prop) :
    0 ≤ cost s p b := (mass_nonneg _ _).trans (mass_le_cost s p b)

set_option maxHeartbeats 4000000 in
lemma sum_rate (s : Finset Ω) (p : Ω → A) (b : Ω → Prop) :
    ∑ i ∈ s, rate (prob s p b i) = cost s p b := by
  apply mean_prob (p := p) (f := fun j => price (prob s p b j))
  intro i hi j hj h
  exact congrArg price (prob_det s p b i hi j hj h)

set_option maxHeartbeats 4000000 in
lemma cost_mono (h : ∀ i ∈ s, b i → c i) (p : Ω → A) :
    cost s p b ≤ cost s p c := by
  rw [← sum_rate, ← sum_rate]
  exact sum_le_sum (fun i hi => rate_mono (prob_nonneg ..) (prob_mono h p i) (prob_le_one hi p c))

set_option maxHeartbeats 4000000 in
lemma cost_le (s : Finset Ω) (p : Ω → A) (b : Ω → Prop) :
    cost s p b ≤ s.card := by
  rw [← sum_rate]
  calc
    _ ≤ ∑ _i ∈ s, rate 1 := sum_le_sum fun _ hi =>
      rate_mono (prob_nonneg ..) (prob_le_one hi p b) le_rfl
    _ = _ := by simp [rate,price]

def outside (t : ℕ) (x : Ω → ℤ) : Ω → Prop := fun i => t < (x i).natAbs

def signAt (t : ℕ) (x : ℤ) : Fin 3 :=
  if (t : ℤ) < x then 1 else if x < -(t : ℤ) then 2 else 0

def trit (t : ℕ) (x : Ω → ℤ) : Ω → Fin 3 := fun i => signAt t (x i)

set_option maxHeartbeats 4000000 in
lemma sign_zero (t : ℕ) (x : ℤ) : signAt t x = 0 ↔ x.natAbs ≤ t := by
  unfold signAt
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma sign_one (t : ℕ) (x : ℤ) : signAt t x = 1 ↔ (t : ℤ) < x := by
  unfold signAt
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma sign_two (t : ℕ) (x : ℤ) : signAt t x = 2 ↔ x < -(t : ℤ) := by
  unfold signAt
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma sign_ne (t : ℕ) (x : ℤ) : signAt t x ≠ 0 ↔ t < x.natAbs := by
  rw [ne_eq, sign_zero, not_le]

def centered (s : Finset Ω) (p : Ω → A) (x : Ω → ℤ) : Prop :=
  ∀ i ∈ s, 2 * mass (blocks s p i) (fun j => 0 < x j) ≤ co s p i ∧
           2 * mass (blocks s p i) (fun j => x j < 0) ≤ co s p i

set_option maxHeartbeats 4000000 in
lemma co_joint (s : Finset Ω) (p : Ω → A) (y : Ω → B) (i : Ω) :
    co s (pair p y) i = mass (blocks s p i) (fun j => y j = y i) := by
  rw [co_pair, mass_card]
  rfl

set_option maxHeartbeats 4000000 in
lemma co_half {x : Ω → ℤ} (hc : centered s p x) (hi : i ∈ s) (t : ℕ)
    (he : outside t x i) :
    2 * co s (pair p (trit t x)) i ≤ co s p i := by
  rw [co_joint]
  have h := hc i hi
  change t < (x i).natAbs at he
  by_cases hv : 0 < x i
  · apply le_trans _ h.1
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mass_mono
    intro j _ e
    have hz : signAt t (x j) = 1 :=
      e.trans ((sign_one t (x i)).mpr (by omega))
    have := (sign_one t (x j)).mp hz
    omega
  · apply le_trans _ h.2
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mass_mono
    intro j _ e
    have hz : signAt t (x j) = 2 :=
      e.trans ((sign_two t (x i)).mpr (by omega))
    have := (sign_two t (x j)).mp hz
    omega

set_option maxHeartbeats 4000000 in
lemma co_outside {x : Ω → ℤ} {t : ℕ} (he : outside t x i) (s : Finset Ω) (p : Ω → A) :
    co s (pair p (trit t x)) i ≤ mass (blocks s p i) (outside t x) := by
  rw [co_joint]
  apply mass_mono
  intro j _ h
  exact (sign_ne t (x j)).mp (fun e => (sign_ne t (x i)).mpr he (h.symm.trans e))

set_option maxHeartbeats 4000000 in
theorem cost_trit {x : Ω → ℤ} (hc : centered s p x) (t : ℕ) :
    cost s p (outside t x) ≤ 3 * info s (trit t x) p := by
  unfold cost info vol
  rw [← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro i hi
  have hq := co_pos hi p
  have hr := co_pos hi (pair p (trit t x))
  by_cases he : outside t x i
  · have ha := co_half hc hi t he
    have hb := co_outside he s p
    have he' := Real.log_le_sub_one_of_pos (div_pos hr hq)
    have hmax : co s (pair p (trit t x)) i / co s p i ≤ 1/2 :=
      (div_le_iff₀ hq).mpr (by linarith)
    have hlog := Real.log_le_log (div_pos hr hq)
      (div_le_div_of_nonneg_right hb hq.le)
    rw [Real.log_div hr.ne' hq.ne'] at hlog he'
    simp only [fee, weight, ite_eq_left he, price, prob]
    linarith
  · simp only [fee, weight, ite_eq_right he]
    exact mul_nonneg (by norm_num)
      (sub_nonneg.mpr (Real.log_le_log hr (first_det.le_co hi)))

set_option maxHeartbeats 4000000 in
lemma larger_threshold {t t' : ℕ} (h : t ≤ t') (s : Finset Ω) (p : Ω → A) (x : Ω → ℤ) :
    cost s p (outside t' x) ≤ cost s p (outside t x) :=
  cost_mono (fun _ _ he => lt_of_le_of_lt h he) p

set_option maxHeartbeats 4000000 in
lemma rare_price {L q : ℝ} (hp : 0 < q) (ht : q ≤ Real.exp (-L)) :
    L ≤ price q := by
  have h := Real.log_le_log hp ht
  rw [Real.log_exp] at h
  unfold price
  linarith

end
end TailWeights
end

section
namespace RectanglePartitions
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
variable {I J D E : Type} {r t : Finset (I × J)} {a : I × J}
variable {X : I × J → D} {U : I × J → A} {W : I × J → B}
variable {e c H : ℝ}
 
def Box (r : Finset (I × J)) : Prop :=
  ∀ i ∈ r, ∀ j ∈ r, (i.1,j.2) ∈ r

def Preserves (t : Finset (I × J)) (f : I × J → E) : Prop :=
  ∀ i ∈ t, ∀ j ∈ t, f i = f j → f (i.1,j.2) = f i

def Big (r t : Finset (I × J)) (c : ℝ) : Prop :=
  c * r.card ≤ (t.card : ℝ)

def Easy (X : I × J → D) (U : I × J → A) (H : ℝ) (r : Finset (I × J)) : Prop :=
  info r X U ≤ r.card * H

def Gain (U : I × J → A) (W : I × J → B) (e c : ℝ)
    (t : Finset (I × J)) (f : I × J → E) : Prop :=
  Preserves t f ∧ det t W f ∧
  info t f U + (8 / c) * t.card ≤ e * ent t f

def Hard (X : I × J → D) (U : I × J → A) (W : I × J → B) (e c H : ℝ)
    (r : Finset (I × J)) : Prop :=
  Box r ∧ ¬Easy X U H r ∧ ∀ t ⊆ r, Box t → Big r t c →
    ¬Easy X U H t ∧ ∀ (E : Type) (f : I × J → E), ¬ Gain U W e c t f

def grant (X : I × J → D) (U : I × J → A) (H c : ℝ) (t : Finset (I × J)) : ℝ :=
  if Easy X U H t then 8/c else 0

abbrev Flags := Bool × Bool
def flag (t : Finset (I × J)) (i : I × J) : Flags :=
  (decide (i.1 ∈ t.image Prod.fst),decide (i.2 ∈ t.image Prod.snd))
def focus : Flags := (true,true)

set_option maxHeartbeats 4000000 in
lemma box_product (s : Finset I) (v : Finset J) : Box (s ×ˢ v) := by
  intro i hi j hj
  exact mem_product.mpr ⟨(mem_product.mp hi).1,(mem_product.mp hj).2⟩

set_option maxHeartbeats 4000000 in
lemma box_univ [Fintype I] [Fintype J] : Box (univ : Finset (I × J)) :=
  fun _ _ _ _ => mem_univ _

set_option maxHeartbeats 4000000 in
lemma Box.product (hr : Box r) : (r.image Prod.fst) ×ˢ (r.image Prod.snd) = r := by
  ext a
  constructor
  · intro h
    obtain ⟨h1,h2⟩ := mem_product.mp h
    obtain ⟨i,hi,hi'⟩ := mem_image.mp h1
    obtain ⟨j,hj,hj'⟩ := mem_image.mp h2
    simpa only [hi',hj',Prod.mk.eta] using hr i hi j hj
  · intro ha
    exact mem_product.mpr ⟨mem_image_of_mem _ ha,mem_image_of_mem _ ha⟩

set_option maxHeartbeats 4000000 in
lemma Preserves.left {f : I × J → E} (ht : Box t) (h : det t Prod.fst f) : Preserves t f := by
  intro i hi j hj _
  exact h _ (ht i hi j hj) _ hi rfl

set_option maxHeartbeats 4000000 in
lemma Box.cell_box (hr : Box r) {f : I × J → E} (hf : Preserves r f) (v : E) :
    Box (cell r f v) := by
  intro i hi j hj
  obtain ⟨hi,hi'⟩ := cell_iff.mp hi
  obtain ⟨hj,hj'⟩ := cell_iff.mp hj
  exact cell_iff.mpr ⟨hr i hi j hj,(hf i hi j hj (hi'.trans hj'.symm)).trans hi'⟩

set_option maxHeartbeats 4000000 in
lemma flag_splice (t : Finset (I × J)) {i j : I × J} (h : flag t i = flag t j) :
    flag t (i.1,j.2) = flag t i :=
  Prod.ext rfl (Prod.mk.inj h).2.symm

set_option maxHeartbeats 4000000 in
lemma flag_iff (ht : Box t) (a : I × J) : flag t a = focus ↔ a ∈ t := by
  simp only [flag,focus,Prod.mk.injEq,decide_eq_true_eq]
  exact mem_product.symm.trans (by rw [ht.product])

set_option maxHeartbeats 4000000 in
lemma select (ht : Box t) (hst : t ⊆ r) : cell r (flag t) focus = t := by
  ext i
  rw [cell_iff,flag_iff ht]
  exact ⟨And.right,fun h => ⟨hst h,h⟩⟩

set_option maxHeartbeats 4000000 in
lemma flag_mem [DecidableEq Flags] (ht : Box t) (hst : t ⊆ r) (hne : t.Nonempty) : focus ∈ r.image (flag t) :=
  let ⟨i,hi⟩ := hne
  mem_image.mpr ⟨i,hst hi,(flag_iff ht i).mpr hi⟩

set_option maxHeartbeats 4000000 in
lemma proper {f : Ω → E} (h : ¬ det s (null Ω) f) (v : E) :
    cell s f v ⊂ s := by
  refine ⟨filter_subset _ _,fun he => h ?_⟩
  intro i hi j hj _
  exact (cell_iff.mp (he hi)).2.trans (cell_iff.mp (he hj)).2.symm

set_option maxHeartbeats 4000000 in
lemma four_cost [Fintype E] (hb : Fintype.card E ≤ 4) (r : Finset (I × J)) (g : I × J → E) : ent r g ≤ r.card * (4 : ℝ) := by
  rcases eq_empty_or_nonempty r with rfl|hr
  · simp [ent,info,vol]
  have hp : (0:ℝ) < (r.image g).card :=
    Nat.cast_pos.mpr (card_pos.mpr (hr.image _))
  have hm : ((r.image g).card:ℝ) ≤ 4 := by
    exact_mod_cast (show (r.image g).card ≤ 4 from
      (card_le_univ _).trans hb)
  have hl : Real.log ((r.image g).card:ℝ) ≤ 4 := by
    linarith [Real.log_le_sub_one_of_pos hp]
  exact (ent_size _ _).trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))

set_option maxHeartbeats 4000000 in
lemma flag_info (r t : Finset (I × J)) (U : I × J → A) (W : I × J → B) :
    info r (flag t) U + info r (flag t) W ≤ 8 * r.card := by
  have h := four_cost (by decide : Fintype.card Flags ≤ 4) r (flag t)
  linarith [conditioning r (flag t) U, conditioning r (flag t) W]

set_option maxHeartbeats 4000000 in
lemma grant_nonneg (hc : 0 < c) (r : Finset (I × J)) :
    0 ≤ grant X U H c r := by
  unfold grant
  split <;> positivity

set_option maxHeartbeats 4000000 in
lemma grant_le (hc : 0 < c) (r : Finset (I × J)) :
    grant X U H c r ≤ 8/c := by
  unfold grant
  split
  · rfl
  · positivity

set_option maxHeartbeats 4000000 in
lemma credit_nonneg (hc : 0 < c) (r : Finset (I × J)) (f : I × J → E) :
    0 ≤ credit (grant X U H c) r f :=
  sum_nonneg fun _ _ => grant_nonneg hc _

set_option maxHeartbeats 4000000 in
lemma Big.pay (ht : Big r t c) (hc : 0 < c) : 8 * (r.card : ℝ) ≤ 8/c * t.card := by
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hc).mpr (by unfold Big at ht; linarith)

set_option maxHeartbeats 4000000 in
lemma Big.nonempty (hb : Big r t c) (hc : 0 < c) (hr : r.Nonempty) : t.Nonempty := by
  have hn : (0:ℝ) < (r.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hr)
  exact card_pos.mp (Nat.cast_pos.mp ((mul_pos hc hn).trans_le hb))

set_option maxHeartbeats 4000000 in
lemma grant_zero (hr : ¬ Easy X U H r) (c : ℝ) : grant X U H c r = 0 := by
  rw [grant, ite_eq_right hr]

set_option maxHeartbeats 4000000 in
lemma heavy_step (hc : 0 < c) (he : 0 ≤ e) (hr : ¬ Easy X U H r) (ht : Box t)
    (hst : t ⊆ r) (hb : Big r t c) (h : Easy X U H t) :
    Step U W e (grant X U H c) r (flag t) := by
  have hm : 8 / c * t.card ≤ credit (grant X U H c) r (flag t) := by
    calc
      _ = ∑ _i ∈ t, 8 / c := by rw [sum_const, nsmul_eq_mul,mul_comm]
      _ = ∑ i ∈ t, grant X U H c (blocks r (flag t) i) := by
        apply sum_congr rfl
        intro i hi
        rw [blocks,(flag_iff ht i).mpr hi,select ht hst,grant,ite_eq_left h]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hst (fun _ _ _ => grant_nonneg hc _)
  unfold Step
  rw [grant_zero hr c,mul_zero,add_zero]
  exact (sub_le_self _ (mul_nonneg he (nonneg ..))).trans
    ((flag_info r t U W).trans ((hb.pay hc).trans hm))

set_option maxHeartbeats 4000000 in
lemma heavy_nontrivial (hr : ¬ Easy X U H r) (ht : Box t)
    (hst : t ⊆ r) (hne : t.Nonempty) (h : Easy X U H t) :
    ¬ det r (null (I × J)) (flag t) := by
  obtain ⟨j,hj⟩ := hne
  intro hd
  have he : r = t := Subset.antisymm
    (fun i hi => (flag_iff ht i).mp ((hd i hi j (hst hj) rfl).trans ((flag_iff ht j).mpr hj))) hst
  exact hr (he.symm ▸ h)

def refineOn (f : I × J → E) (v : Flags) (i : I × J) : Option E :=
  if v = focus then some (f i) else none

def refineFlag (t : Finset (I × J)) (f : I × J → E) :=
  branch (flag t) (refineOn f)

set_option maxHeartbeats 4000000 in
lemma focus_eq {f : I × J → E} (ht : Box t) {i : I × J} (hi : i ∈ t) :
    refineFlag t f i = (focus, some (f i)) := by
  simp [refineFlag,branch,pair,refineOn,(flag_iff ht i).mpr hi]

set_option maxHeartbeats 4000000 in
lemma preserves_refine {f : I × J → E} (ht : Box t)
    (hp : Preserves t f) : Preserves r (refineFlag t f) := by
  intro i _ j _ h
  have he : flag t i = flag t j := (Prod.mk.inj h).1
  have hf := flag_splice t he
  by_cases hi : flag t i = focus
  · have h1 := (flag_iff ht i).mp hi
    have h2 := (flag_iff ht j).mp (he.symm.trans hi)
    rw [focus_eq ht h1, focus_eq ht h2] at h
    have hh : f i = f j := Option.some.inj (Prod.mk.inj h).2
    rw [focus_eq ht (ht i h1 j h2),focus_eq ht h1,hp i h1 j h2 hh]
  · simp only [refineFlag,branch,pair,refineOn,hf,ite_eq_right hi]

set_option maxHeartbeats 4000000 in
lemma refine_info (f : I × J → E) (ht : Box t) (hst : t ⊆ r) (hne : t.Nonempty)
    (V : I × J → C) :
    info r (refineFlag t f) V = info r (flag t) V + info t f V := by
  rw [refineFlag,branch_info,sum_eq_single focus]
  · rw [select ht hst]
    congr 1
    apply info_equiv
    · intro i _ j _ h
      simpa [refineOn] using h
    · intro i _ j _ h
      simp [refineOn,h]
  · intro a _ ha
    exact zero (s := cell r (flag t) a) (p := V) (f := refineOn f a)
      (fun _ _ _ _ _ => by simp [refineOn,ha])
  · intro h
    exact (h (@flag_mem I J r t (fun _ _ => Classical.propDecidable _) ht hst hne)).elim

set_option maxHeartbeats 4000000 in
lemma good_step {f : I × J → E} (hc : 0 < c) (he : 0 ≤ e) (hr : ¬ Easy X U H r)
    (ht : Box t) (hst : t ⊆ r) (hb : Big r t c) (hne : t.Nonempty)
    (h : Gain U W e c t f) :
    Step U W e (grant X U H c) r (refineFlag t f) := by
  have ec : ent r (refineFlag t f) = ent r (flag t) + ent t f :=
    refine_info f ht hst hne (null _)
  unfold Step
  rw [refine_info f ht hst hne U,refine_info f ht hst hne W,
      zero h.2.1,grant_zero hr c,ec,mul_zero]
  have hv : 0 ≤ e * ent r (flag t) := mul_nonneg he (nonneg ..)
  apply le_trans _ (credit_nonneg hc _ _)
  linarith only [hv,h.2.2,flag_info r t U W,hb.pay hc]

set_option maxHeartbeats 4000000 in
lemma good_nontrivial {f : I × J → E} (hc : 0 < c)
    (ht : Box t) (hst : t ⊆ r) (hne : t.Nonempty)
    (h : Gain U W e c t f) :
    ¬ det r (null (I × J)) (refineFlag t f) := by
  intro hd
  have hf : det t (null (I × J)) f := by
    intro i hi j hj _
    have hv := hd i (hst hi) j (hst hj) rfl
    rw [focus_eq ht hi,focus_eq ht hj] at hv
    exact Option.some.inj (Prod.mk.inj hv).2
  have he : ent t f = 0 := zero hf
  have hn : info t f U + (8/c) * t.card > 0 := add_pos_of_nonneg_of_pos (nonneg ..)
      (mul_pos (by positivity) (Nat.cast_pos.mpr (card_pos.mpr hne)))
  have hm := h.2.2
  rw [he,mul_zero] at hm
  exact hn.not_ge hm

set_option maxHeartbeats 4000000 in
lemma easy_empty (X : I × J → D) (U : I × J → A) (H : ℝ) : Easy X U H ∅ := by
  simp [Easy,info,vol]

set_option maxHeartbeats 4000000 in
theorem divide (X : I × J → D) (U : I × J → A) (W : I × J → B)
    (H : ℝ) (hc : 0 < c) (he : 0 ≤ e) (hr : Box r) :
    ∃ ℓ : I × J → Finset (I × J),
      info r ℓ U + info r ℓ W ≤ e * (r.card * Real.log r.card) + r.card * (8 / c) ∧
      ∀ i ∈ r, Easy X U H (blocks r ℓ i) ∨ Hard X U W e c H (blocks r ℓ i) := by
  let Leaf := fun s => Easy X U H s ∨ Hard X U W e c H s
  have move : ∀ s, Box s → Leaf s ∨ ∃ (F : Type) (f : I × J → F),
      Step U W e (grant X U H c) s f ∧
      ∀ a ∈ s.image f, cell s f a ⊂ s ∧ Box (cell s f a) := by
    intro s hs
    by_cases hh : Easy X U H s
    · exact .inl (.inl hh)
    have hn : s.Nonempty := nonempty_iff_ne_empty.mpr
      (fun h => hh (by rw [h]; apply easy_empty))
    by_cases hl : Hard X U W e c H s
    · exact .inl (.inr hl)
    have hm : ¬ ∀ t ⊆ s, Box t → Big s t c → ¬ Easy X U H t ∧
        ∀ (F : Type) (f : I × J → F), ¬ Gain U W e c t f :=
      fun h => hl ⟨hs,hh,h⟩
    push Not at hm
    obtain ⟨t,hst,ht,hb,hbad⟩ := hm
    have hne := hb.nonempty hc hn
    by_cases h : Easy X U H t
    · exact .inr ⟨Flags,flag t, heavy_step hc he hh ht hst hb h, fun a _ =>
        ⟨proper (heavy_nontrivial hh ht hst hne h) a,
         hs.cell_box (fun _ _ _ _ e => flag_splice t e) _⟩⟩
    obtain ⟨F,f,hf⟩ := hbad h
    exact .inr ⟨Flags × Option F,refineFlag t f, good_step hc he hh ht hst hb hne hf,
      fun a _ => ⟨proper (good_nontrivial hc ht hst hne hf) a,
        hs.cell_box (preserves_refine ht hf.1) _⟩⟩
  obtain ⟨ℓ,hℓ,hl⟩ := affordable_partition U W e (grant X U H c) Box Leaf r hr move
  exact ⟨ℓ,total_cost _ _ _ _ hℓ he (grant_nonneg hc _) (fun _ _ => grant_le hc _),hl⟩

set_option maxHeartbeats 4000000 in
lemma info_of_list {f : Ω → E} {M : ℝ} [DecidableEq E]
    (h : ∀ i ∈ s, (((blocks s p i).image f).card : ℝ) ≤ M) :
    info s f p ≤ s.card * Real.log M := by
  have ht : ∑ a ∈ s.image p, ((cell s p a).card : ℝ) = s.card := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using by_cells s p (fun _ => (1:ℝ))
  rw [← cells_ent,← ht,sum_mul]
  apply sum_le_sum
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  let B := blocks s p i
  have hp : (0:ℝ) < (B.image f).card :=
    Nat.cast_pos.mpr (card_pos.mpr ((show B.Nonempty from ⟨i,cell_iff.mpr ⟨hi,rfl⟩⟩).image f))
  apply le_trans (ent_size B f)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he : @image Ω E (fun _ _ => Classical.propDecidable _) f B = B.image f := by
    congr
    exact Subsingleton.elim _ _
  rw [he]
  exact Real.log_le_log hp (h _ hi)

set_option maxHeartbeats 4000000 in
lemma Hard.no_easy (hr : Hard X U W e c H r) (hst : t ⊆ r) (ht : Box t) (hb : Big r t c) :
    ¬ Easy X U H t :=
  (hr.2.2 _ hst ht hb).1

set_option maxHeartbeats 4000000 in
lemma Hard.no_gain (hr : Hard X U W e c H r) (hst : t ⊆ r) (ht : Box t) (hb : Big r t c)
    (f : I × J → E) : ¬ Gain U W e c t f :=
  (hr.2.2 _ hst ht hb).2 _ f

def Gap (e c : ℝ) (M K : ℕ) :=
  Real.log (16 * (M:ℝ)) + 8/c ≤ e * Real.log (c * K)

set_option maxHeartbeats 4000000 in
lemma gap_exists (e c : ℝ) (he : 0 < e) (hc : 0 < c) (M : ℕ) :
    ∃ K : ℕ, M < K ∧ Gap e c M K := by
  let h := (Real.log (16 * (M:ℝ)) + 8/c) / e
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp h / c)
  refine ⟨n + M + 1,by omega,?_⟩
  have hm : Real.exp h ≤ c*((n+M+1 : ℕ) : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp (hn.le.trans (Nat.cast_le.mpr (by omega)))
  have ht := Real.log_le_log (Real.exp_pos h) hm
  rw [Real.log_exp] at ht
  unfold Gap
  rw [mul_comm e]
  exact (div_le_iff₀ he).mp ht

set_option maxHeartbeats 4000000 in
lemma choose_thresholds (e c : ℝ) (he : 0 < e) (hc : 0 < c) :
    ∃ K : ℕ → ℕ, StrictMono K ∧ (∀ i, 1 ≤ K i) ∧ ∀ i, Gap e c (K i) (K (i+1)) := by
  choose f hf using gap_exists e c he hc
  let K : ℕ → ℕ := Nat.rec 1 (fun _ x => f x)
  have hm : StrictMono K := strictMono_nat_of_lt_succ (fun i => (hf (K i)).1)
  exact ⟨K,hm,fun i => hm.monotone (Nat.zero_le i),fun i => (hf (K i)).2⟩

set_option maxHeartbeats 4000000 in
theorem Hard.exclude {f : I × J → E} {M K : ℕ}
    (hr : Hard X U W e c H r) (hst : t ⊆ r) (ht : Box t) (hb : Big r t c)
    (he : 0 ≤ e) (hc : 0 < c) (hk : 0 < K) (gap : Gap e c M K)
    (hf : Preserves t f) (hd : det t W f)
    (hm : ∀ i ∈ t, co t f i * K ≤ r.card)
    (hi : info t f U ≤ t.card * Real.log (16 * (M:ℝ))) : False := by
  have hp : 0 < c * K := by positivity
  have hq : (t.card : ℝ) * Real.log (c * K) ≤ ent t f := by
    apply ent_lo _ _ _ hp
    intro i h
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (hm i h) hc.le).trans hb
  apply hr.no_gain hst ht hb f
  refine ⟨hf,hd,?_⟩
  have hg := mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α := ℝ) t.card)
  linarith only [hg,hi,mul_le_mul_of_nonneg_left hq he]

set_option maxHeartbeats 4000000 in
lemma info_by_hint {f : Ω → D} {g : Ω → E} [DecidableEq E] [DecidableEq D]
    {K V : ℕ} (hg : (s.image g).card ≤ K)
    (hf : ∀ i ∈ s, ((blocks s (pair p g) i).image f).card ≤ V)
    (hk : 0 < K) (hv : 0 < V) :
    info s f p ≤ s.card * Real.log ((V:ℝ) * K) := by
  have h1 : info s g p ≤ s.card * Real.log (K:ℝ) := by
    apply info_of_list
    intro i _
    exact_mod_cast (card_le_card (image_mono g (show blocks s p i ⊆ s from filter_subset _ _))).trans hg
  have h2 : info s f (pair p g) ≤ s.card * Real.log (V:ℝ) :=
    info_of_list (fun i hi => by exact_mod_cast hf i hi)
  rw [Real.log_mul (by positivity) (by positivity)]
  linarith [sub_info s f g p]

set_option maxHeartbeats 4000000 in
lemma Preserves.right {f : I × J → E} (ht : Box t) (h : det t Prod.snd f) : Preserves t f := by
  intro i hi j hj he
  exact (h _ (ht i hi j hj) _ hj rfl).trans he.symm

set_option maxHeartbeats 4000000 in
lemma Box.sub {r₁ : Finset I} {r₂ : Finset J} (hr : Box r)
    (h1 : r₁ ⊆ r.image Prod.fst) (h2 : r₂ ⊆ r.image Prod.snd) : r₁ ×ˢ r₂ ⊆ r := by
  rw [← hr.product]
  exact product_subset_product h1 h2

end
end RectanglePartitions
end
