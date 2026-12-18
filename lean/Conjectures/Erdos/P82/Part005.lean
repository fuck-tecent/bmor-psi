import Conjectures.Erdos.P82.Part004

section SourceTraceDensity
namespace Bounty.Regular82.Trace
noncomputable section
open Finset Real
open scoped Classical
variable {V : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def edge (G : SimpleGraph V) (x y : V) : ℝ := if G.Adj x y then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unit_distance {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |a - b| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [ha.2,hb.1],by linarith [ha.1,hb.2]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem edge_bounds (G : SimpleGraph V) (x y : V) : edge G x y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold edge
  split <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degree_bounds (G : SimpleGraph V) (s : Finset V) (x : V) :
    degree (edge G) s x ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨div_nonneg (sum_nonneg fun y _ => (edge_bounds G x y).1) (Nat.cast_nonneg _),
    div_le_one_of_le₀ ((sum_le_sum (s:=s) fun y _ => (edge_bounds G x y).2).trans_eq
      (by simp)) (Nat.cast_nonneg _)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem square_error_bounds (G : SimpleGraph V) (s : Finset V) (x : V)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    squareError (edge G) s p x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sq_nonneg _,?_⟩
  simpa [squareError] using pow_le_pow_left₀ (abs_nonneg _)
    (unit_distance (degree_bounds G s x) hp) 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem edge_links (G : SimpleGraph V) (s : Finset V) (x : V) :
    degree (edge G) s x * s.card = Control.links G s x := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h,Control.links,Control.nbr]
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  rw [degree,div_mul_cancel₀ _ hn,Control.links_sum]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_square_of_abs (G : SimpleGraph V) (s : Finset V)
    (hs : s.Nonempty) {p γ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (h : (∑ x ∈ s, |Control.links G s x - p * s.card|) ≤ (1 + γ * s.card) * s.card) :
    (∑ x ∈ s, squareError (edge G) s p x) ≤ 1 + γ * s.card := by
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  apply le_of_mul_le_mul_right _ hn
  rw [sum_mul]
  refine le_trans (sum_le_sum ?_) h
  intro x _
  rw [← edge_links, ← sub_mul, abs_mul, abs_of_pos hn]
  apply mul_le_mul_of_nonneg_right _ hn.le
  unfold squareError
  rw [← sq_abs,sq]
  exact mul_le_of_le_one_right (abs_nonneg _) (unit_distance (degree_bounds G s x) hp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem variance_subset [Fintype V] [Nonempty V] (G : SimpleGraph V) {γ : ℝ} (hγ : 0 < γ) :
    ∃ s : Finset V, s.Nonempty ∧ (Fintype.card V : ℝ) ≤ s.card * exp (1 / γ) ∧
      ∃ p ∈ Set.Icc (0 : ℝ) 1, (∑ x ∈ s, squareError (edge G) s p x) ≤ 1 + γ * s.card := by
  obtain ⟨s,hs,hsize,h⟩ := Control.dense_subset G hγ
  exact ⟨s,hs,hsize,Control.density G s,Control.density_bounds G s,
    mean_square_of_abs G s hs (Control.density_bounds G s) h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sender_subset (G : SimpleGraph V) (s : Finset V) (hs : s.Nonempty)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ t : Finset V, t ⊆ s ∧ t.Nonempty ∧ (s.card : ℝ) ≤ t.card * exp (1 / γ) ∧
      ∃ p ∈ Set.Icc (0 : ℝ) 1, (∑ x ∈ t, squareError (edge G) t p x) ≤ 1 + γ * t.card := by
  let _ : Nonempty ↥s := by obtain ⟨x,hx⟩ := hs; exact ⟨⟨x,hx⟩⟩
  let ι : ↥s ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let G' : SimpleGraph ↥s := G.comap ι
  obtain ⟨t,ht,hsize,p,hp,h⟩ := variance_subset G' hγ
  refine ⟨t.map ι,?_,ht.map,?_,p,hp,?_⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact y.property
  · simpa using hsize
  · have ha (x y : ↥s) : edge G (ι x) (ι y) = edge G' x y := by
      unfold edge
      have he : G.Adj (ι x) (ι y) ↔ G'.Adj x y := Iff.rfl
      by_cases hxy : G'.Adj x y <;> simp [he,hxy]
    simpa only [squareError,degree,sum_map,card_map,ha] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem variance_value (G : SimpleGraph V) (s : Finset V) (hs : s.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ v ∈ Set.Icc (0 : ℝ) 1, (∑ x ∈ s, squareError (edge G) s p x) = s.card * v := by
  have hn : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  refine ⟨(∑ x ∈ s, squareError (edge G) s p x) / s.card, ⟨?_,?_⟩,
    (mul_div_cancel₀ _ hn.ne').symm⟩
  · exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hn.le
  · apply (div_le_one hn).mpr
    simpa using sum_le_sum (s := s) fun x _ => (square_error_bounds G s x hp).2
end
end Bounty.Regular82.Trace
end SourceTraceDensity
section SourceEntBase
namespace Bounty.Regular82.Ent
noncomputable section
open Finset Real
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {F : Type} [AddCommGroup F] [Fintype F]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Prob (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Dom (p q : X → ℝ) : Prop := ∀ x, 0 < p x → 0 < q x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def av (p f : X → ℝ) : ℝ := ∑ x, p x * f x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cost (p : X → ℝ) (x : X) : ℝ := -log (p x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cross (p q : X → ℝ) : ℝ := av p (cost q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def H (p : X → ℝ) : ℝ := cross p p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def KL (p q : X → ℝ) : ℝ := cross p q - H p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mix (q : Y → ℝ) (k : Y → X → ℝ) (x : X) : ℝ := ∑ y, q y * k y x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def conv (p q : F → ℝ) (s : F) : ℝ := ∑ x, p x * q (s-x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def dyad (p : F → ℝ) : ℕ → F → ℝ
  | 0 => p
  | n+1 => conv (dyad p n) (dyad p n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def energy (p : X → ℝ) : ℝ := ∑ x, p x ^ 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_reflect (f : F → ℝ) (s : F) : ∑ x, f (s-x) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.subLeft s) f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_shift (f : F → ℝ) (s : F) : ∑ x, f (x-s) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.subRight s) f
variable {p q : X → ℝ} {r : Y → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_const (hp : Prob p) (a : ℝ) : av p (fun _ => a) = a := by
  unfold av
  rw [← sum_mul, hp.2, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_sub (p f g : X → ℝ) : av p (fun x => f x - g x) = av p f - av p g := by
  simp only [av, mul_sub, sum_sub_distrib]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_add (p f g : X → ℝ) : av p (fun x => f x + g x) = av p f + av p g := by
  simp only [av, mul_add, sum_add_distrib]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_mul (p : X → ℝ) (a : ℝ) (f : X → ℝ) :
    av p (fun x => a * f x) = a * av p f := by
  unfold av
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_mono (hp : Prob p) {f g : X → ℝ} (h : ∀ x, 0 < p x → f x ≤ g x) :
    av p f ≤ av p g := by
  apply sum_le_sum
  intro x _
  rcases (hp.1 x).eq_or_lt with hx|hx
  · simp [← hx]
  exact mul_le_mul_of_nonneg_left (h x hx) hx.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_congr (hp : Prob p) {f g : X → ℝ} (h : ∀ x, 0 < p x → f x = g x) :
    av p f = av p g :=
  le_antisymm (av_mono hp fun x hx => (h x hx).le) (av_mono hp fun x hx => (h x hx).ge)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_choose (hp : Prob p) {f : X → ℝ} {a : ℝ} (h : av p f ≤ a) :
    ∃ x, 0 < p x ∧ f x ≤ a := by
  by_contra! hh
  have : av p (fun _ => a) < av p f := by
    apply sum_lt_sum
    · intro x _
      rcases (hp.1 x).eq_or_lt with hx|hx
      · simp [← hx]
      exact mul_le_mul_of_nonneg_left (hh x hx).le hx.le
    · obtain ⟨x,hx⟩ : ∃ x, 0 < p x := by
        by_contra! hn
        have := sum_nonpos (s := univ) (fun x _ => hn x)
        rw [hp.2] at this
        norm_num at this
      exact ⟨x,mem_univ x,mul_lt_mul_of_pos_left (hh x hx) hx⟩
  exact (not_lt_of_ge h) ((av_const hp a) ▸ this)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_mix (r : Y → ℝ) (k : Y → X → ℝ) (f : X → ℝ) :
    av r (fun y => av (k y) f) = av (mix r k) f := by
  unfold av mix
  simp_rw [mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mix_prob (hr : Prob r) {k : Y → X → ℝ} (hk : ∀ y, 0 < r y → Prob (k y)) :
    Prob (mix r k) := by
  constructor
  · intro x
    apply sum_nonneg
    intro y _
    rcases (hr.1 y).eq_or_lt with hy|hy
    · simp [← hy]
    exact mul_nonneg hy.le ((hk y hy).1 x)
  · unfold mix
    rw [sum_comm]
    simp_rw [← mul_sum]
    exact (av_congr hr (f := fun y => ∑ x, k y x) (g := fun _ => 1)
      fun y hy => (hk y hy).2).trans (av_const hr 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mix_pos (hr : Prob r) {k : Y → X → ℝ} (hk : ∀ y, 0 < r y → Prob (k y))
    {y : Y} {x : X} (hy : 0 < r y) (hx : 0 < k y x) : 0 < mix r k x := by
  apply lt_of_lt_of_le (mul_pos hy hx)
  apply single_le_sum _ (mem_univ y)
  intro z _
  rcases (hr.1 z).eq_or_lt with hz|hz
  · simp [← hz]
  exact mul_nonneg hz.le ((hk z hz).1 x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gibbs_subprob (hp : Prob p) (hq : ∀ x, 0 ≤ q x) (hs : ∑ x, q x ≤ 1)
    (hd : Dom p q) : H p ≤ cross p q := by
  have h : H p - cross p q ≤ ∑ x, (q x - p x) := by
    unfold H cross av cost
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro x _
    rcases (hp.1 x).eq_or_lt with hx|hx
    · simp [← hx, hq]
    have hy := hd x hx
    have hlog := log_le_sub_one_of_pos (div_pos hy hx)
    rw [log_div hy.ne' hx.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hx.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne', mul_one] at hmul
    linarith
  rw [sum_sub_distrib,hp.2] at h
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gibbs (hp : Prob p) (hq : Prob q) (hd : Dom p q) : H p ≤ cross p q :=
  gibbs_subprob hp hq.1 hq.2.le hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kl_nn (hp : Prob p) (hq : Prob q) (hd : Dom p q) : 0 ≤ KL p q :=
  sub_nonneg.mpr (gibbs hp hq hd)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_le_one (hp : Prob p) (x : X) : p x ≤ 1 :=
  (single_le_sum (f := p) (fun y _ => hp.1 y) (mem_univ x)).trans hp.2.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem H_nn (hp : Prob p) : 0 ≤ H p := by
  rw [← av_const hp 0]
  exact av_mono hp fun x hx => neg_nonneg.mpr (log_nonpos hx.le (prob_le_one hp x))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem H_mix (hr : Prob r) {k : Y → X → ℝ} (hk : ∀ y, 0 < r y → Prob (k y)) :
    av r (fun y => H (k y)) ≤ H (mix r k) := by
  unfold H cross
  rw [← av_mix]
  exact av_mono hr fun y hy => gibbs (hk y hy) (mix_prob hr hk)
    fun _ hx => mix_pos hr hk hy hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_conv {p q : F → ℝ} (hp : Prob p) (hq : Prob q) : Prob (conv p q) := by
  constructor
  · exact fun _ => sum_nonneg fun x _ => mul_nonneg (hp.1 x) (hq.1 _)
  · unfold conv
    rw [sum_comm]
    simp_rw [← mul_sum, sum_shift, hq.2, mul_one]
    exact hp.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_dyad {p : F → ℝ} (hp : Prob p) (n : ℕ) : Prob (dyad p n) := by
  induction n with
  | zero => exact hp
  | succ _ ih => exact prob_conv ih ih
end
end Bounty.Regular82.Ent
end SourceEntBase
section SourceEntJoint
namespace Bounty.Regular82.Ent
noncomputable section
open Finset Real
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {F : Type} [AddCommGroup F] [Fintype F]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def joint (p : X → ℝ) (k : X → Y → ℝ) (z : X × Y) : ℝ := p z.1 * k z.1 z.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def copies (p : X → ℝ) := joint p (fun _ => p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def diffLaw (p : F → ℝ) (d : F) := ∑ x, p x * p (x-d)
variable {p : X → ℝ} {k : X → Y → ℝ}
omit [Fintype Y] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joint_pos (hp : Prob p) {x : X} {y : Y} :
    0 < joint p k (x,y) ↔ 0 < p x ∧ 0 < k x y := by
  unfold joint
  dsimp
  rw [mul_pos_iff]
  exact or_iff_left (fun h => (hp.1 x).not_gt h.1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_joint (p : X → ℝ) (k : X → Y → ℝ) (f : X × Y → ℝ) :
    av (joint p k) f = av p (fun x => av (k x) fun y => f (x,y)) := by
  simp only [av, joint, Fintype.sum_prod_type, mul_sum, mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_joint (hp : Prob p) (hk : ∀ x, 0 < p x → Prob (k x)) : Prob (joint p k) := by
  constructor
  · rintro ⟨x,y⟩
    rcases (hp.1 x).eq_or_lt with hx|hx
    · simp [joint, ← hx]
    exact mul_nonneg hx.le ((hk x hx).1 y)
  · unfold joint
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum]
    exact (av_congr hp (f := fun x => ∑ y, k x y) (g := fun _ => 1)
      fun x hx => (hk x hx).2).trans (av_const hp 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_joint_left (hp : Prob p) (hk : ∀ x, 0 < p x → Prob (k x)) (f : X → ℝ) :
    av (joint p k) (fun z => f z.1) = av p f := by
  rw [av_joint]
  exact av_congr hp fun x hx => av_const (hk x hx) (f x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_joint_right (p : X → ℝ) (k : X → Y → ℝ) (f : Y → ℝ) :
    av (joint p k) (fun z => f z.2) = av (mix p k) f := by
  rw [av_joint]
  exact av_mix p k f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem H_joint (hp : Prob p) (hk : ∀ x, 0 < p x → Prob (k x)) :
    H (joint p k) = H p + av p (fun x => H (k x)) := by
  calc
    H (joint p k) = av (joint p k) (fun z => cost p z.1 + cost (k z.1) z.2) := by
      apply av_congr (prob_joint hp hk)
      rintro ⟨x,y⟩ h
      obtain ⟨hx,hy⟩ := (joint_pos hp).mp h
      simp [cost, joint, log_mul hx.ne' hy.ne', add_comm]
    _ = _ := by rw [av_add, av_joint_left hp hk, av_joint]; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_copies (hp : Prob p) : Prob (copies p) :=
  prob_joint hp fun _ _ => hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem H_copies (hp : Prob p) : H (copies p) = 2 * H p := by
  rw [copies, H_joint hp (fun _ _ => hp), av_const hp, two_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_copies_left (hp : Prob p) (f : X → ℝ) :
    av (copies p) (fun z => f z.1) = av p f :=
  av_joint_left hp (fun _ _ => hp) f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_copies_right (hp : Prob p) (f : X → ℝ) :
    av (copies p) (fun z => f z.2) = av p f := by
  rw [copies, av_joint]
  exact av_const hp (av p f)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_diff (p f : F → ℝ) :
    av (copies p) (fun z => f (z.1-z.2)) = av (diffLaw p) f := by
  unfold copies
  rw [av_joint]
  unfold av diffLaw
  simp_rw [sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  have h := sum_reflect (fun y => p x * (p y * f (x-y))) x
  simp only [sub_sub_cancel, ← mul_assoc] at h ⊢
  exact h.symm
variable {a b : F → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_diff (ha : Prob a) : Prob (diffLaw a) := by
  constructor
  · exact fun _ => sum_nonneg fun _ _ => mul_nonneg (ha.1 _) (ha.1 _)
  · unfold diffLaw
    rw [sum_comm]
    simp_rw [← mul_sum, sum_reflect, ha.2, mul_one]
    exact ha.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem diff_pos (ha : Prob a) {u v : F} (hu : 0 < a u) (hv : 0 < a v) :
    0 < diffLaw a (u-v) := by
  have h : 0 < a u * a (u-(u-v)) := by simpa using mul_pos hu hv
  exact h.trans_le (single_le_sum (f := fun x => a x * a (x-(u-v)))
    (fun _ _ => mul_nonneg (ha.1 _) (ha.1 _)) (mem_univ u))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem diff_dom (ha : Prob a) (hb : Prob b) (hd : Dom a b) : Dom (diffLaw a) (diffLaw b) := by
  intro d h
  obtain ⟨u,hu⟩ : ∃ u, 0 < a u * a (u-d) := by
    by_contra! hn
    exact h.not_ge (sum_nonpos fun u _ => hn u)
  obtain ⟨hp,hq⟩ := (joint_pos ha (k := fun _ => a) (x := u) (y := u-d)).mp hu
  simpa using diff_pos hb (hd u hp) (hd _ hq)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Reflected (a : F → ℝ) (s : F) : Prop := ∀ u, a (s-u) = a u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_reflect {s : F} (h : Reflected a s) (f : F → ℝ) :
    av a (fun u => f (s-u)) = av a f := by
  unfold Reflected at h
  simpa only [h, av] using sum_reflect (fun u => a u * f u) s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_both {q : F → ℝ} {k : F → F → ℝ} (hq : Prob q)
    (hr : ∀ s, 0 < q s → Reflected (k s) s)
    (f : F → ℝ) :
    av (joint q k) (fun z => f z.2 + f (z.1-z.2)) = 2 * av (mix q k) f := by
  rw [av_add, av_joint_right, av_joint, two_mul]
  congr 1
  rw [← av_mix]
  exact av_congr hq fun s hs => av_reflect (hr s hs) f
end
end Bounty.Regular82.Ent
end SourceEntJoint
section SourceEntMap
namespace Bounty.Regular82.Ent
noncomputable section
open Finset Real
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {F : Type} [AddCommGroup F] [Fintype F]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def push (p : X → ℝ) (f : X → Y) (y : Y) := ∑ x, if f x = y then p x else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def GGMT (m : ℕ) (C : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], (∀ x : G, m • x = 0) →
    ∀ (p : G → ℝ), Prob p → ∀ s : G, Reflected p s →
    ∃ V : AddSubgroup G, H (push p (QuotientAddGroup.mk' V)) ≤ 2*C*(H (diffLaw p)-H p) ∧
      log (Nat.card V) ≤ H p + 2*C*(H (diffLaw p)-H p)
variable {p q : X → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_push (p : X → ℝ) (f : X → Y) (g : Y → ℝ) :
    av p (fun x => g (f x)) = av (push p f) g := by
  unfold av push
  simp_rw [sum_mul, ite_mul, zero_mul]
  rw [sum_comm (s := (univ : Finset Y))]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_push (hp : Prob p) (f : X → Y) : Prob (push p f) := by
  constructor
  · exact fun _ => sum_nonneg fun x _ => ite_nonneg (hp.1 x) le_rfl
  · simpa [av] using (av_push p f (fun _ => 1)).symm.trans (av_const hp 1)
omit [Fintype Y] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_pos (hp : Prob p) (f : X → Y) {x : X} (hx : 0 < p x) :
    0 < push p f (f x) := by
  have h := single_le_sum (f := fun t => if f t = f x then p t else 0)
    (fun y _ => ite_nonneg (hp.1 y) le_rfl) (mem_univ x)
  simp only [if_true] at h
  exact hx.trans_le h
omit [Fintype Y] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dom_push (hq : Prob q) (hd : Dom p q) (f : X → Y) : Dom (push p f) (push q f) := by
  intro y h
  obtain ⟨x,hx,he⟩ : ∃ x, 0 < p x ∧ f x = y := by
    by_contra! hn
    apply h.not_ge
    apply sum_nonpos
    intro x _
    split_ifs with hx
    · exact le_of_not_gt fun hp => hn x hp hx
    · exact le_rfl
  rw [← he]
  exact push_pos hq f (hd x hx)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_comp (p : X → ℝ) (f : X → Y) (g : Y → Z) :
    push (push p f) g = push p (g ∘ f) := by
  funext z
  simpa [av, mul_ite, push, Function.comp_def] using (av_push p f
    (fun y => if g y = z then 1 else 0)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_id (p : X → ℝ) : push p id = p := by
  ext
  simp [push]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kl_push (hp : Prob p) (hq : Prob q) (hd : Dom p q) (f : X → Y) :
    KL (push p f) (push q f) ≤ KL p q := by
  let g := fun y => push p f y / push q f y
  let r := fun x => q x * g (f x)
  have hp' := prob_push hp f
  have hq' := prob_push hq f
  have hr : Prob r := by
    constructor
    · exact fun x => mul_nonneg (hq.1 x) (div_nonneg (hp'.1 _) (hq'.1 _))
    · change av q (fun x => g (f x)) = 1
      rw [av_push]
      refine Eq.trans ?_ hp'.2
      apply sum_congr rfl
      intro y _
      rcases (hp'.1 y).eq_or_lt with hy|hy
      · simp [g, ← hy]
      · exact mul_div_cancel₀ _ (dom_push hq hd f y hy).ne'
  have hdr : Dom p r := fun x hx => mul_pos (hd x hx)
    (div_pos (push_pos hp f hx) (push_pos hq f (hd x hx)))
  have e : cross p r = cross p q + H (push p f) - cross (push p f) (push q f) := by
    unfold H cross
    rw [← av_push, ← av_push, ← av_add, ← av_sub]
    apply av_congr hp
    intro x hx
    have hu := push_pos hp f hx
    have hv := push_pos hq f (hd x hx)
    unfold cost r g
    rw [log_mul (hd x hx).ne' (div_pos hu hv).ne',log_div hu.ne' hv.ne']
    ring
  have h := gibbs hp hr hdr
  unfold KL
  linarith
variable {G : Type} [AddCommGroup G] [Fintype G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_conv (a b g : F → ℝ) :
    av (conv a b) g = av a (fun x => av b fun y => g (x+y)) := by
  unfold av conv
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  have h := sum_shift (fun y => a x * (b y * g (x+y))) x
  simpa only [add_sub_cancel, add_sub_cancel_left, add_sub_cancel_right, add_sub_assoc,
    /- term -/ add_comm x, sub_add_cancel, ← mul_assoc] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_conv (a b : F → ℝ) (f : F →+ G) :
    push (conv a b) f = conv (push a f) (push b f) := by
  have h (g : G → ℝ) : av (push (conv a b) f) g = av (conv (push a f) (push b f)) g := by
    rw [← av_push, av_conv, av_conv, ← av_push]
    apply sum_congr rfl
    intro x _
    dsimp
    simp_rw [map_add]
    rw [← av_push]
  funext z
  simpa [av, mul_ite] using h (fun y => if y = z then 1 else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_dyad (a : F → ℝ) (f : F →+ G) (n : ℕ) :
    push (dyad a n) f = dyad (push a f) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dyad, push_conv, ih, dyad]
end
end Bounty.Regular82.Ent
end SourceEntMap
section SourceEntCoset
namespace Bounty.Regular82.Ent
noncomputable section
open Finset Real
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {F : Type} [AddCommGroup F] [Fintype F]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Cap (p : F → ℝ) (l : ℝ) : Prop :=
  ∀ V : AddSubgroup F, ∀ z : F ⧸ V,
  push p (QuotientAddGroup.mk' V) z ≤ exp (l * (log (Nat.card V) - log (Nat.card F)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def M (C : ℝ) := 100*(C+1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def eps (C : ℝ) := 1/(100*M C)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mass (p : F → ℝ) (V : AddSubgroup F) (a : F) := ∑ x, if x-a ∈ V then p x else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_bot (p : F → ℝ) (a : F) : mass p ⊥ a = p a := by
  simp [mass, sub_eq_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_eq_push (p : F → ℝ) (V : AddSubgroup F) (a : F) :
    mass p V a = push p (QuotientAddGroup.mk' V) (QuotientAddGroup.mk' V a) := by
  apply sum_congr rfl
  intro x _
  have e : QuotientAddGroup.mk' V x = QuotientAddGroup.mk' V a ↔ x-a ∈ V :=
    QuotientAddGroup.eq_iff_sub_mem
  simp only [e]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_push {G : Type} [AddCommGroup G] [Fintype G]
    (p : F → ℝ) (f : F →+ G) (V : AddSubgroup G) (a : F) :
    mass (push p f) V (f a) = mass p (V.comap f) a := by
  simpa [av, mass, mul_ite, map_sub] using
    (av_push p f fun y => if y - f a ∈ V then 1 else 0).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem quotient_size (V : AddSubgroup F) (W : AddSubgroup (F ⧸ V)) :
    Nat.card (W.comap (QuotientAddGroup.mk' V)) = Nat.card W * Nat.card V := by
  have h : 0 < W.index := by rw [AddSubgroup.index_eq_card]; exact Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left h
  have e := (W.comap (QuotientAddGroup.mk' V)).index_mul_card
  rw [W.index_comap_of_surjective (QuotientAddGroup.mk'_surjective V)] at e
  rw [e, ← mul_assoc, W.index_mul_card, ← V.index_eq_card, V.index_mul_card]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem quotient_log (V : AddSubgroup F) (W : AddSubgroup (F ⧸ V)) :
    log (Nat.card (W.comap (QuotientAddGroup.mk' V))) =
    log (Nat.card W) + log (Nat.card V) := by
  rw [quotient_size, Nat.cast_mul, log_mul]
  · exact_mod_cast (Nat.card_pos (α := W)).ne'
  · exact_mod_cast (Nat.card_pos (α := V)).ne'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem quotient_exp {m : ℕ} (hm : ∀ x : F, m • x = 0) (V : AddSubgroup F) :
    ∀ x : F ⧸ V, m • x = 0 := by
  intro x
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective V x
  rw [← map_nsmul, hm u, map_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_nat_card_nn (X : Type) [Finite X] [Nonempty X] : 0 ≤ log (Nat.card X) :=
  log_nonneg (by exact_mod_cast Nat.card_pos (α := X))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cap_conv {p q : F → ℝ} {l : ℝ} (hp : Prob p) (hq : Cap q l) :
    Cap (conv p q) l := by
  intro V z
  rw [push_conv]
  have h := prob_push hp (QuotientAddGroup.mk' V)
  exact (av_mono h (f := fun x => push q (QuotientAddGroup.mk' V) (z-x))
    (g := fun _ => exp (l * (log (Nat.card V) - log (Nat.card F))))
    fun x _ => hq V (z-x)).trans (av_const h _).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cap_dyad {p : F → ℝ} {l : ℝ} (hp : Prob p) (hc : Cap p l) (j : ℕ) :
    Cap (dyad p j) l := by
  induction j with
  | zero => exact hc
  | succ j ih => exact cap_conv (prob_dyad hp j) ih
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cap_entropy {p q : F → ℝ} {l : ℝ} (hp : Prob p) (hq : Prob q) (hd : Dom q p)
    (hc : Cap p l) (V : AddSubgroup F) :
    l*(log (Nat.card F)-log (Nat.card V)) ≤ H (push q (QuotientAddGroup.mk' V)) + KL q p := by
  let f := QuotientAddGroup.mk' V
  have hi := kl_push hq hp hd f
  have h : l*(log (Nat.card F)-log (Nat.card V)) ≤ cross (push q f) (push p f) := by
    rw [← av_const (prob_push hq f) (l*(log (Nat.card F)-log (Nat.card V)))]
    apply av_mono (prob_push hq f)
    intro z hz
    have e := log_le_log (dom_push hp hd f z hz) (hc V z)
    rw [log_exp] at e
    unfold cost f
    unfold f at e
    linarith
  unfold KL at *
  change _ ≤ H (push q f) + _
  linarith
end
end Bounty.Regular82.Ent
end SourceEntCoset
section SourceTraceAffine
namespace Bounty.Regular82.Trace
noncomputable section
open Finset Real
open scoped Classical
variable {V F : Type} [Fintype V] [Fintype F] [AddCommGroup F]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def slice (s : Finset V) (p : V → F) (H : AddSubgroup F) (a : F) :=
  s.filter fun x => p x - a ∈ H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def translate (p : V → F) (H : AddSubgroup F) (a : F) (x : V) : H :=
  if h : p x - a ∈ H then ⟨p x - a,h⟩ else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translate_val {s : Finset V} {p : V → F} {H : AddSubgroup F} {a : F}
    {x : V} (hx : x ∈ slice s p H a) : (translate p H a x : F) = p x - a := by
  simp [translate,(mem_filter.mp hx).2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_uniform (s : Finset V) (p : V → F) (J : AddSubgroup F) (b : F) :
    Ent.mass (Ent.push (uniform s) p) J b =
      ((slice s p J b).card : ℝ) / s.card := by
  have he := Ent.av_push (uniform s) p (fun y => if y-b ∈ J then 1 else 0)
  unfold Ent.av at he
  rw [uniform_sum] at he
  simpa [slice,Ent.mass,mul_ite,← sum_filter] using he.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translate_slice (s : Finset V) (p : V → F) (H : AddSubgroup F) (a : F)
    (J : AddSubgroup H) (b : H) :
    slice (slice s p H a) (translate p H a) J b ⊆
      slice s p (J.map H.subtype) (a + b) := by
  intro x hx
  obtain ⟨hs,hj⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨(mem_filter.mp hs).1, ?_⟩
  refine ⟨translate p H a x - b,hj,?_⟩
  change (translate p H a x : F) - b = p x - (a + b)
  rw [translate_val hs]
  abel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cap_of_max (s : Finset V) (p : V → F) (H : AddSubgroup F) (a : F) (l : ℝ)
    (hs : (slice s p H a).Nonempty)
    (hm : ∀ J : AddSubgroup F, ∀ b, ((slice s p J b).card : ℝ) * exp (-l * log (Nat.card J)) ≤
      (slice s p H a).card * exp (-l * log (Nat.card H))) :
    Ent.Cap (Ent.push (uniform (slice s p H a)) (translate p H a)) l := by
  intro J z
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective J z
  rw [← Ent.mass_eq_push, mass_uniform]
  have hp : (0:ℝ) < (slice s p H a).card := by exact_mod_cast hs.card_pos
  have h := hm (J.map H.subtype) (a + b)
  rw [AddSubgroup.card_map_of_injective H.subtype_injective] at h
  rw [div_le_iff₀ hp]
  apply le_trans (show ((slice (slice s p H a) (translate p H a) J b).card : ℝ) ≤
      (slice s p (J.map H.subtype) (a + b)).card by
      exact_mod_cast card_le_card (translate_slice s p H a J b))
  apply le_of_mul_le_mul_right _ (exp_pos (-l * log (Nat.card J)))
  refine h.trans_eq ?_
  rw [mul_comm (exp _), mul_assoc, ← exp_add]
  congr 2
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem affine_restriction (s : Finset V) (hs : s.Nonempty) (p : V → F)
    {l : ℝ} (hl : 0 ≤ l) :
    ∃ (H : AddSubgroup F) (a : F), (slice s p H a).Nonempty ∧
      (s.card : ℝ) * exp (-l * log (Nat.card F)) ≤ (slice s p H a).card ∧
      Ent.Cap (Ent.push (uniform (slice s p H a)) (translate p H a)) l := by
  let _ : Fintype (AddSubgroup F) := Fintype.ofFinite _
  let score (u : AddSubgroup F × F) := ((slice s p u.1 u.2).card : ℝ) *
    exp (-l * log (Nat.card u.1))
  obtain ⟨⟨H,a⟩,_,hm⟩ := exists_max_image univ score univ_nonempty
  have htop := hm (⊤,0) (mem_univ _)
  have hscore : (s.card : ℝ) * exp (-l * log (Nat.card F)) ≤
      (slice s p H a).card * exp (-l * log (Nat.card H)) := by
    simpa [score, slice, AddSubgroup.card_top] using htop
  have hle : (s.card : ℝ) * exp (-l * log (Nat.card F)) ≤ (slice s p H a).card := by
    apply hscore.trans
    apply mul_le_of_le_one_right (Nat.cast_nonneg _)
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl)
      (Ent.log_nat_card_nn H))
  have hpos : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have ht : (slice s p H a).Nonempty := by
    apply card_pos.mp
    exact_mod_cast (mul_pos hpos (exp_pos _)).trans_le hle
  exact ⟨H,a,ht,hle,cap_of_max s p H a l ht (fun J b => hm (J,b) (mem_univ _))⟩
end
end Bounty.Regular82.Trace
end SourceTraceAffine
section SourceTracePrepared
namespace Bounty.Regular82.Trace
noncomputable section
open Finset Real
open scoped Classical
variable {V F S : Type} [Fintype V] [Fintype F] [AddCommGroup F] {q : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Prepared (G : SimpleGraph V) (R : Set V) (D : Bank.Design q S)
    (Q : Bool → Finset V) (P W T : Finset V) (A : Bool → V → V → ZMod 2)
    (Apm : V → V → ZMod 2) (a : Bank.Vertex S → V) (word : V → Bank.Word q)
    (ordEdit : Bool → V → Prop) (sendEdit : V → Prop)
    (p : V → F) (b : Bool → V → ℝ) (χ : Bool → V → F → ℝ)
    (center size rank l K ε δ η γ : ℝ) : Prop where
  subQ : ∀ u, (Q u : Set V) ⊆ R
  subP : (P : Set V) ⊆ R
  subW : (W : Set V) ⊆ R
  disQ : Disjoint (Q true) (Q false)
  disQP : ∀ u, Disjoint (Q u) P
  disQW : ∀ u, Disjoint (Q u) W
  disPW : Disjoint P W
  sizeQ : ∀ u, size ≤ ((Q u).card : ℝ)
  sizeP : size ≤ (P.card : ℝ)
  posQ : ∀ u, (Q u).Nonempty
  posP : P.Nonempty
  normQ : Pool.NormLE ↑(Q true) ↑(Q false) (Pool.sign Apm) ε
  normP : ∀ u, Pool.NormLE ↑(Q u) ↑P (Pool.sign (A u)) ε
  binary : ∀ x : F, 2 • x = 0
  order : log (Nat.card F) ≤ 2 * rank * log 2
  signs : Signs Q P A p b χ
  cap : Ent.Cap (Ent.push (uniform T) p) l
  sub : P ⊆ T
  density : (T.card : ℝ) ≤ K * P.card
  fibers : ∀ w, (P.filter fun x => word x = w).Nonempty ∧
    (T.card : ℝ) ≤ K * (P.filter fun x => word x = w).card
  sites : Sites G D Q P W a word ordEdit sendEdit
  sparse : Sparse G Q P A Apm ordEdit sendEdit η
  flat : Flat P word δ
  range : center ∈ Set.Icc (0:ℝ) 1
  variance : ∑ x ∈ P, squareError (edge G) P center x ≤ γ * P.card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def CanPrepare (G : SimpleGraph V) (R : Set V) (D : Bank.Design q S)
    (size rank l K ε δ η γ : ℝ) : Prop :=
  ∃ (F : Type) (_ : Fintype F) (_ : AddCommGroup F)
    (Q : Bool → Finset V) (P W T : Finset V) (A : Bool → V → V → ZMod 2)
    (Apm : V → V → ZMod 2) (a : Bank.Vertex S → V) (word : V → Bank.Word q)
    (ordEdit : Bool → V → Prop) (sendEdit : V → Prop)
    (p : V → F) (b : Bool → V → ℝ) (χ : Bool → V → F → ℝ) (center : ℝ),
    Prepared G R D Q P W T A Apm a word ordEdit sendEdit p b χ
      center size rank l K ε δ η γ
end
end Bounty.Regular82.Trace
end SourceTracePrepared
section SourceFourierTruncate
namespace Bounty.Regular82.Fourier
open Finset
open scoped Classical
noncomputable section
variable {H J : Type*} [Fintype H] [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def monomial (b c : J → ℂ) (U : Finset J) : ℂ :=
  (∏ j ∈ U, c j) * ∏ j ∈ Uᶜ, b j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def block (b c : J → ℂ) (A : H → Finset J) : ℂ := ∏ i, monomial b c (A i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem monomial_bound (b c : J → ℂ) (U : Finset J)
    (h : ∀ j, ‖c j‖ ≤ ‖b j‖) :
    ‖monomial b c U‖ ≤ ∏ j, ‖b j‖ := by
  rw [monomial, norm_mul, norm_prod, norm_prod, ← prod_mul_prod_compl U]
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => h j))
    (prod_nonneg fun _ _ => norm_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_le_one (b c : J → ℂ) (A : H → Finset J)
    (hb : ∀ j, ‖b j‖ ≤ 1) (hc : ∀ j, ‖c j‖ ≤ 1) :
    ‖block b c A‖ ≤ 1 := by
  rw [block, norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) ?_
  intro i _
  rw [monomial, norm_mul, norm_prod, norm_prod]
  exact (mul_le_of_le_one_left (prod_nonneg fun _ _ => norm_nonneg _)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hc j))).trans
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hb j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem generate (b c : J → ℂ) (q : ℝ) :
    ∑ U, q ^ U.card * ‖monomial b c U‖ = ∏ j, (q * ‖c j‖ + ‖b j‖) := by
  rw [Fintype.prod_add]
  refine sum_congr rfl ?_
  intro U _
  rw [monomial, norm_mul, norm_prod, norm_prod, prod_mul_distrib, prod_const, mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_generate (b c : J → ℂ) (q : ℝ) :
    ∑ A : H → Finset J, q ^ (∑ i, (A i).card) * ‖block b c A‖ =
      (∏ j, (q * ‖c j‖ + ‖b j‖)) ^ Fintype.card H := by
  have h := Fintype.prod_sum (fun _ : H => fun U : Finset J => q ^ U.card * ‖monomial b c U‖)
  simp only [generate, prod_const, card_univ, prod_mul_distrib, prod_pow_eq_pow_sum] at h
  simp only [block, norm_prod]
  exact h.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def short (H J : Type*) [Fintype H] [Fintype J] (r : ℕ) : Finset (H → Finset J) :=
  Fintype.piFinset (fun _ : H => univ.filter fun U : Finset J => U.card ≤ r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_card (r : ℕ) :
    (short H J r).card =
      (univ.filter fun U : Finset J => U.card ≤ r).card ^ Fintype.card H := by
  simp [short, Fintype.card_piFinset]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem large_support_loss (b c : J → ℂ) (r : ℕ) (q : ℝ) (hq : 1 ≤ q)
    (a : (H → Finset J) → ℂ) (ha : ∀ A, ‖a A‖ ≤ 1) :
    ‖(∑ A, a A * block b c A) - ∑ A ∈ short H J r, a A * block b c A‖ ≤
      (∏ j, (q * ‖c j‖ + ‖b j‖)) ^ Fintype.card H / q ^ (r + 1) := by
  have hq' : 0 < q := lt_of_lt_of_le zero_lt_one hq
  rw [← sum_sdiff_eq_sub (subset_univ _), le_div_iff₀ (pow_pos hq' _),
    ← block_generate (H := H)]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ \ short H J r))
    (fun _ _ _ => by positivity))
  refine sum_le_sum ?_
  intro A hA
  have h := (mem_sdiff.mp hA).2
  simp only [short, Fintype.mem_piFinset, mem_filter, mem_univ, true_and, not_forall, not_le] at h
  obtain ⟨i,hi⟩ := h
  have hdeg : r + 1 ≤ ∑ j, (A j).card :=
    (Nat.succ_le_of_lt hi).trans (single_le_sum (f := fun j => (A j).card)
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  rw [mul_comm, norm_mul]
  exact mul_le_mul (pow_le_pow_right₀ hq hdeg)
    (mul_le_of_le_one_left (norm_nonneg _) (ha A)) (by positivity) (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_coeff_loss (b c : J → ℂ) (hb : ∀ j, ‖b j‖ ≤ 1) (hc : ∀ j, ‖c j‖ ≤ 1)
    (U : Finset (H → Finset J)) (a : (H → Finset J) → ℂ) (δ : ℝ) (hδ : 0 ≤ δ) :
    ‖(∑ A ∈ U, a A * block b c A) -
      ∑ A ∈ U with δ < ‖a A‖, a A * block b c A‖ ≤ U.card * δ := by
  rw [← sum_sdiff_eq_sub (filter_subset _ _)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _A ∈ U \ (U.filter fun A => δ < ‖a A‖), δ := by
      refine sum_le_sum ?_
      intro A hA
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hA
      have h : ‖a A‖ ≤ δ := le_of_not_gt (fun ht => hn (mem_filter.mpr ⟨hm,ht⟩))
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (block_le_one b c A hb hc)).trans h
    _ ≤ ∑ _A ∈ U, δ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => hδ)
    _ = _ := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_truncation (b c : J → ℂ) (hb : ∀ j, ‖b j‖ ≤ 1) (hc : ∀ j, ‖c j‖ ≤ 1)
    (r : ℕ) (q : ℝ) (hq : 1 ≤ q) (a : (H → Finset J) → ℂ)
    (ha : ∀ A, ‖a A‖ ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ) :
    ‖(∑ A, a A * block b c A) -
      ∑ A ∈ short H J r with δ < ‖a A‖, a A * block b c A‖ ≤
      (∏ j, (q * ‖c j‖ + ‖b j‖)) ^ Fintype.card H / q ^ (r + 1) +
      (short H J r).card * δ :=
  (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (large_support_loss b c r q hq a ha)
      (small_coeff_loss b c hb hc _ a δ hδ))
end
end Bounty.Regular82.Fourier
end SourceFourierTruncate
section SourceSpectrum
namespace Bounty.Regular82.Spectrum
open Finset
open scoped Classical
noncomputable section
variable {I Z : Type*} [Fintype Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem holder (a : I → Z → ℝ) (s : Finset I)
    (hs : 0 < s.card) {M : ℝ} (hm : ∀ i ∈ s, ∑ z, |a i z| ^ s.card ≤ M) :
    ∑ z, ∏ i ∈ s, |a i z| ≤ M := by
  have hs' : 0 < (s.card : ℝ) := by exact_mod_cast hs
  calc
    _ ≤ ∑ z, ∑ i ∈ s, (s.card : ℝ)⁻¹ * |a i z| ^ s.card := by
      refine sum_le_sum fun z _ => ?_
      have h := Real.geom_mean_le_arith_mean_weighted s
        (fun _ => (s.card : ℝ)⁻¹) (fun i => |a i z| ^ s.card)
        (fun _ _ => by positivity)
        (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hs'.ne'])
        (fun _ _ => by positivity)
      simpa only [Real.pow_rpow_inv_natCast (abs_nonneg _) hs.ne'] using h
    _ = ∑ i ∈ s, (s.card : ℝ)⁻¹ * ∑ z, |a i z| ^ s.card := by
      rw [sum_comm]
      simp_rw [mul_sum]
    _ ≤ ∑ _i ∈ s, (s.card : ℝ)⁻¹ * M :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hm i hi) (by positivity)
    _ = M := by rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs'.ne', one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def large [Fintype I] (a : I → Z → ℝ) (τ : ℝ) : Finset Z :=
  univ.filter fun z => ∃ i, τ < |a i z|
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_large [Fintype I] (a : I → Z → ℝ) (τ : ℝ) (z : Z) :
    z ∈ large a τ ↔ ∃ i, τ < |a i z| := by simp [large]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_large [Fintype I] (a : I → Z → ℝ) {τ M : ℝ}
    (hτ : 0 ≤ τ) (g : ℕ) (hm : ∀ i, ∑ z, |a i z| ^ g ≤ M) :
    ((large a τ).card : ℝ) * τ ^ g ≤ Fintype.card I * M := by
  calc
    _ = ∑ _z ∈ large a τ, τ ^ g := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ z ∈ large a τ, ∑ i, |a i z| ^ g := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨i, hi⟩ := (mem_large a τ z).mp hz
      exact (pow_le_pow_left₀ hτ hi.le g).trans
        (single_le_sum (f := fun j => |a j z| ^ g) (fun _ _ => by positivity) (mem_univ i))
    _ ≤ ∑ z, ∑ i, |a i z| ^ g := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      exact fun _ _ _ => sum_nonneg fun _ _ => by positivity
    _ ≤ ∑ _i : I, M := by rw [sum_comm]; exact sum_le_sum fun i _ => hm i
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
end
end Bounty.Regular82.Spectrum
end SourceSpectrum
section SourceSpectrumLaw
namespace Bounty.Regular82.Spectrum
open Finset Function
open scoped Classical
noncomputable section
variable {I X D : Type*} [Fintype X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mass (μ : X → ℝ) (E : X → Prop) : ℝ := ∑ x, if E x then μ x else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_nonneg (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (E : X → Prop) : 0 ≤ mass μ E :=
  sum_nonneg fun x _ => by split <;> simp [hμ x]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_mono (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) {E F : X → Prop}
    (h : ∀ x, E x → F x) : mass μ E ≤ mass μ F := by
  refine sum_le_sum fun x _ => ?_
  split
  · next he => rw [ite_eq_left (h x he)]
  · split <;> simp [hμ x]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_union (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (s : Finset D)
    (E : D → X → Prop) {b : ℝ} (h : ∀ d ∈ s, mass μ (E d) ≤ b) :
    mass μ (fun x => ∃ d ∈ s, E d x) ≤ s.card * b := by
  calc
    _ ≤ ∑ d ∈ s, mass μ (E d) := by
      unfold mass
      rw [sum_comm (s := s)]
      refine sum_le_sum fun x _ => ?_
      by_cases he : ∃ d ∈ s, E d x
      · rw [ite_eq_left he]
        obtain ⟨d, hd, he⟩ := he
        simpa only [ite_eq_left he] using
          (single_le_sum (f := fun d => if E d x then μ x else 0)
            (fun d _ => by split <;> simp [hμ x]) hd)
      · rw [ite_eq_right he]
        exact sum_nonneg fun _ _ => by split <;> simp [hμ x]
    _ ≤ ∑ _d ∈ s, b := sum_le_sum h
    _ = _ := by rw [sum_const, nsmul_eq_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_tail (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (f : X → ℝ)
    {τ R : ℝ} (hτ : 0 < τ) (h : ∑ x, μ x * (f x)^2 ≤ R) :
    mass μ (fun x => τ < |f x|) ≤ R / τ^2 := by
  rw [le_div_iff₀ (by positivity)]
  unfold mass
  rw [sum_mul]
  refine le_trans (sum_le_sum fun x _ => ?_) h
  split
  · next hx =>
      refine mul_le_mul_of_nonneg_left ?_ (hμ x)
      simpa using pow_le_pow_left₀ hτ.le hx.le 2
  · rw [zero_mul]
    exact mul_nonneg (hμ x) (sq_nonneg _)
variable [Fintype I] [DecidableEq I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def joint (μ : I → X → ℝ) (x : I → X) : ℝ := ∏ i, μ i (x i)
omit [Fintype X] [DecidableEq I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joint_nonneg (μ : I → X → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (x : I → X) :
    0 ≤ joint μ x := prod_nonneg fun i _ => hμ i _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joint_sum (μ : I → X → ℝ) (hμ : ∀ i, ∑ x, μ i x = 1) :
    ∑ x, joint μ x = 1 := by
  unfold joint
  rw [← Fintype.prod_sum]
  simp [hμ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem resample (μ : I → X → ℝ) (i : I) (hμ : ∑ x, μ i x = 1)
    (f : (I → X) → ℝ) :
    (∑ x, joint μ x * f x) =
      ∑ x, joint μ x * ∑ y, μ i y * f (update x i y) := by
  let σ : ((I → X) × X) → ((I → X) × X) := fun p => (update p.1 i p.2, p.1 i)
  have hinv : Involutive σ := by
    rintro ⟨x,y⟩
    simp [σ]
  have hswap (x : I → X) (y : X) :
      joint μ x * μ i y = joint μ (update x i y) * μ i (x i) := by
    unfold joint
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ
      (fun j => μ j (update x i y j)) (mem_univ i), update_self]
    have he : ∏ j ∈ univ.erase i, μ j (update x i y j) = ∏ j ∈ univ.erase i, μ j (x j) :=
      prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
    rw [he]
    ring
  let F : ((I → X) × X) → ℝ := fun p => joint μ p.1 * (μ i p.2 * f p.1)
  have hh := hinv.bijective.sum_comp F
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hh
  calc
    _ = ∑ x, ∑ y, F (x,y) := by
      refine sum_congr rfl fun x _ => ?_
      simp only [F, ← mul_sum, ← sum_mul, hμ, one_mul]
    _ = ∑ x, ∑ y, F (σ (x,y)) := hh.symm
    _ = _ := by
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      simp only [σ, F, ← mul_assoc]
      rw [hswap x y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_inter (μ : I → X → ℝ) (hμ : ∀ i x, 0 ≤ μ i x)
    (hn : ∀ i, ∑ x, μ i x = 1) (P : Finset I) (E : I → (I → X) → Prop)
    {b : ℝ} (hb : 0 ≤ b)
    (hi : ∀ i ∈ P, ∀ x : I → X, mass (μ i) (fun y => E i (update x i y)) ≤ b)
    (ho : ∀ i ∈ P, ∀ j ∈ P, j ≠ i → ∀ (x : I → X) y, E j (update x i y) → E j x) :
    mass (joint μ) (fun x => ∀ i ∈ P, E i x) ≤ b ^ P.card := by
  induction P using Finset.induction_on with
  | empty => simp [mass, joint_sum μ hn]
  | @insert i P hip ih =>
    let F : (I → X) → Prop := fun x => ∀ j ∈ P, E j x
    have hrest : mass (joint μ) F ≤ b ^ P.card :=
      ih (fun j hj => hi j (mem_insert_of_mem hj))
        (fun j hj k hk => ho j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    rw [card_insert_of_notMem hip, pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hrest hb)
    let f : (I → X) → ℝ := fun x => if ∀ j ∈ insert i P, E j x then 1 else 0
    have he : mass (joint μ) (fun x => ∀ j ∈ insert i P, E j x) =
        ∑ x, joint μ x * f x := by simp [mass, f]
    rw [he, resample μ i (hn i) f]
    unfold mass
    rw [sum_mul]
    refine sum_le_sum fun x _ => ?_
    have hx := joint_nonneg μ hμ x
    by_cases hfx : F x
    · rw [ite_eq_left hfx]
      refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum fun y _ => ?_)
        (hi i (mem_insert_self _ _) x)) hx
      by_cases hall : ∀ j ∈ insert i P, E j (update x i y)
      · simp only [f, ite_eq_left hall, ite_eq_left (hall i (mem_insert_self _ _)), mul_one,
          le_refl]
      · simp only [f, ite_eq_right hall, mul_zero]
        split <;> simp [hμ]
    · have hf0 : ∀ y, f (update x i y) = 0 := by
        intro y
        apply ite_eq_right
        intro hall
        apply hfx
        intro j hj
        have hji : j ≠ i := by rintro rfl; contradiction
        exact ho i (mem_insert_self _ _) j (mem_insert_of_mem hj) hji x y
          (hall j (mem_insert_of_mem hj))
      simp [hf0, hfx]
end
end Bounty.Regular82.Spectrum
end SourceSpectrumLaw
section SourceTransformBase
namespace Bounty.Regular82.Transform
open Finset Bounty.Regular82.Fourier
open scoped Classical
noncomputable section
variable {I H J Y F Z : Type*} [Fintype I] [Fintype H] [Fintype J] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separate {R : Type*} [CommSemiring R] (f : (H → Y) → R)
    (g : I ⊕ H → Y → R) :
    (∑ x : I ⊕ H → Y, f (fun i => x (.inr i)) * ∏ i, g i (x i)) =
      (∑ x : H → Y, f x * ∏ i, g (.inr i) (x i)) * ∏ i : I, ∑ y, g (.inl i) y := by
  rw [Fintype.prod_sum, sum_mul]
  let e := Equiv.sumArrowEquivProdArrow I H Y
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum_type]
  change f y * ((∏ i : I, g (.inl i) (x i)) * ∏ i : H, g (.inr i) (y i)) = _
  rw [mul_comm (∏ i : I, g (.inl i) (x i)), mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem char_sum {A : Type*} [AddCommMonoid F] (χ : F → ℝ)
    (hzero : χ 0 = 1) (hadd : ∀ x y, χ (x+y) = χ x * χ y)
    (U : Finset A) (p : A → F) : χ (∑ i ∈ U, p i) = ∏ i ∈ U, χ (p i) := by
  induction U using Finset.induction_on with
  | empty => simpa using hzero
  | @insert i U hi ih => rw [sum_insert hi, prod_insert hi, hadd, ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def signs (ε : J → Y → ℝ) (x : I → Y) (i : I) (j : J) := ε j (x i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def count (ε : J → Y → ℝ) (x : I → Y) (j : J) : ℕ :=
  (univ.filter fun i => ε j (x i) = 1).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def total [AddCommMonoid F] (p : Y → F) (x : I → Y) : F := ∑ i, p (x i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def restrictTest (f : (H → Y) → ℝ) (x : I ⊕ H → Y) : ℝ := f (fun i => x (.inr i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def coeff (μ : I → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ) (ε : J → Y → ℝ)
    (i : I) (U : Finset J) (z : Z) : ℝ :=
  ∑ y, μ i y * χ z (p y) * ∏ j ∈ U, ε j y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mcoeff (ν : H → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ) (ε : J → Y → ℝ)
    (f : (H → Y) → ℝ) (A : H → Finset J) (z : Z) : ℝ :=
  ∑ x : H → Y, f x * ∏ i, (ν i (x i) * χ z (p (x i)) * ∏ j ∈ A i, ε j (x i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def factor (μ : Y → ℝ) (p : Y → F) (χ : Z → F → ℝ) (ε : J → Y → ℝ)
    (z : Z) (b c : J → ℂ) (y : Y) : ℂ :=
  ↑(μ y * χ z (p y)) * ∏ j, (b j + c j * ↑(ε j y))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def regular (μ : I → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ) (ε : J → Y → ℝ)
    (i : I) (z : Z) (b c : J → ℂ) : ℂ :=
  ∑ y, factor (μ i) p χ ε z b c y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def marked (ν : H → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ) (ε : J → Y → ℝ)
    (f : (H → Y) → ℝ) (z : Z) (b c : J → ℂ) : ℂ :=
  ∑ x : H → Y, ↑(f x) * ∏ i, factor (ν i) p χ ε z b c (x i)
omit [Fintype Y] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem factor_expand (μ : Y → ℝ) (p : Y → F) (χ : Z → F → ℝ) (ε : J → Y → ℝ)
    (z : Z) (b c : J → ℂ) (y : Y) :
    factor μ p χ ε z b c y =
      ∑ U : Finset J, ↑(μ y * χ z (p y) * ∏ j ∈ U, ε j y) * monomial b c U := by
  unfold factor
  simp_rw [add_comm (b _)]
  rw [Fintype.prod_add, mul_sum]
  refine sum_congr rfl fun U _ => ?_
  simp only [prod_mul_distrib, monomial, Complex.ofReal_mul, Complex.ofReal_prod]
  ring
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_expand (μ : I → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ) (ε : J → Y → ℝ)
    (i : I) (z : Z) (b c : J → ℂ) :
    regular μ p χ ε i z b c =
      ∑ U, ↑(coeff μ p χ ε i U z) * monomial b c U := by
  unfold regular
  simp_rw [factor_expand]
  rw [sum_comm]
  simp only [coeff, Complex.ofReal_sum, sum_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_expand (ν : H → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ) (ε : J → Y → ℝ)
    (f : (H → Y) → ℝ) (z : Z) (b c : J → ℂ) :
    marked ν p χ ε f z b c =
      ∑ A, ↑(mcoeff ν p χ ε f A z) * block b c A := by
  unfold marked
  simp_rw [factor_expand, Fintype.prod_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [mcoeff, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib, block, Complex.ofReal_mul, Complex.ofReal_prod, mul_assoc]
end
end Bounty.Regular82.Transform
end SourceTransformBase
section SourceTransformRelabel
namespace Bounty.Regular82.Transform
open Finset Bounty.Regular82.Fourier
open scoped Classical
noncomputable section
variable {I H L J Y F : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def markSplit (ι : H ↪ L) : {l : L // l ∉ Set.range ι} ⊕ H ≃ L :=
  (Equiv.sumComm _ _).trans
    ((Equiv.sumCongr (Equiv.ofInjective ι ι.injective) (Equiv.refl _)).trans
      (Equiv.sumCompl fun l => l ∈ Set.range ι))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem markSplit_inr (ι : H ↪ L) (j : H) : markSplit ι (.inr j) = ι j := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def splitLaw (e : I ⊕ H ≃ L) (μ : L → Y → ℝ) : I ⊕ H → Y → ℝ :=
  Sum.elim (fun i => μ (e (.inl i))) (fun i => μ (e (.inr i)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pick (e : I ⊕ H ≃ L) (x : L → Y) : H → Y := fun i => x (e (.inr i))
variable [Fintype L] [Fintype I] [Fintype H] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_relabel (e : I ⊕ H ≃ L) (g : (I ⊕ H → Y) → ℝ) :
    (∑ x, g x) = ∑ x : L → Y, g (x ∘ e) :=
  ((Equiv.arrowCongr e.symm (Equiv.refl Y)).sum_comp g).symm
omit [Fintype Y] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joint_relabel (e : I ⊕ H ≃ L) (μ : L → Y → ℝ) (x : L → Y) :
    Spectrum.joint (splitLaw e μ) (x ∘ e) = Spectrum.joint μ x := by
  unfold Spectrum.joint
  apply Fintype.prod_equiv e
  rintro (i|i) <;> rfl
omit [Fintype Y] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem count_relabel (e : I ⊕ H ≃ L) (ε : J → Y → ℝ) (x : L → Y) :
    count ε (x ∘ e) = count ε x := by
  funext j
  simp only [count, card_filter]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def testRatio (t : ℕ) (h : J → ℕ) (T : Finset J) (ε : J → Y → ℝ) (y : H → Y) : ℝ :=
  ∏ j ∈ T, Angle.B (1/2) (t - Fintype.card H) (h j - count ε y j) / Angle.B (1/2) t (h j)
variable [AddCommMonoid F]
omit [Fintype Y] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem total_relabel (e : I ⊕ H ≃ L) (p : Y → F) (x : L → Y) :
    total p (x ∘ e) = total p x :=
  e.sum_comp (fun i => p (x i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_relabel (e : I ⊕ H ≃ L) (μ : L → Y → ℝ) (p : Y → F) (s : F) :
    mass (Spectrum.joint (splitLaw e μ)) (total p) s = mass (Spectrum.joint μ) (total p) s := by
  unfold mass Bounty.Regular82.Fourier.slice
  rw [sum_relabel e]
  simp only [joint_relabel, total_relabel]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prior_relabel (e : I ⊕ H ≃ L) (μ : L → Y → ℝ) (p : Y → F) (s : F) (x : L → Y) :
    prior (Spectrum.joint (splitLaw e μ)) (total p) s (x ∘ e) =
      prior (Spectrum.joint μ) (total p) s x := by
  rw [prior, prior, mass_relabel, total_relabel, joint_relabel]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem event_relabel (e : I ⊕ H ≃ L) (μ : L → Y → ℝ) (p : Y → F) (s : F)
    (ε : J → Y → ℝ) (h : J → ℕ) (x : L → Y) :
    eventWeight (prior (Spectrum.joint (splitLaw e μ)) (total p) s)
      (fun y => count ε y = h) (x ∘ e) =
    eventWeight (prior (Spectrum.joint μ) (total p) s) (fun y => count ε y = h) x := by
  simp only [eventWeight, count_relabel, prior_relabel]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem denominator_relabel (e : I ⊕ H ≃ L) (μ : L → Y → ℝ) (p : Y → F) (s : F)
    (ε : J → Y → ℝ) (h : J → ℕ) :
    eventMass (prior (Spectrum.joint (splitLaw e μ)) (total p) s) (fun y => count ε y = h) =
    eventMass (prior (Spectrum.joint μ) (total p) s) (fun y => count ε y = h) := by
  unfold eventMass
  rw [sum_relabel e]
  exact sum_congr rfl fun x _ => event_relabel e μ p s ε h x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem numerator_relabel (e : I ⊕ H ≃ L) (μ : L → Y → ℝ) (p : Y → F) (s : F)
    (ε : J → Y → ℝ) (h : J → ℕ) (f : (H → Y) → ℝ) :
    (∑ y, eventWeight (prior (Spectrum.joint (splitLaw e μ)) (total p) s)
      (fun x => count ε x = h) y * restrictTest f y) =
    ∑ x, eventWeight (prior (Spectrum.joint μ) (total p) s) (fun y => count ε y = h) x *
      f (pick e x) := by
  rw [sum_relabel e]
  exact sum_congr rfl fun x _ => congrArg (· * f (pick e x)) (event_relabel e μ p s ε h x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem posterior_relabel (e : I ⊕ H ≃ L) (μ : L → Y → ℝ) (p : Y → F) (s : F)
    (ε : J → Y → ℝ) (h : J → ℕ) (f : (H → Y) → ℝ) :
    (∑ y, posterior (prior (Spectrum.joint (splitLaw e μ)) (total p) s)
      (fun x => count ε x = h) y * restrictTest f y) =
    ∑ x, posterior (prior (Spectrum.joint μ) (total p) s) (fun y => count ε y = h) x *
      f (pick e x) := by
  rw [sum_relabel e]
  refine sum_congr rfl fun x _ => ?_
  simp only [posterior, event_relabel, denominator_relabel]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ratio_relabel (e : I ⊕ H ≃ L) (μ : L → Y → ℝ) (p : Y → F) (s : F)
    (ε : J → Y → ℝ) (t : ℕ) (h : J → ℕ) (T : Finset J) (f : (H → Y) → ℝ) :
    (∑ y, prior (Spectrum.joint (splitLaw e μ)) (total p) s y * restrictTest f y *
      testRatio t h T ε (fun i => y (.inr i))) =
    ∑ x, prior (Spectrum.joint μ) (total p) s x * f (pick e x) * testRatio t h T ε (pick e x) := by
  rw [sum_relabel e]
  refine sum_congr rfl fun x _ => ?_
  rw [prior_relabel]
  rfl
end
end Bounty.Regular82.Transform
end SourceTransformRelabel
section SourceMomentRows
namespace Bounty.Regular82
namespace Moment
open Finset
open scoped Classical
noncomputable section
variable {I J V : Type} [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem count_event_eq (e : J → V → ℝ) (B : (I → V) → I → J → ℝ)
    (hb : ∀ y i j, B y i j = if e j (y i) = 1 then 1 else 0)
    (h : J → ℕ) :
    (fun y : I → V => Transform.count e y = h) = countEvent B h := by
  have hc (y : I → V) (j : J) : (Transform.count e y j : ℝ) = ∑ i, B y i j := by
    rw [Transform.count, card_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [hb]
    split <;> simp
  funext y
  apply propext
  constructor
  · intro hy j
    rw [← hc]
    exact congrArg Nat.cast (congrFun hy j)
  · intro hy
    funext j
    have hcast : (Transform.count e y j : ℝ) = (h j : ℝ) := (hc y j).trans (hy j)
    exact_mod_cast hcast
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def testFactor (h : J → ℕ) (e : J → V → ℝ) (S : Finset I) (T : Finset J) (y : I → V) :=
  Transform.testRatio (Fintype.card I) h T e (fun i : ↥S => y i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem factor_empty (h : J → ℕ) (e : J → V → ℝ) (S : Finset I) :
    testFactor h e S ∅ = fun _ => 1 := by
  funext y
  simp [testFactor, Transform.testRatio]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem factor_prod (h : J → ℕ) (e : J → V → ℝ) (B : (I → V) → I → J → ℝ)
    (hb : ∀ y i j, B y i j = if e j (y i) = 1 then 1 else 0)
    (hh : ∀ j, 0 < h j) (i : I) (T : Finset J) (y : I → V) :
    testFactor h e {i} T y = ∏ j ∈ T, ratio (Fintype.card I) (h j) (B y i j) := by
  let K := ({i} : Finset I)
  have hk : Fintype.card ↥K = 1 := by simp [K]
  have hy (l : ↥K) : y l = y i := congrArg y (mem_singleton.mp l.property)
  unfold testFactor Transform.testRatio
  apply prod_congr rfl
  intro j _
  let U := univ.filter fun l : ↥K => e j (y l) = 1
  have hc : (U.card : ℝ) = B y i j := by
    rw [hb]
    by_cases he : e j (y i) = 1 <;> simp [U,hy,he]
  exact (ratio_of_card_one U hk (t := Fintype.card I) (hh j)).trans
    (congrArg (ratio (Fintype.card I) (h j)) hc)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem factor_single (h : J → ℕ) (e : J → V → ℝ) (B : (I → V) → I → J → ℝ)
    (hb : ∀ y i j, B y i j = if e j (y i) = 1 then 1 else 0)
    (hh : ∀ j, 0 < h j) (i : I) (j : J) :
    testFactor h e {i} {j} = fun y => ratio (Fintype.card I) (h j) (B y i j) := by
  funext y
  rw [factor_prod h e B hb hh, prod_singleton]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem factor_double (h : J → ℕ) (e : J → V → ℝ) (B : (I → V) → I → J → ℝ)
    (hb : ∀ y i j, B y i j = if e j (y i) = 1 then 1 else 0)
    (hh : ∀ j, 0 < h j) (i : I) (j l : J) (hjl : j ≠ l) :
    testFactor h e {i} {j,l} = fun y =>
      ratio (Fintype.card I) (h j) (B y i j) * ratio (Fintype.card I) (h l) (B y i l) := by
  funext y
  rw [factor_prod h e B hb hh, prod_insert (by simp [hjl]), prod_singleton]
end
end Moment
end Bounty.Regular82
end SourceMomentRows
section SourceMarkedQuery
namespace Bounty.Regular82.MarkedQC
open Finset Function
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Query (J I X Y : Type) where
  idx : Finset I
  T : Finset J
  f : (J → X) → (↥idx → Y) → ℝ
  hT : T.card ≤ 2
  hI : idx.card ≤ 3
  hf : ∀ x y, |f x y| ≤ 1
  hloc : ∀ x x', (∀ i ∈ T, x i = x' i) → ∀ y, f x y = f x' y
namespace Query
variable {J I X Y : Type} (q : Query J I X Y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def split : { i // i ∉ q.idx } ⊕ ↥q.idx ≃ I :=
  (Equiv.sumComm _ _).trans (Equiv.sumCompl (fun i => i ∈ q.idx))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem split_reg (i : { i // i ∉ q.idx }) : q.split (.inl i) = i.val := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem split_mark (i : ↥q.idx) : q.split (.inr i) = i.val := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed [DecidableEq J] (i : J) (hi : i ∉ q.T) (x : J → X) (v : X) (y : ↥q.idx → Y) :
    q.f (update x i v) y = q.f x y := by
  refine q.hloc _ _ (fun j hj => ?_) y
  exact update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem arity : Fintype.card ↥q.idx ≤ 3 := (Fintype.card_coe _).le.trans q.hI
end Query
end
end Bounty.Regular82.MarkedQC
end SourceMarkedQuery
section SourceMomentTests
namespace Bounty.Regular82
namespace Moment
open Finset
open scoped Classical
noncomputable section
variable {I J V : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Test (I J : Type) :=
  ((Unit ⊕ (I × I)) ⊕ (I ⊕ (J × I))) ⊕
    (((I × J) ⊕ (I × J × J)) ⊕ ((I × I) ⊕ (I × I × I)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem test_card [Fintype I] [Fintype J] :
    Fintype.card (Test I J) = let t := Fintype.card I; let k := Fintype.card J
      1 + t + 2*t^2 + t^3 + 2*t*k + t*k^2 := by
  simp only [Test, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def refBit (A : Bool → V → V → ZMod 2) (o : J → Bool) (x : J → V)
    (j : J) (v : V) : ℝ := if A (o j) (x j) v = 0 then 0 else 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bits (A : Bool → V → V → ZMod 2) (o : J → Bool) (x : J → V)
    (y : I → V) (i : I) (j : J) : ℝ := refBit A o x j (y i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mismatch (G : SimpleGraph V) (A : Bool → V → V → ZMod 2) (o : J → Bool)
    (x : J → V) (j : J) (i : I) (y : I → V) : Prop :=
  Pool.adj G (x j) (y i) ≠ A (o j) (x j) (y i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bits_zero_one (A : Bool → V → V → ZMod 2) (o : J → Bool) (x : J → V)
    (y : I → V) (i : I) (j : J) : bits A o x y i j = 0 ∨ bits A o x y i j = 1 := by
  unfold bits refBit
  split <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bits_actual (G : SimpleGraph V) (A : Bool → V → V → ZMod 2) (o : J → Bool)
    (x : J → V) (y : I → V) (j : J) (i : I) (h : ¬mismatch G A o x j i y) :
    bits A o x y i j = (Assembly.edge G (y i) (x j) : ℝ) := by
  unfold mismatch at h
  rw [bits, refBit, ← not_not.mp h, Assembly.edge_symm, Assembly.edge, Pool.adj]
  by_cases he : G.Adj (x j) (y i) <;> simp [he]
namespace Test
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def idx : Test I J → Finset I
  | .inl (.inl (.inl _)) => ∅
  | .inl (.inl (.inr (i,l))) => {i,l}
  | .inl (.inr (.inl i)) => {i}
  | .inl (.inr (.inr (_,i))) => {i}
  | .inr (.inl (.inl (i,_))) => {i}
  | .inr (.inl (.inr (i,_,_))) => {i}
  | .inr (.inr (.inl (i,l))) => {i,l}
  | .inr (.inr (.inr (i,l,n))) => {i,l,n}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rows : Test I J → Finset J
  | .inl (.inr (.inr (j,_))) => {j}
  | .inr (.inl (.inl (_,j))) => {j}
  | .inr (.inl (.inr (_,j,k))) => {j,k}
  | _ => ∅
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem idx_card (q : Test I J) : (idx q).card ≤ 3 := by
  rcases q with ((_|⟨i,l⟩)|(i|⟨j,i⟩)) | ((⟨i,j⟩|⟨i,j,k⟩)|(⟨i,l⟩|⟨i,l,n⟩))
  all_goals simp only [idx]
  all_goals repeat first | exact (card_insert_le _ _).trans (Nat.succ_le_succ (by simp)) |
    apply le_trans (card_insert_le _ _) |
    rw [Nat.succ_le_succ_iff] | simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rows_card (q : Test I J) : (rows q).card ≤ 2 := by
  rcases q with ((_|⟨i,l⟩)|(i|⟨j,i⟩)) | ((⟨i,j⟩|⟨i,j,k⟩)|(⟨i,l⟩|⟨i,l,n⟩))
  all_goals simp [rows]
  exact (card_insert_le _ _).trans (by simp)
variable (G : SimpleGraph V) (A : Bool → V → V → ZMod 2) (o : J → Bool)
    (bank : V → Prop)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def value : (q : Test I J) → (J → V) → (↥(idx q) → V) → ℝ
  | .inl (.inl (.inl _)), _, _ => 1
  | .inl (.inl (.inr (i,l))), _, y =>
      if i ≠ l ∧ y ⟨i,by simp [idx]⟩ = y ⟨l,by simp [idx]⟩ then 1 else 0
  | .inl (.inr (.inl i)), _, y => if bank (y ⟨i,by simp [idx]⟩) then 1 else 0
  | .inl (.inr (.inr (j,i))), x, y =>
      if Pool.adj G (x j) (y ⟨i,by simp [idx]⟩) ≠ A (o j) (x j) (y ⟨i,by simp [idx]⟩)
      then 1 else 0
  | .inr (.inl (.inl (i,j))), x, y => refBit A o x j (y ⟨i,by simp [idx]⟩)
  | .inr (.inl (.inr (i,j,k))), x, y =>
      refBit A o x j (y ⟨i,by simp [idx]⟩) * refBit A o x k (y ⟨i,by simp [idx]⟩)
  | .inr (.inr (.inl (i,l))), _, y =>
      (Assembly.edge G (y ⟨i,by simp [idx]⟩) (y ⟨l,by simp [idx]⟩) : ℝ)
  | .inr (.inr (.inr (i,l,n))), _, y =>
      (Assembly.edge G (y ⟨i,by simp [idx]⟩) (y ⟨l,by simp [idx]⟩) : ℝ) *
        (Assembly.edge G (y ⟨i,by simp [idx]⟩) (y ⟨n,by simp [idx]⟩) : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem value_le (q : Test I J) (x : J → V) (y : ↥(idx q) → V) :
    |value G A o bank q x y| ≤ 1 := by
  rcases q with ((_|⟨i,l⟩)|(i|⟨j,i⟩)) | ((⟨i,j⟩|⟨i,j,k⟩)|(⟨i,l⟩|⟨i,l,n⟩))
  all_goals simp only [value,refBit,Assembly.edge]
  all_goals try split_ifs
  all_goals norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_rows (q : Test I J) (x x' : J → V) (hx : ∀ j ∈ rows q, x j = x' j)
    (y : ↥(idx q) → V) : value G A o bank q x y = value G A o bank q x' y := by
  rcases q with ((_|⟨i,l⟩)|(i|⟨j,i⟩)) | ((⟨i,j⟩|⟨i,j,k⟩)|(⟨i,l⟩|⟨i,l,n⟩))
  all_goals try rfl
  · simp only [value, hx j (by simp [rows])]
  · simp only [value, refBit, hx j (by simp [rows])]
  · simp only [value, refBit, hx j (by simp [rows]), hx k (by simp [rows])]
end Test
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def query (G : SimpleGraph V) (A : Bool → V → V → ZMod 2) (o : J → Bool)
    (bank : V → Prop) (q : Test I J) : MarkedQC.Query J I V V where
  idx := Test.idx q
  T := Test.rows q
  f := Test.value G A o bank q
  hT := Test.rows_card q
  hI := Test.idx_card q
  hf := Test.value_le G A o bank q
  hloc := Test.local_rows G A o bank q
end
end Moment
end Bounty.Regular82
end SourceMomentTests
section SourceAnglePoint
namespace Bounty.Regular82.Angle
noncomputable section
open Real
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_b_pow (p θ : ℝ) (hp : 1/4 ≤ p) (hq : p ≤ 3/4)
    (hθ : |θ| ≤ π) (n : ℕ) :
    ‖b p θ‖ ^ n ≤ exp (-(n:ℝ) / 64 * θ^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_b_decay p θ hp hq hθ) n).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem powers {t l : ℕ} (hl : 1 ≤ l) (hlt : l ≤ t)
    {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hyx : y ≤ x)
    (hy' : y ≤ 4/5) :
    (x^(t-l) * y^l)^2 ≤ (y * (9/10 : ℝ)^(l-1))^2 * x^(t-1) := by
  calc
    _ = y^2 * (x^(2*(t-l)) * (y^(l-1) * y^(l-1))) := by
      conv_lhs => rw [show y^l = y*y^(l-1) by rw [← pow_succ', Nat.sub_add_cancel hl]]
      rw [Nat.mul_comm 2, pow_mul]
      ring
    _ ≤ y^2 * (x^(2*(t-l)) * (x^(l-1) * ((9/10:ℝ)^2)^(l-1))) := by
      gcongr
      exact hy'.trans (by norm_num)
    _ = (y * (9/10 : ℝ)^(l-1))^2 * x^(2*(t-l)+(l-1)) := by
      rw [pow_add, ← pow_mul, Nat.mul_comm 2 _, pow_mul]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact pow_le_pow_of_le_one hx hx' (by omega)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mixed_first (p θ : ℝ) (hp : 1/4 ≤ p) (hq : p ≤ 3/4)
    (hθ : |θ| ≤ π/2) {t l : ℕ} (ht : 2 ≤ t) (hl : 1 ≤ l) (hlt : l ≤ t) :
    ‖b p θ‖^(t-l) * ‖c p θ‖^l ≤
      (‖c p θ‖ * (9/10:ℝ)^(l-1)) * exp (-(t:ℝ)/256*θ^2) := by
  have hp' : 0 ≤ p := by linarith
  have hq' : p ≤ 1 := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  apply (powers hl hlt (norm_nonneg _) (norm_b_le_one p θ hp' hq') (norm_nonneg _)
    (norm_c_le_b p θ hp' hq' hθ) (norm_c_le p θ (abs_le.mpr (by constructor <;> linarith)) hθ)).trans
  conv_rhs => rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (norm_b_pow p θ hp hq (hθ.trans (half_le_self pi_pos.le)) _).trans
  rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_sub (by omega : 1 ≤ t)]
  push_cast
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  nlinarith [mul_le_mul_of_nonneg_right ht' (sq_nonneg θ)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem linear_gaussian (a θ t : ℝ) (ha : 0 ≤ a) (ht : 0 < t) :
    (a + |θ|) * exp (-t/256*θ^2) ≤ (a + 32 / √t) * exp (-(t/512)*θ^2) := by
  let z := t/512 * θ^2
  have hz : 0 ≤ z := by unfold z; positivity
  have hl : |θ| * √t / 32 ≤ exp z := by
    apply le_trans _ (Real.add_one_le_exp _)
    have hsq : (|θ| * √t)^2 = θ^2 * t := by rw [mul_pow, sq_abs, Real.sq_sqrt ht.le]
    unfold z
    nlinarith [sq_nonneg (|θ| * √t - 8)]
  have hθ : |θ| ≤ (32 / √t) * exp z := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have haa := le_mul_of_one_le_right ha (Real.one_le_exp_iff.mpr hz)
  rw [show -t/256*θ^2 = -z + -(t/512)*θ^2 by unfold z; ring, Real.exp_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), add_mul]
  exact add_le_add haa hθ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mixed_point (p θ : ℝ) (hp : 1/4 ≤ p) (hq : p ≤ 3/4)
    (hθ : |θ| ≤ π/2) {t l : ℕ} (ht : 2 ≤ t) (hl : 1 ≤ l) (hlt : l ≤ t) :
    ‖b p θ‖^(t-l) * ‖c p θ‖^l ≤
      ((9/10:ℝ)^(l-1) * (|2*p-1| + 32/√(t:ℝ))) * exp (-((t:ℝ)/512)*θ^2) := by
  apply (mixed_first p θ hp hq hθ ht hl hlt).trans
  rw [mul_comm ‖c p θ‖, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (linear_gaussian _ _ _ (abs_nonneg _) (by
    exact_mod_cast (show 0 < t by omega)))
  exact mul_le_mul_of_nonneg_right (norm_c_small p θ (by linarith) (by linarith)) (by positivity)
end
end Bounty.Regular82.Angle
end SourceAnglePoint
section SourceAngleScale
namespace Bounty.Regular82.Angle
noncomputable section
open Real Stirling
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def amp (t : ℕ) : ℝ := stirlingSeq t * √(2 * (t:ℝ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem amp_mul {t : ℕ} (ht : 0 < t) :
    amp t * ((t:ℝ) / exp 1) ^ t = ↑(t.factorial) := by
  rw [amp, stirlingSeq, mul_assoc]
  exact div_mul_cancel₀ _ (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem amp_bounds {t : ℕ} (ht : 0 < t) :
    √(t:ℝ) ≤ amp t ∧ amp t ≤ 3 * √(t:ℝ) := by
  have h : stirlingSeq t ≤ stirlingSeq 1 := by
    cases t with
    | zero => omega
    | succ n => exact stirlingSeq'_antitone (Nat.zero_le n)
  have h' : 1 ≤ stirlingSeq t := by
    apply le_trans _ (sqrt_pi_le_stirlingSeq ht.ne')
    exact Real.one_le_sqrt.mpr (by linarith [pi_gt_three])
  rw [amp, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), ← mul_assoc]
  have hl : 1 ≤ √(2:ℝ) := Real.one_le_sqrt.mpr (by norm_num)
  constructor
  · exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h' hl)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans
    rw [stirlingSeq_one, div_mul_cancel₀ _ (by positivity)]
    exact exp_one_lt_three.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem amp_binomial {t h : ℕ} (hh : 0 < h) (hlt : h < t) :
    B (h / (t:ℝ)) t h * (amp h * amp (t-h)) = amp t := by
  have ht : 0 < t := by omega
  have hl : 0 < t-h := by omega
  have hq : 1 - h / (t:ℝ) = ↑(t-h : ℕ) / (t:ℝ) := by
    rw [Nat.cast_sub hlt.le]
    field_simp
  have hm (k : ℕ) (hk : 0 < k) :
      ((k:ℝ) / t) ^ k * amp k * ((t:ℝ) / exp 1) ^ k = ↑(k.factorial) := by
    rw [mul_comm _ (amp k), mul_assoc, ← mul_pow, div_mul_div_cancel₀ (by positivity), amp_mul hk]
  apply mul_right_cancel₀ (show ((t:ℝ) / exp 1) ^ t ≠ 0 by positivity)
  rw [amp_mul ht, B, hq]
  calc
    _ = ↑(t.choose h) * (((h:ℝ) / t) ^ h * amp h * ((t:ℝ) / exp 1) ^ h) *
          ((↑(t-h:ℕ) / (t:ℝ)) ^ (t-h) * amp (t-h) * ((t:ℝ) / exp 1) ^ (t-h)) := by
      conv_lhs => rhs; rw [show ((t:ℝ) / exp 1) ^ t =
          ((t:ℝ) / exp 1) ^ h * ((t:ℝ) / exp 1) ^ (t-h) by
            rw [← pow_add, Nat.add_sub_of_le hlt.le]]
      ring
    _ = ↑(t.factorial) := by
      rw [hm h hh, hm (t-h) hl]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hlt.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem B_pos {t h : ℕ} {p : ℝ} (hp : 0 < p) (hq : p < 1) (hh : h ≤ t) :
    0 < B p t h := by
  have := Nat.choose_pos hh
  have := sub_pos.mpr hq
  unfold B
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scale {t h : ℕ} (ht : 0 < t) {p : ℝ} (hp : 1/4 ≤ p) (hq : p ≤ 3/4)
    (he : p * t = h) :
    1/9 ≤ B p t h * √(t:ℝ) ∧ B p t h * √(t:ℝ) ≤ 12 := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hl : (t:ℝ)/4 ≤ h := by nlinarith
  have hu : (h:ℝ) ≤ 3*(t:ℝ)/4 := by nlinarith
  have hh : 0 < h := by exact_mod_cast (show (0:ℝ) < h by linarith)
  have hlt : h < t := by exact_mod_cast (show (h:ℝ) < t by linarith)
  have hr : (t:ℝ)/4 ≤ ↑(t-h:ℕ) := by rw [Nat.cast_sub hlt.le]; linarith
  have H (k : ℕ) (hk : k ≤ t) (hlk : (t:ℝ)/4 ≤ k) :
      √(t:ℝ)/2 ≤ amp k ∧ amp k ≤ 3 * √(t:ℝ) := by
    have hkp : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
    obtain ⟨h1,h2⟩ := amp_bounds hkp
    constructor
    · apply le_trans _ h1
      apply le_of_sq_le_sq _ (by positivity)
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      norm_num
      exact hlk
    · exact h2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hk))
        (by norm_num))
  obtain ⟨h1,h2⟩ := H h hlt.le hl
  obtain ⟨h3,h4⟩ := H (t-h) (Nat.sub_le _ _) hr
  obtain ⟨h5,h6⟩ := amp_bounds ht
  have ha : B p t h * (amp h * amp (t-h)) = amp t := by
    rw [show p = h / (t:ℝ) from (eq_div_iff ht'.ne').mpr he]
    exact amp_binomial hh hlt
  have hb := B_pos (p := p) (by linarith) (by linarith) hlt.le
  have hs : 0 < √(t:ℝ) := by positivity
  constructor
  · apply le_of_mul_le_mul_right _ hs
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul h2 h4 (by linarith) (by positivity)) hb.le]
  · apply le_of_mul_le_mul_right _ hs
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul h1 h3 (by positivity) (by linarith)) hb.le]
end
end Bounty.Regular82.Angle
end SourceAngleScale
section SourceAngleGaussian
namespace Bounty.Regular82.Angle
noncomputable section
open Real MeasureTheory
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def meanArc (f : ℝ → ℝ) : ℝ := (∫ θ in -(π/2)..π/2, f θ) / π
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem meanArc_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ θ, |θ| ≤ π/2 → f θ ≤ g θ) :
    meanArc f ≤ meanArc g := by
  apply div_le_div_of_nonneg_right _ pi_pos.le
  exact intervalIntegral.integral_mono_on (by linarith [pi_pos]) (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) (fun θ hθ => hle θ (abs_le.mpr hθ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem meanArc_gaussian {t : ℕ} (ht : 0 < t) :
    meanArc (fun θ => exp (-((t:ℝ)/512) * θ^2)) ≤ 48 / √(t:ℝ) := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have ha : 0 < (t:ℝ)/512 := by positivity
  have hx : √(π / ((t:ℝ)/512)) ≤ 48 / √(t:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt ht'.le]
    field_simp
    linarith [pi_lt_four]
  rw [meanArc, intervalIntegral.integral_of_le (by linarith [pi_pos])]
  apply (div_le_iff₀ pi_pos).mpr
  apply (setIntegral_le_integral (integrable_exp_neg_mul_sq ha)
    (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le))).trans
  rw [integral_gaussian]
  exact hx.trans (le_mul_of_one_le_right (by positivity) (by linarith [pi_gt_three]))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem meanArc_scaled {t h : ℕ} (ht : 0 < t) {p : ℝ} (hp : 1/4 ≤ p) (hq : p ≤ 3/4)
    (he : p * t = h) {D : ℝ} (hD : 0 ≤ D) {f : ℝ → ℝ} (hf : Continuous f)
    (hle : ∀ θ, |θ| ≤ π/2 → f θ ≤ D * exp (-((t:ℝ)/512)*θ^2)) :
    meanArc f ≤ D * (432 * B p t h) := by
  apply (meanArc_le hf (g := fun θ => D * exp (-((t:ℝ)/512)*θ^2)) (by fun_prop) hle).trans
  rw [meanArc, intervalIntegral.integral_const_mul, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hD
  apply (meanArc_gaussian ht).trans
  apply (div_le_iff₀ (by positivity)).mpr
  linarith [(scale ht hp hq he).1]
end
end Bounty.Regular82.Angle
end SourceAngleGaussian
section SourceAngleInversion
namespace Bounty.Regular82.Angle
noncomputable section
open Real MeasureTheory
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def arc (r : ℝ) (f : ℝ → ℂ) : ℂ := (∫ θ in -r..r, f θ) / ↑π
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def half (f : ℝ → ℂ) : ℂ := arc (π/2) f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def kernel (h : ℕ) (θ : ℝ) : ℂ := wave (-(h:ℝ) * θ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kernel_norm (h : ℕ) (θ : ℝ) : ‖kernel h θ‖ = 1 := wave_norm _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kernel_cont (h : ℕ) : Continuous (kernel h) :=
  wave_cont.comp (continuous_const.mul continuous_id)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem arc_const_mul (r : ℝ) (z : ℂ) (f : ℝ → ℂ) :
    arc r (fun x => z * f x) = z * arc r f := by
  rw [arc, intervalIntegral.integral_const_mul, arc, mul_div_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem arc_sum {ι : Type*} (r : ℝ) (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    arc r (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, arc r (f i) := by
  unfold arc
  rw [intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).intervalIntegrable _ _),
    Finset.sum_div]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem arc_wave (r w : ℝ) (hw : ∃ k : ℤ, w * r = k * π) :
    arc r (fun x => wave (w * x)) = if w = 0 then (2 * r : ℂ) / ↑π else 0 := by
  by_cases h : w = 0
  · simp [h, arc, wave, Complex.real_smul, two_mul, sub_neg_eq_add]
  rw [ite_eq_right h, arc]
  obtain ⟨k,hk⟩ := hw
  have H : Complex.exp ((↑w * Complex.I) * ↑r) =
      Complex.exp ((↑w * Complex.I) * ↑(-r)) := by
    have hk' : (w:ℂ) * r = k * (π:ℂ) := by exact_mod_cast hk
    rw [show (↑w * Complex.I) * ↑r = (↑w * Complex.I) * ↑(-r) +
          k * (2 * (π:ℂ) * Complex.I) by push_cast; linear_combination 2 * Complex.I * hk',
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp_rw [wave, Complex.ofReal_mul, mul_right_comm (↑w : ℂ) _ Complex.I]
  rw [integral_exp_mul_complex (mul_ne_zero (Complex.ofReal_ne_zero.mpr h) Complex.I_ne_zero),
    H, sub_self, zero_div, zero_div]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kernel_wave (u h : ℕ) (θ : ℝ) :
    kernel h θ * wave θ ^ u = wave (((u:ℝ) - h) * θ) := by
  rw [kernel, wave_pow, ← wave_add]
  congr 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_wave (u h : ℕ) :
    arc π (fun θ => kernel h θ * wave θ ^ u) = if u = h then 2 else 0 := by
  simp_rw [kernel_wave]
  rw [arc_wave π _ ⟨(u:ℤ)-h, by push_cast; rfl⟩]
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  simp [sub_eq_zero, hπ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem half_even (u h : ℕ) (hu : Even u) (hh : Even h) :
    half (fun θ => kernel h θ * wave θ ^ u) = if u = h then 1 else 0 := by
  obtain ⟨v,rfl⟩ := hu
  obtain ⟨j,rfl⟩ := hh
  simp_rw [kernel_wave]
  rw [half, arc_wave _ _ ⟨(v:ℤ)-j, by push_cast; ring⟩]
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  simp only [show (↑(v+v:ℕ):ℝ) - ↑(j+j:ℕ) = 0 ↔ v + v = j + j by rw [sub_eq_zero, Nat.cast_inj]]
  have hn : 2 * (↑(π/2) : ℂ) / ↑π = 1 := by push_cast; field_simp
  rw [hn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem b_expand (p θ : ℝ) (t : ℕ) :
    b p θ ^ t = ∑ u ∈ Finset.range (t+1), ↑(B p t u) * wave θ ^ u := by
  rw [b, add_comm, add_pow]
  refine Finset.sum_congr rfl ?_
  intro u hu
  unfold B
  push_cast
  rw [mul_pow]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_binomial (p : ℝ) (t h : ℕ) (hh : h ≤ t) :
    arc π (fun θ => kernel h θ * b p θ ^ t) = 2 * ↑(B p t h) := by
  have H : (fun θ => kernel h θ * b p θ ^ t) =
      (fun θ => ∑ u ∈ Finset.range (t+1), ↑(B p t u) * (kernel h θ * wave θ ^ u)) := by
    funext θ
    rw [b_expand, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [H, arc_sum π _ (fun u θ => ↑(B p t u) * (kernel h θ * wave θ ^ u))
    (fun u _ => continuous_const.mul ((kernel_cont h).mul (wave_cont.pow u)))]
  simp_rw [arc_const_mul, full_wave]
  simp [Nat.lt_succ_of_le hh, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem outer_error {f : ℝ → ℂ} (hf : Continuous f) {D : ℝ}
    (hD : ∀ θ : ℝ, π/2 ≤ |θ| → |θ| ≤ π → ‖f θ‖ ≤ D) :
    ‖half f - arc π f‖ ≤ D := by
  let a := π / 2
  have ha : 0 < a := pi_div_two_pos
  have hb : a ≤ π := half_le_self pi_pos.le
  have hL : ‖∫ θ in -π..-a, f θ‖ ≤ D * a := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := f) (a := -π) (b := -a) (C := D) (by
        rw [Set.uIoc_of_le (neg_le_neg hb)]
        intro θ hθ
        apply hD <;> rw [abs_of_nonpos (show θ ≤ 0 by linarith [hθ.2])] <;>
          linarith [hθ.1, hθ.2, show a = π/2 by rfl])
    rwa [show -a - -π = a by unfold a; ring, abs_of_pos ha] at h
  have hR : ‖∫ θ in a..π, f θ‖ ≤ D * a := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := f) (a := a) (b := π) (C := D) (by
        rw [Set.uIoc_of_le hb]
        intro θ hθ
        apply hD <;> rw [abs_of_pos (ha.trans hθ.1)]
        · exact hθ.1.le
        · exact hθ.2)
    rwa [show π - a = a by unfold a; ring, abs_of_pos ha] at h
  have hF : (∫ θ in -π..π, f θ) =
      (∫ θ in -π..-a, f θ) + (∫ θ in -a..a, f θ) + (∫ θ in a..π, f θ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  rw [half, arc, arc, ← sub_div, hF,
    show (∫ θ in -(π/2)..π/2, f θ) - ((∫ θ in -π..-a, f θ) +
      (∫ θ in -a..a, f θ) + (∫ θ in a..π, f θ)) =
      -((∫ θ in -π..-a, f θ) + (∫ θ in a..π, f θ)) by unfold a; ring,
    norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos]
  apply (div_le_iff₀ pi_pos).mpr
  exact (norm_add_le _ _).trans ((add_le_add hL hR).trans_eq (by unfold a; ring))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem half_binomial (p : ℝ) (t h : ℕ) (hp : 1/4 ≤ p) (hq : p ≤ 3/4) (hh : h ≤ t) :
    ‖half (fun θ => kernel h θ * b p θ ^ t) - 2 * ↑(B p t h)‖ ≤ (4/5:ℝ)^t := by
  rw [← full_binomial p t h hh]
  refine outer_error ((kernel_cont h).mul ((b_cont p).pow t)) ?_
  intro θ hθ hθ'
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [norm_mul, kernel_norm, one_mul, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_b_outer p θ hp hq hθ hθ') _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def marked (p : ℝ) (t h r u : ℕ) (θ : ℝ) : ℂ :=
  kernel h θ * (b p θ + c p θ) ^ u * (b p θ - c p θ) ^ (r-u) * b p θ ^ (t-r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_eq (p : ℝ) (t h r u : ℕ) (hu : u ≤ h) :
    marked p t h r u = fun θ =>
      ↑((2*p)^u * (2*(1-p))^(r-u)) * (kernel (h-u) θ * b p θ ^ (t-r)) := by
  funext θ
  have hk : kernel h θ * wave θ ^ u = kernel (h-u) θ := by
    rw [kernel_wave, kernel, Nat.cast_sub hu, neg_sub]
  rw [marked, b_add_c, b_sub_c, mul_pow, ← hk]
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_full (p : ℝ) (t h r u : ℕ) (hu : u ≤ h) (hr : u ≤ r) (ht : h-u ≤ t-r)
    (hrt : r ≤ t) :
    arc π (marked p t h r u) =
      2 * ↑((2:ℝ)^r * ↑((t-r).choose (h-u)) * p^h * (1-p)^(t-h)) := by
  rw [marked_eq p t h r u hu, arc_const_mul, full_binomial _ _ _ ht]
  have ha : (2*p)^u * (2*(1-p))^(r-u) * B p (t-r) (h-u) =
      (2:ℝ)^r * ↑((t-r).choose (h-u)) * p^h * (1-p)^(t-h) := by
    rw [B, mul_pow, mul_pow]
    calc
      _ = (2^u * (2:ℝ)^(r-u)) * ↑((t-r).choose (h-u)) * (p^u * p^(h-u)) *
            ((1-p)^(r-u) * (1-p)^(t-r-(h-u))) := by ring
      _ = _ := by
        rw [← pow_add, ← pow_add, ← pow_add, Nat.add_sub_of_le hr, Nat.add_sub_of_le hu,
          show r-u+(t-r-(h-u)) = t-h by omega]
  rw [← ha]
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_tail (p : ℝ) (t h r u : ℕ) (hu : u ≤ h)
    (hp : 1/4 ≤ p) (hq : p ≤ 3/4) :
    ‖half (marked p t h r u) - arc π (marked p t h r u)‖ ≤
       (2*p)^u * (2*(1-p))^(r-u) * (4/5:ℝ)^(t-r) := by
  rw [marked_eq p t h r u hu, half, arc_const_mul, arc_const_mul, ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (show 0 ≤ (2*p)^u * (2*(1-p))^(r-u) by
        have : 0 ≤ p := by linarith
        have : 0 ≤ 1-p := by linarith
        positivity)]
  have : 0 ≤ p := by linarith
  have : 0 ≤ 1-p := by linarith
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine outer_error ((kernel_cont _).mul ((b_cont p).pow _)) ?_
  intro θ hθ hθ'
  simp only [Pi.mul_apply, Pi.pow_apply, norm_mul, kernel_norm, one_mul, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_b_outer p θ hp hq hθ hθ') _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fairB (t h : ℕ) (hh : h ≤ t) :
    B (1/2) t h = ↑(t.choose h) / 2^t := by
  rw [B, show (1:ℝ)-1/2=1/2 by norm_num, mul_assoc, ← pow_add, Nat.add_sub_of_le hh]
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_ratio (p : ℝ) (t h r u : ℕ) (hu : u ≤ h) (hr : u ≤ r) (ht : h-u ≤ t-r)
    (hrt : r ≤ t) :
    arc π (marked p t h r u) =
      2 * ↑(B p t h * (B (1/2) (t-r) (h-u) / B (1/2) t h)) := by
  have hh : h ≤ t := by omega
  rw [marked_full p t h r u hu hr ht hrt, fairB _ _ ht, fairB _ _ hh]
  have hc : (↑(t.choose h):ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hh).ne'
  have he : (2:ℝ)^t = 2^r * 2^(t-r) := by rw [← pow_add, Nat.add_sub_of_le hrt]
  congr 2
  rw [he, B]
  field_simp
end
end Bounty.Regular82.Angle
end SourceAngleInversion
section SourceAngleMoments
namespace Bounty.Regular82.Angle
noncomputable section
open Real MeasureTheory
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def M (p : ℝ) (t h l : ℕ) : ℂ :=
  half (fun θ => kernel h θ * b p θ ^ (t-l) * c p θ ^ l) / (2 * ↑(B p t h))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_half_le (f : ℝ → ℂ) : ‖half f‖ ≤ meanArc (fun θ => ‖f θ‖) := by
  rw [half, arc, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos, meanArc]
  apply div_le_div_of_nonneg_right _ pi_pos.le
  exact intervalIntegral.norm_integral_le_integral_norm (by linarith [pi_pos])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem M_zero {p : ℝ} {t h : ℕ} (hp : 1/4 ≤ p) (hq : p ≤ 3/4) (hh : h ≤ t) :
    ‖M p t h 0 - 1‖ ≤ (4/5:ℝ)^t / (2 * B p t h) := by
  have hb := B_pos (p := p) (by linarith) (by linarith) hh
  have hn : (2:ℂ) * ↑(B p t h) ≠ 0 := by exact_mod_cast (show 2 * B p t h ≠ 0 by positivity)
  simp only [M, Nat.sub_zero, pow_zero, mul_one]
  rw [div_sub_one hn, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hb, Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right (half_binomial p t h hp hq hh) (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem M_pos {p : ℝ} {t h l : ℕ} (ht : 2 ≤ t) (hp : 1/4 ≤ p) (hq : p ≤ 3/4)
    (he : p * t = h) (hl : 1 ≤ l) (hlt : l ≤ t) :
    ‖M p t h l‖ ≤ (9/10:ℝ)^(l-1) * (216 * (|2*p-1| + 32/√(t:ℝ))) := by
  have ht' : 0 < t := by omega
  have hh : h ≤ t := by exact_mod_cast (show (h:ℝ) ≤ t by nlinarith)
  have hb := B_pos (p := p) (by linarith) (by linarith) hh
  rw [M, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hb, Complex.norm_ofNat]
  apply (div_le_iff₀ (by positivity)).mpr
  apply (norm_half_le _).trans
  simp only [norm_mul, kernel_norm, one_mul, norm_pow]
  have hcont : Continuous (fun θ => ‖b p θ‖^(t-l) * ‖c p θ‖^l) :=
    ((b_cont p).norm.pow _).mul ((c_cont p).norm.pow _)
  apply (meanArc_scaled ht' hp hq he (by positivity) hcont
    (fun θ hθ => mixed_point p θ hp hq hθ ht hl hlt)).trans_eq
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem M_geometric {p : ℝ} {t h l : ℕ} (ht : 2 ≤ t) (hp : 1/4 ≤ p) (hq : p ≤ 3/4)
    (he : p * t = h) (hl : 1 ≤ l) (hlt : l ≤ t) {R : ℝ}
    (hR : 240 * (|2*p-1| + 32/√(t:ℝ)) ≤ exp (-R)) :
    ‖M p t h l‖ ≤ (9/10:ℝ)^l * exp (-R) := by
  apply (M_pos ht hp hq he hl hlt).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hR (by positivity))
  rw [show (9/10:ℝ)^l = (9/10:ℝ)^(l-1) * (9/10) by rw [← pow_succ, Nat.sub_add_cancel hl]]
  exact le_of_eq (by ring)
end
end Bounty.Regular82.Angle
end SourceAngleMoments
section SourceAngleMarked
namespace Bounty.Regular82.Angle
noncomputable section
open Real
variable {H : Type*} [Fintype H] [DecidableEq H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sign (s : Finset H) (i : H) : ℂ := if i ∈ s then 1 else -1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_sign (s : Finset H) (x y : ℂ) :
    (∏ i, (y * sign s i + x)) = (x+y)^s.card * (x-y)^(Fintype.card H - s.card) := by
  rw [← Finset.prod_mul_prod_compl s]
  have hl : (∏ i ∈ s, (y * sign s i + x)) = (x+y)^s.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl (fun i hi => by simp [sign, hi, add_comm])
  have hr : (∏ i ∈ sᶜ, (y * sign s i + x)) = (x-y)^sᶜ.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl (fun i hi => by
      simp [sign, Finset.mem_compl.mp hi, sub_eq_add_neg, add_comm])
  rw [hl, hr, Finset.card_compl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem binomial_marked (s : Finset H) (x y z : ℂ) {t : ℕ} (ht : Fintype.card H ≤ t) :
    z * (x+y)^s.card * (x-y)^(Fintype.card H - s.card) * x^(t - Fintype.card H) =
      ∑ U : Finset H, (∏ i ∈ U, sign s i) * (z * x^(t-U.card) * y^U.card) := by
  rw [mul_assoc z, ← product_sign s, Fintype.prod_add (fun i => y * sign s i) (fun _ => x),
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro U hU
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_compl]
  have hle := Finset.card_le_univ U
  have he : x^(t-U.card) = x^(Fintype.card H - U.card) * x^(t - Fintype.card H) := by
    rw [← pow_add, show Fintype.card H - U.card + (t - Fintype.card H) = t-U.card by omega]
  rw [he]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_half_sum (p : ℝ) (t h : ℕ) (s : Finset H) (ht : Fintype.card H ≤ t) :
    (∑ U : Finset H, M p t h U.card * ∏ i ∈ U, sign s i) =
      half (marked p t h (Fintype.card H) s.card) / (2 * ↑(B p t h)) := by
  let f : Finset H → ℝ → ℂ := fun U θ =>
     (∏ i ∈ U, sign s i) * (kernel h θ * b p θ^(t-U.card) * c p θ^U.card)
  have hc (U : Finset H) (_ : U ∈ Finset.univ) : Continuous (f U) :=
    continuous_const.mul (((kernel_cont h).mul ((b_cont p).pow _)).mul ((c_cont p).pow _))
  have he : marked p t h (Fintype.card H) s.card = fun θ => ∑ U, f U θ := by
    funext θ
    exact binomial_marked s (b p θ) (c p θ) (kernel h θ) ht
  rw [he, half, arc_sum (π/2) _ f hc, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro U _
  unfold f M half
  rw [arc_const_mul]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reconstruction (p : ℝ) (t h : ℕ) (s : Finset H)
    (hp : 1/4 ≤ p) (hq : p ≤ 3/4) (ht : Fintype.card H ≤ t)
    (hu : s.card ≤ h) (hv : h - s.card ≤ t - Fintype.card H) :
    ‖(∑ U : Finset H, M p t h U.card * ∏ i ∈ U, sign s i) -
      ↑(B (1/2) (t-Fintype.card H) (h-s.card) / B (1/2) t h)‖ ≤
        (2*p)^s.card * (2*(1-p))^(Fintype.card H - s.card) * (4/5:ℝ)^(t-Fintype.card H)
          / (2 * B p t h) := by
  have hr := Finset.card_le_univ s
  have hb := B_pos (t := t) (h := h) (p := p) (by linarith) (by linarith) (by omega)
  have hn : (2:ℂ) * ↑(B p t h) ≠ 0 := by exact_mod_cast (show 2 * B p t h ≠ 0 by positivity)
  rw [marked_half_sum _ _ _ s ht]
  have he : ↑(B (1/2) (t-Fintype.card H) (h-s.card) / B (1/2) t h) =
      arc π (marked p t h (Fintype.card H) s.card) / (2 * ↑(B p t h)) := by
    rw [marked_ratio p t h _ _ hu hr hv ht, Complex.ofReal_mul, ← mul_assoc,
      mul_div_cancel_left₀ _ hn]
  rw [he, ← sub_div, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb,
    Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right (marked_tail p t h _ _ hu hp hq) (by positivity)
end
end Bounty.Regular82.Angle
end SourceAngleMarked
