import Mathlib
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseSingleStepSpectralGap

namespace SphMS
open Finset CarryGap
noncomputable section
namespace CarryGap.Params

variable (s : Params)

def thin (z : Pt) := s.cutoff * s.len z < s.b
instance thinDec (z : Pt) : Decidable (s.thin z) := inferInstanceAs (Decidable (_ < _))
def cls (z : Pt) := if s.thin z then {z} else s.chain z

def fee (b K T : ℕ) := if b / 100 ≤ K then 600*T else b

theorem self_chain {z : Pt} (hz : z ∈ s.sqr 0) : z ∈ s.chain z :=
  (s.mem_chain z z).mpr ⟨hz,rfl⟩

theorem thin_iff {u z : Pt} (hu : u ∈ s.chain z) : s.thin u ↔ s.thin z := by
  simp only [thin,len,((s.mem_chain z u).mp hu).2]

theorem cls_sub {z : Pt} (hz : z ∈ s.sqr 0) : s.cls z ⊆ s.chain z := by
  unfold cls
  split
  · exact singleton_subset_iff.mpr (s.self_chain hz)
  · exact Subset.rfl

def proj (f : Pt → ℝ) (z : Pt) : ℝ :=
  (∑ u ∈ s.cls z, s.mass u)⁻¹ * ∑ u ∈ s.cls z, s.mass u * f u

theorem proj_const {u z : Pt} (hu : u ∈ s.cls z) (f : Pt → ℝ) :
    s.proj f u = s.proj f z := by
  have h : s.cls u = s.cls z := by
    unfold cls at hu ⊢
    split at hu
    · rw [mem_singleton.mp hu]
    · next hn => simp only [s.thin_iff hu, s.chain_same hu,ite_eq_right hn]
  unfold proj
  rw [h]

theorem proj_thin {z : Pt} (hz : z ∈ s.sqr 0) (ht : s.thin z) (f : Pt → ℝ) :
    s.proj f z = f z := by
  rw [proj,cls,ite_eq_left ht,sum_singleton,sum_singleton,inv_mul_cancel_left₀ (s.mass_pos hz).ne']

theorem cancel {z : Pt} (hz : z ∈ s.sqr 0) (f : Pt → ℝ) :
    ∑ u ∈ s.chain z, s.mass u * (f u - s.proj f u) = 0 := by
  by_cases ht : s.thin z
  · exact sum_eq_zero fun u hu => by
      rw [s.proj_thin ((s.mem_chain z u).mp hu).1 ((s.thin_iff hu).mpr ht),sub_self,mul_zero]
  have hp : 0 < ∑ u ∈ s.chain z, s.mass u :=
    sum_pos' (fun u _ => s.mass_nn u) ⟨z,s.self_chain hz,s.mass_pos hz⟩
  have he : s.cls z = s.chain z := ite_eq_right ht
  simp only [mul_sub,sum_sub_distrib]
  rw [sum_congr (s₁ := s.chain z) (f := fun u => s.mass u * s.proj f u)
    (g := fun u => s.mass u * s.proj f z) rfl (fun u hu => by rw [s.proj_const (he.symm ▸ hu) f]),
    ← sum_mul,proj,he,mul_inv_cancel_left₀ hp.ne',sub_self]

theorem perp_proj (f g : Pt → ℝ) :
    ∑ z ∈ s.sqr 0, s.mass z * ((f z - s.proj f z) * s.proj g z) = 0 := by
  have h (z) (hz : z ∈ s.sqr 0) :
      ∑ u ∈ s.chain z, s.mass u * ((f u - s.proj f u) * s.proj g u) = ∑ _u ∈ s.chain z, (0:ℝ) := by
    by_cases ht : s.thin z
    · exact sum_congr rfl fun u hu => by
        rw [s.proj_thin ((s.mem_chain z u).mp hu).1 ((s.thin_iff hu).mpr ht),sub_self,zero_mul,mul_zero]
    have he : s.cls z = s.chain z := ite_eq_right ht
    rw [sum_congr (s₁ := s.chain z)
      (g := fun u => s.mass u * (f u - s.proj f u) * s.proj g z) rfl
      (fun u hu => by rw [s.proj_const (he.symm ▸ hu) g,mul_assoc]),← sum_mul,s.cancel hz f,zero_mul,sum_const_zero]
  have h' := le_antisymm (s.by_chain _ _ fun z hz => (h z hz).le)
    (s.by_chain _ _ fun z hz => (h z hz).ge)
  exact h'.trans sum_const_zero

theorem split_norm (f : Pt → ℝ) :
    s.norm2 (fun z => f z - s.proj f z) = s.norm2 f - s.norm2 (s.proj f) := by
  unfold norm2
  rw [← sub_zero (∑ z ∈ s.sqr 0, s.mass z * f z ^ 2),
    ← show 2 * (∑ z ∈ s.sqr 0, s.mass z * ((f z - s.proj f z) * s.proj f z)) = 0 by
      rw [s.perp_proj,mul_zero],mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun z _ => by ring

theorem proj_dual (f g : Pt → ℝ) :
    (∑ z ∈ s.sqr 0, s.mass z * (2*s.proj f z*g z - g z^2)) ≤
      ∑ z ∈ s.sqr 0, s.mass z * (2*f z*s.proj g z - (s.proj g z)^2) := by
  have h : 0 ≤ s.norm2 (fun z => g z - s.proj g z) := s.norm2_nn _
  have e1 := s.perp_proj f g
  have e2 := s.perp_proj g f
  rw [s.split_norm] at h
  unfold norm2 at h
  simp only [sub_mul,mul_sub,sum_sub_distrib] at e1 e2 ⊢
  simp only [mul_left_comm (s.mass _) 2, mul_assoc, ← mul_sum, mul_comm (g _) (s.proj f _),
    mul_comm (s.proj g _) (s.proj f _)] at e1 e2 ⊢
  linarith

theorem flip_mem {z : Pt} {r : ℕ} (hz : z ∈ s.sqr r) : s.flip r z ∈ s.sqr r := by
  rw [s.mem_sqr,ok] at hz
  rw [s.mem_sqr,ok,flip]
  dsimp
  omega

theorem flip_twice {z : Pt} {r : ℕ} (hz : z ∈ s.sqr r) :
    s.flip r (s.flip r z) = z := by
  rw [s.mem_sqr,ok] at hz
  apply Prod.ext <;> simp only [flip] <;> omega

theorem fee_width {z : Pt} (hz : z ∈ s.sqr 0) (hh : 2 ≤ s.len z) (hl : ¬ s.thin z) :
    s.b ≤ fee s.b s.K s.cutoff * s.width z := by
  have hk := s.hk
  unfold fee
  split
  · next hb =>
    have ht : s.b ≤ s.cutoff * s.len z := le_of_not_gt hl
    rw [show 600*s.cutoff*s.width z = 200*(s.cutoff*(3*s.width z)) by ring]
    unfold width
    rcases le_total (s.len z / 2) ((s.K+1)/2) with hw|hw
    · rw [min_eq_left hw]
      have := Nat.mul_le_mul_left s.cutoff
        (show s.len z ≤ 3*(s.len z / 2) by omega)
      omega
    · rw [min_eq_right hw]
      have hp : 0 < s.cutoff := Nat.pos_of_ne_zero (fun e => by
        have := s.hb
        rw [e,zero_mul] at ht
        omega)
      have := Nat.le_mul_of_pos_left (3*((s.K+1)/2)) hp
      omega
  · exact Nat.le_mul_of_pos_right _ (by unfold width; omega)

theorem step (f : Pt → ℝ) :
    let q := Real.exp (-2 * rate (fee s.b s.K s.cutoff) * s.p)
    s.norm2 (s.trans f) ≤ q * s.norm2 f + (1-q) * s.norm2 (s.proj f) := by
  intro q
  let A := fee s.b s.K s.cutoff
  let g := fun z => f z - s.proj f z
  have he : s.p * s.norm2 g ≤ price A * (s.norm2 f - s.norm2 (s.trans f)) := by
    rw [← s.identity]
    unfold norm2
    rw [mul_sum,mul_sum]
    apply s.by_chain
    intro z hz
    rw [← mul_sum,← mul_sum]
    by_cases ht : s.thin z
    · have h0 (u) (hu : u ∈ s.chain z) : g u = 0 := by
        unfold g
        rw [s.proj_thin ((s.mem_chain z u).mp hu).1 ((s.thin_iff hu).mpr ht),sub_self]
      rw [sum_eq_zero (fun u hu => by rw [h0 u hu]; ring),mul_zero]
      exact mul_nonneg (price_pos _).le (sum_nonneg fun _ _ => s.err_nn _ _ _)
    let F := fun w => s.trans f w - s.proj f z
    have h0 : s.cls z = s.chain z := ite_eq_right ht
    have herr (u) (hu : u ∈ s.chain z) : s.err g F u = s.err f (s.trans f) u := by
      unfold err g F
      rw [s.proj_const (h0.symm ▸ hu) f]
      simp only [sub_sub_sub_cancel_right]
    rw [← sum_congr (s₁ := s.chain z) rfl herr]
    apply s.on_chain hz g F (s.cancel hz f)
    by_cases h : 2 ≤ s.len z
    · have hw := s.fee_width hz h ht
      exact Or.inr (Or.inl ⟨s.width z,by have := s.hk; unfold width; omega,
        by unfold width; omega,by unfold width; omega,(s.len_le hz).trans hw,s.k_le.trans hw⟩)
    · exact Or.inr (Or.inr (by omega))
  have hd : s.norm2 g - (s.norm2 f - s.norm2 (s.trans f)) ≤ q * s.norm2 g :=
    decay (s.norm2_nn g) (by rw [sub_sub_cancel]; exact he)
  have h : s.norm2 g = s.norm2 f - s.norm2 (s.proj f) := s.split_norm f
  rw [h] at hd
  linarith

end CarryGap.Params
end
end SphMS

namespace SphMS
open Finset Function
noncomputable section
namespace SpherePC

variable {ι α β : Type} [Fintype ι] [DecidableEq ι]

def grid (t : ι → Finset α) := Fintype.piFinset t

theorem mem {t : ι → Finset α} {z : ι → α} :
    z ∈ grid t ↔ ∀ j, z j ∈ t j := Fintype.mem_piFinset

theorem upd {t : ι → Finset α} {z : ι → α} {i : ι} {u : α}
    (hz : z ∈ grid t) (hu : u ∈ t i) : update z i u ∈ grid t := by
  refine mem.mpr fun j => ?_
  by_cases h : j = i
  · subst j; simpa
  · rw [update_of_ne h]; exact mem.mp hz j

def wt (w : ι → α → ℝ) (z : ι → α) := ∏ i, w i (z i)

def av (t : ι → Finset α) (w : ι → α → ℝ) (f : (ι → α) → ℝ) :=
  ∑ z ∈ grid t, wt w z * f z

theorem weight_sum (t : ι → Finset α) (w : ι → α → ℝ) :
    (∑ z ∈ grid t, wt w z) = ∏ i, ∑ a ∈ t i, w i a :=
  (prod_univ_sum t w).symm

theorem weight_one {t : ι → Finset α} {w : ι → α → ℝ}
    (hw : ∀ i, ∑ a ∈ t i, w i a = 1) : (∑ z ∈ grid t, wt w z) = 1 := by
  rw [weight_sum]
  exact prod_eq_one fun i _ => hw i

theorem wt_nn {t : ι → Finset α} {w : ι → α → ℝ}
    (hw : ∀ i, ∀ a ∈ t i, 0 ≤ w i a) {z : ι → α} (hz : z ∈ grid t) : 0 ≤ wt w z :=
  prod_nonneg fun i _ => hw i _ (mem.mp hz i)

theorem av_le {t : ι → Finset α} {w : ι → α → ℝ}
    (hw : ∀ z ∈ grid t, 0 ≤ wt w z) {f g : (ι → α) → ℝ}
    (h : ∀ z ∈ grid t, f z ≤ g z) : av t w f ≤ av t w g :=
  sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (h z hz) (hw z hz)

theorem av_const {t : ι → Finset α} {w : ι → α → ℝ} (hw : (∑ z ∈ grid t, wt w z) = 1)
    (c : ℝ) : av t w (fun _ => c) = c := by rw [av,← sum_mul,hw,one_mul]

theorem av_mul (t : ι → Finset α) (w : ι → α → ℝ) (c : ℝ) (f : (ι → α) → ℝ) :
    av t w (fun z => c * f z) = c * av t w f := by
  rw [av,av,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem av_add (t : ι → Finset α) (w : ι → α → ℝ) (f g : (ι → α) → ℝ) :
    av t w (fun z => f z + g z) = av t w f + av t w g := by
  simp only [av,mul_add,sum_add_distrib]

theorem av_prod (t : ι → Finset α) (w g : ι → α → ℝ) :
    av t w (fun z => ∏ i, g i (z i)) = ∏ i, ∑ u ∈ t i, w i u * g i u := by
  rw [prod_univ_sum t (fun i a => w i a * g i a)]
  simp only [av,wt,prod_mul_distrib,grid]

theorem wt_swap (w : ι → α → ℝ) (z : ι → α) (i : ι) (u : α) :
    wt w z * w i u = wt w (update z i u) * w i (z i) := by
  unfold wt
  rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul univ
    (fun j => w j (update z i u j)) (mem_univ i),update_self,mul_right_comm]
  congr 2
  exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

theorem raw_resample (t : ι → Finset α) (w : ι → α → ℝ) (i : ι)
    (f : (ι → α) → ℝ) :
    av t w (fun z => ∑ u ∈ t i, w i u * f (update z i u)) = (∑ u ∈ t i, w i u) * av t w f := by
  let swap := fun x : (ι → α) × α => (update x.1 i x.2,x.1 i)
  have hs (x) (hx : x ∈ grid t ×ˢ t i) : swap x ∈ grid t ×ˢ t i :=
    mem_product.mpr ⟨upd (mem_product.mp hx).1 (mem_product.mp hx).2,
      mem.mp (mem_product.mp hx).1 i⟩
  have hi (x) : swap (swap x) = x := by simp [swap]
  calc
    _ = ∑ x ∈ grid t ×ˢ t i, wt w x.1 * w i x.2 * f (update x.1 i x.2) := by
      simp only [sum_product,av,mul_sum,mul_assoc]
    _ = ∑ x ∈ grid t ×ˢ t i, wt w x.1 * w i x.2 * f x.1 := by
      refine sum_bij' (fun x _ => swap x) (fun x _ => swap x) hs hs
        (fun x _ => hi x) (fun x _ => hi x) (fun x _ => ?_)
      exact congrArg (· * f (update x.1 i x.2)) (wt_swap w x.1 i x.2)
    _ = (∑ u ∈ t i, w i u) * av t w f := by
      rw [sum_product,av,mul_sum]
      apply sum_congr rfl
      intro z _
      dsimp only
      rw [← sum_mul,← mul_sum]
      ring

theorem resample (t : ι → Finset α) (w : ι → α → ℝ) (i : ι)
    (hw : ∑ u ∈ t i, w i u = 1) (f : (ι → α) → ℝ) :
    av t w (fun z => ∑ u ∈ t i, w i u * f (update z i u)) = av t w f := by
  rw [raw_resample t w i f,hw,one_mul]

theorem av_slice {t : ι → Finset α} {w : ι → α → ℝ} {i : ι}
    (hn : ∀ z ∈ grid t, 0 ≤ wt w z) (hw : ∑ u ∈ t i, w i u = 1)
    {f g : (ι → α) → ℝ}
    (h : ∀ z ∈ grid t, (∑ u ∈ t i, w i u * f (update z i u)) ≤
      ∑ u ∈ t i, w i u * g (update z i u)) : av t w f ≤ av t w g := by
  rw [← resample t w i hw f,← resample t w i hw g]
  exact av_le hn h

theorem grid_map {t : ι → Finset α} {s : ι → Finset β}
    (a : ι → α → β) (b : ι → β → α)
    (ha : ∀ i, ∀ x ∈ t i, a i x ∈ s i) (hb : ∀ i, ∀ y ∈ s i, b i y ∈ t i)
    (hab : ∀ i, ∀ x ∈ t i, b i (a i x) = x) (hba : ∀ i, ∀ y ∈ s i, a i (b i y) = y)
    {f : (ι → α) → ℝ} {g : (ι → β) → ℝ}
    (he : ∀ z ∈ grid t, f z = g (fun i => a i (z i))) :
    (∑ z ∈ grid t, f z) = ∑ z ∈ grid s, g z :=
  sum_bij' (fun z _ i => a i (z i)) (fun z _ i => b i (z i))
    (fun _ hz => mem.mpr fun i => ha i _ (mem.mp hz i))
    (fun _ hz => mem.mpr fun i => hb i _ (mem.mp hz i))
    (fun _ hz => funext fun i => hab i _ (mem.mp hz i))
    (fun _ hz => funext fun i => hba i _ (mem.mp hz i)) he

theorem pair_sum (t s : ι → Finset α) (f : (ι → α) → (ι → α) → ℝ) :
    (∑ z ∈ grid (fun i => t i ×ˢ s i), f (fun i => (z i).1) (fun i => (z i).2)) =
      ∑ x ∈ grid t, ∑ y ∈ grid s, f x y := by
  rw [← sum_product']
  exact sum_bij' (fun z _ => (fun i => (z i).1, fun i => (z i).2))
    (fun xy _ i => (xy.1 i,xy.2 i))
    (fun _ hz => mem_product.mpr ⟨mem.mpr fun i => (mem_product.mp (mem.mp hz i)).1,
      mem.mpr fun i => (mem_product.mp (mem.mp hz i)).2⟩)
    (fun _ hz => mem.mpr fun i => mem_product.mpr
      ⟨mem.mp (mem_product.mp hz).1 i,mem.mp (mem_product.mp hz).2 i⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

end SpherePC
end
end SphMS

namespace SphMS
open Finset Function CarryGap
noncomputable section
namespace SpherePC

abbrev Pair (ι : Type) := ι → Pt

structure Model (ι : Type) where
  s : ι → Params
  J : Finset ι

namespace Model

variable {ι : Type} [Fintype ι] [DecidableEq ι] (m : Model ι)

def states (i : ι) := (m.s i).sqr 0
def plans (i : ι) := range ((m.s i).K + 1)
def prob (i : ι) (r : ℕ) :=
  if i ∈ m.J then (m.s i).prob r else if r = (m.s i).r₀ then (1:ℝ) else 0
def edge (i : ι) (r : ℕ) (z : Pt) :=
  if (m.s i).ok r z then m.prob i r / ((m.s i).m r:ℝ)^2 else 0
def mu (i : ι) (z : Pt) := ∑ r ∈ m.plans i, m.edge i r z

omit [Fintype ι] [DecidableEq ι] in
theorem center_mem (i : ι) : (m.s i).r₀ ∈ m.plans i :=
  mem_range.mpr (Nat.lt_succ_of_le (m.s i).hr)

omit [Fintype ι] in
theorem prob_nn (i : ι) (r : ℕ) : 0 ≤ m.prob i r := by
  unfold prob
  split
  · exact (m.s i).prob_nn _
  · split <;> norm_num

omit [Fintype ι] in
theorem prob_one (i : ι) : ∑ r ∈ m.plans i, m.prob i r = 1 := by
  by_cases hi : i ∈ m.J
  · simp only [prob,hi,ite_true,plans,(m.s i).prob_sum]
  · simp [prob,hi,m.center_mem]

omit [Fintype ι] in
theorem edge_nn (i : ι) (r : ℕ) (z : Pt) : 0 ≤ m.edge i r z := by
  unfold edge
  split
  · exact div_nonneg (m.prob_nn ..) (sq_nonneg _)
  · exact le_rfl

omit [Fintype ι] in
theorem edge_sum (i : ι) (r : ℕ) (hr : r ∈ m.plans i) :
    ∑ z ∈ m.states i, m.edge i r z = m.prob i r := by
  unfold states edge
  rw [(m.s i).inside r (fun _ => m.prob i r / ((m.s i).m r:ℝ)^2),sum_const,
    nsmul_eq_mul,Params.sqr,card_product,card_range,Nat.cast_mul,← sq,
    mul_div_cancel₀ _ (pow_ne_zero _ ((m.s i).m_pos (Nat.le_of_lt_succ (mem_range.mp hr))).ne')]

omit [Fintype ι] in
theorem mu_nn (i : ι) (z : Pt) : 0 ≤ m.mu i z :=
  sum_nonneg fun _ _ => m.edge_nn ..

omit [Fintype ι] in
theorem mu_sum (i : ι) : ∑ z ∈ m.states i, m.mu i z = 1 := by
  unfold mu
  rw [sum_comm,← m.prob_one i]
  exact sum_congr rfl (m.edge_sum i)

theorem mass_nn (z) (_ : z ∈ grid m.states) : 0 ≤ wt m.mu z :=
  prod_nonneg fun _ _ => m.mu_nn ..

theorem mass_sum : (∑ z ∈ grid m.states, wt m.mu z) = 1 := weight_one m.mu_sum

omit [Fintype ι] in
theorem mu_active {i : ι} (hi : i ∈ m.J) : m.mu i = (m.s i).mass := by
  funext z
  simp only [mu,plans,edge,prob,hi,ite_true,Params.mass,Params.w]

def P (i : ι) (f : Pair ι → ℝ) (z : Pair ι) :=
  (m.s i).proj (fun u => f (update z i u)) (z i)

def K (i : ι) (f : Pair ι → ℝ) (z : Pair ι) :=
  (m.s i).trans (fun u => f (update z i u)) (z i)

def walk : List ι → (Pair ι → ℝ) → Pair ι → ℝ
  | [], f => f
  | i :: l, f => m.K i (walk l f)

def energy (f : Pair ι → ℝ) := av m.states m.mu fun z => f z ^ 2

def test (f g : Pair ι → ℝ) := av m.states m.mu fun z => 2 * f z * g z - g z ^ 2

theorem energy_nn (f) : 0 ≤ m.energy f :=
  sum_nonneg fun z hz => mul_nonneg (m.mass_nn z hz) (sq_nonneg _)

theorem test_self (f) : m.test f f = m.energy f :=
  sum_congr rfl fun z _ => by ring

omit [Fintype ι] in
theorem P_upd (i : ι) (f) (z : Pair ι) (u : Pt) :
    m.P i f (update z i u) = (m.s i).proj (fun v => f (update z i v)) u := by
  simp only [P,update_self,update_idem]

omit [Fintype ι] in
theorem K_upd (i : ι) (f) (z : Pair ι) (u : Pt) :
    m.K i f (update z i u) = (m.s i).trans (fun v => f (update z i v)) u := by
  simp only [K,update_self,update_idem]

theorem test_P {i : ι} (hi : i ∈ m.J) (f g) :
    m.test (m.P i f) g ≤ m.test f (m.P i g) := by
  apply av_slice m.mass_nn (m.mu_sum i)
  intro z _
  simp only [m.P_upd,m.mu_active hi]
  exact (m.s i).proj_dual (fun v => f (update z i v)) (fun v => g (update z i v))

theorem energy_P {i : ι} (hi : i ∈ m.J) (f) : m.energy (m.P i f) ≤ m.energy f := by
  apply av_slice m.mass_nn (m.mu_sum i)
  intro z _
  simp only [m.P_upd,m.mu_active hi]
  have h := (m.s i).norm2_nn (fun u => f (update z i u) -
    (m.s i).proj (fun v => f (update z i v)) u)
  rw [(m.s i).split_norm (fun v => f (update z i v))] at h
  exact sub_nonneg.mp h

def q (i : ι) := Real.exp (-2 * rate (Params.fee (m.s i).b (m.s i).K (m.s i).cutoff) * (m.s i).p)

theorem energy_K {i : ι} (hi : i ∈ m.J) (f) :
    m.energy (m.K i f) ≤ m.q i * m.energy f + (1-m.q i) * m.energy (m.P i f) := by
  unfold energy
  rw [← av_mul,← av_mul,← av_add]
  apply av_slice m.mass_nn (m.mu_sum i)
  intro z _
  simp only [m.mu_active hi,m.K_upd,m.P_upd,mul_add,sum_add_distrib,
    mul_left_comm ((m.s i).mass _) (m.q i),mul_left_comm ((m.s i).mass _) (1-m.q i),← mul_sum]
  exact (m.s i).step (fun v => f (update z i v))

omit [Fintype ι] in
theorem commute {i j : ι} (hij : i ≠ j) (f) : m.P i (m.K j f) = m.K j (m.P i f) := by
  funext z
  simp only [P,K,update_of_ne hij,update_of_ne hij.symm,update_comm hij,
    Params.proj,Params.trans]
  split
  · simp
  let a := m.s i
  let b := m.s j
  let c := (∑ u ∈ a.cls (z i), a.mass u)⁻¹
  rw [show (∑ u ∈ a.cls (z i), a.mass u)⁻¹ = c from rfl]
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  split
  · exact sum_congr rfl fun u _ => by ring
  · simp

omit [Fintype ι] in
theorem walk_P {i : ι} {l : List ι} (hi : i ∉ l) (f) :
    m.P i (m.walk l f) = m.walk l (m.P i f) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at hi
    rw [walk,walk,m.commute hi.1,ih hi.2]

def whole (U : Finset ι) (g : Pair ι → ℝ) :=
  ∀ i ∈ U, ∀ z ∈ grid m.states, ∀ u ∈ (m.s i).chain (z i), g (update z i u) = g z

def fixed (U : Finset ι) (g : Pair ι → ℝ) :=
  ∀ i ∈ U, ∀ z ∈ grid m.states, ∀ u ∈ (m.s i).cls (z i), g (update z i u) = g z

theorem more_fixed {i : ι} {U : Finset ι} {g} (hg : m.fixed U g) :
    m.fixed (insert i U) (m.P i g) := by
  intro j hj z hz u hu
  by_cases h : j = i
  · subst j
    rw [m.P_upd]
    exact (m.s i).proj_const hu _
  have hj' := (mem_insert.mp hj).resolve_left h
  unfold P
  rw [update_of_ne (Ne.symm h)]
  unfold Params.proj
  congr 1
  refine sum_congr rfl fun v hv => ?_
  have hv' := ((m.s i).mem_chain _ _).mp ((m.s i).cls_sub (mem.mp hz i) hv)
  dsimp only
  rw [update_comm h,hg j hj' _ (upd hz hv'.1) u (by rw [update_of_ne h]; exact hu)]

end Model
end SpherePC
end
end SphMS

namespace SphMS
open Finset Function CarryGap
noncomputable section
namespace SpherePC

abbrev Plan (ι : Type) := ι → ℕ

def mean {α : Type} (s : Finset α) (f : α → ℝ) := (s.card:ℝ)⁻¹ * ∑ x ∈ s, f x

theorem mean_le {α : Type} {s : Finset α} {f g : α → ℝ} (h : ∀ x ∈ s, f x ≤ g x) :
    mean s f ≤ mean s g :=
  mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)

theorem mean_const {α : Type} {s : Finset α} (hs : s.Nonempty) (c : ℝ) :
    mean s (fun _ => c) = c := by
  rw [mean,sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hs.card_pos.ne')]

namespace Model
variable {ι : Type} [Fintype ι] [DecidableEq ι] (m : Model ι)

def digits (r : Plan ι) (i : ι) := range ((m.s i).m (r i))
def pairs (r : Plan ι) (i : ι) := (m.s i).sqr (r i)
def dens (r : Plan ι) := ∏ i, m.prob i (r i) / ((m.s i).m (r i):ℝ)^2

def joint (f : Plan ι → Pair ι → ℝ) :=
  ∑ r ∈ grid m.plans, m.dens r * ∑ z ∈ grid (m.pairs r), f r z

def eW (z : Pair ι) (i : ι) (a : ℕ) := m.edge i a (z i)
def flip (r : Plan ι) (z : Pair ι) : Pair ι := fun i => (m.s i).flip (r i) (z i)
def turn (S : Finset ι) (r : Plan ι) (z : Pair ι) : Pair ι :=
  fun i => if i ∈ S then (m.s i).flip (r i) (z i) else z i

theorem pairs_sub (r) : grid (m.pairs r) ⊆ grid m.states :=
  fun _ hz => mem.mpr fun i => (m.s i).sqr_subset _ (mem.mp hz i)

theorem pairs_card (r) : (grid (m.pairs r)).card = (grid (m.digits r)).card ^ 2 := by
  simp only [grid,Fintype.card_piFinset,pairs,Params.sqr,card_product,card_range,
    digits,prod_mul_distrib,sq]

theorem pairs_ne {r} (hr : r ∈ grid m.plans) : (grid (m.pairs r)).Nonempty := by
  refine ⟨fun _ => (0,0),mem.mpr fun i => ?_⟩
  have hp := (m.s i).m_pos (Nat.le_of_lt_succ (mem_range.mp (mem.mp hr i)))
  simpa only [pairs,Params.sqr,mem_product,mem_range,and_self] using (Nat.cast_pos.mp hp)

theorem dens_nn (r) : 0 ≤ m.dens r :=
  prod_nonneg fun _ _ => div_nonneg (m.prob_nn ..) (sq_nonneg _)

theorem dens_eq (r) : m.dens r = wt m.prob r * ((grid (m.pairs r)).card:ℝ)⁻¹ := by
  rw [dens,prod_div_distrib,m.pairs_card,div_eq_mul_inv]
  simp only [wt,grid,sq,prod_mul_distrib,
    Fintype.card_piFinset,digits,card_range,Nat.cast_mul,Nat.cast_prod]

theorem probW_nn (r) (_ : r ∈ grid m.plans) : 0 ≤ wt m.prob r :=
  prod_nonneg fun _ _ => m.prob_nn ..

theorem probW_sum : (∑ r ∈ grid m.plans, wt m.prob r) = 1 := weight_one m.prob_one

theorem joint_mean (f) :
    m.joint f = av m.plans m.prob (fun r => mean (grid (m.pairs r)) (f r)) := by
  simp only [joint,m.dens_eq,av,mean,mul_assoc]

theorem joint_bound {f M}
    (h : ∀ r ∈ grid m.plans, mean (grid (m.pairs r)) (f r) ≤ M) : m.joint f ≤ M := by
  rw [m.joint_mean]
  exact (av_le m.probW_nn (g := fun _ => M) h).trans_eq (av_const m.probW_sum M)

theorem joint_le {f g} (h : ∀ r ∈ grid m.plans, ∀ z ∈ grid (m.pairs r), f r z ≤ g r z) :
    m.joint f ≤ m.joint g :=
  sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (sum_le_sum (h r hr)) (m.dens_nn r)

theorem joint_plus (f g) :
    m.joint (fun r z => f r z + g r z) = m.joint f + m.joint g := by
  simp only [joint,sum_add_distrib,mul_add]

theorem joint_scale (a : ℝ) (f) :
    m.joint (fun r z => a * f r z) = a * m.joint f := by
  simp only [joint,← mul_sum,mul_left_comm (m.dens _) a]

theorem joint_alt (f) :
    m.joint f = ∑ z ∈ grid m.states, av m.plans (m.eW z) (fun r => f r z) := by
  unfold joint av
  rw [sum_comm (s := grid m.states)]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_subset_zero_on_sdiff (m.pairs_sub r) ?_ ?_
  · intro z hz
    have hn := (mem_sdiff.mp hz).2
    rw [mem] at hn
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    have he : m.edge i (r i) (z i) = 0 := by
      rw [edge,ite_eq_right]
      exact fun ho => hi (((m.s i).mem_sqr _ _).mpr ho)
    rw [wt,prod_eq_zero (mem_univ i) (show m.eW z i (r i) = 0 from he),zero_mul]
  · intro z hz
    have he : wt (m.eW z) r = m.dens r := prod_congr rfl fun i _ =>
      ite_eq_left (((m.s i).mem_sqr _ _).mp (mem.mp hz i))
    rw [he]

theorem marginal (f : Pair ι → ℝ) :
    m.joint (fun _ z => f z) = av m.states m.mu f := by
  rw [m.joint_alt]
  unfold av
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_mul,weight_sum]
  rfl

theorem joint_one : m.joint (fun _ _ => 1) = 1 :=
  (m.marginal _).trans (av_const m.mass_sum 1)

theorem turn_mem (S r) {z} (hz : z ∈ grid (m.pairs r)) : m.turn S r z ∈ grid (m.pairs r) := by
  refine mem.mpr fun i => ?_
  unfold turn
  split
  · exact (m.s i).flip_mem (mem.mp hz i)
  · exact mem.mp hz i

theorem turn_turn (S r) {z} (hz : z ∈ grid (m.pairs r)) :
    m.turn S r (m.turn S r z) = z := by
  funext i
  simp only [turn]
  split
  · exact (m.s i).flip_twice (mem.mp hz i)
  · rfl

theorem flip_mem (r) {z} (hz : z ∈ grid (m.pairs r)) : m.flip r z ∈ grid (m.pairs r) :=
  mem.mpr fun i => (m.s i).flip_mem (mem.mp hz i)

theorem flip_flip (r) {z} (hz : z ∈ grid (m.pairs r)) : m.flip r (m.flip r z) = z :=
  funext fun i => (m.s i).flip_twice (mem.mp hz i)

theorem flip_turn (S r) {z} (hz : z ∈ grid (m.pairs r)) :
    m.flip r (m.turn S r z) = m.turn Sᶜ r z := by
  funext i
  simp only [flip,turn,mem_compl]
  by_cases h : i ∈ S
  · simpa only [h,ite_true,not_true_eq_false,ite_false] using (m.s i).flip_twice (mem.mp hz i)
  · simp [h]

theorem joint_turn (S f) : m.joint f = m.joint (fun r z => f r (m.turn S r z)) := by
  refine sum_congr rfl fun r _ => congrArg (m.dens r * ·) ?_
  symm
  exact sum_bij' (fun z _ => m.turn S r z) (fun z _ => m.turn S r z)
    (fun _ hz => m.turn_mem S _ hz) (fun _ hz => m.turn_mem S _ hz)
    (fun _ hz => m.turn_turn S _ hz) (fun _ hz => m.turn_turn S _ hz) (fun _ _ => rfl)

end Model
end SpherePC
end
end SphMS

namespace SphMS
open Finset Function CarryGap
noncomputable section
namespace SpherePC

variable {α β : Type} [DecidableEq β]

theorem partition_sum (s : Finset α) (key : α → β) (f : α → ℝ) :
    ∑ v ∈ s.image key, ∑ x ∈ s.filter (fun x => key x = v), f x = ∑ x ∈ s, f x :=
  sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem _ hx) _

theorem partition_bound (s : Finset α) (key : α → β) (f : α → ℝ) (M : ℝ)
    (h : ∀ a ∈ s, ∑ x ∈ s.filter (fun x => key x = key a), f x ≤
      ((s.filter (fun x => key x = key a)).card:ℝ) * M) :
    ∑ x ∈ s, f x ≤ (s.card:ℝ) * M := by
  have he : (s.card:ℝ) * M = ∑ _x ∈ s, M := by rw [sum_const,nsmul_eq_mul]
  rw [he,← partition_sum s key f,← partition_sum s key (fun _ => M)]
  refine sum_le_sum ?_
  intro v hv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  rw [sum_const,nsmul_eq_mul]
  exact h a ha

theorem dual_bound (s : Finset α) (key : α → β) (f g : α → ℝ) (M : ℝ)
    (hs : s.Nonempty)
    (hg : ∀ x ∈ s, ∀ y ∈ s, key x = key y → g x = g y)
    (ht : (s.card:ℝ)⁻¹ * (∑ v ∈ s.image key,
      let t := s.filter fun x => key x = v
      (t.card:ℝ)⁻¹ * (∑ x ∈ t, f x)^2) ≤ M) :
    ∑ x ∈ s, (2 * f x * g x - g x ^ 2) ≤ (s.card:ℝ) * M := by
  rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr hs.card_pos)] at ht
  apply le_trans _ ht
  rw [← partition_sum s key]
  refine sum_le_sum ?_
  intro v hv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  let t := s.filter fun x => key x = key a
  have hp : 0 < (t.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩)
  calc
    _ = ∑ x ∈ t, (2 * f x * g a - g a ^ 2) := sum_congr rfl fun x hx => by
      rw [hg x (mem_filter.mp hx).1 a ha (mem_filter.mp hx).2]
    _ ≤ (t.card:ℝ)⁻¹ * (∑ x ∈ t, f x)^2 := by
      rw [sum_sub_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul,le_inv_mul_iff₀ hp]
      nlinarith only [sq_nonneg ((∑ x ∈ t, f x) - t.card * g a)]

namespace Model

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : Model ι}

theorem fixed_eq {U : Finset ι} {g} (hg : m.whole U g) {z w : Pair ι}
    (hz : z ∈ grid m.states) (hw : w ∈ grid m.states)
    (hu : ∀ i ∈ U, w i ∈ (m.s i).chain (z i)) (ho : ∀ i ∉ U, w i = z i) :
    g w = g z := by
  suffices h : ∀ S ⊆ U, g (fun i => if i ∈ S then w i else z i) = g z by
    have he : (fun i => if i ∈ U then w i else z i) = w :=
      funext fun i => by split <;> [rfl; exact (ho i (by assumption)).symm]
    rw [← he,h U (Subset.refl _)]
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    intro hs
    let v := fun i => if i ∈ S then w i else z i
    have hv : v ∈ grid m.states := mem.mpr fun i => by
      unfold v; split
      · exact mem.mp hw i
      · exact mem.mp hz i
    have he : (fun i => if i ∈ insert j S then w i else z i) = update v j (w j) := by
      funext i
      by_cases h : i = j
      · subst i; simp
      · simp [h,v]
    have hju := hs (mem_insert_self ..)
    rw [he,hg j hju v hv (w j) (by simpa only [v,ite_eq_right hj] using hu j hju)]
    exact ih ((subset_insert ..).trans hs)

def restrict (V : Finset ι) (z : Pair ι) : Pair ι :=
  fun i => if i ∈ V then z i else (0,0)

def cut (t : ι → Finset Pt) (V : Finset ι) (z : Pair ι) (i : ι) :=
  if i ∈ V then {z i} else t i

theorem cut_eq {t : ι → Finset Pt} (V : Finset ι) {z} (hz : z ∈ grid t) :
    (grid t).filter (fun x => restrict V x = restrict V z) = grid (cut t V z) := by
  ext x
  rw [mem_filter,mem,mem]
  constructor
  · rintro ⟨h,e⟩ i
    by_cases hi : i ∈ V
    · simpa [cut,hi,restrict] using congrFun e i
    · simpa [cut,hi] using h i
  · intro h
    constructor
    · intro i
      by_cases hi : i ∈ V
      · rw [show x i = z i by simpa [cut,hi] using h i]; exact mem.mp hz i
      · simpa [cut,hi] using h i
    · funext i
      by_cases hi : i ∈ V
      · simpa [restrict,hi,cut] using h i
      · simp [restrict,hi]

end Model
end SpherePC
end
end SphMS

namespace SphMS
open Finset Function CarryGap
noncomputable section
namespace SpherePC.Model

variable {ι : Type} [Fintype ι] [DecidableEq ι] (m : Model ι)

def R (i : ι) (f : Pair ι → ℝ) (z : Pair ι) := f z - m.P i f z

theorem split_energy {i : ι} (hi : i ∈ m.J) (f) :
    m.energy (m.R i f) + m.energy (m.P i f) = m.energy f := by
  unfold energy
  rw [← av_add,← resample _ _ i (m.mu_sum i),← resample _ _ i (m.mu_sum i) (fun z => f z ^ 2)]
  apply sum_congr rfl
  intro z _
  congr 1
  simp only [R,m.P_upd,m.mu_active hi,mul_add,sum_add_distrib]
  exact (congrArg (· + _) ((m.s i).split_norm (fun v => f (update z i v)))).trans (sub_add_cancel _ _)

theorem test_R {i : ι} (hi : i ∈ m.J) (f g) :
    m.test (m.R i f) g ≤ m.test f (m.R i g) := by
  apply av_slice m.mass_nn (m.mu_sum i)
  intro z _
  simp only [R,m.P_upd,m.mu_active hi]
  have loc (s : Params) (a b : Pt → ℝ) :
      (∑ u ∈ s.sqr 0, s.mass u * (2 * (a u - s.proj a u) * b u - b u^2)) ≤
        ∑ u ∈ s.sqr 0, s.mass u * (2 * a u * (b u - s.proj b u) - (b u - s.proj b u)^2) := by
    have hp := s.norm2_nn (s.proj b)
    have e1 := s.perp_proj a b
    have e2 := s.perp_proj b a
    have e3 := s.split_norm b
    unfold Params.norm2 at e3 hp
    simp only [sub_mul,mul_sub,sum_sub_distrib] at e1 e2 ⊢
    simp only [mul_left_comm (s.mass _) 2, mul_assoc, ← mul_sum, mul_comm (b _) (s.proj a _),
      mul_comm (s.proj b _) (s.proj a _)] at e1 e2 ⊢
    linarith
  exact loc (m.s i) (fun v => f (update z i v)) (fun v => g (update z i v))

theorem fixed_R {i : ι} {U : Finset ι} {g} (hg : m.fixed U g) : m.fixed U (m.R i g) := by
  intro j hj z hz u hu
  unfold R
  rw [hg j hj z hz u hu,m.more_fixed hg j (mem_insert_of_mem hj) z hz u hu]

omit [Fintype ι] in
theorem walk_sub (l : List ι) (f g : Pair ι → ℝ) :
    m.walk l (fun z => f z - g z) = fun z => m.walk l f z - m.walk l g z := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext z
    simp only [walk,ih,K,Params.trans,mul_sub]
    split
    · ring
    rw [← mul_sub,← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun r _ => by split <;> ring

theorem walk_split {i : ι} {l : List ι} (hi : i ∈ m.J) (hl : i ∉ l) (f) :
    m.energy (m.walk (i :: l) f) ≤
      m.q i * m.energy (m.walk l (m.R i f)) + m.energy (m.walk l (m.P i f)) := by
  rw [walk]
  refine (m.energy_K hi _).trans_eq ?_
  have hr : m.walk l (m.R i f) = m.R i (m.walk l f) := by
    unfold R
    rw [m.walk_sub,m.walk_P hl]
  rw [hr,← m.walk_P hl,← m.split_energy hi (m.walk l f)]
  ring

end SpherePC.Model
end
end SphMS

namespace SphMS
open Finset Function CarryGap
noncomputable section
namespace SpherePC.Model

variable {ι : Type} [Fintype ι] [DecidableEq ι] (m : Model ι)

def low (S : Finset ι) (d : ℕ) (M : ℝ) (f : Pair ι → ℝ) : Prop :=
  ∀ U ⊆ S, S.card < U.card + d → ∀ g, m.fixed U g → m.test f g ≤ M

theorem low_P {S : Finset ι} {i : ι} {d M f} (hi : i ∈ m.J) (hs : i ∉ S)
    (h : m.low (insert i S) d M f) : m.low S d M (m.P i f) := by
  intro U hu hd g hg
  have he := card_insert_of_notMem (show i ∉ U from fun hi => hs (hu hi))
  exact (m.test_P hi f g).trans (h (insert i U) (insert_subset_insert i hu)
    (by rw [he,card_insert_of_notMem hs]; omega) _ (m.more_fixed hg))

theorem low_R {S : Finset ι} {i : ι} {d M f} (hi : i ∈ m.J) (hs : i ∉ S)
    (h : m.low (insert i S) (d+1) M f) : m.low S d M (m.R i f) := by
  intro U hu hd g hg
  exact (m.test_R hi f g).trans (h U (hu.trans (subset_insert ..))
    (by rw [card_insert_of_notMem hs]; omega) _ (m.fixed_R hg))

theorem norm_walk {l : List ι} (hl : ∀ i ∈ l, i ∈ m.J) (f) :
    m.energy (m.walk l f) ≤ m.energy f := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    have hi := hl i (List.mem_cons_self ..)
    have hq : 0 ≤ 1 - m.q i := by
      have hp := (m.s i).hp
      have hr := rate_pos (Params.fee (m.s i).b (m.s i).K (m.s i).cutoff)
      rw [sub_nonneg,q,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hr.le) hp.le
    rw [walk]
    refine (m.energy_K hi _).trans (le_trans ?_ (ih fun j hj => hl j (List.mem_cons_of_mem _ hj)))
    linarith only [mul_le_mul_of_nonneg_left (m.energy_P hi (m.walk l f)) hq]

theorem tensor {l : List ι} {q η M : ℝ} {d : ℕ} {f}
    (hl : ∀ i ∈ l, i ∈ m.J) (hn : l.Nodup)
    (he : 0 < η) (he' : η ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hm : 0 ≤ M) (hs : ∀ i ∈ l, m.q i = q)
    (ht : m.low l.toFinset d M f) :
    m.energy (m.walk l f) ≤ q^d * m.energy f + (1+η)^l.length * (η⁻¹)^d * M := by
  induction l generalizing d f with
  | nil =>
    cases d with
    | zero => simp only [walk,pow_zero,one_mul]; exact le_add_of_nonneg_right (by positivity)
    | succ d =>
      have ht' : m.energy f ≤ M := by
        rw [← m.test_self]
        exact ht ∅ (empty_subset _) (by simp) f (by intro i hi; simp at hi)
      rw [walk,List.length_nil,pow_zero,one_mul]
      refine ht'.trans (le_add_of_nonneg_of_le (mul_nonneg (pow_nonneg hq _) (m.energy_nn f)) ?_)
      exact le_mul_of_one_le_left hm (one_le_pow₀ ((one_le_inv₀ he).mpr he'))
  | cons i l ih =>
    cases d with
    | zero =>
      rw [pow_zero,one_mul]
      exact (m.norm_walk hl f).trans (le_add_of_nonneg_right (by positivity))
    | succ d =>
      obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp hl
      obtain ⟨hi',hn⟩ := List.nodup_cons.mp hn
      obtain ⟨eq,hs⟩ := List.forall_mem_cons.mp hs
      have hi'' : i ∉ l.toFinset := by simpa using hi'
      rw [List.toFinset_cons] at ht
      have hR := ih hl hn hs (m.low_R hi hi'' ht)
      have hP := ih hl hn hs (m.low_P hi hi'' ht)
      refine (m.walk_split hi hi' f).trans ?_
      rw [eq,List.length_cons]
      refine (add_le_add (mul_le_mul_of_nonneg_left hR hq) hP).trans ?_
      rw [← m.split_energy hi f,pow_succ,pow_succ,pow_succ]
      have hqη : q * ((1+η)^l.length * (η⁻¹)^d * M) ≤ (1+η)^l.length * (η⁻¹)^d * M :=
        mul_le_of_le_one_left (by positivity) hq'
      have ha := mul_inv_cancel₀ he.ne'
      linear_combination hqη - (1+η)^l.length * (η⁻¹)^d * M * ha

end SpherePC.Model
end
end SphMS
