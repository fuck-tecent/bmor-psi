import Mathlib
import Conjectures.Erdos.P52.Part005

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace Ledger.Tariff
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
variable {S R T : Type} {ι : Type*} {F : Filter ι} {q : ι → Tariff S} {p : Tariff S}

open Sum
variable {I : Type}

set_option maxHeartbeats 4000000 in
lemma finite_mids (p : Tariff S) (u v : I → S) (D : Finset I) :
    ∃ r : Tariff (S ⊕ I), r.pull inl = p ∧
      ∀ i ∈ D, r.Mid (inl (u i)) (inl (v i)) (inr i) := by
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨p.pull (Sum.elim id u),?_,by simp⟩
    rw [pull_twice,show Sum.elim id u ∘ inl = id from rfl,pull_id]
  | @insert i D hi ih =>
    obtain ⟨r,k,t⟩ := ih
    obtain ⟨w,e,h⟩ := r.extend_mid (inl (u i)) (inl (v i))
    let f : S ⊕ I → Option (S ⊕ I) := Sum.elim (some ∘ inl)
      (fun j => if j = i then none else some (inr j))
    refine ⟨w.pull f,?_,fun j hj => ?_⟩
    · rw [pull_twice,show f ∘ inl = some ∘ inl from rfl,← pull_twice,e,k]
    apply Mid.pull
    rcases Finset.mem_insert.mp hj with hji|hp
    · subst j
      rw [show f (inr i) = none by simp [f]]
      exact h
    have kji := ne_of_mem_of_not_mem hp hi
    rw [show f (inr j) = some (inr j) by simp [f,kji]]
    exact (t _ hp).image e

set_option maxHeartbeats 4000000 in
theorem many_mids [Nonempty S] (p : Tariff S) (u v : I → S) :
    ∃ r : Tariff (S ⊕ I), r.pull inl = p ∧
      ∀ i, r.Mid (inl (u i)) (inl (v i)) (inr i) := by
  choose r e t using p.finite_mids u v
  have k (D : Finset I) (x y : S) : (r D).gap (inl x) (inl y) = p.gap x y := by
    rw [← pull_gap,e]
  have h : Limited r atTop := by
    let x := Classical.arbitrary S
    apply Limited.basepoint (inl x)
    rintro (y|i)
    · exact ⟨p.gap x y,Eventually.of_forall fun D => (k D x y).le⟩
    refine ⟨p.gap x (u i) + p.gap (u i) (v i)/2,?_⟩
    filter_upwards [eventually_ge_atTop ({i} : Finset I)] with D hd
    apply ((r D).gap_triangle _ (inl (u i)) _).trans_eq
    rw [(t D i (hd (by simp))).1,k,k]
  obtain ⟨F,hne,hf,w,hw⟩ := h.select
  refine ⟨w,hw.preserves (fun A => Eventually.of_forall fun D => by rw [e]),
    fun i => hw.mid ?_⟩
  filter_upwards [(eventually_ge_atTop ({i} : Finset I)).filter_mono hf] with D hd
  exact t D i (hd (by simp))

end
end Ledger.Tariff
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
variable {S R T : Type} {ι : Type*} {F : Filter ι} {q : ι → Tariff S} {p : Tariff S}

open Sum
variable {I : Type}

variable {a b x y : S} {v w : ℝ → S} {ε t s : ℝ}

structure Track (p : Tariff S) (a b : S) (v : ℝ → S) (ε : ℝ) : Prop where
  bounded (t : ℝ) : p.gap a (v t) ≤ p.gap a b
  left (t : ℝ) : 0 ≤ t → t ≤ 1 → p.gap a (v t) ≤ t * p.gap a b
  right (t : ℝ) : 0 ≤ t → t ≤ 1 → p.gap (v t) b ≤ (1-t+ε) * p.gap a b
  along (t s : ℝ) : 0 ≤ t → t ≤ s → s ≤ 1 →
    p.gap (v t) (v s) ≤ (s-t+ε) * p.gap a b

abbrev Arc (p : Tariff S) (a b : S) (v : ℝ → S) := Track p a b v 0

namespace Track

set_option maxHeartbeats 4000000 in
lemma start (p : Tariff S) (a b : S) : Track p a b (fun _ => a) 1 where
  bounded _ := by simpa using p.gap_pos a b
  left t h _ := by simpa using mul_nonneg h (p.gap_pos a b)
  right t _ h := le_mul_of_one_le_left (p.gap_pos a b) (by linarith)
  along t s _ h _ := by simpa using mul_nonneg (by linarith : 0 ≤ s-t+1) (p.gap_pos a b)

set_option maxHeartbeats 4000000 in
lemma map {r : Tariff R} {f : S → R} (h : Track p a b v ε) (he : r.pull f = p) :
    Track r (f a) (f b) (f ∘ v) ε := by
  subst p
  exact ⟨by simpa [Tariff.pull_gap] using h.bounded,by simpa [Tariff.pull_gap] using h.left,by simpa [Tariff.pull_gap] using h.right,by simpa [Tariff.pull_gap] using h.along⟩

set_option maxHeartbeats 4000000 in
lemma pull {f : R → S} {x y : R} {w : ℝ → R}
    (h : Track p (f x) (f y) (f ∘ w) ε) : Track (p.pull f) x y w ε :=
  ⟨by simpa [Tariff.pull_gap] using h.bounded,by simpa [Tariff.pull_gap] using h.left,
    by simpa [Tariff.pull_gap] using h.right,by simpa [Tariff.pull_gap] using h.along⟩

set_option maxHeartbeats 4000000 in
lemma halve (h : Track p a b v ε)
    (l : ∀ t : ℝ, t ≤ 1/2 → p.Mid a (v (2*t)) (w t))
    (r : ∀ t : ℝ, 1/2 < t → p.Mid (v (2*t-1)) b (w t)) : Track p a b w (ε/2) := by
  have z := p.gap_pos a b
  refine ⟨fun t => ?_,fun t ht hs => ?_,fun t ht hs => ?_,fun t s ht hts hs => ?_⟩
  · rcases le_or_gt t (1/2) with k|k
    · linarith only [(l t k).1,h.bounded (2*t),z]
    linarith only [(p.same_mid a).joint (r t k),h.bounded (2*t-1)]
  · rcases le_or_gt t (1/2) with k|k
    · linarith only [(l t k).1,h.left (2*t) (by linarith) (by linarith)]
    linarith only [(p.same_mid a).joint (r t k),h.left (2*t-1) (by linarith) (by linarith)]
  · rcases le_or_gt t (1/2) with k|k
    · linarith only [(l t k).joint (p.same_mid b),h.right (2*t) (by linarith) (by linarith)]
    linarith only [(r t k).2,h.right (2*t-1) (by linarith) (by linarith)]
  rcases le_or_gt s (1/2) with k|k
  · linarith only [(l t (hts.trans k)).joint (l s k),p.gap_self a,
      h.along (2*t) (2*s) (by linarith) (by linarith) (by linarith)]
  rcases le_or_gt t (1/2) with j|j
  · linarith only [(l t j).joint (r s k),h.right (2*t) (by linarith) (by linarith),
      h.left (2*s-1) (by linarith) (by linarith)]
  linarith only [(r t j).joint (r s k),p.gap_self b,
      h.along (2*t-1) (2*s-1) (by linarith) (by linarith) (by linarith)]

end Track

end
end Ledger
end

section
namespace Ledger.Tariff
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
variable {S R T : Type} {ι : Type*} {F : Filter ι} {q : ι → Tariff S} {p : Tariff S}

open Sum
variable {I : Type}

abbrev mark (S : Type) (i : I) (t : ℝ) : S ⊕ (I × ℝ) := inr (i,t)

set_option maxHeartbeats 4000000 in
lemma grids [Nonempty S] (p : Tariff S) (u v : I → S) (n : ℕ) :
    ∃ r : Tariff (S ⊕ (I × ℝ)), r.pull inl = p ∧
      ∀ i, Track r (inl (u i)) (inl (v i)) (mark S i) ((1/2)^n) := by
  induction n with
  | zero =>
    let f : S ⊕ I × ℝ → S := Sum.elim id (u ∘ Prod.fst)
    refine ⟨p.pull f,?_,fun i => ?_⟩
    · rw [pull_twice,show f ∘ inl = id from rfl,pull_id]
    rw [pow_zero]
    exact Track.pull (Track.start p (u i) (v i))
  | succ n ih =>
    obtain ⟨r,hr,h⟩ := ih
    let L (w : I × ℝ) := if w.2 ≤ 1/2 then inl (u w.1) else mark S w.1 (2*w.2-1)
    let R (w : I × ℝ) := if w.2 ≤ 1/2 then mark S w.1 (2*w.2) else inl (v w.1)
    obtain ⟨t,ht,k⟩ := r.many_mids L R
    let j : S ⊕ I × ℝ → (S ⊕ I × ℝ) ⊕ I × ℝ := Sum.elim (inl ∘ inl) inr
    refine ⟨t.pull j,?_,fun i => ?_⟩
    · rw [pull_twice,show j ∘ inl = inl ∘ inl from rfl,← pull_twice,ht,hr]
    rw [pow_succ,← div_eq_mul_one_div]
    apply Track.pull
    change Track t (inl (inl (u i))) (inl (inl (v i))) (fun z => inr (i,z)) _
    refine ((h i).map ht).halve (fun z hz => ?_) (fun z hz => ?_)
    · simpa only [L,R,hz,ite_true,Function.comp_apply] using k (i,z)
    simpa only [L,R,not_le.mpr hz,ite_false,Function.comp_apply] using k (i,z)

end
end Ledger.Tariff
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
variable {S R T : Type} {ι : Type*} {F : Filter ι} {q : ι → Tariff S} {p : Tariff S}

open Sum
variable {I : Type}

variable {a b x y : S} {v w : ℝ → S} {ε t s : ℝ}

set_option maxHeartbeats 4000000 in
lemma Approaches.arc [F.NeBot] {d : ι → ℝ} (l : Approaches q F p) (hd : Tendsto d F (𝓝 0))
    (h : ∀ i, Track (q i) a b v (d i)) : Arc p a b v := by
  refine ⟨fun t => ?_,fun t ht hs => ?_,fun t ht hs => ?_,fun t s ht hts hs => ?_⟩
  · exact le_of_tendsto_of_tendsto (l.gap _ _) (l.gap _ _)
      (Eventually.of_forall fun i => (h i).bounded t)
  · exact le_of_tendsto_of_tendsto (l.gap _ _) (tendsto_const_nhds.mul (l.gap _ _))
      (Eventually.of_forall fun i => (h i).left t ht hs)
  · exact le_of_tendsto_of_tendsto (l.gap _ _) ((tendsto_const_nhds.add hd).mul (l.gap _ _))
      (Eventually.of_forall fun i => (h i).right t ht hs)
  exact le_of_tendsto_of_tendsto (l.gap _ _) ((tendsto_const_nhds.add hd).mul (l.gap _ _))
    (Eventually.of_forall fun i => (h i).along t s ht hts hs)

namespace Tariff

set_option maxHeartbeats 4000000 in
theorem segments [Nonempty S] (p : Tariff S) (u v : I → S) :
    ∃ r : Tariff (S ⊕ (I × ℝ)), r.pull inl = p ∧
      ∀ i, Arc r (inl (u i)) (inl (v i)) (mark S i) := by
  choose r e h using p.grids u v
  have k (n : ℕ) (x y : S) : (r n).gap (inl x) (inl y) = p.gap x y := by
    rw [← pull_gap,e]
  have t : Limited r atTop := by
    let x := Classical.arbitrary S
    apply Limited.basepoint (inl x)
    rintro (y|⟨i,z⟩)
    · exact ⟨p.gap x y,Eventually.of_forall fun n => (k n x y).le⟩
    refine ⟨p.gap x (u i)+p.gap (u i) (v i),Eventually.of_forall fun n => ?_⟩
    exact ((r n).gap_triangle _ (inl (u i)) _).trans (add_le_add
      (k n _ _).le (((h n i).bounded z).trans_eq (k n _ _)))
  obtain ⟨G,hG,he,P,g⟩ := t.select
  have l := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  exact ⟨P,g.preserves fun A => Eventually.of_forall fun n => by rw [e],
    fun i => g.arc (l.mono_left he) fun n => h n i⟩

end Tariff

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
variable {S R T : Type} {ι : Type*} {F : Filter ι} {q : ι → Tariff S} {p : Tariff S}

open Sum
variable {I : Type}

variable {a b x y : S} {v w : ℝ → S} {ε t s : ℝ}

set_option maxHeartbeats 4000000 in
lemma Tariff.gap_eq (h : p.gap a x = 0) (k : p.gap b y = 0) :
    p.gap a b = p.gap x y := by
  linarith only [h,k,p.gap_swap x a,p.gap_swap y b,p.gap_triangle a x b,
    p.gap_triangle x y b,p.gap_triangle x a y,p.gap_triangle a b y]

set_option maxHeartbeats 4000000 in
lemma Tariff.gap_diff (p : Tariff S) (a b x y : S) :
    |p.gap a b - p.gap x y| ≤ p.gap a x + p.gap b y := by
  rw [abs_le]
  constructor <;> linarith only [p.gap_swap x a,p.gap_swap y b,p.gap_triangle a x b,
    p.gap_triangle x y b,p.gap_triangle x a y,p.gap_triangle a b y]

namespace Track
variable (h : Arc p a b v)
include h
set_option maxHeartbeats 4000000 in
lemma from_start (hl : 0 ≤ t) (hr : t ≤ 1) :
    p.gap a (v t) = t*p.gap a b := by
  linarith only [h.left _ hl hr,h.right _ hl hr,p.gap_triangle a (v t) b]
set_option maxHeartbeats 4000000 in
lemma to_end (hl : 0 ≤ t) (hr : t ≤ 1) :
    p.gap (v t) b = (1-t)*p.gap a b := by
  linarith only [h.left _ hl hr,h.right _ hl hr,p.gap_triangle a (v t) b]
set_option maxHeartbeats 4000000 in
lemma length (hl : 0 ≤ t) (hm : t ≤ s) (hr : s ≤ 1) :
    p.gap (v t) (v s) = (s-t)*p.gap a b := by
  linarith only [h.along _ _ hl hm hr,h.from_start hl (hm.trans hr),
    h.from_start (hl.trans hm) hr,p.gap_triangle a (v t) (v s)]
set_option maxHeartbeats 4000000 in
lemma distance (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    p.gap (v t) (v s) = |t-s| * p.gap a b := by
  rcases le_total t s with e|e
  · rw [h.length ht e hs',abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr e)]
  rw [p.gap_swap,h.length hs e ht',abs_of_nonneg (sub_nonneg.mpr e)]
set_option maxHeartbeats 4000000 in
lemma middle (hl : 0 ≤ t) (hm : t ≤ s) (hr : s ≤ 1) :
    p.Mid (v t) (v s) (v ((t+s)/2)) := by
  rw [Tariff.Mid,h.length hl hm hr,h.length hl (by linarith) (by linarith),
    h.length (by linarith) (by linarith) hr]
  constructor <;> ring
set_option maxHeartbeats 4000000 in
lemma at_zero : p.gap a (v 0) = 0 := by rw [h.from_start le_rfl zero_le_one,zero_mul]
set_option maxHeartbeats 4000000 in
lemma at_one : p.gap b (v 1) = 0 := by rw [p.gap_swap,h.to_end zero_le_one le_rfl];ring

end Track

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {G : ℝ → ℝ} {x y c t : ℝ}

set_option maxHeartbeats 4000000 in
lemma dyadic_tail (h : ∀ n : ℕ, x ≤ y + c*((1/2)^n)) : x ≤ y := by
  have e := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have k := tendsto_const_nhds (x:=y) |>.add (e.const_mul c)
  simpa using ge_of_tendsto k (Eventually.of_forall h)

set_option maxHeartbeats 4000000 in
lemma convex_interval (hx : 0 ≤ x) (hy : 0 ≤ y) (l : G 0 ≤ x) (r : G 1 ≤ y)
    (u : ∀ t, 0 ≤ t → t ≤ 1 → G t ≤ c)
    (m : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → G ((a+b)/2) ≤ (G a+G b)/2)
    (h : 0 ≤ t) (k : t ≤ 1) : G t ≤ (1-t)*x+t*y := by
  apply dyadic_tail (c:=c)
  intro n
  induction n generalizing t with
  | zero =>
    rw [pow_zero,mul_one]
    exact (u _ h k).trans (le_add_of_nonneg_left (add_nonneg (mul_nonneg (sub_nonneg.mpr k) hx) (mul_nonneg h hy)))
  | succ n ih =>
    rw [pow_succ]
    rcases le_or_gt t (1/2) with g|g
    · have a := m 0 (2*t) le_rfl (by linarith) (by linarith)
      rw [show (0+2*t)/2 = t by ring] at a
      linarith only [l,a,ih (t:=2*t) (by linarith) (by linarith)]
    have a := m (2*t-1) 1 (by linarith) (by linarith) le_rfl
    rw [show (2*t-1+1)/2 = t by ring] at a
    linarith only [r,a,ih (t:=2*t-1) (by linarith) (by linarith)]

set_option maxHeartbeats 4000000 in
lemma bounded_ray (h : ∀ t, 0 ≤ t → G t ≤ c)
    (m : ∀ t, 0 ≤ t → G t ≤ (G 0 + G (2*t))/2) (ht : 0 ≤ t) : G t ≤ G 0 := by
  apply dyadic_tail (c:=c-G 0)
  intro n
  induction n generalizing t with
  | zero => simpa using h t ht
  | succ n ih =>
    rw [pow_succ]
    linarith only [m _ ht,ih (t:=2*t) (by positivity)]

set_option maxHeartbeats 4000000 in
lemma bounded_line (h : ∀ t, G t ≤ c)
    (m : ∀ x y, G ((x+y)/2) ≤ (G x+G y)/2) (a b : ℝ) : G a = G b := by
  have q (a b : ℝ) : G a ≤ G b := by
    have u := bounded_ray (G:=fun t => G (b+t*(a-b))) (fun _ _ => h _) (by
      intro t _
      simp only [zero_mul,add_zero]
      have k := m b (b+2*t*(a-b))
      rwa [show (b+(b+2*t*(a-b)))/2 = b+t*(a-b) by ring] at k) (t:=1) zero_le_one
    simpa using u
  exact le_antisymm (q a b) (q b a)

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
variable {S R T : Type} {ι : Type*} {F : Filter ι} {q : ι → Tariff S} {p : Tariff S}

open Sum
variable {I : Type}

variable {a b x y : S} {v w : ℝ → S} {ε t s : ℝ}

namespace Track
variable (h : Arc p a b v)
include h

set_option maxHeartbeats 4000000 in
lemma joint (k : Arc p x y w) (hl : 0 ≤ t) (hr : t ≤ 1) :
    p.gap (v t) (w t) ≤ (1-t)*p.gap a x + t*p.gap b y := by
  refine convex_interval (G:=fun s => p.gap (v s) (w s)) (c:=p.gap a b+p.gap a x+p.gap x y)
    (p.gap_pos ..) (p.gap_pos ..) (Tariff.gap_eq h.at_zero k.at_zero).ge
    (Tariff.gap_eq h.at_one k.at_one).ge (fun s _ _ => ?_)
    (fun s t hs e ht => (h.middle hs e ht).joint (k.middle hs e ht)) hl hr
  linarith only [p.gap_swap (v s) a,h.bounded s,k.bounded s,
    p.gap_triangle (v s) a (w s),p.gap_triangle a x (w s)]

set_option maxHeartbeats 4000000 in
lemma from_point (z : S) (t : ℝ) : p.gap (v t) z ≤ p.gap a b + p.gap a z := by
  exact (p.gap_triangle _ a z).trans (add_le_add_left
    ((p.gap_swap ..).trans_le (h.bounded _)) _)

set_option maxHeartbeats 4000000 in
lemma chord (z : S) {l r : ℝ} (hl : 0 ≤ l) (hle : l ≤ r) (hr : r ≤ 1)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    p.gap (v ((1-t)*l+t*r)) z ≤ (1-t)*p.gap (v l) z + t*p.gap (v r) z := by
  let f (t : ℝ) := (1-t)*l+t*r
  refine convex_interval (G:=fun t => p.gap (v (f t)) z) (c:=p.gap a b+p.gap a z)
    (p.gap_pos ..) (p.gap_pos ..) (by simp [f]) (by simp [f]) (fun _ _ _ => h.from_point z _)
    (fun s u hs e h' => ?_) ht hu
  have m (i j : ℝ) (hij : i ≤ j) : f i ≤ f j := by
    unfold f
    linarith only [mul_nonneg (sub_nonneg.mpr hij) (sub_nonneg.mpr hle)]
  have a : 0 ≤ f s := hl.trans (by simpa [f] using m 0 s hs)
  have b : f u ≤ 1 := le_trans (by simpa [f] using m u 1 h') hr
  rw [show f ((s+u)/2) = (f s + f u)/2 by unfold f;ring]
  exact (h.middle a (m s u e) b).joint (p.same_mid z)

end Track

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
variable {S R T : Type} {ι : Type*} {F : Filter ι} {q : ι → Tariff S} {p : Tariff S}

open Sum
variable {I : Type}

variable {a b x y : S} {v w : ℝ → S} {ε t s : ℝ}

variable {z : S} {k L : ℝ}

def BadFour (p : Tariff S) (a x b y : S) :=
  max (p.gap a x + p.gap b y) (p.gap a y + p.gap b x) < p.gap a b + p.gap x y

def NonTree := ∃ (S : Type) (p : Tariff S) (a x b y : S), BadFour p a x b y

set_option maxHeartbeats 4000000 in
lemma BadFour.positive (h : BadFour p a x b y) : 0 < p.gap a b := by
  have h₁ := lt_of_le_of_lt (le_max_left _ _) h
  linarith only [h₁,p.gap_swap a x,p.gap_triangle x a y,p.gap_triangle a b y]

set_option maxHeartbeats 4000000 in
lemma BadFour.map {q : Tariff R} {f : S → R} (h : BadFour p a x b y) (e : q.pull f = p) :
    BadFour q (f a) (f x) (f b) (f y) := by
  subst p
  simpa only [BadFour,Tariff.pull_gap] using h

def Interior (p : Tariff S) (a b z : S) (v : ℝ → S) (t : ℝ) :=
  0 < t ∧ t < 1 ∧ p.gap a z < t*p.gap a b + p.gap (v t) z ∧
    p.gap b z < (1-t)*p.gap a b + p.gap (v t) z

set_option maxHeartbeats 4000000 in
lemma Track.arm (h : Arc p a b v) (l : 0 < p.gap a b) (z : S)
    (g : ¬ ∃ t, Interior p a b z v t) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p.gap a z = t*p.gap a b+p.gap (v t) z ∧
      p.gap b z = (1-t)*p.gap a b+p.gap (v t) z := by
  let t := ((p.gap a z-p.gap b z+p.gap a b)/2)/p.gap a b
  have e : t*p.gap a b = (p.gap a z-p.gap b z+p.gap a b)/2 := div_mul_cancel₀ _ l.ne'
  have hl : 0 ≤ t := nonneg_of_mul_nonneg_left
    (by linarith only [e,p.gap_triangle b a z,p.gap_swap a b]) l
  have hu : t ≤ 1 := le_of_mul_le_mul_right (by linarith only [e,p.gap_triangle a b z]) l
  have m := p.gap_triangle a (v t) z
  rw [h.from_start hl hu] at m
  refine ⟨t,hl,hu,?_⟩
  rcases m.eq_or_lt with hm|hm
  · exact ⟨hm,by linarith only [hm,e]⟩
  have k : p.gap b z < (1-t)*p.gap a b+p.gap (v t) z := by linarith only [e,hm]
  refine (g ⟨t,hl.lt_of_ne ?_,hu.lt_of_ne ?_,hm,k⟩).elim
  · intro ht
    rw [← ht,zero_mul,zero_add] at hm
    exact hm.ne (Tariff.gap_eq h.at_zero (p.gap_self z))
  intro ht
  rw [ht,sub_self,zero_mul,zero_add] at k
  exact k.ne (Tariff.gap_eq h.at_one (p.gap_self z))

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
variable {S R T : Type} {ι : Type*} {F : Filter ι} {q : ι → Tariff S} {p : Tariff S}

open Sum
variable {I : Type}

variable {a b x y : S} {v w : ℝ → S} {ε t s : ℝ}

variable {z : S} {k L : ℝ}

def GoodSlope (p : Tariff S) (a b z : S) (v : ℝ → S) (k t : ℝ) :=
  0 < t ∧ t < 1 ∧ p.gap a z < t*k+p.gap (v t) z ∧ p.gap b z < (1-t)*k+p.gap (v t) z

set_option maxHeartbeats 4000000 in
lemma Interior.slope (h : Interior p a b z v t) (d : 0 < p.gap a b) :
    ∃ k, 0 ≤ k ∧ k < p.gap a b ∧ GoodSlope p a b z v k t := by
  let A := (p.gap a z - p.gap (v t) z) / t
  let B := (p.gap b z - p.gap (v t) z) / (1-t)
  have ht := h.1
  have hk := sub_pos.mpr h.2.1
  have l : A < p.gap a b := (div_lt_iff₀ ht).mpr (by linarith only [h.2.2.1])
  have r : B < p.gap a b := (div_lt_iff₀ hk).mpr (by linarith only [h.2.2.2])
  obtain ⟨k,x,y⟩ := exists_between (max_lt d (max_lt l r))
  obtain ⟨w,t'⟩ := max_lt_iff.mp x
  obtain ⟨u,v'⟩ := max_lt_iff.mp t'
  exact ⟨k,w.le,y,ht,h.2.1,by linarith only [(div_lt_iff₀ ht).mp u],
    by linarith only [(div_lt_iff₀ hk).mp v']⟩

set_option maxHeartbeats 4000000 in
lemma GoodSlope.in_order (l : Arc p a b v) (u : GoodSlope p a b z v k t)
    (w : GoodSlope p a b z v k s) (e : t ≤ s) :
    |p.gap (v t) z - p.gap (v s) z| ≤ k * |t-s| := by
  obtain ⟨ht,ht',_,hb⟩ := u
  obtain ⟨hs,hs',ha,_⟩ := w
  have g := l.chord z (l:=0) le_rfl hs.le hs'.le
    (show 0 ≤ t/s by positivity) ((div_le_one hs).mpr e)
  rw [mul_zero,zero_add,div_mul_cancel₀ _ hs.ne',
    ← Tariff.gap_eq l.at_zero (p.gap_self z)] at g
  have a₁ : p.gap (v t) z - p.gap (v s) z ≤ k*(s-t) := by
    apply le_of_mul_le_mul_right _ hs
    have i := g
    field_simp at i
    linarith only [i,mul_le_mul_of_nonneg_right ha.le (sub_nonneg.mpr e)]
  have hs1 := sub_pos.mpr ht'
  have k' := l.chord z ht.le ht'.le le_rfl
    (show 0 ≤ (s-t)/(1-t) from div_nonneg (sub_nonneg.mpr e) hs1.le)
    ((div_le_one hs1).mpr (by linarith))
  have w' : (1-(s-t)/(1-t))*t+(s-t)/(1-t)*1 = s := by field_simp;ring
  rw [w',← Tariff.gap_eq l.at_one (p.gap_self z)] at k'
  have a₂ : p.gap (v s) z - p.gap (v t) z ≤ k*(s-t) := by
    apply le_of_mul_le_mul_right _ hs1
    have i := k'
    field_simp at i
    linarith only [i,mul_le_mul_of_nonneg_right hb.le (sub_nonneg.mpr e)]
  rw [abs_sub_comm t,abs_of_nonneg (sub_nonneg.mpr e),abs_le]
  exact ⟨by linarith only [a₂],a₁⟩

set_option maxHeartbeats 4000000 in
lemma GoodSlope.diff (l : Arc p a b v) (u : GoodSlope p a b z v k t)
    (w : GoodSlope p a b z v k s) :
    |p.gap (v t) z - p.gap (v s) z| ≤ k * |t-s| := by
  rcases le_total t s with e|e
  · exact u.in_order l w e
  rw [abs_sub_comm,abs_sub_comm t]
  exact w.in_order l u e

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
variable {S R T : Type} {ι : Type*} {F : Filter ι} {q : ι → Tariff S} {p : Tariff S}

open Sum
variable {I : Type}

variable {a b x y : S} {v w : ℝ → S} {ε t s : ℝ}

variable {z : S} {k L : ℝ}

set_option maxHeartbeats 4000000 in
lemma BadFour.bent (h : BadFour p a x b y) (line : Arc p a b v) :
    ∃ z t, Interior p a b z v t := by
  by_contra he
  obtain ⟨t,ht,ht',h₁,h₂⟩ := line.arm h.positive x (fun e => he ⟨x,e⟩)
  obtain ⟨s,hs,hs',h₃,h₄⟩ := line.arm h.positive y (fun e => he ⟨y,e⟩)
  have e := line.distance ht ht' hs hs'
  have g : p.gap x y ≤ p.gap (v t) x + p.gap (v t) (v s) + p.gap (v s) y := by
    linarith only [p.gap_triangle x (v t) y,p.gap_triangle (v t) (v s) y,
      p.gap_swap x (v t)]
  rcases le_total t s with w|w
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr w)] at e
    linarith only [e,g,h₂,h₃,lt_of_le_of_lt (le_max_right _ _) h]
  rw [abs_of_nonneg (sub_nonneg.mpr w)] at e
  linarith only [e,g,h₁,h₄,lt_of_le_of_lt (le_max_left _ _) h]

structure Bend where
  S : Type
  p : Tariff S
  a : S
  b : S
  z : S
  v : ℝ → S
  t : ℝ
  line : Arc p a b v
  long : 0 < p.gap a b
  inside : Interior p a b z v t

set_option maxHeartbeats 4000000 in
lemma NonTree.bend (h : NonTree) : Nonempty Bend := by
  obtain ⟨S,p,a,x,b,y,k⟩ := h
  let : Nonempty S := ⟨a⟩
  obtain ⟨q,e,w⟩ := p.segments (fun _ : Unit => a) (fun _ => b)
  have t := k.map e
  obtain ⟨z,r,g⟩ := t.bent (w ())
  exact ⟨⟨_,q,_,_,z,_,r,w (),t.positive,g⟩⟩

set_option maxHeartbeats 4000000 in
lemma Interior.map {f : S → R} {r : Tariff R} (h : Interior p a b z v t)
    (e : r.pull f = p) : Interior r (f a) (f b) (f z) (f ∘ v) t := by
  subst p
  simpa only [Interior,Tariff.pull_gap,Function.comp_apply] using h

set_option maxHeartbeats 4000000 in
lemma Interior.height (h : Interior p a b z v t) (l : Arc p a b v) : 0 < p.gap (v t) z := by
  have w := l.from_start h.1.le h.2.1.le
  by_contra! he
  have k := le_antisymm he (p.gap_pos _ _)
  have e := Tariff.gap_eq (p.gap_self a) k
  linarith only [k,w,e,h.2.2.1]

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
variable {S R T : Type} {ι : Type*} {F : Filter ι} {q : ι → Tariff S} {p : Tariff S}

open Sum
variable {I : Type}

variable {a b x y : S} {v w : ℝ → S} {ε t s : ℝ}

variable {z : S} {k L : ℝ}

set_option maxHeartbeats 4000000 in
lemma interior_eventually {u : ι → ℝ} (hu : Tendsto u F (𝓝 t))
    (ht : 0 < t) (hj : t < 1) : ∀ᶠ i in F, 0 < u i ∧ u i < 1 :=
  (hu.eventually (lt_mem_nhds ht)).and (hu.eventually (gt_mem_nhds hj))

set_option maxHeartbeats 4000000 in
lemma Track.continuous_distance {u : ι → ℝ} (l : Arc p a b v) (z : S)
    (hu : Tendsto u F (𝓝 t)) (ht : 0 < t) (hj : t < 1) :
    Tendsto (fun i => p.gap (v (u i)) z) F (𝓝 (p.gap (v t) z)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have g := ((hu.sub_const t).abs).mul_const (p.gap a b)
  simp only [sub_self,abs_zero,zero_mul] at g
  refine squeeze_zero' (Eventually.of_forall fun i => dist_nonneg) ?_ g
  filter_upwards [interior_eventually hu ht hj] with i hi
  rw [Real.dist_eq,← l.distance hi.1.le hi.2.le ht.le hj.le]
  simpa using p.gap_diff (v (u i)) z (v t) z

set_option maxHeartbeats 4000000 in
lemma GoodSlope.persist {u : ι → ℝ} (h : GoodSlope p a b z v k t)
    (l : Arc p a b v) (hu : Tendsto u F (𝓝 t)) :
    ∀ᶠ i in F, GoodSlope p a b z v k (u i) := by
  obtain ⟨ha,hb,hx,hy⟩ := h
  have g := l.continuous_distance z hu ha hb
  have k₁ := ((hu.mul_const k).add g).eventually (lt_mem_nhds hx)
  have k₂ := (((hu.const_sub 1).mul_const k).add g).eventually (lt_mem_nhds hy)
  filter_upwards [interior_eventually hu ha hb,k₁,k₂] with i hi l r
  exact ⟨hi.1,hi.2,l,r⟩

structure Fan extends Bend where
  k : ℝ
  nn : 0 ≤ k
  short : k < p.gap a b
  stable : GoodSlope p a b z v k t
  ray : ℝ → ℝ → S
  vertical (s : ℝ) : Arc p (v s) z (ray s)

set_option maxHeartbeats 4000000 in
lemma Bend.fill (d : Bend) : Nonempty Fan := by
  let : Nonempty d.S := ⟨d.a⟩
  obtain ⟨q,e,h⟩ := d.p.segments d.v (fun _ => d.z)
  have a := d.inside.map e
  have b : 0 < q.gap (inl d.a) (inl d.b) := by rw [← Tariff.pull_gap,e];exact d.long
  obtain ⟨k,u,r,t⟩ := a.slope b
  exact ⟨⟨⟨_,q,_,_,_,_,_,d.line.map e,b,a⟩,k,u,r,t,Tariff.mark _,h⟩⟩

end
end Ledger
end

section
namespace Ledger.Fan
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable (d : Fan)

def horizontal : ℝ := d.p.gap d.a d.b
def height (x : ℝ) := d.p.gap (d.v x) d.z
def speed : ℝ := d.height d.t
set_option maxHeartbeats 4000000 in
lemma hpos : 0 < d.horizontal := d.long
set_option maxHeartbeats 4000000 in
lemma vpos : 0 < d.speed := d.inside.height d.line

def unit (n : ℕ) : ℝ := (1/2)^n
set_option maxHeartbeats 4000000 in
lemma unit_pos (n : ℕ) : 0 < unit n := by unfold unit;positivity
set_option maxHeartbeats 4000000 in
lemma vanishes : Tendsto unit atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

def foot (n : ℕ) (x : ℝ) := d.t + unit n*x
def place (n : ℕ) (w : ℝ × ℝ) := d.ray (d.foot n w.1) (unit n*max w.2 0)
def zoom (n : ℕ) := (d.p.pull (d.place n)).scale (unit n)⁻¹ (inv_pos.mpr (unit_pos n)).le

set_option maxHeartbeats 4000000 in
lemma zoom_eq (n : ℕ) {x t y s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (d.zoom n).gap (x,t) (y,s) = (unit n)⁻¹ *
      d.p.gap (d.ray (d.foot n x) (unit n*t)) (d.ray (d.foot n y) (unit n*s)) := by
  simp only [zoom,Tariff.scale_gap,Tariff.pull_gap,place,max_eq_left ht,max_eq_left hs]

set_option maxHeartbeats 4000000 in
lemma small (t : ℝ) : ∀ᶠ n in atTop, unit n*t ≤ 1 := by
  have u : Tendsto (fun n => unit n*t) atTop (𝓝 0) := by simpa using vanishes.mul_const t
  exact u.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1))

set_option maxHeartbeats 4000000 in
lemma foot_limit (x : ℝ) : Tendsto (fun n => d.foot n x) atTop (𝓝 d.t) := by
  simpa only [zero_mul,add_zero,foot] using (vanishes.mul_const x).const_add d.t

set_option maxHeartbeats 4000000 in
lemma nearby (x : ℝ) : ∀ᶠ n in atTop,
    GoodSlope d.p d.a d.b d.z d.v d.k (d.foot n x) :=
  d.stable.persist d.line (d.foot_limit x)

set_option maxHeartbeats 4000000 in
lemma speed_limit (x : ℝ) : Tendsto (fun n => d.height (d.foot n x)) atTop (𝓝 d.speed) :=
  d.line.continuous_distance _ (d.foot_limit x) d.inside.1 d.inside.2.1

set_option maxHeartbeats 4000000 in
lemma foot_difference (x y : ℝ) (n : ℕ) :
    |d.foot n x-d.foot n y| = unit n * |x-y| := by
  rw [foot,foot,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos (unit_pos n)]

end
end Ledger.Fan
end

section
namespace Ledger.Fan
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable (d : Fan)

set_option maxHeartbeats 4000000 in
lemma rise (x t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ∀ᶠ n in atTop, (d.zoom n).gap (x,t) (x,s) = |t-s| * d.height (d.foot n x) := by
  filter_upwards [small t,small s] with n h g
  have u := unit_pos n
  rw [d.zoom_eq _ ht hs, (d.vertical _).distance (mul_nonneg u.le ht) h
    (mul_nonneg u.le hs) g, ← mul_sub, abs_mul,abs_of_pos u,height,← mul_assoc,inv_mul_cancel_left₀ u.ne']

set_option maxHeartbeats 4000000 in
lemma base (x y : ℝ) :
    ∀ᶠ n in atTop, d.p.gap (d.v (d.foot n x)) (d.v (d.foot n y)) =
      unit n * (|x-y| * d.horizontal) := by
  filter_upwards [d.nearby x,d.nearby y] with n h g
  rw [d.line.distance h.1.le h.2.1.le g.1.le g.2.1.le,d.foot_difference,mul_assoc,horizontal]

set_option maxHeartbeats 4000000 in
lemma ground (x y : ℝ) :
    ∀ᶠ n in atTop, (d.zoom n).gap (x,0) (y,0) = |x-y| * d.horizontal := by
  filter_upwards [d.base x y] with n h
  rw [d.zoom_eq _ le_rfl le_rfl,mul_zero,← Tariff.gap_eq (d.vertical _).at_zero
    (d.vertical _).at_zero,h,inv_mul_cancel_left₀ (unit_pos _).ne']

set_option maxHeartbeats 4000000 in
lemma across (x y t : ℝ) (ht : 0 ≤ t) :
    ∀ᶠ n in atTop, (d.zoom n).gap (x,t) (y,t) ≤ |x-y| * d.horizontal := by
  filter_upwards [d.base x y,small t] with n h g
  have u := unit_pos n
  have v := mul_nonneg u.le ht
  have a := (d.vertical (d.foot n x)).joint (d.vertical (d.foot n y)) v g
  simp only [Tariff.gap_self, mul_zero, add_zero] at a
  rw [d.zoom_eq _ ht ht,inv_mul_le_iff₀ u,← h]
  exact a.trans (mul_le_of_le_one_left (d.p.gap_pos _ _) (sub_le_self _ v))

end
end Ledger.Fan
end

section
namespace Ledger.Fan
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable (d : Fan)

set_option maxHeartbeats 4000000 in
lemma transverse (x y t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ∀ᶠ n in atTop, |t*d.height (d.foot n x)-s*d.height (d.foot n y)| ≤
      (d.zoom n).gap (x,t) (y,s) + d.k*|x-y| := by
  filter_upwards [d.nearby x,d.nearby y,small t,small s] with n hx hy hx' hy'
  have u := unit_pos n
  have m := GoodSlope.diff d.line hx hy
  rw [d.foot_difference] at m
  have b := d.p.gap_diff (d.ray (d.foot n x) (unit n*t)) d.z
    (d.ray (d.foot n y) (unit n*s)) d.z
  rw [(d.vertical _).to_end (mul_nonneg u.le ht) hx',
      (d.vertical _).to_end (mul_nonneg u.le hs) hy',d.p.gap_self,add_zero] at b
  rw [d.zoom_eq _ ht hs,height,height,← mul_le_mul_iff_right₀ u,mul_add,
    mul_inv_cancel_left₀ u.ne',← abs_of_pos u,← abs_mul,abs_of_pos u]
  obtain ⟨l,r⟩ := abs_le.mp b
  obtain ⟨j,k⟩ := abs_le.mp m
  apply abs_le.mpr
  constructor <;> linarith only [l,r,j,k]

set_option maxHeartbeats 4000000 in
lemma clamp (n : ℕ) (x t : ℝ) :
    (d.zoom n).gap (0,0) (x,t) = (d.zoom n).gap (0,0) (x,max t 0) := by
  simp [zoom,Tariff.scale_gap,Tariff.pull_gap,place]

set_option maxHeartbeats 4000000 in
lemma limited : Limited d.zoom atTop := by
  apply Limited.basepoint (0,0)
  rintro ⟨x,t⟩
  let u := max t 0
  refine ⟨|0-x| * d.horizontal + |0-u| * (d.horizontal + d.p.gap d.a d.z),?_⟩
  filter_upwards [d.ground 0 x,d.rise x 0 u le_rfl (le_max_right _ _)] with n h e
  rw [d.clamp]
  apply ((d.zoom n).gap_triangle _ (x,0) _).trans
  rw [h,e]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (d.line.from_point _ _) (abs_nonneg _))

end
end Ledger.Fan
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
abbrev XY := ℝ × ℝ

structure HalfPlane (p : Tariff XY) (L V k : ℝ) : Prop where
  vertical (x t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    p.gap (x,t) (x,s) = |t-s| *V
  horizontal (x y t : ℝ) (ht : 0 ≤ t) :
    p.gap (x,t) (y,t) ≤ |x-y| *L
  base (x y : ℝ) :
    p.gap (x,0) (y,0) = |x-y| *L
  cross (x y t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    |t-s| *V ≤ p.gap (x,t) (y,s) + k*|x-y|

set_option maxHeartbeats 4000000 in
theorem Fan.limit (d : Fan) :
    ∃ p, HalfPlane p d.horizontal d.speed d.k := by
  obtain ⟨G,_,g,p,h⟩ := d.limited.select
  have m (x : ℝ) := (d.speed_limit x).mono_left g
  refine ⟨p,?_⟩
  constructor
  · intro x t s ht hs
    exact tendsto_nhds_unique_of_eventuallyEq (h.gap _ _) ((m x).const_mul _) ((d.rise _ _ _ ht hs).filter_mono g)
  · intro x y t ht
    exact le_of_tendsto (h.gap _ _) ((d.across _ _ _ ht).filter_mono g)
  · intro x y
    exact tendsto_nhds_unique_of_eventuallyEq (h.gap _ _) tendsto_const_nhds ((d.ground x y).filter_mono g)
  · intro x y t s ht hs
    have a := le_of_tendsto_of_tendsto
      (((m x).const_mul t).sub ((m y).const_mul s)).abs
      ((h.gap (x,t) (y,s)).add_const (d.k*|x-y|))
      ((d.transverse _ _ _ _ ht hs).filter_mono g)
    rwa [← sub_mul,abs_mul,abs_of_pos d.vpos] at a

end
end Ledger
end

section
namespace Ledger.HalfPlane
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {L V k : ℝ} {p : Tariff XY} {x y t s : ℝ}

variable (h : HalfPlane p L V k)
include h

set_option maxHeartbeats 4000000 in
lemma manhattan (x y t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    p.gap (x,t) (y,s) ≤ |x-y| *L + |t-s| *V := by
  apply (p.gap_triangle _ (y,t) _).trans
  exact add_le_add (h.horizontal x y t ht) (h.vertical y t s ht hs).le

def deficit (p : Tariff XY) (L t x : ℝ) := x*L - p.gap (0,t) (x,t)

omit h in
set_option maxHeartbeats 4000000 in
lemma price (x y : ℝ) :
    (y-x)*L - p.gap (x,t) (y,t) ≤ deficit p L t y - deficit p L t x := by
  unfold deficit
  linarith only [p.gap_triangle (0,t) (x,t) (y,t)]

set_option maxHeartbeats 4000000 in
lemma increasing (ht : 0 ≤ t) : Monotone (deficit p L t) := by
  intro x y xy
  have a := h.horizontal x y t ht
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr xy)] at a
  exact sub_nonneg.mp ((sub_nonneg.mpr a).trans (price (L := L) (p := p) (t := t) x y))

set_option maxHeartbeats 4000000 in
lemma bounded (hL : 0 ≤ L) (ht : 0 ≤ t) :
    BddAbove (Set.range (deficit p L t)) := by
  refine ⟨2*(t*V),?_⟩
  rintro _ ⟨x,rfl⟩
  have a := p.gap_diff (0,0) (x,0) (0,t) (x,t)
  rw [h.base,h.vertical 0 0 t le_rfl ht,h.vertical x 0 t le_rfl ht,zero_sub,zero_sub,
    abs_neg,abs_neg,abs_of_nonneg ht] at a
  unfold deficit
  linarith only [(abs_le.mp a).2,mul_le_mul_of_nonneg_right (le_abs_self x) hL]

end
end Ledger.HalfPlane
end

section
namespace Ledger.HalfPlane
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {L V k : ℝ} {p : Tariff XY} {x y t s : ℝ}

def shift (r : ℝ) (z : XY) : XY := (r+z.1,max z.2 0)

set_option maxHeartbeats 4000000 in
lemma goes (x : ℝ) : Tendsto (fun r : ℝ => r+x) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b-x)] with r h
  linarith

variable (h : HalfPlane p L V k)
include h

set_option maxHeartbeats 4000000 in
lemma limited : Limited (fun r => p.pull (shift r)) atTop := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  refine ⟨|a-c| * L + |max b 0 - max d 0| * V, Eventually.of_forall fun r => ?_⟩
  simpa only [Tariff.pull_gap,shift,add_sub_add_left_eq_sub] using
    h.manhattan (r+a) (r+c) (max b 0) (max d 0) (le_max_right _ _) (le_max_right _ _)

set_option maxHeartbeats 4000000 in
lemma closes {q : Tariff XY} {F : Filter ℝ} [F.NeBot] (g : F ≤ atTop)
    (u : Approaches (fun r => p.pull (shift r)) F q) (hL : 0 ≤ L)
    (ht : 0 ≤ t) (e : x ≤ y) : q.gap (x,t) (y,t) = |x-y| * L := by
  have w := tendsto_atTop_ciSup (h.increasing ht) (h.bounded hL ht)
  have a := (w.comp ((goes y).mono_left g)).sub (w.comp ((goes x).mono_left g))
  let i := u.gap (x,t) (y,t)
  rw [sub_self] at a
  apply le_antisymm
  · apply le_of_tendsto i
    refine Eventually.of_forall fun r => ?_
    simpa only [Tariff.pull_gap,shift,max_eq_left ht,add_sub_add_left_eq_sub] using
      h.horizontal (r+x) (r+y) t ht
  · apply sub_nonpos.mp
    apply le_of_tendsto_of_tendsto (i.const_sub _) a
    refine Eventually.of_forall fun r => ?_
    simpa only [Function.comp_apply,Tariff.pull_gap,shift,max_eq_left ht,add_sub_add_left_eq_sub,
      abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr e)] using
      price (L := L) (p := p) (t := t) (r+x) (r+y)

end
end Ledger.HalfPlane
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {L V k : ℝ} {p : Tariff XY} {x y t s : ℝ}

def Rows (p : Tariff XY) (L : ℝ) := ∀ x y t, 0 ≤ t → p.gap (x,t) (y,t) = |x-y| * L

open HalfPlane
set_option maxHeartbeats 4000000 in
theorem HalfPlane.flatten (h : HalfPlane p L V k) (hL : 0 ≤ L) :
    ∃ q, HalfPlane q L V k ∧ Rows q L := by
  obtain ⟨F,_,g,q,u⟩ := h.limited.select
  have e : Rows q L := by
    intro x y t ht
    rcases le_total x y with a|a
    · exact h.closes g u hL ht a
    · rw [q.gap_swap,abs_sub_comm]
      exact h.closes g u hL ht a
  refine ⟨q,⟨?_,fun x y t ht => (e x y t ht).le,fun x y => e x y 0 le_rfl,?_⟩,e⟩
  · intro x t s ht hs
    apply tendsto_nhds_unique_of_eventuallyEq (u.gap _ _) tendsto_const_nhds
    exact Eventually.of_forall fun r => by
      simp only [Tariff.pull_gap,shift,max_eq_left ht,max_eq_left hs,h.vertical _ t s ht hs]
  · intro x y t s ht hs
    apply ge_of_tendsto ((u.gap _ _).add_const _)
    exact Eventually.of_forall fun r => by
      simpa only [Tariff.pull_gap,shift,max_eq_left ht,max_eq_left hs,add_sub_add_left_eq_sub] using
        h.cross (r+x) (r+y) t s ht hs

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {L V k : ℝ} {p : Tariff XY} {x y t s : ℝ}

structure Flat (p : Tariff XY) (L V k : ℝ) : Prop where
  vertical (x t s : ℝ) : p.gap (x,t) (x,s) = |t-s| * V
  horizontal (x y t : ℝ) : p.gap (x,t) (y,t) = |x-y| * L
  cross (x y t s : ℝ) : |t-s| * V ≤ p.gap (x,t) (y,s) + k*|x-y|

namespace HalfPlane
def lift (r : ℝ) (z : XY) : XY := (z.1,r+z.2)

set_option maxHeartbeats 4000000 in
lemma high (t : ℝ) : ∀ᶠ r in atTop, 0 ≤ r+t := (goes t).eventually (eventually_ge_atTop 0)

set_option maxHeartbeats 4000000 in
theorem extend (h : HalfPlane p L V k) (e : Rows p L) : ∃ q, Flat q L V k := by
  have b : Limited (fun r => p.pull (lift r)) atTop := by
    rintro ⟨x,t⟩ ⟨y,s⟩
    refine ⟨|x-y| * L + |t-s| * V,?_⟩
    filter_upwards [high t,high s] with r a b
    simpa only [Tariff.pull_gap,lift,add_sub_add_left_eq_sub] using
      h.manhattan x y (r+t) (r+s) a b
  obtain ⟨F,_,g,q,u⟩ := b.select
  have h' (t) := (high t).filter_mono g
  refine ⟨q,?_⟩
  constructor
  · intro x t s
    apply tendsto_nhds_unique_of_eventuallyEq (u.gap _ _) tendsto_const_nhds
    filter_upwards [h' t,h' s] with r a b
    simpa only [Tariff.pull_gap,lift,add_sub_add_left_eq_sub] using h.vertical x _ _ a b
  · intro x y t
    apply tendsto_nhds_unique_of_eventuallyEq (u.gap _ _) tendsto_const_nhds
    filter_upwards [h' t] with r a
    simpa only [Tariff.pull_gap,lift] using e x y _ a
  · intro x y t s
    apply ge_of_tendsto ((u.gap _ _).add_const _)
    filter_upwards [h' t,h' s] with r a b
    simpa only [Tariff.pull_gap,lift,add_sub_add_left_eq_sub] using h.cross x y _ _ a b
end HalfPlane

end
end Ledger
end

section
namespace Ledger.Flat
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {L V k : ℝ} {p : Tariff XY} {x y t s : ℝ}

set_option maxHeartbeats 4000000 in
lemma middle (x y : ℝ) :
    |x-(x+y)/2| = |x-y|/2 ∧ |(x+y)/2-y| = |x-y|/2 := by
  rw [show x-(x+y)/2 = (x-y)/2 by ring,show (x+y)/2-y=(x-y)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact ⟨rfl,rfl⟩

variable (h : Flat p L V k)
include h

set_option maxHeartbeats 4000000 in
lemma upper (x y t s : ℝ) : p.gap (x,t) (y,s) ≤ |x-y| * L + |t-s| * V := by
  simpa only [h.horizontal,h.vertical] using p.gap_triangle (x,t) (y,t) (y,s)

set_option maxHeartbeats 4000000 in
lemma right (x y t : ℝ) : p.Mid (x,t) (y,t) ((x+y)/2,t) := by
  simp only [Tariff.Mid,h.horizontal,(middle x y).1,(middle x y).2]
  constructor <;> ring

set_option maxHeartbeats 4000000 in
lemma up (x t s : ℝ) : p.Mid (x,t) (x,s) (x,(t+s)/2) := by
  simp only [Tariff.Mid,h.vertical,(middle t s).1,(middle t s).2]
  constructor <;> ring

set_option maxHeartbeats 4000000 in
lemma shift_x (x y t s a : ℝ) : p.gap (x+a,t) (y+a,s) = p.gap (x,t) (y,s) := by
  let G : ℝ → ℝ := fun r => p.gap (x+r,t) (y+r,s)
  have b (r : ℝ) : G r ≤ |x-y| * L + |t-s| * V := by
    simpa only [G,add_sub_add_right_eq_sub] using h.upper (x+r) (y+r) t s
  have m (r u : ℝ) : G ((r+u)/2) ≤ (G r + G u)/2 := by
    unfold G
    rw [show x+(r+u)/2 = (x+r+(x+u))/2 by ring,show y+(r+u)/2 = (y+r+(y+u))/2 by ring]
    exact (h.right _ _ _).joint (h.right _ _ _)
  simpa [G] using bounded_line b m a 0

set_option maxHeartbeats 4000000 in
lemma shift_y (x y t s a : ℝ) : p.gap (x,t+a) (y,s+a) = p.gap (x,t) (y,s) := by
  let G : ℝ → ℝ := fun r => p.gap (x,t+r) (y,s+r)
  have b (r : ℝ) : G r ≤ |x-y| * L + |t-s| * V := by
    simpa only [G,add_sub_add_right_eq_sub] using h.upper x y (t+r) (s+r)
  have m (r u : ℝ) : G ((r+u)/2) ≤ (G r + G u)/2 := by
    unfold G
    rw [show t+(r+u)/2 = (t+r+(t+u))/2 by ring,show s+(r+u)/2 = (s+r+(s+u))/2 by ring]
    exact (h.up _ _ _).joint (h.up _ _ _)
  simpa [G] using bounded_line b m a 0

set_option maxHeartbeats 4000000 in
lemma translate (x y z : XY) : p.gap (x+z) (y+z) = p.gap x y := by
  change p.gap (x.1+z.1,x.2+z.2) (y.1+z.1,y.2+z.2) = _
  rw [h.shift_y,h.shift_x]

end
end Ledger.Flat
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S : Type} [Nonempty S] {J : Type} {P : Tariff S → Prop}

structure ClosedFamily (P : Tariff S → Prop) : Prop where
  bounded (s t : S) : ∃ c, ∀ p, P p → p.gap s t ≤ c
  closed {ι : Type} {F : Filter ι} [F.NeBot] {q : ι → Tariff S} {p : Tariff S} :
    Approaches q F p → (∀ i, P (q i)) → P p

set_option maxHeartbeats 4000000 in
lemma ClosedFamily.minimize (h : ClosedFamily P) (c : Tariff S → J → ℝ)
    (ct : ∀ {ι : Type} {F : Filter ι} [F.NeBot] {q : ι → Tariff S} {p : Tariff S},
      Approaches q F p → ∀ j, Tendsto (fun i => c (q i) j) F (𝓝 (c p j)))
    {p : Tariff S} (hp : P p) :
    ∃ r, P r ∧ c r ≤ c p ∧ ∀ q, P q → c q ≤ c r → c r ≤ c q := by
  let A := {w | ∃ q, P q ∧ c q = w}
  have k : ∀ B ⊆ A, IsChain (fun x y => y ≤ x) B →
      ∀ w ∈ B, ∃ u ∈ A, ∀ v ∈ B, u ≤ v := by
    intro B ba t w hw
    let : Nonempty B := ⟨⟨w,hw⟩⟩
    let : IsCodirectedOrder B := ⟨by
      intro a b
      rcases t.directedOn a.1 a.2 b.1 b.2 with ⟨z,hz,x,y⟩
      exact ⟨⟨z,hz⟩,x,y⟩⟩
    have ex (b : B) : ∃ q, P q ∧ c q = b.val := ba b.2
    choose q hq eq using ex
    have m : Limited q atBot := by
      intro s t
      obtain ⟨u,hu⟩ := h.bounded s t
      exact ⟨u,Eventually.of_forall fun i => hu _ (hq i)⟩
    obtain ⟨F,_,g,r,u⟩ := m.select
    refine ⟨c r,⟨r,h.closed u hq,rfl⟩,?_⟩
    intro v hv j
    apply le_of_tendsto (ct u j)
    filter_upwards [(eventually_le_atBot (⟨v,hv⟩ : B)).filter_mono g] with i hi
    rw [eq i]
    exact hi j
  obtain ⟨w,l,⟨q,hq,rfl⟩,m⟩ := zorn_ge_nonempty₀ A k (c p) ⟨p,hp,rfl⟩
  exact ⟨q,hq,l,fun r hr => m ⟨r,hr,rfl⟩⟩

end
end Ledger
end

section
namespace Ledger.Flat
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {L V k : ℝ} {p : Tariff XY} {x y t s : ℝ}

set_option maxHeartbeats 4000000 in
lemma family (L V k : ℝ) : ClosedFamily (fun q => Flat q L V k) := by
  constructor
  · rintro ⟨x,t⟩ ⟨y,s⟩
    exact ⟨_,fun p hp => hp.upper x y t s⟩
  intro ι F _ q p h e
  constructor
  · intro x t s
    apply tendsto_nhds_unique_of_eventuallyEq (h.gap _ _) tendsto_const_nhds
    exact Eventually.of_forall fun i => (e i).vertical x t s
  · intro x y t
    apply tendsto_nhds_unique_of_eventuallyEq (h.gap _ _) tendsto_const_nhds
    exact Eventually.of_forall fun i => (e i).horizontal x y t
  · intro x y t s
    apply ge_of_tendsto ((h.gap _ _).add_const _)
    exact Eventually.of_forall fun i => (e i).cross x y t s

def twice (p : Tariff XY) : Tariff XY :=
  (p.pull (fun x => x+x)).scale (1/2) (by norm_num)

set_option maxHeartbeats 4000000 in
lemma twice_at (x y : XY) : (twice p).gap x y = p.gap (x+x) (y+y) / 2 := by
  rw [twice,Tariff.scale_gap,Tariff.pull_gap]
  ring

set_option maxHeartbeats 4000000 in
lemma two_diff (x y : ℝ) : |x+x-(y+y)| = 2 * |x-y| := by
  rw [show x+x-(y+y) = 2*(x-y) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

set_option maxHeartbeats 4000000 in
lemma doubled (h : Flat p L V k) : Flat (twice p) L V k := by
  constructor
  · intro x t s
    rw [twice_at]
    change p.gap (x+x,t+t) (x+x,s+s) / 2 = _
    rw [h.vertical,two_diff]
    ring
  · intro x y t
    rw [twice_at]
    change p.gap (x+x,t+t) (y+y,t+t) / 2 = _
    rw [h.horizontal,two_diff]
    ring
  · intro x y t s
    rw [twice_at]
    change _ ≤ p.gap (x+x,t+t) (y+y,s+s) / 2 + _
    have a := h.cross (x+x) (y+y) (t+t) (s+s)
    rw [two_diff,two_diff] at a
    linarith only [a]

set_option maxHeartbeats 4000000 in
lemma shorter (h : Flat p L V k) (x y : XY) :
    (twice p).gap x y ≤ p.gap x y := by
  have a := p.gap_triangle (x+x) (y+x) (y+y)
  rw [h.translate,add_comm y x,h.translate] at a
  rw [twice_at]
  linarith only [a]

end
end Ledger.Flat
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {L V k : ℝ} {p : Tariff XY} {x y t s : ℝ}
variable {a b z : XY}

structure Balanced (p : Tariff XY) (L V k : ℝ) : Prop extends Flat p L V k where
  double (a b : XY) : p.gap (a+a) (b+b) = 2*p.gap a b

set_option maxHeartbeats 4000000 in
lemma Flat.balance (h : Flat p L V k) : ∃ q, Balanced q L V k := by
  let c (q : Tariff XY) (j : XY × XY) := q.gap j.1 j.2
  obtain ⟨q,hq,_,low⟩ := (Flat.family L V k).minimize c (fun u j => u.gap j.1 j.2) h
  refine ⟨q,⟨hq,?_⟩⟩
  intro a b
  have e := low _ hq.doubled (fun j => hq.shorter j.1 j.2) (a,b)
  have g : q.gap a b = (Flat.twice q).gap a b := le_antisymm e (hq.shorter _ _)
  rw [Flat.twice_at] at g
  linarith only [g]

namespace Balanced
variable (h : Balanced p L V k)
include h

set_option maxHeartbeats 4000000 in
lemma sub (a b : XY) : p.gap a b = p.gap (a-b) 0 := by
  rw [← h.translate a b (-b),← sub_eq_add_neg,add_neg_cancel]

set_option maxHeartbeats 4000000 in
lemma half (a b : XY) : p.gap ((1/2 : ℝ) • a) ((1/2 : ℝ) • b) = p.gap a b / 2 := by
  have m (u : XY) : (1/2 : ℝ) • u + (1/2 : ℝ) • u = u := by
    rw [← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0),mul_comm,← h.double,m,m]

set_option maxHeartbeats 4000000 in
lemma middle (a b : XY) : p.Mid a b ((1/2 : ℝ) • (a+b)) := by
  set u := (1/2 : ℝ) • (a+b)
  have e : u+u = a+b := by
    rw [← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  have l := h.double a u
  have r := h.double u b
  rw [e,add_comm a b,h.translate] at l
  rw [e,h.translate] at r
  constructor <;> linarith only [l,r]
end Balanced

end
end Ledger
end

section
namespace Ledger.Balanced
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {L V k : ℝ} {p : Tariff XY} {x y t s : ℝ}
variable {a b z : XY}

variable (h : Balanced p L V k)
include h

set_option maxHeartbeats 4000000 in
lemma triangular (a b : XY) : p.gap (a+b) 0 ≤ p.gap a 0 + p.gap b 0 := by
  apply (p.gap_triangle _ b _).trans
  have e := h.translate a 0 b
  rw [zero_add] at e
  rw [e]

set_option maxHeartbeats 4000000 in
lemma segment (a : XY) (ht : 0 ≤ t) (he : t ≤ 1) :
    p.gap (t • a) 0 ≤ t * p.gap a 0 := by
  let F (r : ℝ) := p.gap (r • a) 0
  have l : F 0 ≤ 0 := by simp [F]
  have r : F 1 ≤ p.gap a 0 := by simp [F]
  have u (r : ℝ) (hr : 0 ≤ r) (hs : r ≤ 1) :
      F r ≤ abs (|a.1| * L + |a.2| * V) := by
    have b := h.upper (r*a.1) 0 (r*a.2) 0
    rw [sub_zero,sub_zero,abs_mul,abs_mul,abs_of_nonneg hr,mul_assoc,mul_assoc,← mul_add] at b
    exact b.trans ((mul_le_mul_of_nonneg_left (le_abs_self _) hr).trans
      (mul_le_of_le_one_left (abs_nonneg _) hs))
  have mid (x y : ℝ) (_ : 0 ≤ x) (_ : x ≤ y) (_ : y ≤ 1) :
      F ((x+y)/2) ≤ (F x + F y)/2 := by
    have v := (h.middle (x • a) (y • a)).joint (p.same_mid 0)
    rwa [← add_smul,smul_smul,show (1/2:ℝ)*(x+y) = (x+y)/2 by ring] at v
  simpa only [mul_zero,zero_add] using convex_interval le_rfl (p.gap_pos _ _) l r u mid ht he

set_option maxHeartbeats 4000000 in
lemma piece (a : XY) (ht : 0 ≤ t) (he : t ≤ 1) :
    p.gap (t • a) 0 = t * p.gap a 0 := by
  apply le_antisymm (h.segment _ ht he)
  have e := h.triangular (t • a) ((1-t) • a)
  rw [← add_smul,show t+(1-t) = 1 by ring,one_smul] at e
  linarith only [e,h.segment a (sub_nonneg.mpr he) (sub_le_self 1 ht)]

set_option maxHeartbeats 4000000 in
lemma positive (a : XY) (ht : 0 ≤ t) :
    p.gap (t • a) 0 = t * p.gap a 0 := by
  rcases le_or_gt t 1 with e|e
  · exact h.piece a ht e
  have b := zero_lt_one.trans e
  have u := h.piece (t • a) (inv_pos.mpr b).le (inv_le_one_of_one_le₀ e.le)
  rw [inv_smul_smul₀ b.ne'] at u
  rw [u,mul_inv_cancel_left₀ b.ne']

end
end Ledger.Balanced
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {L V k : ℝ} {p : Tariff XY} {x y t s : ℝ}

structure Rates (L V k : ℝ) : Prop where
  steep : k < L
  nn : 0 ≤ k
  rise : 0 < V

set_option maxHeartbeats 4000000 in
lemma Rates.hpos (r : Rates L V k) : 0 < L := r.nn.trans_lt r.steep

namespace Flat
variable (h : Flat p L V k) (r : Rates L V k)
include h

set_option maxHeartbeats 4000000 in
lemma across_origin (x t : ℝ) :
    |x| * L ≤ p.gap (x,t) 0 + |t| * V := by
  have b := p.gap_triangle (x,t) (0,0) (0,t)
  rw [h.horizontal,h.vertical,sub_zero,zero_sub,abs_neg] at b
  exact b

set_option maxHeartbeats 4000000 in
lemma above (x t : ℝ) : |t| * V ≤ p.gap (x,t) 0 + k*|x| := by
  have a := h.cross x 0 t 0
  rw [sub_zero,sub_zero] at a
  exact a

include r
set_option maxHeartbeats 4000000 in
lemma separation (x t : ℝ) :
    (L-k) * (|t| * V) ≤ (L+k) * p.gap (x,t) 0 := by
  linarith only [mul_le_mul_of_nonneg_left (h.above x t) r.hpos.le,
    mul_le_mul_of_nonneg_left (h.across_origin x t) r.nn]

set_option maxHeartbeats 4000000 in
lemma definite (a : XY) (e : p.gap a 0 = 0) : a = 0 := by
  rcases a with ⟨x,t⟩
  have m := h.separation r x t
  rw [e,mul_zero] at m
  have n : |t| * V ≤ 0 := (mul_le_mul_iff_right₀ (sub_pos.mpr r.steep)).mp (by rwa [mul_zero])
  have m' : |t| ≤ 0 := (mul_le_mul_iff_left₀ r.rise).mp (by rwa [zero_mul])
  have ht := abs_nonpos_iff.mp m'
  have l := h.across_origin x t
  rw [e,ht,abs_zero,zero_mul,zero_add] at l
  have hx : x = 0 := abs_nonpos_iff.mp ((mul_le_mul_iff_left₀ r.hpos).mp (by rwa [zero_mul]))
  exact Prod.ext hx ht

def altitude (L V k : ℝ) := (L+k)/((L-k)*V)

set_option maxHeartbeats 4000000 in
lemma offset (x : ℝ) : 1 ≤ p.gap (x,altitude L V k) 0 := by
  have a := h.separation r x (altitude L V k)
  have u := sub_pos.mpr r.steep
  have v := r.rise
  have w := add_pos_of_pos_of_nonneg r.hpos r.nn
  unfold altitude at a ⊢
  rw [abs_of_pos (by positivity)] at a
  apply (mul_le_mul_iff_right₀ w).mp
  convert a using 1
  field_simp
end Flat

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {L V k : ℝ} {p : Tariff XY} {x y t s : ℝ}
variable {a b z : XY}

namespace Balanced
variable (h : Balanced p L V k)
include h

set_option maxHeartbeats 4000000 in
lemma neg (a : XY) : p.gap (-a) 0 = p.gap a 0 := by
  rw [← h.translate (-a) 0 a,neg_add_cancel,zero_add,p.gap_swap]

set_option maxHeartbeats 4000000 in
lemma rescale (a : XY) (t : ℝ) : p.gap (t • a) 0 = |t| * p.gap a 0 := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht,h.positive _ ht]
  rw [abs_of_nonpos ht,← h.positive _ (neg_nonneg.mpr ht),neg_smul,h.neg]

def normOf (h : Balanced p L V k) (r : Rates L V k) : AddGroupNorm XY :=
  { add_le' := h.triangular
    toFun a := p.gap a 0
    map_zero' := p.gap_self _
    neg' := h.neg
    eq_zero_of_map_eq_zero' := h.definite r }
end Balanced

set_option maxHeartbeats 4000000 in
theorem NonTree.balanced (h : NonTree) :
    ∃ (p : Tariff XY) (L V k : ℝ), Balanced p L V k ∧ Rates L V k := by
  obtain ⟨b⟩ := h.bend
  obtain ⟨d⟩ := b.fill
  obtain ⟨p,g⟩ := d.limit
  obtain ⟨q,u,e⟩ := g.flatten d.hpos.le
  obtain ⟨w,r⟩ := u.extend e
  obtain ⟨a,k⟩ := r.balance
  exact ⟨a,_,_,_,k,⟨d.short,d.nn,d.vpos⟩⟩

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

structure Stage where
  E : Type
  [group : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  axis : E
  offset : E
  unit : ‖axis‖ = 1
  sep : ∀ x : ℝ, 1 ≤ ‖offset + x • axis‖
  spans : ∀ z : E, ∃ x t : ℝ, x • axis + t • offset = z
  price : Tariff E
  metric : ∀ a b : E, price.gap a b = dist a b

instance instP52Stagegroup : (fun {α : Sort _} (_ : α) => α) (@Stage.group) := @Stage.group
instance instP52Stagespace : (fun {α : Sort _} (_ : α) => α) (@Stage.space) := @Stage.space

set_option maxHeartbeats 4000000 in
theorem NonTree.plane (w : NonTree) : Nonempty Stage := by
  obtain ⟨p,L,V,k,h,r⟩ := w.balanced
  let G := (h.normOf r).toNormedAddCommGroup
  let : NormedAddCommGroup XY := G
  let : SeminormedAddCommGroup XY := G.toSeminormedAddCommGroup
  let : Norm XY := G.toNorm
  let : Dist XY := G.toMetricSpace.toDist
  let : NormedSpace ℝ XY := ⟨by
    intro t a
    rw [Real.norm_eq_abs]
    exact (h.rescale a t).le⟩
  have en (a : XY) : ‖a‖ = p.gap a 0 := rfl
  have e : 0 < L := r.hpos
  let H := Flat.altitude L V k
  have g : 0 < H := div_pos (add_pos_of_pos_of_nonneg r.hpos r.nn) (mul_pos (sub_pos.mpr r.steep) r.rise)
  refine ⟨⟨XY,(L⁻¹,0),(0,H),?_,?_,?_,p,?_⟩⟩
  · rw [en]
    change p.gap (L⁻¹,0) (0,0) = _
    rw [h.horizontal,sub_zero,abs_of_pos (inv_pos.mpr e),inv_mul_cancel₀ e.ne']
  · intro x
    rw [en]
    change 1 ≤ p.gap (0+x*L⁻¹,H+x*0) 0
    rw [mul_zero,add_zero]
    exact h.offset r _
  · rintro ⟨x,t⟩
    refine ⟨x*L,t/H,?_⟩
    change (x*L*L⁻¹+(t/H)*0,x*L*0+(t/H)*H) = (x,t)
    rw [mul_zero,mul_zero,add_zero,zero_add,mul_inv_cancel_right₀ e.ne',div_mul_cancel₀ t g.ne']
  · intro a b
    rw [dist_eq_norm,en,h.sub]

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S : Type} [Nonempty S] {J : Type 1} {P : Tariff S → Prop}

structure FullFamily (P : Tariff S → Prop) : Prop where
  bounded (s t : S) : ∃ c, ∀ p, P p → p.gap s t ≤ c
  closed {ι : Type 1} {F : Filter ι} [F.NeBot] {q : ι → Tariff S} {p : Tariff S} :
    Approaches q F p → (∀ i, P (q i)) → P p

set_option maxHeartbeats 4000000 in
lemma FullFamily.minimize (h : FullFamily P) (c : Tariff S → J → ℝ)
    (ct : ∀ {ι : Type 1} {F : Filter ι} [F.NeBot] {q : ι → Tariff S} {p : Tariff S},
      Approaches q F p → ∀ j, Tendsto (fun i => c (q i) j) F (𝓝 (c p j)))
    {p : Tariff S} (hp : P p) :
    ∃ r, P r ∧ c r ≤ c p ∧ ∀ q, P q → c q ≤ c r → c r ≤ c q := by
  let A := {w | ∃ q, P q ∧ c q = w}
  have k : ∀ B ⊆ A, IsChain (fun x y => y ≤ x) B →
      ∀ w ∈ B, ∃ u ∈ A, ∀ v ∈ B, u ≤ v := by
    intro B ba t w hw
    let : Nonempty B := ⟨⟨w,hw⟩⟩
    let : IsCodirectedOrder B := ⟨by
      intro a b
      rcases t.directedOn a.1 a.2 b.1 b.2 with ⟨z,hz,x,y⟩
      exact ⟨⟨z,hz⟩,x,y⟩⟩
    have ex (b : B) : ∃ q, P q ∧ c q = b.val := ba b.2
    choose q hq eq using ex
    have m : Limited q atBot := by
      intro s t
      obtain ⟨u,hu⟩ := h.bounded s t
      exact ⟨u,Eventually.of_forall fun i => hu _ (hq i)⟩
    obtain ⟨F,_,g,r,u⟩ := m.select
    refine ⟨c r,⟨r,h.closed u hq,rfl⟩,?_⟩
    intro v hv j
    apply le_of_tendsto (ct u j)
    filter_upwards [(eventually_le_atBot (⟨v,hv⟩ : B)).filter_mono g] with i hi
    rw [eq i]
    exact hi j
  obtain ⟨w,l,⟨q,hq,rfl⟩,m⟩ := zorn_ge_nonempty₀ A k (c p) ⟨p,hp,rfl⟩
  exact ⟨q,hq,l,fun r hr => m ⟨r,hr,rfl⟩⟩

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Nonempty I] {p q : Tariff E} {t : ℝ}

def Isometric (p : Tariff E) := ∀ a b, p.gap a b = dist a b
structure Least (p : Tariff E) : Prop where
  metric : Isometric p
  low (q : Tariff E) : Isometric q → (∀ A, q A ≤ p A) → p = q

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 4000000 in
theorem Isometric.minimize (h : Isometric p) : ∃ q : Tariff E, Least q := by
  have g : FullFamily (Isometric (E := E)) := by
    refine ⟨fun s t => ⟨_,fun a e => (e s t).le⟩,?_⟩
    intro ι F _ q p lim e a b
    apply tendsto_nhds_unique_of_eventuallyEq (lim.gap _ _) tendsto_const_nhds
    exact Eventually.of_forall fun i => e i _ _
  obtain ⟨q,k,_,m⟩ := g.minimize (J := Menu E) (@Tariff.value E) (fun u j => u j) h
  exact ⟨q,k,fun a ha b => Tariff.ext (fun A => le_antisymm (m _ ha b A) (b A))⟩

set_option maxHeartbeats 4000000 in
lemma Isometric.mid (h : Isometric p) (a b : E) : p.Mid a b ((1/2 : ℝ) • (a+b)) := by
  have e : a - (1/2 : ℝ) • (a+b) = (1/2 : ℝ) • (a-b) := by module
  have f : (1/2 : ℝ) • (a+b) - b = (1/2 : ℝ) • (a-b) := by module
  simp only [Tariff.Mid,h _ _,dist_eq_norm,e,f,norm_smul,Real.norm_eq_abs]
  rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  constructor <;> ring

end
end Ledger
end

section
namespace Ledger.Isometric
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Nonempty I] {p q : Tariff E} {t : ℝ}

variable (h : Isometric p)
include h

set_option maxHeartbeats 4000000 in
lemma moving {u : ℝ → I → E} (m : ∀ x y i, u ((x+y)/2) i =
    (1/2 : ℝ) • (u x i + u y i)) (A : Menu I) (x y : ℝ) :
    p.pull (u ((x+y)/2)) A ≤ (p.pull (u x) A + p.pull (u y) A)/2 := by
  apply Tariff.menu_mid
  intro i
  rw [m]
  exact h.mid _ _

set_option maxHeartbeats 4000000 in
lemma translate (f : I → E) (z : E) :
    p.pull (fun i => f i + z) = p.pull f := by
  let u (t : ℝ) (i : I) := f i + t • z
  have m (x y : ℝ) (i : I) : u ((x+y)/2) i = (1/2 : ℝ) • (u x i + u y i) := by
    unfold u
    module
  have l : Limited (fun t => p.pull (u t)) ⊤ := by
    intro i j
    refine ⟨dist (f i) (f j),Eventually.of_forall fun t => ?_⟩
    rw [Tariff.pull_gap,h]
    exact (dist_add_right _ _ _).le
  apply Ledger.Tariff.ext; intro A
  obtain ⟨c,hc⟩ := l.menu A
  have b : ∀ t, p.pull (u t) A ≤ c := by simpa using hc
  have e := bounded_line b (h.moving m A) 1 0
  simpa [u] using e

set_option maxHeartbeats 4000000 in
lemma interval_bound (f g : I → E) (A : Menu I) :
    ∃ c : ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      p.pull (fun i => f i + t • g i) A ≤ c := by
  let u (t : ℝ) (i : I) := f i + t • g i
  have l : Limited (fun t => p.pull (u t)) (𝓟 (Set.Icc (0:ℝ) 1)) := by
    intro i j
    refine ⟨‖f i - f j‖ + ‖g i - g j‖,?_⟩
    rw [eventually_principal]
    intro t ht
    rw [Tariff.pull_gap,h,dist_eq_norm]
    unfold u
    rw [add_sub_add_comm,← smul_sub]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) ht.2)
  obtain ⟨c,hc⟩ := l.menu A
  exact ⟨c,fun t a b => eventually_principal.mp hc t ⟨a,b⟩⟩

end
end Ledger.Isometric
end
