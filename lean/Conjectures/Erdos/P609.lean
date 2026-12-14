import Mathlib

/-!
# Short monochromatic odd cycles

Each color missing all short odd cycles admits three approximate sign
functions. At every vertex at least one is a sign. The first is a sign
in all but six colors. A rank-two complex kernel for each color vanishes
at opposite signs of its first function and is small at every edge of
the color. In the product, row sparsity makes the matrix nonsingular
although the rank is at most 2^n.

The explicit length bound gives the exponent 19/40.
-/

section

namespace E609

def NoShort {V : Type} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ (v : V) (p : G.Walk v v), p.IsCycle → Odd p.length → p.length ≤ m → False

def Smooth {V : Type} (G : SimpleGraph V) (L : ℕ) (f : V → ℝ) : Prop :=
  (∀ v, |f v| ≤ 1) ∧ ∀ u v, G.Adj u v → |f u + f v| ≤ 1/(L : ℝ)

noncomputable def cost {V : Type} [Fintype V] (w f : V → ℝ) : ℝ := by
  classical
  exact ∑ v, if |f v| = 1 then 0 else w v

def CanSmooth {V : Type} [Fintype V] (G : SimpleGraph V) (L q : ℕ) : Prop :=
  ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
    ∃ f : V → ℝ, Smooth G L f ∧ (q : ℝ) * cost w f ≤ ∑ v, w v

end E609

end

section

namespace E609

open SimpleGraph

private noncomputable def radLevel (L R d : ℕ) : ℝ :=
  min 1 (1 - ((d : ℝ) - R) / L)

private noncomputable def radClip (L R d : ℕ) (a : ℝ) : ℝ :=
  if Even d then max a (radLevel L R d) else min a (-radLevel L R d)

private lemma radClip_bound {L R d : ℕ} {a : ℝ} (ha : |a| ≤ 1) :
    |radClip L R d a| ≤ 1 := by
  have hz : radLevel L R d ≤ 1 := min_le_left _ _
  obtain ⟨h₁, h₂⟩ := abs_le.mp ha
  unfold radClip
  split
  · exact abs_le.mpr ⟨h₁.trans (le_max_left _ _), max_le h₂ hz⟩
  · exact abs_le.mpr ⟨le_min h₁ (neg_le_neg hz), (min_le_left _ _).trans h₂⟩

private lemma radClip_inner {L R d : ℕ} (hd : d ≤ R) {a : ℝ} (ha : |a| ≤ 1) :
    |radClip L R d a| = 1 := by
  have hd' : (d : ℝ) ≤ R := by exact_mod_cast hd
  have hz : radLevel L R d = 1 := by
    unfold radLevel
    apply min_eq_left
    have hq := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd') (Nat.cast_nonneg (α := ℝ) L)
    linarith
  unfold radClip
  rw [hz, max_eq_right (abs_le.mp ha).2, min_eq_right (abs_le.mp ha).1]
  split
  · exact abs_one
  · rw [abs_neg, abs_one]

private lemma radClip_outer {L R d : ℕ} (hL : 0 < L) (hd : R + 2 * L ≤ d)
    {a : ℝ} (ha : |a| ≤ 1) : radClip L R d a = a := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hd' : (R : ℝ) + 2 * L ≤ d := by exact_mod_cast hd
  have hz : radLevel L R d ≤ -1 := by
    apply (min_le_right _ _).trans
    have hq : (2 : ℝ) ≤ ((d : ℝ) - R) / L := (le_div_iff₀ hL').mpr (by linarith)
    linarith
  obtain ⟨h₁, h₂⟩ := abs_le.mp ha
  unfold radClip
  rw [max_eq_left (hz.trans h₁), min_eq_left (by linarith : a ≤ -radLevel L R d), ite_self]

private lemma radLevel_step {L R d e : ℕ} (hL : 0 < L) (he : e ≤ d + 1) :
    radLevel L R d - radLevel L R e ≤ 1 / (L : ℝ) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have he' : (e : ℝ) ≤ d + 1 := by exact_mod_cast he
  have hq : ((e : ℝ) - R) / L - ((d : ℝ) - R) / L ≤ 1 / (L : ℝ) := by
    rw [← sub_div]
    exact (div_le_div_iff_of_pos_right hL').mpr (by linarith)
  have hb : radLevel L R d ≤ (1 : ℝ) := min_le_left _ _
  have hc : radLevel L R d ≤ 1 - ((d : ℝ) - R) / L := min_le_right _ _
  rw [sub_le_comm]
  unfold radLevel at hb hc ⊢
  exact le_min (by linarith [show (0 : ℝ) ≤ 1 / L by positivity]) (by linarith)

private lemma radClip_even_odd {L R d e : ℕ} (hL : 0 < L)
    (hde : d ≤ e + 1) (hed : e ≤ d + 1) (hd : Even d) (he : ¬ Even e)
    {a b : ℝ} (hab : |a + b| ≤ 1 / (L : ℝ)) :
    |radClip L R d a + radClip L R e b| ≤ 1 / (L : ℝ) := by
  rw [radClip, radClip, ite_eq_left hd, ite_eq_right he]
  obtain ⟨h₁, h₂⟩ := abs_le.mp hab
  have h₃ := radLevel_step (R := R) hL hde
  have h₄ := radLevel_step (R := R) hL hed
  apply abs_le.mpr
  constructor
  · rw [← sub_le_iff_le_add']
    exact le_min (by linarith [le_max_left a (radLevel L R d)])
      (by linarith [le_max_right a (radLevel L R d)])
  · rw [← le_sub_iff_add_le]
    exact max_le (by linarith [min_le_left b (-radLevel L R e)])
      (by linarith [min_le_right b (-radLevel L R e)])

-- A repeated vertex splits off a nonempty closed walk.
private lemma rad_repeat {V : Type} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (h : ¬p.support.Nodup) :
    ∃ (z : V) (c : G.Walk z z) (s : G.Walk u v),
      0 < c.length ∧ c.length + s.length = p.length := by
  induction p with
  | nil => simp at h
  | @cons u w v ha p ih =>
    rw [Walk.support_cons, List.nodup_cons] at h
    by_cases hu : u ∈ p.support
    · obtain ⟨l, r, hlr⟩ := p.mem_support_iff_exists_append.mp hu
      refine ⟨u, l.cons ha, r, by simp, ?_⟩
      rw [hlr, Walk.length_cons, Walk.length_cons, Walk.length_append]
      omega
    · obtain ⟨z, c, s, hc, he⟩ := ih (fun hn => h ⟨hu, hn⟩)
      exact ⟨z, c, s.cons ha, hc, by simp only [Walk.length_cons]; omega⟩

-- If the tail is not a path, one of the two shorter closed walks is odd.
theorem NoShort.odd_walk {V : Type} {G : SimpleGraph V} {m : ℕ} (hg : NoShort G m)
    (n : ℕ) : ∀ (v : V) (p : G.Walk v v), p.length = n → Odd n → n ≤ m → False := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v p hn ho hm
    have hne : p.length ≠ 1 := fun he => (p.adj_of_length_eq_one he).ne rfl
    have hodd := Nat.odd_iff.mp ho
    have hl : 3 ≤ p.length := by omega
    cases p with
    | nil => simp at hl
    | cons ha p =>
      by_cases hp : p.support.Nodup
      · refine hg _ (p.cons ha) (Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, hl⟩)
          (hn.symm ▸ ho) (hn.symm ▸ hm)
        simpa only [Walk.getVert_cons_succ, Walk.tail_cons, Walk.isPath_copy] using Walk.IsPath.mk' hp
      obtain ⟨z, c, s, hc, hs⟩ := rad_repeat p hp
      simp only [Walk.length_cons] at hn
      by_cases hc' : Odd c.length
      · exact ih c.length (by omega) z c rfl hc' (by omega)
      have hs' : Odd (s.cons ha).length := by
        rw [Nat.odd_iff] at hc' ⊢
        rw [Walk.length_cons]
        omega
      exact ih (s.cons ha).length (by rw [Walk.length_cons]; omega)
        v (s.cons ha) rfl hs' (by rw [Walk.length_cons]; omega)

theorem triangle_cycle {V : Type} {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) :
    (Walk.cons huv (.cons hvw (.cons hwu .nil))).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  simp [Walk.tail_cons, Walk.isPath_def, huv.ne.symm, hvw.ne, hwu.ne]

theorem NoShort.no_triangle {V : Type} {G : SimpleGraph V} {m : ℕ} (hg : NoShort G m)
    (hm : 3 ≤ m) {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) :
    False :=
  hg u _ (triangle_cycle huv hvw hwu) (by exact ⟨1, rfl⟩) hm

private lemma rad_reach {V : Type} {G : SimpleGraph V} {x u : V} {D : ℕ}
    (hu : G.edist x u ≤ (D : ℕ∞)) : G.Reachable x u := by
  apply reachable_of_edist_ne_top
  intro he
  rw [he] at hu
  exact ENat.natCast_ne_top D (top_unique hu)

private lemma rad_edge {V : Type} {G : SimpleGraph V} {x u v : V} {D m : ℕ}
    (hg : NoShort G m) (hm : 2 * D + 1 ≤ m)
    (hu : G.edist x u ≤ (D : ℕ∞)) (hv : G.edist x v ≤ (D : ℕ∞)) (ha : G.Adj u v) :
    G.dist x u ≠ G.dist x v := by
  intro he
  obtain ⟨p, hp⟩ := (rad_reach hu).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (rad_reach hv).exists_walk_length_eq_dist
  have hd : G.dist x u ≤ D := ENat.toNat_le_of_le_natCast hu
  refine hg.odd_walk (2 * G.dist x u + 1) x (p.append (q.reverse.cons ha)) ?_
    ⟨G.dist x u, rfl⟩ (by omega)
  rw [Walk.length_append, Walk.length_cons, Walk.length_reverse, hp, hq]
  omega

private lemma rad_boundary {V : Type} {G : SimpleGraph V} {x u v : V} {D : ℕ}
    (hu : G.edist x u ≤ (D : ℕ∞)) (hv : ¬ G.edist x v ≤ (D : ℕ∞)) (ha : G.Adj u v) :
    D ≤ G.dist x u := by
  have hr := (rad_reach hu).trans ha.reachable
  rw [← hr.coe_dist_eq_edist, ENat.natCast_le_natCast] at hv
  have h := ha.reachable.dist_triangle_right x
  rw [dist_eq_one_iff_adj.mpr ha] at h
  omega

theorem radial {V : Type} (G : SimpleGraph V) {L R m : ℕ} (hL : 0 < L)
    (hg : NoShort G m) (hm : 2 * (R + 2 * L) + 1 ≤ m) (x : V)
    {f : V → ℝ} (hf : Smooth G L f) :
    ∃ g : V → ℝ, Smooth G L g ∧ (∀ v, G.edist x v ≤ (R : ℕ∞) → |g v| = 1) ∧
      ∀ v, ¬ G.edist x v ≤ ((R + 2 * L : ℕ) : ℕ∞) → g v = f v := by
  let D := R + 2 * L
  let g (v : V) := if G.edist x v ≤ (D : ℕ∞) then radClip L R (G.dist x v) (f v) else f v
  refine ⟨g, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro v
    unfold g
    split
    · exact radClip_bound (hf.1 v)
    · exact hf.1 v
  · intro u v ha
    unfold g
    by_cases hu : G.edist x u ≤ (D : ℕ∞) <;> by_cases hv : G.edist x v ≤ (D : ℕ∞)
    · rw [ite_eq_left hu, ite_eq_left hv]
      have hne := rad_edge hg hm hu hv ha
      have h₁ := ha.reachable.dist_triangle_right x
      have h₂ := ha.symm.reachable.dist_triangle_right x
      rw [dist_eq_one_iff_adj.mpr ha] at h₁
      rw [dist_eq_one_iff_adj.mpr ha.symm] at h₂
      have hpar : Even (G.dist x u) ∧ ¬ Even (G.dist x v) ∨
          Even (G.dist x v) ∧ ¬ Even (G.dist x u) := by
        simp only [Nat.even_iff]
        omega
      rcases hpar with ⟨hd, he⟩ | ⟨he, hd⟩
      · exact radClip_even_odd hL h₂ h₁ hd he (hf.2 u v ha)
      · rw [add_comm]
        exact radClip_even_odd hL h₁ h₂ he hd (hf.2 v u ha.symm)
    · rw [ite_eq_left hu, ite_eq_right hv, radClip_outer hL (rad_boundary hu hv ha) (hf.1 u)]
      exact hf.2 u v ha
    · rw [ite_eq_right hu, ite_eq_left hv, radClip_outer hL (rad_boundary hv hu ha.symm) (hf.1 v)]
      exact hf.2 u v ha
    · rw [ite_eq_right hu, ite_eq_right hv]
      exact hf.2 u v ha
  · intro v hv
    have hv' : G.edist x v ≤ (D : ℕ∞) :=
      hv.trans (ENat.natCast_le_natCast.mpr (Nat.le_add_right _ _))
    unfold g
    rw [ite_eq_left hv']
    exact radClip_inner (ENat.toNat_le_of_le_natCast hv) (hf.1 v)
  · intro v hv
    exact ite_eq_right hv

end E609

end

section

namespace E609

open Finset
open scoped ENat

/-- Growth by a factor of 1 + 1/q for q steps would at least double the mass. -/
private theorem weighted_growth {n q : ℕ} (hq : 0 < q) (a : ℕ → ℝ)
    {b : ℝ} (hb : 0 < b) (hstart : b ≤ a 0)
    (hend : a (q * (n + 2)) ≤ (2 ^ n + 1) * b) :
    ∃ j < q * (n + 2), (q : ℝ) * a (j + 1) ≤ (q + 1 : ℝ) * a j := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  let d := 1 + 1 / (q : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have htwo : (2 : ℝ) ≤ d ^ q := by
    calc
      (2 : ℝ) = 1 + q * (1 / (q : ℝ)) := by rw [mul_div_cancel₀ _ hq'.ne']; norm_num
      _ ≤ d ^ q := one_add_mul_le_pow (a := 1 / (q : ℝ))
        (le_trans (by norm_num : (-2 : ℝ) ≤ 0) (by positivity)) q
  by_contra! h
  have hbound : ∀ i ≤ q * (n + 2), d ^ i * b ≤ a i := by
    intro i
    induction i with
    | zero => intro _; simpa using hstart
    | succ i ih =>
      intro hi
      have hstep : d * a i ≤ a (i + 1) := by
        apply le_of_mul_le_mul_left _ hq'
        rw [← mul_assoc, show (q : ℝ) * d = q + 1 by
          unfold d
          rw [mul_add, mul_one, mul_div_cancel₀ _ hq'.ne']]
        exact (h i hi).le
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) hd.le).trans hstep
  have hp : (2 : ℝ) ^ n + 1 < d ^ (q * (n + 2)) := by
    rw [pow_mul]
    calc
      (2 : ℝ) ^ n + 1 < 2 ^ (n + 2) := by
        rw [pow_add]
        have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        linarith
      _ ≤ (d ^ q) ^ (n + 2) := pow_le_pow_left₀ (by norm_num) htwo _
  exact (not_lt_of_ge ((hbound _ le_rfl).trans hend)) (mul_lt_mul_of_pos_right hp hb)

variable {V : Type} [Fintype V]

private noncomputable def ballMass (G : SimpleGraph V) (w : V → ℝ) (x : V) (r : ℕ) :
    ℝ := ∑ v, if G.edist x v ≤ (r : ℕ∞) then w v else 0

private theorem weighted_ball (G : SimpleGraph V) {n L q : ℕ}
    (hv : Fintype.card V ≤ 2 ^ n + 1) (hq : 0 < q)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (x : V) (hx : 0 < w x)
    (hmax : ∀ v, w v ≤ w x) :
    ∃ j < q * (n + 2), (q : ℝ) * ballMass G w x (2 * L * j + 2 * L) ≤
      (q + 1 : ℝ) * ballMass G w x (2 * L * j) := by
  let a := fun j : ℕ => ballMass G w x (2 * L * j)
  have hstart : w x ≤ a 0 := by
    unfold a ballMass
    simpa using (single_le_sum
      (f := fun v => if G.edist x v ≤ ((2 * L * 0 : ℕ) : ℕ∞) then w v else 0)
      (by intro v _; split <;> simp [hw v]) (mem_univ x))
  have hend : a (q * (n + 2)) ≤ (2 ^ n + 1) * w x := by
    calc
      a (q * (n + 2)) ≤ ∑ _ : V, w x := by
        apply sum_le_sum
        intro v _
        split
        · exact hmax v
        · exact hx.le
      _ = (Fintype.card V : ℝ) * w x := by simp
      _ ≤ (2 ^ n + 1) * w x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hx.le
  obtain ⟨j, hj, hr⟩ := weighted_growth hq a hx hstart hend
  exact ⟨j, hj, by simpa only [a, Nat.mul_succ] using hr⟩

private noncomputable def outsideWeight (G : SimpleGraph V) (w : V → ℝ) (x : V) (r : ℕ)
    (v : V) : ℝ := if G.edist x v ≤ (r : ℕ∞) then 0 else w v

private theorem weighted_budget (G : SimpleGraph V) {q R T : ℕ} (hRT : R ≤ T)
    {w f g : V → ℝ} (hw : ∀ v, 0 ≤ w v) (x : V)
    (hg : ∀ v, G.edist x v ≤ (R : ℕ∞) → |g v| = 1)
    (hout : ∀ v, ¬ G.edist x v ≤ (T : ℕ∞) → g v = f v)
    (hball : (q : ℝ) * ballMass G w x T ≤ (q + 1 : ℝ) * ballMass G w x R)
    (hc : (q : ℝ) * cost (outsideWeight G w x T) f ≤ ∑ v, outsideWeight G w x T v) :
    (q : ℝ) * cost w g ≤ ∑ v, w v := by
  classical
  have hinc : (R : ℕ∞) ≤ (T : ℕ∞) := by exact_mod_cast hRT
  have hsum : (∑ v, outsideWeight G w x T v) + ballMass G w x T = ∑ v, w v := by
    unfold ballMass
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    simp only [outsideWeight]
    split <;> simp
  have hmono : ballMass G w x R ≤ ballMass G w x T := by
    apply sum_le_sum
    intro v _
    by_cases hi : G.edist x v ≤ (R : ℕ∞)
    · simp [hi, hi.trans hinc]
    · rw [ite_eq_right hi]
      split
      · exact hw v
      · exact le_rfl
  -- Only the annulus can add to the cost.
  have hcost : cost w g + ballMass G w x R ≤
      cost (outsideWeight G w x T) f + ballMass G w x T := by
    simp only [cost, ballMass, ← sum_add_distrib]
    apply sum_le_sum
    intro v _
    by_cases hi : G.edist x v ≤ (R : ℕ∞)
    · simp [hi, hi.trans hinc, hg v hi, outsideWeight]
    by_cases ho : G.edist x v ≤ (T : ℕ∞)
    · simp only [outsideWeight, ite_eq_left ho, ite_eq_right hi, ite_self, add_zero, zero_add]
      split
      · exact hw v
      · exact le_rfl
    · simp [hi, ho, hout v ho, outsideWeight]
  have hqcost := mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α := ℝ) q)
  linarith only [hc, hsum, hmono, hqcost, hball]

theorem can_smooth {V : Type} [Fintype V] (G : SimpleGraph V) {n L q m : ℕ}
    (hv : Fintype.card V ≤ 2 ^ n + 1) (hL : 0 < L) (hq : 0 < q)
    (hg : NoShort G m) (hm : 4 * L * (q * (n + 2) + 1) + 1 ≤ m) :
    CanSmooth G L q := by
  classical
  intro w hw
  -- The outer ball removes at least its positive-weight center.
  generalize he : (univ.filter fun v => 0 < w v).card = k
  induction k using Nat.strongRecOn generalizing w with
  | ind k ih =>
    by_cases hpos : (univ.filter fun v => 0 < w v).Nonempty
    · obtain ⟨x, hx, hbest⟩ := exists_max_image _ w hpos
      have hx' : 0 < w x := (mem_filter.mp hx).2
      have hmax : ∀ v, w v ≤ w x := by
        intro v
        by_cases h : 0 < w v
        · exact hbest v (mem_filter.mpr ⟨mem_univ v, h⟩)
        · exact (le_of_not_gt h).trans hx'.le
      obtain ⟨j, hj, hball⟩ := weighted_ball (L := L) G hv hq w hw x hx' hmax
      let R := 2 * L * j
      let T := R + 2 * L
      let w' := outsideWeight G w x T
      have hw' : ∀ v, 0 ≤ w' v := by
        intro v
        unfold w' outsideWeight
        split <;> simp [hw v]
      have hlt : (univ.filter fun v => 0 < w' v).card < k := by
        rw [← he]
        apply card_lt_card
        constructor
        · intro v hv'
          obtain ⟨hv₀, hp⟩ := mem_filter.mp hv'
          refine mem_filter.mpr ⟨hv₀, ?_⟩
          unfold w' outsideWeight at hp
          split at hp
          · exact (lt_irrefl _ hp).elim
          · exact hp
        · intro hsub
          have hp := (mem_filter.mp (hsub hx)).2
          simp [w', outsideWeight] at hp
      obtain ⟨f, hf, hc⟩ := ih _ hlt w' hw' rfl
      have hr : 2 * (R + 2 * L) + 1 ≤ m := by
        calc
          2 * (R + 2 * L) + 1 = 4 * L * (j + 1) + 1 := by unfold R; ring
          _ ≤ 4 * L * (q * (n + 2) + 1) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ hj.le)) _
          _ ≤ m := hm
      obtain ⟨g, hs, hin, hout⟩ := radial G hL hg hr x hf
      exact ⟨g, hs, weighted_budget G (Nat.le_add_right R (2 * L)) hw x hin hout hball hc⟩
    · have hz : ∀ v, w v = 0 := by
        intro v
        apply le_antisymm _ (hw v)
        exact le_of_not_gt fun h => hpos ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩
      refine ⟨fun _ => 0, ⟨by simp, ?_⟩, by simp [cost, hz]⟩
      intro u v _
      simp only [zero_add, abs_zero]
      positivity

end E609

end

section

namespace E609

open Finset

variable {V : Type} [Fintype V] {n L q : ℕ}

private lemma cost_filter (w f : V → ℝ) :
    cost w f = ∑ v ∈ univ.filter (fun v => |f v| ≠ 1), w v := by
  simp [cost, sum_filter, ite_not]

-- Apply the weighted bound to the indicator of the remaining vertices.
private lemma shrink_bad {G : SimpleGraph V} (h : CanSmooth G L q) (s : Finset V) :
    ∃ g : V → ℝ, Smooth G L g ∧ q * (s.filter (fun v => |g v| ≠ 1)).card ≤ s.card := by
  classical
  obtain ⟨g, hg, hc⟩ := h (fun v => if v ∈ s then 1 else 0) (by
    intro v
    split <;> norm_num)
  have hw : (∑ v : V, if v ∈ s then (1 : ℝ) else 0) = (s.card : ℝ) := by
    rw [← sum_filter]
    simp
  have hb : cost (fun v => if v ∈ s then 1 else 0) g =
      ((s.filter (fun v => |g v| ≠ 1)).card : ℝ) := by
    rw [cost_filter, ← sum_filter]
    have he : (univ.filter (fun v => |g v| ≠ 1)).filter (fun v => v ∈ s) =
        s.filter (fun v => |g v| ≠ 1) := by
      ext v
      simp [and_comm]
    rw [he]
    simp
  rw [hw, hb] at hc
  exact ⟨g, hg, by exact_mod_cast hc⟩

private lemma cover_bad {G : SimpleGraph V} (h : CanSmooth G L q) (f : V → ℝ)
    (hb : (univ.filter (fun v => |f v| ≠ 1)).card < q^2) :
    ∃ g r : V → ℝ, Smooth G L g ∧ Smooth G L r ∧
      ∀ v, |f v| = 1 ∨ |g v| = 1 ∨ |r v| = 1 := by
  let s := univ.filter (fun v => |f v| ≠ 1)
  obtain ⟨g, hg, hg'⟩ := shrink_bad h s
  let t := s.filter (fun v => |g v| ≠ 1)
  obtain ⟨r, hr, hr'⟩ := shrink_bad h t
  refine ⟨g, r, hg, hr, ?_⟩
  intro v
  by_contra! hv
  have hv' : v ∈ t.filter (fun v => |r v| ≠ 1) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hv.1⟩, hv.2.1⟩, hv.2.2⟩
  have hqt : q ≤ t.card :=
    (Nat.le_mul_of_pos_right q (card_pos.mpr ⟨v, hv'⟩)).trans hr'
  exact hb.not_ge (by rw [sq]; exact (Nat.mul_le_mul_left q hqt).trans hg')

-- Mix the current potential with a uniform weight of equal total mass.
private lemma mixed_step [Nonempty V] {G : SimpleGraph V} (h : CanSmooth G L q)
    (hbig : 2 * Fintype.card V < q^3) (w : V → ℝ) (hw : ∀ v, 0 < w v) :
    ∃ f : V → ℝ, Smooth G L f ∧
      (univ.filter (fun v => |f v| ≠ 1)).card < q^2 ∧
      (q : ℝ) * cost w f ≤ 2 * ∑ v, w v := by
  let N : ℝ := Fintype.card V
  let T := ∑ v, w v
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hT : 0 < T := sum_pos (fun v _ => hw v) univ_nonempty
  obtain ⟨f, hf, hc⟩ := h (fun v => N * w v + T)
    (fun v => (add_pos (mul_pos hN (hw v)) hT).le)
  let B := univ.filter (fun v => |f v| ≠ 1)
  have htotal : (∑ v, (N * w v + T)) = 2 * N * T := by
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    change N * T + N * T = 2 * N * T
    ring
  have hcost : cost (fun v => N * w v + T) f = N * cost w f + (B.card : ℝ) * T := by
    rw [cost_filter, cost_filter, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [htotal, hcost] at hc
  have hcf : 0 ≤ cost w f := by
    rw [cost_filter]
    exact sum_nonneg fun v _ => (hw v).le
  have hcount : (q : ℝ) * B.card ≤ 2 * N := by
    apply le_of_mul_le_mul_right _ hT
    calc
      _ = (q : ℝ) * ((B.card : ℝ) * T) := mul_assoc _ _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (mul_nonneg hN.le hcf)) (Nat.cast_nonneg q)).trans hc
  have hcount' : q * B.card ≤ 2 * Fintype.card V := by
    unfold N at hcount
    exact_mod_cast hcount
  refine ⟨f, hf, ?_, ?_⟩
  · by_contra! hge
    apply hbig.not_ge
    rw [show q^3 = q * q^2 from pow_succ' q 2]
    exact (Nat.mul_le_mul_left q hge).trans hcount'
  · apply le_of_mul_le_mul_left _ hN
    calc
      N * ((q : ℝ) * cost w f) = (q : ℝ) * (N * cost w f) := mul_left_comm _ _ _
      _ ≤ 2 * N * T := (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg B.card) hT.le))
        (Nat.cast_nonneg q)).trans hc
      _ = N * (2 * ∑ v, w v) := by change 2 * N * T = N * (2 * T); ring

private lemma choose_first [Nonempty V] (G : Fin n → SimpleGraph V)
    (h : ∀ i, CanSmooth (G i) L q) (hq : 0 < q) (hbig : 2 * Fintype.card V < q^3)
    (s : Finset (Fin n)) :
    ∃ f : Fin n → V → ℝ,
      (∀ i ∈ s, Smooth (G i) L (f i) ∧ (univ.filter (fun v => |f i v| ≠ 1)).card < q^2) ∧
      (∑ v, (q : ℝ) ^ (s.filter (fun i => |f i v| ≠ 1)).card) ≤
        Fintype.card V * (3 : ℝ)^s.card := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ => 0, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨f, hf, hp⟩ := ih
    let w := fun v => (q : ℝ) ^ (s.filter (fun j => |f j v| ≠ 1)).card
    have hw : ∀ v, 0 < w v := fun _ => pow_pos (Nat.cast_pos.mpr hq) _
    obtain ⟨a, ha, hb, hc⟩ := mixed_step (h i) hbig w hw
    let F := fun j => if j = i then a else f j
    have hold (j) (hj : j ∈ s) : F j = f j :=
      ite_eq_right (show j ≠ i from fun he => hi (he ▸ hj))
    have hnew : F i = a := ite_eq_left rfl
    refine ⟨F, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rw [hnew]
        exact ⟨ha, hb⟩
      · rw [hold j hj]
        exact hf j hj
    · have hstep (v) :
          (q : ℝ) ^ ((insert i s).filter (fun j => |F j v| ≠ 1)).card ≤
            w v + (q : ℝ) * (if |a v| = 1 then 0 else w v) := by
        have hfilter : s.filter (fun j => |F j v| ≠ 1) = s.filter (fun j => |f j v| ≠ 1) := by
          apply filter_congr
          intro j hj
          rw [hold j hj]
        have hnot : i ∉ s.filter (fun j => |f j v| ≠ 1) :=
          fun hm => hi (mem_filter.mp hm).1
        rw [filter_insert, hfilter, hnew]
        by_cases he : |a v| = 1
        · simp [he, w]
        · simpa only [ite_eq_left he, ite_eq_right he, card_insert_of_notMem hnot, pow_succ', w]
            using (le_add_of_nonneg_left (hw v).le :
              (q : ℝ) * w v ≤ w v + (q : ℝ) * w v)
      calc
        _ ≤ ∑ v, (w v + (q : ℝ) * (if |a v| = 1 then 0 else w v)) :=
          sum_le_sum fun v _ => hstep v
        _ = (∑ v, w v) + (q : ℝ) * cost w a := by
          unfold cost
          rw [sum_add_distrib, ← mul_sum]
        _ ≤ 3 * ∑ v, w v := by linarith only [hc]
        _ ≤ 3 * (Fintype.card V * (3 : ℝ)^s.card) :=
          mul_le_mul_of_nonneg_left hp (by norm_num)
        _ = _ := by rw [card_insert_of_notMem hi, pow_succ]; ring

theorem simultaneous {V : Type} [Fintype V] {n L q : ℕ} (G : Fin n → SimpleGraph V)
    (h : ∀ i, CanSmooth (G i) L q) (hq : 0 < q) (hbig : 2 * Fintype.card V < q^3)
    (hpot : Fintype.card V * 3^n < q^6) :
    ∃ f g h : Fin n → V → ℝ,
      (∀ i, Smooth (G i) L (f i) ∧ Smooth (G i) L (g i) ∧ Smooth (G i) L (h i)) ∧
      (∀ i v, |f i v| = 1 ∨ |g i v| = 1 ∨ |h i v| = 1) ∧
      ∀ v, (Finset.univ.filter (fun i : Fin n => |f i v| ≠ 1)).card ≤ 6 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, by simp [Smooth]⟩
  obtain ⟨f, hf, hp⟩ := choose_first G h hq hbig univ
  choose g r hgr using fun i => cover_bad (h i) (f i) (hf i (mem_univ i)).2
  refine ⟨f, g, r, fun i => ⟨(hf i (mem_univ i)).1, (hgr i).1, (hgr i).2.1⟩,
    fun i => (hgr i).2.2, ?_⟩
  intro v
  rw [card_univ, Fintype.card_fin] at hp
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have hpow : (q : ℝ) ^ (univ.filter (fun i => |f i v| ≠ 1)).card < (q : ℝ)^6 :=
    lt_of_le_of_lt ((single_le_sum (f := fun u => (q : ℝ) ^
      (univ.filter (fun i => |f i u| ≠ 1)).card) (fun _ _ => by positivity)
      (mem_univ v)).trans hp) (by exact_mod_cast hpot)
  exact le_of_not_gt fun hgt => hpow.not_ge (pow_le_pow_right₀ hq' hgt.le)

end E609

end

section

namespace E609

noncomputable section

private def coordZ (x y t : ℝ) : ℂ :=
  if |x| < 1 then (y : ℂ) + Complex.I * (t : ℂ) else 1

private lemma coordComplexNorm (y t : ℝ) :
    ‖(y : ℂ) + Complex.I * (t : ℂ)‖ ≤ |y| + |t| := by
  simpa only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    using norm_add_le (y : ℂ) (Complex.I * (t : ℂ))

private lemma coordZBounds {x y t : ℝ} (hy : |y| ≤ 1) (ht : |t| ≤ 1)
    (hp : |x| = 1 ∨ |y| = 1 ∨ |t| = 1) :
    1 ≤ ‖coordZ x y t‖ ∧ ‖coordZ x y t‖ ≤ 2 := by
  unfold coordZ
  split
  · rename_i hx
    refine ⟨?_, (coordComplexNorm y t).trans (by linarith)⟩
    rcases hp with he | he | he
    · exact (hx.ne he).elim
    · simpa [Complex.mul_re, he] using
        Complex.abs_re_le_norm ((y : ℂ) + Complex.I * (t : ℂ))
    · simpa [Complex.mul_im, he] using
        Complex.abs_im_le_norm ((y : ℂ) + Complex.I * (t : ℂ))
  · norm_num

private def coordD (x : ℝ) : ℝ := (1 + x)^2 + (1 - x)^2

private lemma coordDLower (x : ℝ) : 1 ≤ coordD x := by
  unfold coordD
  nlinarith [sq_nonneg x]

private def coordK (x y : ℝ) (z w : ℂ) : ℂ :=
  ((((1 + x) * (1 + y) : ℝ) : ℂ) + (((1 - x) * (1 - y) : ℝ) : ℂ) * (z / w)) /
    (coordD x : ℂ)

private lemma coordDivBound (u : ℂ) {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ‖u / w‖ ≤ ‖u‖ := by
  rw [norm_div]
  exact div_le_self (norm_nonneg _) hw

private lemma coordKNum (x y : ℝ) (z w : ℂ) :
    ‖coordK x y z w‖ ≤
      ‖(((1 + x) * (1 + y) : ℝ) : ℂ) + (((1 - x) * (1 - y) : ℝ) : ℂ) * (z / w)‖ := by
  apply coordDivBound
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (coordDLower x).trans (le_abs_self _)

private lemma coordProducts {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |(1 + x) * (1 + y)| ≤ 4 ∧ |(1 - x) * (1 - y)| ≤ 4 := by
  have h (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
      |(1 + a) * (1 + b)| ≤ 4 := by
    rw [abs_mul]
    have bound (t : ℝ) (ht : |t| ≤ 1) : |1 + t| ≤ 2 := by
      exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    exact (mul_le_mul (bound a ha) (bound b hb) (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  exact ⟨h x y hx hy, by
    simpa only [sub_eq_add_neg] using h (-x) (-y)
      (by simpa only [abs_neg] using hx) (by simpa only [abs_neg] using hy)⟩

private lemma coordKBound {x y : ℝ} {z w : ℂ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hz : ‖z‖ ≤ 2) (hw : 1 ≤ ‖w‖) : ‖coordK x y z w‖ ≤ 16 := by
  refine (coordKNum x y z w).trans ((norm_add_le _ _).trans ?_)
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  obtain ⟨hp, hq⟩ := coordProducts hx hy
  have hr := (coordDivBound z hw).trans hz
  have hb := mul_le_mul hq hr (norm_nonneg _) (by norm_num)
  linarith

private lemma coordCancel {P Q δ : ℝ} {z w : ℂ} (hd : 0 ≤ δ)
    (hPQ : |P - Q| ≤ 2 * δ) (hQ : |Q| ≤ 4)
    (hz : ‖z‖ ≤ 2) (hw : 1 ≤ ‖w‖)
    (hcase : P = 0 ∨ Q = 0 ∨ ‖z + w‖ ≤ 2 * δ) :
    ‖(P : ℂ) + (Q : ℂ) * (z / w)‖ ≤ 64 * δ := by
  rcases hcase with hP | hQ0 | hzw
  · subst P
    simp only [zero_sub, abs_neg] at hPQ
    rw [Complex.ofReal_zero, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hr := (coordDivBound z hw).trans hz
    exact (mul_le_mul hPQ hr (norm_nonneg _) (by positivity)).trans (by linarith)
  · subst Q
    rw [sub_zero] at hPQ
    rw [Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs]
    linarith
  · have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
    have heq : (P : ℂ) + (Q : ℂ) * (z / w) =
        ((P - Q : ℝ) : ℂ) + (Q : ℂ) * ((z + w) / w) := by
      rw [Complex.ofReal_sub, add_div, div_self hw0]
      ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hr := (coordDivBound (z + w) hw).trans hzw
    have hb := mul_le_mul hQ hr (norm_nonneg _) (by norm_num)
    linarith

private lemma coordKEdge {x y a b c d δ : ℝ} (hd : 0 ≤ δ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hxy : |x + y| ≤ δ)
    (hab : |a + b| ≤ δ) (hcd : |c + d| ≤ δ)
    (hz : ‖coordZ x a c‖ ≤ 2) (hw : 1 ≤ ‖coordZ y b d‖) :
    ‖coordK x y (coordZ x a c) (coordZ y b d)‖ ≤ 64 * δ := by
  refine (coordKNum _ _ _ _).trans
    (coordCancel hd ?_ (coordProducts hx hy).2 hz hw ?_)
  · rw [show (1 + x) * (1 + y) - (1 - x) * (1 - y) = 2 * (x + y) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hxy (by norm_num)
  · rcases hx.lt_or_eq with h1 | h1
    · rcases hy.lt_or_eq with h2 | h2
      · right
        right
        have eq : coordZ x a c + coordZ y b d =
            ((a + b : ℝ) : ℂ) + Complex.I * ((c + d : ℝ) : ℂ) := by
          simp only [coordZ, ite_eq_left h1, ite_eq_left h2, Complex.ofReal_add]
          ring
        rw [eq]
        exact (coordComplexNorm _ _).trans (by linarith)
      · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h2 with hp | hp <;> simp [hp]
    · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h1 with hp | hp <;> simp [hp]

private lemma coordKDiag (x : ℝ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    coordK x x z z = 1 := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hd : (coordD x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (lt_of_lt_of_le zero_lt_one (coordDLower x)))
  unfold coordK
  rw [div_self hz0, mul_one, ← Complex.ofReal_add]
  rw [show (1 + x) * (1 + x) + (1 - x) * (1 - x) = coordD x by
    simp only [coordD, pow_two]]
  exact div_self hd

private def coordLeft (x : ℝ) (z : ℂ) (j : Bool) : ℂ :=
  if j then (((1 + x : ℝ) : ℂ) / (coordD x : ℂ))
  else (((1 - x : ℝ) : ℂ) * z / (coordD x : ℂ))

private def coordRight (y : ℝ) (w : ℂ) (j : Bool) : ℂ :=
  if j then ((1 + y : ℝ) : ℂ)
  else (((1 - y : ℝ) : ℂ) / w)

private lemma coordFactor (x y : ℝ) (z w : ℂ) :
    (∑ j : Bool, coordLeft x z j * coordRight y w j) = coordK x y z w := by
  rw [Fintype.sum_bool]
  simp only [coordLeft, coordRight, coordK, Bool.false_eq_true, ite_false, ite_true,
    Complex.ofReal_mul]
  ring

theorem coordinate {V : Type} (G : SimpleGraph V) {L : ℕ} (hL : 0 < L)
    (f g h : V → ℝ) (hf : Smooth G L f) (hg : Smooth G L g) (hh : Smooth G L h)
    (hp : ∀ x, |f x| = 1 ∨ |g x| = 1 ∨ |h x| = 1) :
    ∃ a b : V → Bool → ℂ, let K (u v : V) := ∑ j : Bool, a u j * b v j;
      (∀ u, K u u = 1) ∧ (∀ u v, ‖K u v‖ ≤ 16) ∧
      (∀ u v, |f u| = 1 → |f v| = 1 → K u v = 0 ∨ K u v = 1) ∧
      (∀ u v, f u = 1 → f v = -1 → K u v = 0) ∧
      (∀ u v, f u = -1 → f v = 1 → K u v = 0) ∧
      ∀ u v, G.Adj u v → ‖K u v‖ ≤ 64/(L : ℝ) := by
  let z (u : V) := coordZ (f u) (g u) (h u)
  have hz (u : V) : 1 ≤ ‖z u‖ ∧ ‖z u‖ ≤ 2 :=
    coordZBounds (hg.1 u) (hh.1 u) (hp u)
  refine ⟨fun u => coordLeft (f u) (z u), fun v => coordRight (f v) (z v), ?_⟩
  simp only [coordFactor]
  refine ⟨fun u => coordKDiag _ (hz u).1,
    fun u v => coordKBound (hf.1 u) (hf.1 v) (hz u).2 (hz v).1, ?_, ?_, ?_, ?_⟩
  · intro u v hu hv
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hu with hu | hu <;>
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hv with hv | hv <;>
      norm_num [coordK, coordD, z, coordZ, hu, hv]
  · intro u v hu hv
    norm_num [coordK, hu, hv]
  · intro u v hu hv
    norm_num [coordK, hu, hv]
  · intro u v huv
    have hδ : 0 ≤ 1 / (L : ℝ) := by positivity
    simpa only [mul_one_div] using
      coordKEdge hδ (hf.1 u) (hf.1 v) (hf.2 u v huv)
        (hg.2 u v huv) (hh.2 u v huv) (hz u).2 (hz v).1

end

end E609

end

section

namespace E609
open scoped Classical
open Finset

private theorem sparse_ramsey {V : Type} {n : ℕ} (G : Fin n → SimpleGraph V)
    (tri : ∀ i x y z, (G i).Adj x y → (G i).Adj y z → (G i).Adj z x → False)
    (k : ℕ) (t : Finset (Fin n)) (ht : t.card ≤ 12) (hk : t.card ≤ k)
    (s : Finset V)
    (hc : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∃ i ∈ t, (G i).Adj a b) :
    s.card ≤ 13 ^ k := by
  induction k generalizing t s with
  | zero =>
    rw [pow_zero, card_le_one]
    intro a ha b hb
    by_contra h
    obtain ⟨i, hi, _⟩ := hc a ha b hb h
    have hpos : 0 < t.card := card_pos.mpr ⟨i, hi⟩
    omega
  | succ k ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    let N := fun i => s.filter fun b => (G i).Adj a b
    have sub : s.erase a ⊆ t.biUnion N := by
      intro b hb
      obtain ⟨hne, hmem⟩ := mem_erase.mp hb
      obtain ⟨i, hi, hab⟩ := hc a ha b hmem (Ne.symm hne)
      exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hmem, hab⟩⟩
    have small : ∀ i ∈ t, (N i).card ≤ 13 ^ k := by
      intro i hi
      have he := card_erase_add_one hi
      apply ih (t.erase i) (by omega) (by omega) (N i)
      intro b hb c hc' hbc
      obtain ⟨hb', hab⟩ := mem_filter.mp hb
      obtain ⟨hc'', hac⟩ := mem_filter.mp hc'
      obtain ⟨j, hj, hjbc⟩ := hc b hb' c hc'' hbc
      refine ⟨j, mem_erase.mpr ⟨?_, hj⟩, hjbc⟩
      intro hji
      subst j
      exact tri i a b c hab hjbc hac.symm
    calc
      s.card = (s.erase a).card + 1 := (card_erase_add_one ha).symm
      _ ≤ (t.biUnion N).card + 1 := Nat.add_le_add_right (card_le_card sub) _
      _ ≤ t.card * 13 ^ k + 1 := Nat.add_le_add_right (card_biUnion_le_card_mul t N (13 ^ k) small) _
      _ ≤ 12 * 13 ^ k + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ ht) _
      _ ≤ 13 ^ (k+1) := by
        rw [pow_succ]
        have : 0 < 13 ^ k := by positivity
        omega

private noncomputable def sparse_indices {n : ℕ} (g : Fin 6 → Option (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => ∃ a, g a = some i

private theorem sparse_indices_card {n : ℕ} (g : Fin 6 → Option (Fin n)) :
    (sparse_indices g).card ≤ 6 := by
  calc
    (sparse_indices g).card ≤ (univ.image g).card := by
      apply card_le_card_of_injOn some
      · intro i hi
        change i ∈ (univ.filter fun j => ∃ a, g a = some j) at hi
        obtain ⟨a, ha⟩ := (mem_filter.mp hi).2
        exact mem_image.mpr ⟨a, mem_univ a, ha⟩
      · intro i _ j _ h
        exact Option.some.inj h
    _ ≤ (univ : Finset (Fin 6)).card := card_image_le
    _ = 6 := by simp

private theorem sparse_indices_cover {n : ℕ} (s : Finset (Fin n)) (h : s.card ≤ 6) :
    ∃ g : Fin 6 → Option (Fin n), s ⊆ sparse_indices g := by
  have hcard : Fintype.card s ≤ Fintype.card (Fin 6) := by simpa using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let g := Function.extend e (fun i : s => some i.val) (fun _ => none)
  refine ⟨g, ?_⟩
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, e ⟨i, hi⟩, ?_⟩
  exact e.injective.extend_apply _ _ ⟨i, hi⟩

theorem sparse {V : Type} [Fintype V] {n : ℕ} (G : Fin n → SimpleGraph V)
    (cov : ∀ x y, x ≠ y → ∃ i, (G i).Adj x y)
    (tri : ∀ i x y z, (G i).Adj x y → (G i).Adj y z → (G i).Adj z x → False)
    (f : Fin n → V → ℝ) (K : Fin n → V → V → ℂ)
    (pole : ∀ i x y, |f i x| = 1 → |f i y| = 1 → K i x y ≠ 0 → f i x = f i y)
    (same : ∀ i x y, |f i x| = 1 → f i x = f i y → ¬ (G i).Adj x y)
    (rare : ∀ v, (Finset.univ.filter (fun i : Fin n => |f i v| ≠ 1)).card ≤ 6) (x : V) :
    (Finset.univ.filter (fun y => (∏ i, K i x y) ≠ 0)).card ≤
      (n+1)^6 * 13^13 := by
  let bad := fun v => univ.filter fun i : Fin n => |f i v| ≠ 1
  let S := univ.filter fun y => (∏ i, K i x y) ≠ 0
  let cell := fun g : Fin 6 → Option (Fin n) =>
    S.filter fun y => bad y ⊆ sparse_indices g
  have sub : S ⊆ univ.biUnion cell := by
    intro y hy
    obtain ⟨g, hg⟩ := sparse_indices_cover (bad y) (rare y)
    exact mem_biUnion.mpr ⟨g, mem_univ _, mem_filter.mpr ⟨hy, hg⟩⟩
  have bound : ∀ g ∈ univ, (cell g).card ≤ 13^13 := by
    intro g _
    let t := bad x ∪ sparse_indices g
    have ht : t.card ≤ 12 := (card_union_le _ _).trans
      (Nat.add_le_add (rare x) (sparse_indices_card g))
    apply sparse_ramsey G tri 13 t ht (by omega)
    intro y hy z hz hyz
    obtain ⟨i, hi⟩ := cov y z hyz
    refine ⟨i, ?_, hi⟩
    by_contra hit
    have hx : |f i x| = 1 := by
      by_contra hn
      exact hit (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hn⟩))
    have agree : ∀ v ∈ cell g, |f i v| = 1 ∧ f i x = f i v := by
      intro v hv
      obtain ⟨hS, hbad⟩ := mem_filter.mp hv
      have hp : |f i v| = 1 := by
        by_contra hn
        exact hit (mem_union_right _ (hbad (mem_filter.mpr ⟨mem_univ _, hn⟩)))
      exact ⟨hp, pole i x v hx hp (prod_ne_zero_iff.mp (mem_filter.mp hS).2 i (mem_univ _))⟩
    obtain ⟨hy1, hxy⟩ := agree y hy
    exact same i y z hy1 (hxy.symm.trans (agree z hz).2) hi
  calc
    S.card ≤ (univ.biUnion cell).card := card_le_card sub
    _ ≤ (univ : Finset (Fin 6 → Option (Fin n))).card * 13^13 :=
      card_biUnion_le_card_mul univ cell (13 ^ 13) bound
    _ = (n+1)^6 * 13^13 := by simp

end E609

end

section

/-!
A strictly diagonally dominant matrix on V is nonsingular. If it comes
from a product of n kernels, each expressed as a sum of two separated
products, expansion bounds its rank by 2^n.
-/

open Finset
open scoped Classical

namespace E609

variable {V : Type} [Fintype V]

private theorem trivial_kernel (P : V → V → ℂ)
    (diag : ∀ v, P v v = 1)
    (small : ∀ v, (∑ w ∈ univ.erase v, ‖P v w‖) < 1)
    (z : V → ℂ) (hz : ∀ v, ∑ w, P v w * z w = 0) : ∀ v, z v = 0 := by
  by_contra! h
  obtain ⟨w,hw⟩ := h
  obtain ⟨v,-,hv⟩ := exists_max_image univ (fun i => ‖z i‖) ⟨w,mem_univ _⟩
  have hp : 0 < ‖z v‖ := (norm_pos_iff.mpr hw).trans_le (hv w (mem_univ _))
  have hs := hz v
  rw [← sum_erase_add _ _ (mem_univ v), diag, one_mul] at hs
  have he : ∑ u ∈ univ.erase v, P v u * z u = -z v := eq_neg_of_add_eq_zero_left hs
  apply (lt_irrefl ‖z v‖)
  calc
    ‖z v‖ = ‖∑ u ∈ univ.erase v, P v u * z u‖ := by rw [he, norm_neg]
    _ ≤ ∑ u ∈ univ.erase v, ‖P v u * z u‖ := norm_sum_le _ _
    _ ≤ ∑ u ∈ univ.erase v, ‖P v u‖ * ‖z v‖ := by
      apply sum_le_sum
      intro u _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hv u (mem_univ _)) (norm_nonneg _)
    _ = (∑ u ∈ univ.erase v, ‖P v u‖) * ‖z v‖ := (sum_mul _ _ _).symm
    _ < 1 * ‖z v‖ := mul_lt_mul_of_pos_right (small v) hp
    _ = ‖z v‖ := one_mul _

theorem product_rank {n : ℕ} (a b : Fin n → V → Bool → ℂ)
    (P : V → V → ℂ)
    (rep : ∀ x y, P x y = ∏ i, ∑ j, a i x j * b i y j)
    (diag : ∀ v, P v v = 1)
    (small : ∀ v, (∑ w ∈ univ.erase v, ‖P v w‖) < 1) :
    Fintype.card V ≤ 2^n := by
  let A : V → (Fin n → Bool) → ℂ := fun x s => ∏ i, a i x (s i)
  let B : V → (Fin n → Bool) → ℂ := fun y s => ∏ i, b i y (s i)
  have hsum (x y : V) : P x y = ∑ s, A x s * B y s := by
    rw [rep, Fintype.prod_sum]
    apply sum_congr rfl
    intro s _
    exact prod_mul_distrib
  have hli : LinearIndependent ℂ B := by
    rw [Fintype.linearIndependent_iff]
    intro z hz
    apply trivial_kernel P diag small z
    intro v
    calc
      _ = ∑ w, ∑ s, A v s * (z w * B w s) := by
        apply sum_congr rfl
        intro w _
        rw [hsum, sum_mul]
        apply sum_congr rfl
        intro s _
        ring
      _ = ∑ s, A v s * (∑ w, z w * B w s) := by
        rw [sum_comm]
        exact sum_congr rfl fun s _ => (mul_sum _ _ _).symm
      _ = 0 := by
        apply sum_eq_zero
        intro s _
        have h := congrFun hz s
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
        rw [h,mul_zero]
  simpa only [Module.finrank_pi, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] using hli.fintype_card_le_finrank

end E609

end

section

open Filter

namespace E609

def rowCount (n : ℕ) : ℕ := (n + 1)^6 * 13^13
def width (n : ℕ) : ℕ := rowCount n * 16^12 * 64 + 1
def scale (n : ℕ) : ℕ := 2^(9*n/20)
def cutoff (n : ℕ) : ℕ := 4 * width n * (scale n * (n+2) + 1) + 1

lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
lemma width_two (n : ℕ) : 2 ≤ width n := by
  have hp : 0 < rowCount n * 16^12 * 64 := by unfold rowCount; positivity
  exact Nat.succ_le_succ hp

theorem parameters {n : ℕ} (hn : 100 ≤ n) :
    2 * (2^n + 1) < (scale n)^3 ∧ (2^n + 1) * 3^n < (scale n)^6 := by
  have hn1 : 2^n + 1 ≤ (2 : ℕ)^(n+1) := by
    rw [pow_succ]
    have h : 0 < (2 : ℕ)^n := by positivity
    omega
  constructor
  · calc
      _ ≤ 2 * 2^(n+1) := Nat.mul_le_mul_left _ hn1
      _ = 2^(n+2) := by rw [mul_comm, pow_succ 2 (n+1)]
      _ < (scale n)^3 := by
        unfold scale
        rw [← pow_mul]
        exact pow_lt_pow_right₀ (by norm_num) (by omega)
  · have h5 : ((2^n + 1) * 3^n : ℕ)^5 < ((scale n)^6)^5 := by
      calc
        _ ≤ (2^(n+1) * 3^n)^5 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hn1) _
        _ = 2^5 * (6^5)^n := by
          rw [pow_succ 2 n, mul_comm (2^n) 2, mul_assoc, ← mul_pow, mul_pow, ← pow_mul (2*3) n 5,
            Nat.mul_comm n 5, pow_mul (2*3) 5 n, show (2:ℕ)*3 = 6 by norm_num]
        _ ≤ 2^5 * (2^13)^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
        _ = 2^(5+13*n) := by rw [pow_add, pow_mul]
        _ < ((scale n)^6)^5 := by
          unfold scale
          rw [← pow_mul, ← pow_mul]
          exact pow_lt_pow_right₀ (by norm_num) (by omega)
    exact lt_of_not_ge (fun h => h5.not_ge (Nat.pow_le_pow_left h 5))

private def coeff : ℕ := 64 * (13^13 * 16^12 * 64) + 1

private theorem bound {n : ℕ} (hn : 1 ≤ n) :
    cutoff n ≤ ((16 * coeff + 1) * n^7) * scale n := by
  have hw : width n ≤ coeff * n^6 := by
    have hh := Nat.pow_le_pow_left (show n+1 ≤ 2*n by omega) 6
    have h1 : 1 ≤ n^6 := Nat.one_le_pow _ _ hn
    unfold width rowCount coeff
    calc
      _ ≤ (2*n)^6 * 13^13 * 16^12 * 64 + n^6 := by gcongr
      _ = _ := by ring
  have hs := scale_pos n
  have he : scale n * (n+2) + 1 ≤ 4*n*scale n := by
    have ht := Nat.mul_le_mul_left (scale n) (show n+3 ≤ 4*n by omega)
    nlinarith
  have h1 : 1 ≤ n^7 * scale n := Nat.succ_le_of_lt (by positivity)
  unfold cutoff
  calc
    _ ≤ 4 * (coeff * n^6) * (4*n*scale n) + n^7 * scale n := by gcongr
    _ = _ := by ring

theorem eventual_bound :
    ∀ᶠ n : ℕ in atTop, (cutoff n : ℝ) ≤ 2 ^ ((19/40 : ℝ) * (n : ℝ)) := by
  let C : ℝ := ↑(16 * coeff + 1)
  have hc : 0 < C := by unfold C; positivity
  have hr : 1 < (2 : ℝ) ^ (1/40 : ℝ) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  have hlim := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 7 hr
  filter_upwards [hlim.bound (show 0 < C⁻¹ by positivity), eventually_ge_atTop 1] with n hn hn1
  simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (n:ℝ)^7 by positivity),
    abs_of_nonneg (show 0 ≤ ((2:ℝ)^(1/40 : ℝ))^n by positivity)] at hn
  have hpoly : C * (n:ℝ)^7 ≤ (2:ℝ)^((1/40 : ℝ)*(n:ℝ)) := by
    rw [Real.rpow_mul_natCast (by norm_num)]
    exact (le_inv_mul_iff₀ hc).mp hn
  have hq : (scale n : ℝ) ≤ (2:ℝ)^((9/20 : ℝ)*(n:ℝ)) := by
    unfold scale
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hh : ((9*n/20 : ℕ) : ℝ) * 20 ≤ 9*(n:ℝ) := by
      exact_mod_cast (show 9*n/20 * 20 ≤ 9*n by omega)
    linarith
  calc
    _ ≤ C * (n : ℝ)^7 * scale n := by
      unfold C
      exact_mod_cast bound hn1
    _ ≤ 2^((1/40 : ℝ)*(n:ℝ)) * 2^((9/20 : ℝ)*(n:ℝ)) :=
      mul_le_mul hpoly hq (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring

end E609

end

section

open Finset
open scoped Classical

namespace E609

variable {V : Type} {n : ℕ}

/-- Absolute value control for a bounded family of complex factors. -/
private lemma prod_sixteen (g : Fin n → ℂ) (hb : ∀ i, ‖g i‖ ≤ 16) (s : Finset (Fin n)) :
    ‖∏ i ∈ s, g i‖ ≤ (16 : ℝ)^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [prod_insert h, norm_mul, card_insert_of_notMem h, pow_succ']
    exact mul_le_mul (hb a) ih (norm_nonneg _) (by norm_num)

private lemma bound_entry (K : Fin n → V → V → ℂ) (f : Fin n → V → ℝ)
    (hb : ∀ i u v, ‖K i u v‖ ≤ 16)
    (ha : ∀ i u v, |f i u| = 1 → |f i v| = 1 → K i u v = 0 ∨ K i u v = 1)
    (rare : ∀ v, (univ.filter (fun i : Fin n => |f i v| ≠ 1)).card ≤ 6)
    (x y : V) (hne : (∏ i, K i x y) ≠ 0)
    (j : Fin n) (hedge : ‖K j x y‖ ≤ 64 / (width n : ℝ)) :
    ‖∏ i, K i x y‖ ≤ 16^12 * (64 / (width n : ℝ)) := by
  let B (v : V) := univ.filter (fun i : Fin n => |f i v| ≠ 1)
  let D := (B x ∪ B y).erase j
  have hd : D.card ≤ 12 :=
    card_erase_le.trans ((card_union_le _ _).trans (Nat.add_le_add (rare x) (rare y)))
  have he : (∏ i ∈ D, K i x y) = ∏ i ∈ univ.erase j, K i x y := by
    apply prod_subset (erase_subset_erase _ (subset_univ _))
    intro i hi h
    have h' : i ∉ B x ∪ B y := fun h' => h (mem_erase.mpr ⟨(mem_erase.mp hi).1,h'⟩)
    simp only [B,mem_union,mem_filter,mem_univ,true_and,not_or,not_not] at h'
    exact (ha i x y h'.1 h'.2).resolve_left
      (fun hzero => hne (prod_eq_zero (mem_univ i) hzero))
  rw [← prod_erase_mul _ _ (mem_univ j), ← he, norm_mul]
  have hD := (prod_sixteen (fun i => K i x y) (fun i => hb i x y) D).trans
    (pow_le_pow_right₀ (by norm_num) hd)
  exact mul_le_mul hD hedge (norm_nonneg _) (by positivity)

/-- All nonzero entries off the diagonal have a small factor from their
edge color. Only the exceptional first coordinates can enlarge it. -/
theorem rows_small [Fintype V] (K : Fin n → V → V → ℂ) (f : Fin n → V → ℝ)
    (hb : ∀ i u v, ‖K i u v‖ ≤ 16)
    (ha : ∀ i u v, |f i u| = 1 → |f i v| = 1 → K i u v = 0 ∨ K i u v = 1)
    (rare : ∀ v, (univ.filter (fun i : Fin n => |f i v| ≠ 1)).card ≤ 6)
    (hedge : ∀ x y, x ≠ y → ∃ j, ‖K j x y‖ ≤ 64 / (width n : ℝ))
    (hrow : ∀ x, (univ.filter (fun y : V => (∏ i, K i x y) ≠ 0)).card ≤ rowCount n)
    (x : V) : (∑ y ∈ univ.erase x, ‖∏ i, K i x y‖) < 1 := by
  let S := (univ.erase x).filter (fun y => (∏ i, K i x y) ≠ 0)
  have hS : S.card ≤ rowCount n :=
    (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hrow x)
  have he : (∑ y ∈ S, ‖∏ i, K i x y‖) = ∑ y ∈ univ.erase x, ‖∏ i, K i x y‖ :=
    sum_filter_of_ne fun _ _ h => norm_ne_zero_iff.mp h
  have hh : 0 < (width n : ℝ) := by exact_mod_cast (show 0 < width n from lt_of_lt_of_le (by decide) (width_two n))
  rw [← he]
  calc
    _ ≤ ∑ _y ∈ S, (16:ℝ)^12 * (64 / width n) := by
      apply sum_le_sum
      intro y hy
      obtain ⟨hy,hxy⟩ := mem_filter.mp hy
      obtain ⟨j,hj⟩ := hedge x y (mem_erase.mp hy).1.symm
      exact bound_entry K f hb ha rare x y hxy j hj
    _ = (S.card : ℝ) * (16^12 * (64 / width n)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (rowCount n : ℝ) * (16^12 * (64 / width n)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)
    _ < 1 := by
      rw [← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hh, one_mul, ← mul_assoc]
      unfold width
      push_cast
      linarith

end E609

end

section

open Finset Filter
open scoped Classical

namespace E609

variable {V : Type} {n : ℕ}

private lemma small_edge {G : SimpleGraph V} {f : V → ℝ}
    (hf : Smooth G (width n) f) {x y : V} (he : G.Adj x y) :
    |f x + f y| ≤ 1/2 := by
  have hw : (2 : ℝ) ≤ width n := by exact_mod_cast width_two n
  exact (hf.2 x y he).trans (one_div_le_one_div_of_le (by norm_num) hw)

private lemma triangle_small {G : SimpleGraph V} {f : V → ℝ}
    (hf : Smooth G (width n) f) {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) : |f x| ≠ 1 := by
  have hx := abs_le.mp (small_edge hf hxy)
  have hy := abs_le.mp (small_edge hf hyz)
  have hz := abs_le.mp (small_edge hf hzx)
  exact ne_of_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)

private lemma sign_cases {t : ℝ} (h : |t| = 1) : t = 1 ∨ t = -1 := by
  rcases le_total 0 t with ht|ht
  · exact Or.inl ((abs_of_nonneg ht).symm.trans h)
  · have := (abs_of_nonpos ht).symm.trans h
    exact Or.inr (by linarith)

theorem card_bound [Fintype V] (G : Fin n → SimpleGraph V)
    (cov : ∀ x y, x ≠ y → ∃ i, (G i).Adj x y)
    (hs : ∀ i, CanSmooth (G i) (width n) (scale n))
    (hbig : 2 * Fintype.card V < (scale n)^3)
    (hpot : Fintype.card V * 3^n < (scale n)^6) : Fintype.card V ≤ 2^n := by
  obtain ⟨f,g,h,hsmooth,hp,hr⟩ := simultaneous G hs (scale_pos n) hbig hpot
  have tri (i : Fin n) (x y z : V) (h₁ : (G i).Adj x y)
      (h₂ : (G i).Adj y z) (h₃ : (G i).Adj z x) : False := by
    obtain ⟨hf,hg,hh⟩ := hsmooth i
    rcases hp i x with e|e|e
    · exact triangle_small hf h₁ h₂ h₃ e
    · exact triangle_small hg h₁ h₂ h₃ e
    · exact triangle_small hh h₁ h₂ h₃ e
  have hw : 0 < width n := (show 0 < 2 by norm_num).trans_le (width_two n)
  choose a b hk using (fun i => coordinate (G i) hw (f i) (g i) (h i)
    (hsmooth i).1 (hsmooth i).2.1 (hsmooth i).2.2 (hp i))
  let K (i : Fin n) (x y : V) := ∑ j, a i x j * b i y j
  have hd (i : Fin n) (x : V) : K i x x = 1 := (hk i).1 x
  have hb (i : Fin n) (x y : V) : ‖K i x y‖ ≤ 16 := (hk i).2.1 x y
  have ha (i : Fin n) (x y : V) (hx : |f i x| = 1) (hy : |f i y| = 1) :
      K i x y = 0 ∨ K i x y = 1 := (hk i).2.2.1 x y hx hy
  have pole (i : Fin n) (x y : V) (hx : |f i x| = 1) (hy : |f i y| = 1)
      (hne : K i x y ≠ 0) : f i x = f i y := by
    rcases sign_cases hx with h₁|h₁ <;> rcases sign_cases hy with h₂|h₂
    · exact h₁.trans h₂.symm
    · exact (hne ((hk i).2.2.2.1 x y h₁ h₂)).elim
    · exact (hne ((hk i).2.2.2.2.1 x y h₁ h₂)).elim
    · exact h₁.trans h₂.symm
  have same (i : Fin n) (x y : V) (hx : |f i x| = 1) (he : f i x = f i y) :
      ¬ (G i).Adj x y := by
    intro hxy
    have hh := abs_le.mp (small_edge (hsmooth i).1 hxy)
    rcases sign_cases hx with he'|he' <;> linarith
  have hedge (x y : V) (hxy : x ≠ y) : ∃ i, ‖K i x y‖ ≤ 64 / (width n : ℝ) := by
    obtain ⟨i,hi⟩ := cov x y hxy
    exact ⟨i,(hk i).2.2.2.2.2 x y hi⟩
  exact product_rank a b (fun x y => ∏ i, K i x y) (fun _ _ => rfl)
    (fun x => prod_eq_one fun i _ => hd i x)
    (rows_small K f hb ha hr hedge (sparse G cov tri f K pole same hr))

/-- Every coloring on the prescribed number of vertices contains an odd
cycle of length at most the explicit cutoff. -/
theorem short_cycle (hn : 100 ≤ n) (G : Fin n → SimpleGraph (Fin (2^n+1)))
    (cov : ∀ x y, x ≠ y → ∃ i, (G i).Adj x y) :
    ∃ i x, ∃ p : (G i).Walk x x, p.IsCycle ∧ Odd p.length ∧ p.length ≤ cutoff n := by
  by_contra no
  have hns (i : Fin n) : NoShort (G i) (cutoff n) := by
    intro x p hc ho hl
    exact no ⟨i,x,p,hc,ho,hl⟩
  have hs (i : Fin n) : CanSmooth (G i) (width n) (scale n) :=
    can_smooth (n := n) (G i) (by simp) (lt_of_lt_of_le (by norm_num) (width_two n))
      (scale_pos n) (hns i) le_rfl
  have hb := card_bound G cov hs (by simpa using (parameters hn).1)
    (by simpa using (parameters hn).2)
  rw [Fintype.card_fin] at hb
  exact Nat.not_succ_le_self _ hb

end E609

end

theorem Conjectures.Erdos.P609 : ((
letI := Classical.propDecidable;
let mono (n : ℕ) (c : Sym2 (Fin (2 ^ n + 1)) → Fin n) (i : Fin n) :
    SimpleGraph (Fin (2 ^ n + 1)) := SimpleGraph.fromRel (fun u v => c s(u, v) = i);
let hasOddCycleLe (n m : ℕ) (c : Sym2 (Fin (2 ^ n + 1)) → Fin n) : Prop :=
  ∃ (i : Fin n) (u : Fin (2 ^ n + 1)) (p : (mono n c i).Walk u u),
    p.IsCycle ∧ Odd p.length ∧ p.length ≤ m;
let f (n : ℕ) : ℕ := sInf {m : ℕ | ∀ c : Sym2 (Fin (2 ^ n + 1)) → Fin n, hasOddCycleLe n m c};
∃ c : ℝ, c < 1 / 2 ∧ ∀ᶠ n : ℕ in Filter.atTop, (f n : ℝ) ≤ 2 ^ (c * (n : ℝ))
)) := by
  classical
  refine ⟨19/40, by norm_num, ?_⟩
  filter_upwards [E609.eventual_bound, Filter.eventually_ge_atTop 100] with n hb hn
  apply le_trans _ hb
  apply Nat.cast_le.mpr
  apply Nat.sInf_le
  intro c
  apply E609.short_cycle hn (fun i => SimpleGraph.fromRel
    (fun u v : Fin (2^n+1) => c s(u,v) = i))
  intro x y h
  exact ⟨c s(x,y), (SimpleGraph.fromRel_adj _ _ _).mpr ⟨h,Or.inl rfl⟩⟩
