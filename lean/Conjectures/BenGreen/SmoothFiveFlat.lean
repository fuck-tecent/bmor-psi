import Mathlib

-- Rotate all complex coordinates by a fifth root of unity.
-- On the sup norm sphere each equatorial inclusion contracts in the next
-- complex coordinate. The prism identity below implements these contractions
-- on functions of ordered tuples, with no regularity required of the functions.
noncomputable section
namespace FF
open Finset
open scoped Classical

abbrev G := ZMod 5
abbrev X := Fin 9 → ℂ
abbrev Co := List X → G

def rot (g : G) (x : X) : X := (ZMod.stdAddChar g : ℂ) • x

def R (i : ℕ) : Set X := {x | ‖x‖ = 1 ∧ ∀ j : Fin 9, i ≤ j.val → x j = 0}

def Fine (i : ℕ) (r : ℝ) (l : List X) : Prop :=
  (∀ x ∈ l, x ∈ R i) ∧ ∀ x ∈ l, ∀ y ∈ l, dist x y < r

def OrbitLaw : Prop :=
  ∀ F : X → Fin 2 → ℝ, ContinuousOn F {x : X | ‖x‖ = 1} →
    ∃ x : X, ‖x‖ = 1 ∧ ∀ g : G, F (rot g x) = F x

def d (f : Co) : Co
  | [] => 0
  | a :: l => f l - d (fun w => f (a :: w)) l

theorem d_sub (f g : Co) (l : List X) : d (f-g) l = d f l - d g l := by
  induction l generalizing f g with
  | nil => simp [d]
  | cons a l ih =>
    rw [d, d, d]
    have h := ih (fun w => f (a :: w)) (fun w => g (a :: w))
    change d (fun w => (f-g) (a::w)) l = _ at h
    rw [h, Pi.sub_apply]
    abel

theorem rot_zero (x : X) : rot 0 x = x := by
  simp [rot, AddChar.map_zero_eq_one]

theorem rot_norm (g : G) (x : X) : ‖rot g x‖ = ‖x‖ := by
  rw [rot, norm_smul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]

theorem rot_add (g h : G) (x : X) : rot (g+h) x = rot g (rot h x) := by
  rw [rot, AddChar.map_add_eq_mul, mul_smul]
  rfl

theorem rot_dist (g : G) (x y : X) : dist (rot g x) (rot g y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, rot, rot, ← smul_sub]
  exact rot_norm g _

end FF
end

-- Alternating deletion of vertices and the action on tuples.
noncomputable section
namespace FF
open Finset
open scoped Classical

theorem d_zero (l : List X) : d 0 l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => change (0 : G) - d 0 l = 0; rw [ih,sub_zero]

theorem d_add (f g : Co) (l : List X) : d (f+g) l = d f l + d g l := by
  induction l generalizing f g with
  | nil => simp [d]
  | cons a l ih =>
    rw [d, d, d]
    have h := ih (fun w => f (a :: w)) (fun w => g (a :: w))
    change d (fun w => (f+g) (a::w)) l = _ at h
    rw [h, Pi.add_apply]
    abel

theorem d_sum {α : Type} (s : Finset α) (F : α → Co) (l : List X) :
    d (∑ g ∈ s, F g) l = ∑ g ∈ s, d (F g) l := by
  induction s using Finset.induction_on with
  | empty => simp [d_zero]
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, d_add, ih]

theorem d_d (f : Co) (l : List X) : d (d f) l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [d]
    change d f l - d (f - d (fun w => f (a::w))) l = 0
    rw [d_sub, ih, sub_zero, sub_self]

theorem d_agree {f g : Co} (l : List X)
    (h : ∀ t : List X, t ⊆ l → t.length + 1 = l.length → f t = g t) :
    d f l = d g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    rw [d, d, h l (List.subset_cons_of_subset a (List.Subset.refl _)) rfl]
    congr 1
    apply ih
    intro t ht hl
    apply h (a::t) (List.cons_subset_cons a ht)
    simp [hl]

theorem d_const_two (c : G) (l : List X) (hl : l.length = 2) :
    d (fun _ => c) l = 0 := by
  match l with
  | [] => simp at hl
  | [_] => simp at hl
  | [_,_] => simp [d]
  | _::_::_::_ => simp at hl

def tr (g : G) (l : List X) : List X := l.map (rot g)
def pull (g : G) (f : Co) : Co := fun l => f (tr g l)
theorem tr_zero (l : List X) : tr 0 l = l := by simp [tr, show rot 0 = id from funext rot_zero]

theorem tr_tr (g h : G) (l : List X) : tr g (tr h l) = tr (g+h) l := by
  simp only [tr,List.map_map,show rot g ∘ rot h = rot (g+h) from (funext (rot_add g h)).symm]

theorem tr_length (g : G) (l : List X) : (tr g l).length = l.length := List.length_map _

theorem d_pull (g : G) (f : Co) (l : List X) :
    d (pull g f) l = d f (tr g l) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    change f (tr g l) - d (pull g (fun t => f (rot g a :: t))) l =
      f (tr g l) - d (fun t => f (rot g a :: t)) (tr g l)
    rw [ih]

theorem Fine.sub {i : ℕ} {r : ℝ} {l t : List X} (hl : Fine i r l) (ht : t ⊆ l) :
    Fine i r t := by
  exact ⟨fun x hx => hl.1 x (ht hx),fun x hx y hy => hl.2 x (ht hx) y (ht hy)⟩

theorem Fine.turn {i : ℕ} {r : ℝ} {l : List X} (hl : Fine i r l) (g : G) :
    Fine i r (tr g l) := by
  constructor
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hn,h0⟩ := hl.1 y hy
    refine ⟨(rot_norm g _).trans hn, ?_⟩
    intro j hj
    simp [rot, h0 j hj]
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    rw [rot_dist]
    exact hl.2 a ha b hb

theorem Fine.weaker {i j : ℕ} {r s : ℝ} {l : List X} (hl : Fine i r l)
    (hij : i ≤ j) (hrs : r ≤ s) : Fine j s l := by
  refine ⟨fun x hx => ⟨(hl.1 x hx).1, fun k hk => (hl.1 x hx).2 k (hij.trans hk)⟩,
    fun x hx y hy => lt_of_lt_of_le (hl.2 x hx y hy) hrs⟩

structure Marking (r : ℝ) where
  phase : List X → G
  weight : List X → ℕ
  bounds : ∀ l : List X, l ≠ [] → Fine 9 r l → 1 ≤ weight l ∧ weight l ≤ 8
  shift : ∀ l : List X, l ≠ [] → Fine 9 r l → ∀ g : G, phase (tr g l) = phase l + g
  shift_wt : ∀ l : List X, ∀ g : G, weight (tr g l) = weight l
  decrease : ∀ l t : List X, t ⊆ l → phase t ≠ phase l → weight t < weight l

end FF
end

-- The prism joining two close maps on a tuple gives a cochain homotopy.
noncomputable section
namespace FF
open scoped Classical

private def prism (u v : X → X) (f : Co) : Co
  | [] => 0
  | a :: l => f (u a :: v a :: l.map v) - prism u v (fun w => f (u a :: w)) l

private theorem prism_sub (u v : X → X) (f g : Co) (l : List X) :
    prism u v (f-g) l = prism u v f l - prism u v g l := by
  induction l generalizing f g with
  | nil => simp [prism]
  | cons a l ih =>
    rw [prism, prism, prism]
    have h := ih (fun w => f (u a :: w)) (fun w => g (u a :: w))
    change prism u v (fun w => (f-g) (u a::w)) l = _ at h
    rw [h, Pi.sub_apply]
    abel

private theorem prism_pull (v : X → X) (f : Co) (l : List X) :
    d (fun w => f (w.map v)) l = d f (l.map v) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, d, d, ← ih]
    rfl

private theorem prism_identity (u v : X → X) (f : Co) (l : List X) :
    d (prism u v f) l + prism u v (d f) l = f (l.map v) - f (l.map u) := by
  induction l generalizing f with
  | nil => simp [d, prism]
  | cons a l ih =>
    let b : Co := fun w => f (u a :: w)
    let c : Co := fun w => b (v a :: w)
    have hp : (fun w => prism u v f (a::w)) =
        (fun w => c (w.map v)) - prism u v b := by
      funext w
      rw [prism]
      rfl
    have hd : (fun w => d f (u a::w)) = f - d b := by
      funext w
      rw [d]
      rfl
    rw [d, hp, d_sub, prism_pull, prism, hd, prism_sub]
    change prism u v f l - (d c (l.map v) - d (prism u v b) l) +
        (d f (u a :: v a :: l.map v) - (prism u v f l - prism u v (d b) l)) =
        f (v a :: l.map v) - b (l.map u)
    have h' : d f (u a :: v a :: l.map v) =
        f (v a :: l.map v) - (b (l.map v) - d c (l.map v)) := by
      rw [d, d]
    rw [h', sub_eq_iff_eq_add.mp (ih b).symm]
    abel

private theorem prism_zero (u v : X → X) (f : Co) (l : List X)
    (h : ∀ w : List X, w.length = l.length + 1 →
      (∀ y ∈ w, ∃ x ∈ l, y = u x ∨ y = v x) → f w = 0) :
    prism u v f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [prism]
    have h₁ : f (u a :: v a :: l.map v) = 0 := by
      apply h _ (by simp)
      intro y hy
      simp only [List.mem_cons, List.mem_map] at hy
      rcases hy with hya|hya|⟨x,hx,rfl⟩
      · exact ⟨a,List.mem_cons_self,Or.inl hya⟩
      · exact ⟨a,List.mem_cons_self,Or.inr hya⟩
      · exact ⟨x,List.mem_cons_of_mem _ hx,Or.inr rfl⟩
    rw [h₁, ih, sub_zero]
    intro w hw hw'
    apply h _ (by simp [hw])
    intro y hy
    rcases List.mem_cons.mp hy with hya|hy
    · exact ⟨a,List.mem_cons_self,Or.inl hya⟩
    · obtain ⟨x,hx,he⟩ := hw' y hy
      exact ⟨x,List.mem_cons_of_mem _ hx,he⟩

private theorem prism_step {i n : ℕ} {r : ℝ} {f : Co}
    (hf : ∀ l : List X, l.length = n+2 → Fine (i+1) r l → d f l = 0)
    (u v : X → X)
    (hu : ∀ x ∈ R i, u x ∈ R (i+1)) (hv : ∀ x ∈ R i, v x ∈ R (i+1))
    (hu' : ∀ x ∈ R i, ∀ y ∈ R i, dist (u x) (u y) ≤ dist x y)
    (hv' : ∀ x ∈ R i, ∀ y ∈ R i, dist (v x) (v y) ≤ dist x y)
    (huv : ∀ x ∈ R i, dist (u x) (v x) < r/2)
    (l : List X) (hl : l.length = n+1) (hl' : Fine i (r/2) l) :
    f (l.map v) - f (l.map u) = d (prism u v f) l := by
  rw [← prism_identity]
  suffices prism u v (d f) l = 0 by rw [this, add_zero]
  apply prism_zero
  intro w hw hw'
  apply hf w (by omega)
  constructor
  · intro x hx
    obtain ⟨a,ha,rfl|rfl⟩ := hw' x hx
    · exact hu a (hl'.1 a ha)
    · exact hv a (hl'.1 a ha)
  · intro x hx y hy
    obtain ⟨a,ha,ha'⟩ := hw' x hx
    obtain ⟨b,hb,hb'⟩ := hw' y hy
    have ha₁ := hl'.1 a ha
    have hb₁ := hl'.1 b hb
    have h₁ := (hu' a ha₁ b hb₁).trans_lt (hl'.2 a ha b hb)
    have h₂ := (hv' a ha₁ b hb₁).trans_lt (hl'.2 a ha b hb)
    have h₃ := huv a ha₁
    have h₄ := huv b hb₁
    rcases ha' with rfl|rfl <;> rcases hb' with rfl|rfl
    · linarith [dist_nonneg (x := u a) (y := u b)]
    · linarith [dist_triangle (u a) (v a) (v b)]
    · linarith [dist_triangle (v a) (u a) (u b), dist_comm (v a) (u a)]
    · linarith [dist_nonneg (x := v a) (y := v b)]

private theorem prism_segment {i n : ℕ} {r : ℝ} {f : Co} (hr : 0 < r)
    (hf : ∀ l : List X, l.length = n+2 → Fine (i+1) r l → d f l = 0)
    (H : ℝ → X → X)
    (hm : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ R i, H t x ∈ R (i+1))
    (hx : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ R i, ∀ y ∈ R i,
      dist (H t x) (H t y) ≤ dist x y)
    (ht : ∀ t s : ℝ, ∀ x ∈ R i, dist (H t x) (H s x) ≤ |t-s|) :
    ∃ h : Co, ∀ l : List X, l.length = n+1 → Fine i (r/2) l →
      f (l.map (H 1)) - f (l.map (H 0)) = d h l := by
  obtain ⟨m,hm'⟩ := exists_nat_one_div_lt (show 0 < r/2 by linarith)
  let t (k : ℕ) := (k : ℝ)/(m+1)
  have tm : ∀ k ≤ m+1, t k ∈ Set.Icc (0:ℝ) 1 := by
    intro k hk
    exact ⟨by unfold t; positivity,
      (div_le_one (by positivity : 0 < (m:ℝ)+1)).mpr (by exact_mod_cast hk)⟩
  have hh : ∀ k ≤ m+1, ∃ h : Co, ∀ l : List X, l.length = n+1 → Fine i (r/2) l →
      f (l.map (H (t k))) - f (l.map (H 0)) = d h l := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨f-f, ?_⟩
      intro l _ _
      rw [d_sub, sub_self, show t 0 = 0 by simp [t], sub_self]
    | succ k ih =>
      obtain ⟨h,h'⟩ := ih (by omega)
      let u := H (t k)
      let v := H (t (k+1))
      have hk' := tm k (by omega)
      have hk'' := tm (k+1) hk
      have huv : ∀ x ∈ R i, dist (v x) (u x) < r/2 := by
        intro x xmem
        apply lt_of_le_of_lt (ht _ _ x xmem)
        have he : t (k+1) - t k = 1 / ((m:ℝ)+1) := by
          simp [t, ← sub_div]
        rw [he, abs_of_pos (by positivity)]
        exact hm'
      refine ⟨h - prism v u f, ?_⟩
      intro l hl hl'
      have hstep := prism_step hf v u (hm _ hk'') (hm _ hk') (hx _ hk'') (hx _ hk')
        huv l hl hl'
      rw [d_sub, ← hstep, ← h' l hl hl']
      dsimp only [u,v]
      abel
  have hz := hh (m+1) le_rfl
  rw [show t (m+1) = 1 by
    unfold t
    rw [Nat.cast_add, Nat.cast_one, div_self (by positivity)]] at hz
  exact hz

private def tip (i : ℕ) : X := fun j => if j.val = i then 1 else 0

private theorem prism_mem {i : ℕ} (hi : i < 9) {x : X} (hx : x ∈ R i)
    {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hone : a = 1 ∨ b = 1) : a • x + b • tip i ∈ R (i+1) := by
  constructor
  · apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro j
      by_cases h : j.val = i
      · simpa [tip, h, hx.2 j h.ge, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb.1]
          using hb.2
      · have hxj : ‖x j‖ ≤ 1 := (norm_le_pi_norm x j).trans_eq hx.1
        simp only [Pi.add_apply, Pi.smul_apply, tip, ite_eq_right h, smul_zero, add_zero,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans hxj
    · rcases hone with rfl|rfl
      · rw [one_smul]
        apply le_trans hx.1.ge
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        intro j
        by_cases h : j.val = i
        · rw [hx.2 j h.ge, norm_zero]
          exact norm_nonneg _
        · have h' := norm_le_pi_norm (x + b • tip i) j
          simpa only [Pi.add_apply, Pi.smul_apply, tip, ite_eq_right h, smul_zero, add_zero] using h'
      · rw [one_smul]
        have h' := norm_le_pi_norm (a • x + tip i) ⟨i,hi⟩
        simpa [tip, hx.2 ⟨i,hi⟩ le_rfl] using h'
  · intro j hj
    simp [tip, hx.2 j (by omega), show j.val ≠ i by omega]

private theorem prism_constant {i n : ℕ} {r : ℝ} {f : Co} (hr : 0 < r)
    (hf : ∀ l : List X, l.length = n+2 → Fine (i+1) r l → d f l = 0)
    (z : X) (hz : z ∈ R (i+1)) :
    ∃ h : Co, ∀ l : List X, l.length = n+1 → f (l.map (fun _ => z)) = d h l := by
  refine ⟨fun l => f (z :: l.map (fun _ => z)), ?_⟩
  intro l hl
  have hz' : ∀ t ∈ z :: l.map (fun _ => z), t = z := by
    intro t ht
    rcases List.mem_cons.mp ht with ht|ht
    · exact ht
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
      rfl
  have hh := hf (z :: l.map (fun _ => z)) (by simp [hl]) (by
    constructor
    · intro x hx
      rwa [hz' x hx]
    · intro x hx y hy
      rwa [hz' x hx, hz' y hy, dist_self])
  rw [d, sub_eq_zero] at hh
  exact hh.trans (prism_pull (fun _ => z) (fun w => f (z::w)) l).symm

theorem contract (i n : ℕ) (hi : i < 9) (f : Co) (r : ℝ) (hr : 0 < r)
    (hf : ∀ l : List X, l.length = n+2 → Fine (i+1) r l → d f l = 0) :
    ∃ s : ℝ, 0 < s ∧ ∃ h : Co, ∀ l : List X, l.length = n+1 → Fine i s l →
      f l = d h l := by
  let U := fun (t : ℝ) (x : X) => x + t • tip i
  let V := fun (t : ℝ) (x : X) => t • x + tip i
  have hz : tip i ∈ R (i+1) := by
    constructor
    · apply le_antisymm
      · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
        intro j
        by_cases h : j.val = i <;> simp [tip, h]
      · simpa [tip] using norm_le_pi_norm (tip i) ⟨i,hi⟩
    · intro j hj
      simp [tip, show j.val ≠ i by omega]
  have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hu,hu'⟩ := prism_segment hr hf U (by
    intro t ht x hx
    simpa only [one_smul, U] using prism_mem hi hx h1 ht (Or.inl rfl)) (by
    intro t _ x _ y _
    simp [U]) (by
    intro t s x _
    simp only [U, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
      Real.norm_eq_abs, hz.1, mul_one, le_refl])
  obtain ⟨hv,hv'⟩ := prism_segment hr hf V (by
    intro t ht x hx
    simpa only [one_smul, V] using prism_mem hi hx ht h1 (Or.inr rfl)) (by
    intro t ht x _ y _
    simp only [V, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2) (by
    intro t s x hx
    simp only [V, dist_eq_norm, add_sub_add_right_eq_sub, ← sub_smul, norm_smul,
      Real.norm_eq_abs, hx.1, mul_one, le_refl])
  obtain ⟨hc,hc'⟩ := prism_constant hr hf _ hz
  refine ⟨r/2, by linarith, hv - (hu - hc), ?_⟩
  intro l hl hl'
  rw [d_sub, d_sub, ← hu' l hl hl', ← hv' l hl hl', ← hc' l hl]
  simp only [U, V, one_smul, zero_smul, add_zero, zero_add, List.map_id_fun']
  abel

end FF
end

-- Alternate the sum over a whole orbit and the first difference.
-- Starting at the marked phase gives local inverses on their kernels.
noncomputable section
namespace FF
open Finset
open scoped Classical

def tot (f : Co) : Co := ∑ g : G, pull g f
def dif (f : Co) : Co := pull 1 f - f
def op (n : ℕ) (f : Co) : Co := if n % 2 = 0 then tot f else dif f

theorem tot_apply (f : Co) (l : List X) : tot f l = ∑ g : G, f (tr g l) := by
  simp [tot, Finset.sum_apply, pull]

theorem dif_apply (f : Co) (l : List X) : dif f l = f (tr 1 l) - f l := rfl

theorem op_sub (n : ℕ) (f h : Co) (l : List X) :
    op n (f-h) l = op n f l - op n h l := by
  unfold op
  split
  · simp only [tot_apply, Pi.sub_apply, sum_sub_distrib]
  · simp only [dif_apply, Pi.sub_apply]; abel

theorem d_op (n : ℕ) (f : Co) (l : List X) : d (op n f) l = op n (d f) l := by
  unfold op
  split
  · rw [tot_apply,tot,d_sum]
    simp only [d_pull]
  · rw [dif_apply,dif,d_sub,d_pull]

theorem tot_rot (f : Co) (l : List X) (a : G) : tot f (tr a l) = tot f l := by
  simp only [tot_apply,tr_tr]
  exact Equiv.sum_comp (Equiv.addRight a) (fun g => f (tr g l))

theorem op_op (n : ℕ) (f : Co) (l : List X) :
    op n (op (n+1) f) l = 0 := by
  unfold op
  by_cases he : n % 2 = 0
  · rw [ite_eq_left he, ite_eq_right (by omega)]
    simp only [tot_apply,dif_apply,tr_tr,sum_sub_distrib]
    apply sub_eq_zero.mpr
    exact Equiv.sum_comp (Equiv.addLeft 1) (fun g => f (tr g l))
  · rw [ite_eq_right he, ite_eq_left (by omega),dif_apply,tot_rot,sub_self]

def primitive (a : G) (f : Co) : Co := ∑ j ∈ range a.val, pull ((j : G)-a) f
def select (a : G) (f : Co) : Co := if a=0 then f else 0
def liftOp (n : ℕ) (a : G) (f : Co) : Co := if n % 2 = 0 then select a f else primitive a f

theorem primitive_apply (a : G) (f : Co) (l : List X) :
    primitive a f l = ∑ j ∈ range a.val, f (tr ((j:G)-a) l) := by
  simp [primitive,Finset.sum_apply,pull]

theorem d_lift (n : ℕ) (a : G) (f : Co) (l : List X) :
    d (liftOp n a f) l = liftOp n a (d f) l := by
  unfold liftOp
  split
  · unfold select
    split
    · rfl
    · exact d_zero _
  · rw [primitive_apply,primitive,d_sum]
    simp only [d_pull]

theorem lift_vanish (n : ℕ) (a : G) (f : Co) (l : List X)
    (h : ∀ g, f (tr g l) = 0) : liftOp n a f l = 0 := by
  unfold liftOp select
  split
  · split
    · simpa [tr_zero] using h 0
    · rfl
  · simp [primitive_apply,h]

theorem full_period (f : G → G) : (∑ j ∈ range 5, f j) = ∑ g : G, f g := by
  rw [Finset.sum_range]
  have he : ∀ j : Fin 5, ((j.val : ℕ) : G) = ZMod.finEquiv 5 j := by
    intro j
    exact ZMod.natCast_zmod_val (ZMod.finEquiv 5 j)
  simp only [he]
  exact Equiv.sum_comp (ZMod.finEquiv 5).toEquiv f

theorem primitive_step (a : G) (f : Co) (l : List X) (hz : tot f l = 0) :
    primitive (a+1) f (tr 1 l) - primitive a f l = f l := by
  have hx : primitive (a+1) f (tr 1 l) =
      ∑ j ∈ range (a.val+1), f (tr ((j:G)-a) l) := by
    rw [primitive_apply]
    simp only [tr_tr, show ∀ y : G, y-(a+1)+1=y-a from fun y => by abel]
    rw [ZMod.val_add, show (1:G).val=1 from rfl]
    by_cases h : a.val+1 < 5
    · rw [Nat.mod_eq_of_lt h]
    have hv := a.val_lt
    have h5 : a.val+1 = 5 := by omega
    rw [h5,Nat.mod_self,range_zero,sum_empty,full_period (fun g => f (tr (g-a) l))]
    rw [← hz,tot_apply]
    exact (Equiv.sum_comp (Equiv.subRight a) (fun g => f (tr g l))).symm
  rw [hx,sum_range_succ,primitive_apply,ZMod.natCast_zmod_val,sub_self,tr_zero]
  abel

theorem dif_vanish (f : Co) (l : List X) (h : ∀ g, dif f (tr g l) = 0) (a : G) :
    f (tr a l) = f l := by
  have hx (j : ℕ) : f (tr (j:G) l) = f l := by
    induction j with
    | zero => simp [tr_zero]
    | succ j ih =>
      have hh := sub_eq_zero.mp (h (j:G) : f (tr 1 (tr (j:G) l)) - f (tr (j:G) l) = 0)
      rw [tr_tr,add_comm] at hh
      rw [Nat.cast_succ,hh,ih]
  simpa only [ZMod.natCast_zmod_val] using hx a.val

end FF
end

-- Successive lifts of the constant cochain. A nonzero coboundary
-- requires a strict drop in weight on some face. Indeed one can freeze
-- the phase at that of the whole tuple, after which the square of d vanishes.
noncomputable section
namespace FF
open Finset
open scoped Classical

variable {r : ℝ} (M : Marking r)

def psi : ℕ → Co
  | 0 => fun l => if M.phase l = 0 then 1 else 0
  | n+1 => fun l => liftOp (n+1) (M.phase l) (d (psi n)) l

theorem not_empty {l : List X} {m : ℕ} (h : l.length = m+1) : l ≠ [] := by
  intro he
  simp [he] at h

theorem psi_zero (l : List X) (hl : l.length = 1) (hf : Fine 9 r l) :
    op 0 (psi M 0) l = 1 := by
  change tot (psi M 0) l = 1
  rw [tot_apply, sum_eq_single (-M.phase l)]
  · simp [psi,M.shift l (not_empty (m := 0) hl) hf]
  · intro g _ hg
    have hh : M.phase l + g ≠ 0 := fun he => hg (eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans he))
    simp only [psi,M.shift l (not_empty (m := 0) hl) hf,ite_eq_right hh]
  · simp

theorem lift_step (n : ℕ) (l : List X) (hl : l ≠ []) (hf : Fine 9 r l) (f : Co)
    (hz : ∀ g : G, op n f (tr g l) = 0) :
    op (n+1) (fun t => liftOp (n+1) (M.phase t) f t) l = f l := by
  by_cases he : n % 2 = 0
  · have h : tot f l = 0 := by simpa [op,he,tr_zero] using hz 0
    have ho : (n+1) % 2 ≠ 0 := by omega
    simp only [op,ite_eq_right ho,dif_apply,liftOp,M.shift l hl hf]
    exact primitive_step _ _ _ h
  · have h : ∀ g : G, dif f (tr g l) = 0 := by simpa only [op,ite_eq_right he] using hz
    have ho : (n+1) % 2 = 0 := by omega
    rw [op,ite_eq_left ho, tot_apply, sum_eq_single (-M.phase l)]
    · simp only [liftOp,ite_eq_left ho,select,M.shift l hl hf,add_neg_cancel,ite_true]
      exact dif_vanish f l h _
    · intro g _ hg
      have hh : M.phase l + g ≠ 0 := fun heq =>
        hg (eq_neg_of_add_eq_zero_left ((add_comm g _).trans heq))
      simp only [liftOp,ite_eq_left ho,select,M.shift l hl hf,ite_eq_right hh,Pi.zero_apply]
    · simp

theorem psi_step (n : ℕ) (l : List X) (hl : l.length = n+2) (hf : Fine 9 r l) :
    op (n+1) (psi M (n+1)) l = d (psi M n) l := by
  induction n generalizing l with
  | zero =>
    rw [psi]
    apply lift_step M 0 l (not_empty hl) hf
    intro g
    rw [← d_op]
    refine (d_agree (g := fun _ => 1) (tr g l) ?_).trans
      (d_const_two _ _ (by rw [tr_length,hl]))
    intro t ht hlen
    rw [tr_length,hl] at hlen
    exact psi_zero M t (by omega) ((hf.turn g).sub ht)
  | succ n ih =>
    rw [psi]
    apply lift_step M (n+1) l (not_empty hl) hf
    intro g
    rw [← d_op]
    refine (d_agree (g := d (psi M n)) (tr g l) ?_).trans (d_d _ _)
    intro t ht hlen
    rw [tr_length,hl] at hlen
    exact ih t (by omega) ((hf.turn g).sub ht)

theorem psi_closed (n : ℕ) (l : List X) (hl : l.length = n+2)
    (hf : Fine 9 r l) (hc : M.weight l ≤ n+1) :
    d (psi M n) l = 0 := by
  induction n generalizing l with
  | zero =>
    refine (d_agree (g := fun _ => psi M 0 l) l ?_).trans (d_const_two _ _ hl)
    intro t ht hlen
    have hn : t ≠ [] := not_empty (m:=0) (by omega)
    have hb := (M.bounds t hn (hf.sub ht)).1
    have he : M.phase t = M.phase l := by
      by_contra h
      have := M.decrease l t ht h
      omega
    simp only [psi,he]
  | succ n ih =>
    let b := liftOp (n+1) (M.phase l) (d (psi M n))
    have hz : d b l = 0 := by
      unfold b
      rw [d_lift]
      exact lift_vanish _ _ _ _ (fun _ => d_d _ _)
    refine (d_agree (g := b) l ?_).trans hz
    intro t ht hlen
    by_cases he : M.phase t = M.phase l
    · simp only [psi, he, b]
    have hdecr := M.decrease l t ht he
    have hz' : ∀ g, d (psi M n) (tr g t) = 0 := by
      intro g
      apply ih
      · rw [tr_length]; omega
      · exact (hf.sub ht).turn g
      · rw [M.shift_wt]; omega
    rw [psi]
    exact (lift_vanish _ _ _ _ hz').trans (lift_vanish _ _ _ _ hz').symm

end FF
end

-- Descend from the top closed cochain. Each contraction removes one
-- coordinate while preserving the obstruction at the next lower degree.
-- At degree zero a locally constant primitive would give five times a
-- constant equal to one in the field with five elements.
noncomputable section
namespace FF
open Finset
open scoped Classical

variable {r : ℝ} (M : Marking r)

theorem base_point : ∃ x, x ∈ R 1 := by
  refine ⟨Pi.single (0 : Fin 9) (1:ℂ), ?_, ?_⟩
  · rw [Pi.norm_single, norm_one]
  intro j hj
  have hj' : j ≠ 0 := by intro h; simp [h] at hj
  exact Pi.single_eq_of_ne hj' _

theorem descend (hr : 0 < r) (n : ℕ) (hn : n ≤ 7)
    (f : Co) (he : ∀ l, op n f l = op n (psi M n) l)
    (b : ℝ) (hb : 0 < b)
    (hc : ∀ l : List X, l.length = n+2 → Fine (n+1+1) b l → d f l = 0) :
    False := by
  induction n generalizing f b with
  | zero =>
    obtain ⟨s,hs,h,hh⟩ := contract 1 0 (by decide) f b hb hc
    obtain ⟨x,hx⟩ := base_point
    have hl : Fine 1 s [x] := by simp [Fine,hx,hs]
    have hr' : Fine 9 r [x] := by
      apply Fine.weaker (i:=1) (r:=r) _ (by decide) le_rfl
      simp [Fine,hx,hr]
    have hu := (he [x]).trans (psi_zero M [x] rfl hr')
    change tot f [x] = 1 at hu
    have hz : tot f [x] = 0 := by
      have hall (g : G) : f (tr g [x]) = h [] := by
        rw [hh _ (by rw [tr_length]; rfl) (hl.turn g)]
        simp [tr,d]
      rw [tot_apply]
      simp only [hall,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
      rw [show ((5 : ℕ) : G) = 0 by decide,zero_mul]
    exact (by decide : (0:G) ≠ 1) (hz.symm.trans hu)
  | succ n ih =>
    obtain ⟨s,hs,h,hh⟩ := contract (n+1+1) (n+1) (by omega) f b hb hc
    let u := psi M n - op (n+1) h
    have hop (l : List X) : op n u l = op n (psi M n) l := by
      rw [show u = psi M n - op (n+1) h by rfl, op_sub,op_op,sub_zero]
    apply ih (by omega) u hop (min r s) (lt_min hr hs)
    intro l hl hf
    have hf' := hf.weaker (show n+1+1 ≤ 9 by omega) (min_le_left _ _)
    have hm := hf.weaker le_rfl (min_le_right _ _)
    have ha (g : G) : f (tr g l) = d h (tr g l) :=
      hh _ (by rw [tr_length]; exact hl) (hm.turn g)
    have ht : op (n+1) f l = op (n+1) (d h) l := by
      unfold op
      split
      · simp only [tot_apply,ha]
      · rw [dif_apply,dif_apply,ha,show f l = d h l by simpa only [tr_zero] using ha 0]
    unfold u
    rw [d_sub, d_op, ← ht, he, psi_step M n l hl hf', sub_self]

theorem no_marking (hr : 0 < r) (M' : Marking r) : False := by
  apply descend M' hr 7 le_rfl (psi M' 7) (fun _ => rfl) r hr
  intro l hl hf
  have h := hf.weaker (show 7+1+1 ≤ 9 by decide) le_rfl
  exact psi_closed M' 7 l hl h (M'.bounds l (not_empty hl) h).2

end FF
end

-- A nonconstant orbit has positive oscillation, uniformly by compactness.
-- Mark rotations giving values above a row minimum by a fixed margin.
-- In each row of a fine tuple at least one rotation stays unmarked.
noncomputable section
namespace FF
open Finset
open scoped Classical

private abbrev Surf := {x : X | ‖x‖ = 1}
private abbrev Score := X → Fin 2 → ℝ

private theorem surf_compact : IsCompact Surf := by
  simpa [Surf, Metric.sphere, dist_zero_right] using isCompact_sphere (0 : X) 1

private def level (F : Score) (x : X) (j : Fin 2) (g : G) : ℝ := F (rot (-g) x) j

private def gap (F : Score) (p : Fin 2 × G × G) (x : X) : ℝ :=
  level F x p.1 p.2.1 - level F x p.1 p.2.2

private def swing (F : Score) (x : X) : ℝ :=
  univ.sup' univ_nonempty (fun p => gap F p x)

private theorem swing_cont {F : Score} (hF : ContinuousOn F Surf) :
    ContinuousOn (swing F) Surf := by
  have hc (j : Fin 2) (g : G) : ContinuousOn (fun x => level F x j g) Surf := by
    have hr : Continuous (rot (-g)) :=
      continuous_id.const_smul (ZMod.stdAddChar (-g) : ℂ)
    have hs : Set.MapsTo (rot (-g)) Surf Surf := fun x hx => (rot_norm _ x).trans hx
    exact (continuous_apply j).comp_continuousOn (hF.comp hr.continuousOn hs)
  exact ContinuousOn.finset_sup'_apply (f := gap F) univ_nonempty fun p _ =>
    (hc p.1 p.2.1).sub (hc p.1 p.2.2)

private theorem swing_pos {F : Score}
    (hn : ¬ ∃ x : X, ‖x‖ = 1 ∧ ∀ g : G, F (rot g x) = F x) {x : X} (hx : x ∈ Surf) :
    0 < swing F x := by
  by_contra! h
  have hle (j : Fin 2) (g k : G) : level F x j g ≤ level F x j k := by
    apply sub_nonpos.mp
    exact (le_sup' (fun p => gap F p x) (mem_univ (j,g,k))).trans h
  apply hn
  refine ⟨x,hx,?_⟩
  intro g
  funext j
  simpa [level,rot_zero] using le_antisymm (hle j (-g) 0) (hle j 0 (-g))

private def marked (F : Score) (ε : ℝ) (l : List X) (j : Fin 2) : Finset G :=
  univ.filter fun g => ∃ x ∈ l, ∃ k : G, ε < level F x j g - level F x j k

private theorem mem_marked {F : Score} {ε : ℝ} {l : List X} {j : Fin 2} {g : G} :
    g ∈ marked F ε l j ↔ ∃ x ∈ l, ∃ k : G, ε < level F x j g - level F x j k := by
  simp [marked]

private theorem marked_subset {l t : List X} (ht : t ⊆ l)
    (F : Score) (ε : ℝ) (j : Fin 2) : marked F ε t j ⊆ marked F ε l j := by
  intro g hg
  obtain ⟨x,hx,hk⟩ := mem_marked.mp hg
  exact mem_marked.mpr ⟨x,ht hx,hk⟩

private theorem level_turn (F : Score) (x : X) (j : Fin 2) (g a : G) :
    level F (rot a x) j (g+a) = level F x j g := by
  unfold level
  rw [← rot_add, show -(g+a)+a = -g by abel]

private theorem marked_turn (F : Score) (ε : ℝ) (l : List X) (j : Fin 2) (a : G) :
    marked F ε (tr a l) j = (marked F ε l j).image (· + a) := by
  ext g
  rw [mem_marked, mem_image]
  constructor
  · rintro ⟨z,hz,k,hk⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    refine ⟨g-a,mem_marked.mpr ⟨x,hx,k-a,?_⟩,sub_add_cancel _ _⟩
    simpa only [← level_turn F x j (g-a) a, ← level_turn F x j (k-a) a,
      sub_add_cancel] using hk
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨x,hx,k,hk⟩ := mem_marked.mp hg
    exact ⟨rot a x,List.mem_map.mpr ⟨x,hx,rfl⟩,k+a,by simpa only [level_turn] using hk⟩

private theorem marked_card_turn (F : Score) (ε : ℝ) (l : List X) (j : Fin 2) (a : G) :
    (marked F ε (tr a l) j).card = (marked F ε l j).card := by
  rw [marked_turn]
  exact card_image_of_injective _ (fun _ _ h => add_right_cancel h)

private theorem marked_nonempty {F : Score} {ε r : ℝ} {l : List X}
    (hε : ∀ x ∈ Surf, ε < swing F x) (hl : l ≠ []) (hf : Fine 9 r l) :
    ∃ j : Fin 2, 0 < (marked F ε l j).card := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l hl
  have ht : ε < univ.sup' univ_nonempty (fun p => gap F p x) := hε _ (hf.1 x hx).1
  rw [lt_sup'_iff] at ht
  obtain ⟨⟨j,g,k⟩,_,hjk⟩ := ht
  exact ⟨j, card_pos.mpr ⟨g, mem_marked.mpr ⟨x,hx,k,hjk⟩⟩⟩

private theorem marked_proper {F : Score} {ε r : ℝ} {l : List X}
    (hr : ∀ x ∈ Surf, ∀ y ∈ Surf, dist x y < r → dist (F x) (F y) < ε/2)
    (hl : l ≠ []) (hf : Fine 9 r l) (j : Fin 2) : (marked F ε l j).card < 5 := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l hl
  obtain ⟨g,_,hg⟩ := univ.exists_min_image (level F x j) univ_nonempty
  have hn : g ∉ marked F ε l j := by
    intro hm
    obtain ⟨y,hy,k,hk⟩ := mem_marked.mp hm
    have hclose (b : G) : |level F x j b - level F y j b| < ε / 2 := by
      rw [← Real.dist_eq]
      refine lt_of_le_of_lt (dist_le_pi_dist (F (rot (-b) x)) (F (rot (-b) y)) j) ?_
      apply hr _ ((rot_norm _ x).trans (hf.1 x hx).1) _ ((rot_norm _ y).trans (hf.1 y hy).1)
      rw [rot_dist]
      exact hf.2 x hx y hy
    linarith only [hg k (mem_univ k), (abs_lt.mp (hclose g)).1,
      (abs_lt.mp (hclose k)).2, hk]
  simpa [G,ZMod.card] using card_lt_univ_of_notMem hn

local instance markPrime : Fact (Nat.Prime 5) := ⟨by decide⟩

private def meanMark (s : Finset G) : G := (∑ g ∈ s, g) / (s.card : G)

private theorem meanMark_turn (s : Finset G) (hs : 0 < s.card) (hb : s.card < 5)
    (a : G) : meanMark (s.image (· + a)) = meanMark s + a := by
  have hi : Function.Injective (fun g : G => g + a) := fun _ _ h => add_right_cancel h
  have hc : (s.card : G) ≠ 0 := by
    intro h
    have hv := ZMod.val_natCast_of_lt hb
    rw [h,ZMod.val_zero] at hv
    omega
  unfold meanMark
  rw [card_image_of_injective _ hi, sum_image hi.injOn, sum_add_distrib, sum_const,
    nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hc]

private def wtMark (F : Score) (ε : ℝ) (l : List X) : ℕ :=
  (marked F ε l 0).card + (marked F ε l 1).card

private def rowMark (F : Score) (ε : ℝ) (l : List X) : Fin 2 :=
  if 0 < (marked F ε l 0).card then 0 else 1

private def phaseMark (F : Score) (ε : ℝ) (l : List X) : G :=
  meanMark (marked F ε l (rowMark F ε l))

private theorem rowMark_pos {F : Score} {ε r : ℝ} {l : List X}
    (hε : ∀ x ∈ Surf, ε < swing F x) (hl : l ≠ []) (hf : Fine 9 r l) :
    0 < (marked F ε l (rowMark F ε l)).card := by
  obtain ⟨j,hj⟩ := marked_nonempty hε hl hf
  unfold rowMark
  split_ifs with h0
  · exact h0
  · fin_cases j
    · exact False.elim (h0 hj)
    · exact hj

private theorem phaseMark_decrease (F : Score) (ε : ℝ) (l t : List X) (ht : t ⊆ l)
    (hp : phaseMark F ε t ≠ phaseMark F ε l) : wtMark F ε t < wtMark F ε l := by
  by_contra h
  have h0 := card_le_card (marked_subset ht F ε 0)
  have h1 := card_le_card (marked_subset ht F ε 1)
  unfold wtMark at h
  have he : marked F ε t = marked F ε l := by
    funext j
    apply eq_of_subset_of_card_le (marked_subset ht F ε j)
    fin_cases j
    · change (marked F ε l 0).card ≤ (marked F ε t 0).card
      omega
    · change (marked F ε l 1).card ≤ (marked F ε t 1).card
      omega
  apply hp
  simp only [phaseMark,rowMark,he]

private theorem wtMark_pos {F : Score} {ε r : ℝ} {l : List X}
    (hε : ∀ x ∈ Surf, ε < swing F x) (hl : l ≠ []) (hf : Fine 9 r l) :
    1 ≤ wtMark F ε l := by
  obtain ⟨j,hj⟩ := marked_nonempty hε hl hf
  fin_cases j
  · exact Nat.le_add_right_of_le hj
  · exact Nat.le_add_left_of_le hj

theorem get_marking (h : ¬ OrbitLaw) : ∃ r : ℝ, 0 < r ∧ Nonempty (Marking r) := by
  unfold OrbitLaw at h
  obtain ⟨F,h⟩ := not_forall.mp h
  obtain ⟨hF,hn⟩ := Classical.not_imp.mp h
  have hs : Surf.Nonempty := by
    refine ⟨(1 : X),?_⟩
    exact norm_one
  obtain ⟨x,hx,hmin⟩ := surf_compact.exists_isMinOn hs (swing_cont hF)
  let ε := swing F x / 2
  have hp := swing_pos hn hx
  have hε : ∀ y ∈ Surf, ε < swing F y := fun _ hy =>
    lt_of_lt_of_le (half_lt_self hp) (hmin hy)
  obtain ⟨r,rpos,hr⟩ := Metric.uniformContinuousOn_iff.mp
    (surf_compact.uniformContinuousOn_of_continuous hF) (ε / 2)
    (half_pos (half_pos hp))
  refine ⟨r,rpos,⟨⟨phaseMark F ε,wtMark F ε,?_,?_,?_,phaseMark_decrease F ε⟩⟩⟩
  · intro l hl hf
    refine ⟨wtMark_pos hε hl hf, ?_⟩
    have h0 := marked_proper hr hl hf 0
    have h1 := marked_proper hr hl hf 1
    unfold wtMark
    omega
  · intro l hl hf a
    have he : rowMark F ε (tr a l) = rowMark F ε l := by
      rw [rowMark,rowMark,marked_card_turn]
    unfold phaseMark
    rw [he,marked_turn]
    exact meanMark_turn _ (rowMark_pos hε hl hf) (marked_proper hr hl hf _) _
  · intro l a
    unfold wtMark
    rw [marked_card_turn,marked_card_turn]

end FF
end

-- The real plane of a complex line contains the five distinct rotations.
noncomputable section
namespace FF
open scoped Classical

private def inside (m : ℕ) : X →ₗ[ℝ] (Fin m → ℝ) where
  toFun x i :=
    if h : i.val < 9 then (x ⟨i.val,h⟩).re / 2
    else if h' : i.val < 18 then (x ⟨i.val-9,by omega⟩).im / 2
    else 0
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> simp [add_div]
  map_smul' r x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [mul_div_assoc]

private theorem inside_inj {m : ℕ} (hm : 18 ≤ m) : Function.Injective (inside m) := by
  intro x y h
  funext i
  apply Complex.ext
  · have he := congrFun h ⟨i.val,by omega⟩
    simpa [inside, i.isLt] using he
  · have he := congrFun h ⟨i.val+9,by omega⟩
    simpa [inside, show ¬ i.val+9 < 9 by omega, show i.val+9 < 18 by omega] using he

private theorem inside_unit {x : X} (hx : ‖x‖ = 1) {m : ℕ} (i : Fin m) :
    inside m x i ∈ Set.Ioo (-1 : ℝ) 1 := by
  have h (j : Fin 9) : ‖x j‖ ≤ 1 := (norm_le_pi_norm x j).trans hx.le
  simp only [inside, LinearMap.coe_mk, AddHom.coe_mk, Set.mem_Ioo]
  split_ifs with h1 h2
  · let j : Fin 9 := ⟨i.val,h1⟩
    have he := abs_le.mp ((Complex.abs_re_le_norm _).trans (h j))
    change -1 < (x j).re/2 ∧ (x j).re/2 < 1
    constructor <;> linarith
  · let j : Fin 9 := ⟨i.val-9,by omega⟩
    have he := abs_le.mp ((Complex.abs_im_le_norm _).trans (h j))
    change -1 < (x j).im/2 ∧ (x j).im/2 < 1
    constructor <;> linarith
  · norm_num

private def orbitMap (m : ℕ) (x : X) : ℂ →ₗ[ℝ] ((Fin m → ℝ) × (Fin 2 → ℝ)) where
  toFun z := (inside m (z • x), 0)
  map_add' z w := by simp [add_smul]
  map_smul' r z := by
    rw [smul_assoc r z x, map_smul]
    simp

theorem orbit_coincidence : OrbitLaw := by
  by_contra he
  obtain ⟨r,hr,⟨M⟩⟩ := get_marking he
  exact no_marking hr M

theorem continuous_five {m : ℕ} (hm : 18 ≤ m) (f : (Fin m → ℝ) → (Fin 2 → ℝ))
    (hf : ContinuousOn f {x | ∀ i, x i ∈ Set.Ioo (-1 : ℝ) 1}) :
    ∃ P : AffineSubspace ℝ ((Fin m → ℝ) × (Fin 2 → ℝ)),
      Module.finrank ℝ P.direction = 2 ∧
      5 ≤ {z : (Fin m → ℝ) × (Fin 2 → ℝ) |
        (∀ i, z.1 i ∈ Set.Ioo (-1 : ℝ) 1) ∧ z.2 = f z.1 ∧ z ∈ P}.encard := by
  have hc : ContinuousOn (f ∘ inside m) {x : X | ‖x‖ = 1} := by
    apply hf.comp (inside m).continuous_of_finiteDimensional.continuousOn
    intro x hx i
    exact inside_unit (show ‖x‖ = 1 from hx) i
  obtain ⟨x,hx,he⟩ := orbit_coincidence _ hc
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  have hinj : Function.Injective (orbitMap m x) := by
    intro z w hzw
    exact smul_left_injective ℂ hx0 (inside_inj hm (congrArg Prod.fst hzw))
  let p : (Fin m → ℝ) × (Fin 2 → ℝ) := (0, f (inside m x))
  let P := AffineSubspace.mk' p (LinearMap.range (orbitMap m x))
  refine ⟨P, ?_, ?_⟩
  · rw [show P.direction = LinearMap.range (orbitMap m x) from
      AffineSubspace.direction_mk' _ _, LinearMap.finrank_range_of_inj hinj]
    exact Complex.finrank_real_complex
  let pts (g : G) : (Fin m → ℝ) × (Fin 2 → ℝ) :=
    (inside m (rot g x), f (inside m x))
  have hi : Function.Injective pts := by
    intro g k hg
    apply ZMod.injective_stdAddChar
    exact smul_left_injective ℂ hx0 (inside_inj hm (congrArg Prod.fst hg))
  have hcard : (Set.range pts).encard = 5 := by
    rw [hi.encard_range]
    simp [ENat.card_eq_coe_fintype_card, G, ZMod.card]
  apply hcard.ge.trans
  apply Set.encard_mono
  rintro _ ⟨g,rfl⟩
  refine ⟨fun i => inside_unit ((rot_norm g x).trans hx) i, (he g).symm, ?_⟩
  rw [AffineSubspace.mem_mk']
  refine ⟨ZMod.stdAddChar g, ?_⟩
  simp [pts, p, orbitMap, rot, vsub_eq_sub]

end FF
end

theorem Conjectures.BenGreen.SmoothFiveFlat : (by
  classical
  exact
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ f : (Fin m → ℝ) → (Fin 2 → ℝ), ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) f {x | ∀ i, x i ∈ Set.Ioo (-2 : ℝ) 2} → f 0=0 → ∃ P : AffineSubspace ℝ ((Fin m → ℝ) × (Fin 2 → ℝ)), Module.finrank ℝ P.direction=2 ∧ 5 ≤ {z : (Fin m → ℝ) × (Fin 2 → ℝ) | (∀ i, z.1 i ∈ Set.Ioo (-1 : ℝ) 1) ∧ z.2=f z.1 ∧ z ∈ P}.encard) := by
  refine ⟨18, ?_⟩
  intro m hm f hf _
  apply FF.continuous_five hm f
  apply hf.continuousOn.mono
  intro x hx i
  exact ⟨lt_trans (by norm_num) (hx i).1, lt_trans (hx i).2 (by norm_num)⟩
