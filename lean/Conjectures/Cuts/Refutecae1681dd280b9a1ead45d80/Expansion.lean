import Mathlib
import Conjectures.Cuts.Refutecae1681dd280b9a1ead45d80.Framework

/-
Walsh characters and triangular XOR maps give uniformly expanding permutations of the binary tree.
-/

section

namespace E611.XTower

open Finset

variable {H : ℕ}

/- Two single-bit flips and six shears, all preserving agreement of initial bits. -/

def flipBit (n : ℕ) (x : Bits H) : Bits H :=
  fun i => if i.val = n then !(x i) else x i

theorem flip_inv (n : ℕ) : Function.Involutive (flipBit (H := H) n) := by
  intro x
  funext i
  simp only [flipBit]
  split <;> simp

def flipPerm (n : ℕ) : Equiv.Perm (Bits H) :=
  (flip_inv n).toPerm _

theorem flip_preserves (n : ℕ) : Preserves (H := H) (flipPerm n) := by
  intro h x y
  have aux : ∀ a b : Bits H, Agree h a b → Agree h (flipBit n a) (flipBit n b) := by
    intro a b hab i hi
    simp only [flipBit, hab i hi]
  change Agree h x y ↔ Agree h (flipBit n x) (flipBit n y)
  exact ⟨aux x y, fun hxy => by simpa only [flip_inv n x, flip_inv n y] using aux _ _ hxy⟩

abbrev Shift := Fin 3 × Fin 2

def dist (s : Shift) : ℕ := s.2.val + 1

def shear (s : Shift) (x : Bits H) : Bits H :=
  fun i => if i.val % 3 = s.1.val ∧ dist s ≤ i.val then
    x i ^^ x ⟨i.val - dist s, by omega⟩ else x i

def dual (s : Shift) (v : Bits H) : Bits H :=
  fun j => if h : (j.val + dist s) % 3 = s.1.val ∧ j.val + dist s < H then
    v j ^^ v ⟨j.val + dist s, h.2⟩ else v j

theorem shear_inv (s : Shift) : Function.Involutive (shear (H := H) s) := by
  intro x
  funext i
  by_cases hi : i.val % 3 = s.1.val ∧ dist s ≤ i.val
  · have hn : (i.val - dist s) % 3 ≠ s.1.val := by
      unfold dist at *
      omega
    simp only [shear, ite_eq_left hi, hn, false_and, ite_false, Bool.xor_assoc, Bool.xor_self,
      Bool.xor_false]
  · simp only [shear, ite_eq_right hi]

theorem dual_inv (s : Shift) : Function.Involutive (dual (H := H) s) := by
  intro v
  funext j
  by_cases hj : (j.val + dist s) % 3 = s.1.val ∧ j.val + dist s < H
  · have hn : (j.val + dist s + dist s) % 3 ≠ s.1.val := by
      unfold dist at *
      omega
    simp only [dual, dite_eq_left hj, hn, false_and, dite_false, Bool.xor_assoc, Bool.xor_self,
      Bool.xor_false]
  · simp only [dual, dite_eq_right hj]

def shearPerm (s : Shift) : Equiv.Perm (Bits H) :=
  (shear_inv s).toPerm _

theorem shear_preserves (s : Shift) : Preserves (H := H) (shearPerm s) := by
  intro h x y
  have aux : ∀ a b : Bits H, Agree h a b → Agree h (shear s a) (shear s b) := by
    intro a b hab i hi
    have he : a ⟨i.val - dist s, by omega⟩ = b ⟨i.val - dist s, by omega⟩ :=
      hab _ (by simp only; omega)
    simp only [shear, hab i hi, he]
  change Agree h x y ↔ Agree h (shear s x) (shear s y)
  exact ⟨aux x y, fun hxy => by simpa only [shear_inv s x, shear_inv s y] using aux _ _ hxy⟩

abbrev Letter := Option (Fin 2 ⊕ Shift)

def step : Letter → Equiv.Perm (Bits H)
  | none => Equiv.refl _
  | some (.inl i) => flipPerm i.val
  | some (.inr s) => shearPerm s

theorem step_preserves (l : Letter) : Preserves (H := H) (step l) := by
  rcases l with _ | (i | s)
  · exact fun _ _ _ => Iff.rfl
  · exact flip_preserves i.val
  · exact shear_preserves s

end E611.XTower

end

section

namespace E611.XTower

open Finset

variable {H : ℕ}

def sgn (a b : Bool) : ℝ := if a && b then -1 else 1

def wal (v x : Bits H) : ℝ := ∏ i, sgn (v i) (x i)

def mass (S : Finset (Bits H)) (v : Bits H) : ℝ := ∑ x ∈ S, wal v x

def blank : Bits H := fun _ => false

theorem wal_symm (v x : Bits H) : wal v x = wal x v := by
  apply prod_congr rfl
  intro i _
  simp only [sgn, Bool.and_comm]

theorem wal_sq (v x : Bits H) : wal v x * wal v x = 1 := by
  unfold wal
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  unfold sgn
  split <;> norm_num

theorem blank_mass (S : Finset (Bits H)) : mass S blank = S.card := by
  simp [mass, wal, blank, sgn]

theorem wal_flip (v x : Bits H) (i : Fin H) :
    wal v (flipBit i.val x) = wal v x * sgn (v i) true := by
  unfold wal
  have hm : (∏ j : Fin H, if j = i then sgn (v j) true else 1) = sgn (v i) true := by
    rw [prod_ite_eq', ite_eq_left (mem_univ _)]
  rw [← hm, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j
    cases v i <;> cases hx : x i <;> simp [flipBit, sgn, hx]
  · have hv : j.val ≠ i.val := fun h => hj (Fin.ext h)
    simp only [flipBit, ite_eq_right hv, ite_eq_right hj, mul_one]

theorem wal_ortho (x y : Bits H) :
    ∑ v, wal v x * wal v y = if x = y then (2 : ℝ)^H else 0 := by
  by_cases h : x = y
  · subst y
    simp [wal_sq, Bits]
  rw [ite_eq_right h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have he : ∀ v : Bits H,
      wal (flipPerm i.val v) x * wal (flipPerm i.val v) y = -(wal v x * wal v y) := by
    intro v
    change wal (flipBit i.val v) x * wal (flipBit i.val v) y = _
    rw [wal_symm _ x, wal_symm _ y, wal_flip, wal_flip, wal_symm x, wal_symm y]
    cases hx : x i <;> cases hy : y i <;> simp_all only [sgn, Bool.and_true, Bool.false_eq_true,
      ite_false, ite_true, Bool.true_eq_false, ne_eq, not_true_eq_false, not_false_eq_true]
    all_goals ring
  have hsum := Equiv.sum_comp (flipPerm (H := H) i.val) (fun v => wal v x * wal v y)
  simp only [he, sum_neg_distrib] at hsum
  linarith

theorem mass_pair (S T : Finset (Bits H)) :
    ∑ v, mass S v * mass T v = (2 : ℝ)^H * (S ∩ T).card := by
  simp only [mass, sum_mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ x ∈ S, ∑ y ∈ T, if x = y then (2 : ℝ)^H else 0 := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      simp only [wal_ortho]
    _ = (2 : ℝ)^H * (S ∩ T).card := by
      simp only [sum_ite_eq, ← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_comm]

theorem mass_flip (S : Finset (Bits H)) (v : Bits H) (i : Fin H) (hi : v i = true) :
    mass (S.image (flipPerm i.val)) v = -mass S v := by
  unfold mass
  rw [sum_image (flipPerm i.val).injective.injOn, ← sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  change wal v (flipBit i.val x) = _
  simp [wal_flip, hi, sgn]

theorem sgn_xor_right (a b c : Bool) : sgn a (b ^^ c) = sgn a b * sgn a c := by
  cases a <;> cases b <;> cases c <;> norm_num [sgn]

theorem sgn_xor_left (a b c : Bool) : sgn (a ^^ b) c = sgn a c * sgn b c := by
  cases a <;> cases b <;> cases c <;> norm_num [sgn]

def auxLeft (s : Shift) (v x : Bits H) (i : Fin H) : ℝ :=
  if i.val % 3 = s.1.val ∧ dist s ≤ i.val then
    sgn (v i) (x ⟨i.val - dist s, by omega⟩) else 1

def auxRight (s : Shift) (v x : Bits H) (j : Fin H) : ℝ :=
  if h : (j.val + dist s) % 3 = s.1.val ∧ j.val + dist s < H then
    sgn (v ⟨j.val + dist s, h.2⟩) (x j) else 1

theorem aux_prod (s : Shift) (v x : Bits H) :
    ∏ i, auxLeft s v x i = ∏ j, auxRight s v x j := by
  let L := univ.filter (fun i : Fin H => i.val % 3 = s.1.val ∧ dist s ≤ i.val)
  let R := univ.filter (fun j : Fin H => (j.val + dist s) % 3 = s.1.val ∧ j.val + dist s < H)
  have hL (i) (hi : i ∈ L) : i.val % 3 = s.1.val ∧ dist s ≤ i.val :=
    (mem_filter.mp hi).2
  have hR (j) (hj : j ∈ R) : (j.val + dist s) % 3 = s.1.val ∧ j.val + dist s < H :=
    (mem_filter.mp hj).2
  have lp : ∏ i ∈ L, auxLeft s v x i = ∏ i, auxLeft s v x i := by
    apply prod_subset (subset_univ L)
    intro i _ hi
    simp only [L, mem_filter, mem_univ, true_and] at hi
    exact ite_eq_right hi
  have rp : ∏ j ∈ R, auxRight s v x j = ∏ j, auxRight s v x j := by
    apply prod_subset (subset_univ R)
    intro j _ hj
    simp only [R, mem_filter, mem_univ, true_and] at hj
    exact dite_eq_right hj
  rw [← lp, ← rp]
  refine prod_bij' (fun i _ => ⟨i.val - dist s, by omega⟩)
    (fun j hj => ⟨j.val + dist s, (hR j hj).2⟩) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simpa only [R, mem_filter, mem_univ, true_and, Nat.sub_add_cancel (hL i hi).2] using
      And.intro (hL i hi).1 i.isLt
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (hR j hj).1, Nat.le_add_left _ _⟩
  · intro i hi
    exact Fin.ext (Nat.sub_add_cancel (hL i hi).2)
  · intro j _
    exact Fin.ext (Nat.add_sub_cancel _ _)
  · intro i hi
    simp only [auxLeft, auxRight, (hL i hi).2, ite_true, Nat.sub_add_cancel (hL i hi).2,
      (hL i hi).1, i.isLt, and_self, dite_true]

theorem wal_shear (s : Shift) (v x : Bits H) : wal v (shear s x) = wal (dual s v) x := by
  have hl (i : Fin H) : sgn (v i) (shear s x i) = sgn (v i) (x i) * auxLeft s v x i := by
    unfold shear auxLeft
    split
    · exact sgn_xor_right _ _ _
    · exact (mul_one _).symm
  have hr (j : Fin H) : sgn (dual s v j) (x j) = sgn (v j) (x j) * auxRight s v x j := by
    unfold dual auxRight
    split
    · exact sgn_xor_left _ _ _
    · exact (mul_one _).symm
  simp only [wal, hl, hr, prod_mul_distrib, aux_prod]

theorem mass_shear (S : Finset (Bits H)) (s : Shift) (v : Bits H) :
    mass (S.image (shearPerm s)) v = mass S (dual s v) := by
  unfold mass
  rw [sum_image (shearPerm s).injective.injOn]
  exact sum_congr rfl (fun x _ => wal_shear s v x)

end E611.XTower

end

section

namespace E611.XTower

open Finset

variable {H : ℕ}

def Starts (v : Bits H) (i : Fin H) : Prop :=
  v i = true ∧ ∀ j : Fin H, j.val < i.val → v j = false

theorem starts_exists (v : Bits H) (hv : v ≠ blank) : ∃ i, Starts v i := by
  let s := univ.filter (fun i => v i = true)
  have hn : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, by simpa [blank] using hi⟩⟩
  refine ⟨s.min' hn, (mem_filter.mp (s.min'_mem hn)).2, ?_⟩
  intro j hj
  by_contra h
  have hj' : j ∈ s := mem_filter.mpr ⟨mem_univ _, by simpa using h⟩
  exact (not_le_of_gt hj) (s.min'_le j hj')

noncomputable def selectShift (v : Bits H) (r : Fin 2) : Shift :=
  if h : v ≠ blank then (⟨(starts_exists v h).choose.val % 3, by omega⟩, r) else (0, r)

noncomputable def send (z : Bits H × Fin 2) : Bits H :=
  dual (selectShift z.1 z.2) z.1

def Deep (v : Bits H) : Prop :=
  v ≠ blank ∧ ∀ i : Fin H, i.val < 2 → v i = false

/- The first two nonzero bits determine the residue class and the displacement. -/

def Two (v : Bits H) (a b : Fin H) : Prop :=
  a.val < b.val ∧ v a = true ∧ v b = true ∧
    ∀ j : Fin H, j.val < b.val → v j = true → j = a

theorem Two.nonblank {v : Bits H} {a b : Fin H} (h : Two v a b) : v ≠ blank := by
  intro he
  have ht := h.2.1
  rw [he] at ht
  exact Bool.false_ne_true ht

theorem Two.last_le {v : Bits H} {a b c d : Fin H} (h : Two v a b) (g : Two v c d) :
    b.val ≤ d.val := by
  by_contra! hlt
  have hc := h.2.2.2 c (lt_trans g.1 hlt) g.2.1
  have hd := h.2.2.2 d hlt g.2.2.1
  have := g.1
  rw [hc, hd] at this
  exact (lt_irrefl _ this)

theorem Two.unique {v : Bits H} {a b c d : Fin H} (h : Two v a b) (g : Two v c d) :
    a = c ∧ b = d := by
  have hb : b = d := Fin.ext (le_antisymm (h.last_le g) (g.last_le h))
  subst d
  exact ⟨g.2.2.2 a h.1 h.2.1, rfl⟩

theorem shifted_two (v : Bits H) (hv : Deep v) (r : Fin 2) :
    ∃ a b : Fin H, Two (send (v,r)) a b ∧
      b.val = a.val + r.val + 1 ∧
      (selectShift v r).1.val = b.val % 3 ∧ (selectShift v r).2 = r := by
  let i := (starts_exists v hv.1).choose
  have hi : Starts v i := (starts_exists v hv.1).choose_spec
  have hi2 : 2 ≤ i.val := by
    by_contra! hf
    exact Bool.false_ne_true ((hv.2 i hf).symm.trans hi.1)
  let s := selectShift v r
  have hs : s.1.val = i.val % 3 ∧ s.2 = r := by
    simp only [s, i, selectShift, dite_eq_left hv.1, and_self]
  have hd : dist s = r.val + 1 := by rw [dist, hs.2]
  let a : Fin H := ⟨i.val - dist s, by omega⟩
  have ha : a.val + dist s = i.val := Nat.sub_add_cancel (by omega)
  have hai : a.val < i.val := by omega
  refine ⟨a, i, ?_, by omega, hs⟩
  change Two (dual s v) a i
  refine ⟨hai, ?_, ?_, ?_⟩
  · have h1 : (a.val + dist s) % 3 = s.1.val ∧ a.val + dist s < H := by
      rw [ha]
      exact ⟨hs.1.symm, i.isLt⟩
    rw [dual, dite_eq_left h1, hi.2 a hai, show (⟨a.val + dist s, h1.2⟩ : Fin H) = i from
      Fin.ext ha, hi.1]
    rfl
  · have h1 : ¬ ((i.val + dist s) % 3 = s.1.val ∧ i.val + dist s < H) := by omega
    rw [dual, dite_eq_right h1, hi.1]
  · intro j hj hu
    rw [dual, hi.2 j hj] at hu
    split at hu
    next ht =>
      have hle : i.val ≤ j.val + dist s := by
        by_contra! hj'
        rw [hi.2 ⟨_, ht.2⟩ hj'] at hu
        contradiction
      apply Fin.ext
      omega
    next => contradiction

theorem send_nonblank (v : Bits H) (hv : Deep v) (r : Fin 2) :
    send (v,r) ≠ blank := by
  obtain ⟨_, _, h, _⟩ := shifted_two v hv r
  exact h.nonblank

theorem send_inj {v w : Bits H} (hv : Deep v) (hw : Deep w) (r t : Fin 2)
    (he : send (v,r) = send (w,t)) : (v,r) = (w,t) := by
  obtain ⟨a,b,hv',hb,hv1,hv2⟩ := shifted_two v hv r
  obtain ⟨c,d,hw',hd,hw1,hw2⟩ := shifted_two w hw t
  rw [he] at hv'
  obtain ⟨rfl,rfl⟩ := hv'.unique hw'
  have hrt : r = t := Fin.ext (by omega)
  have hs : selectShift v r = selectShift w t := by
    exact Prod.ext (Fin.ext (hv1.trans hw1.symm)) (hv2.trans (hrt.trans hw2.symm))
  change dual (selectShift v r) v = dual (selectShift w t) w at he
  rw [hs] at he
  exact Prod.ext ((dual_inv _).injective he) hrt

end E611.XTower

end

section

namespace E611.XTower

open Finset

variable {H : ℕ}

def loss (S : Finset (Bits H)) (v : Bits H) (l : Letter) : ℝ :=
  (mass S v - mass (S.image (step l)) v)^2

theorem loss_nonneg (S : Finset (Bits H)) (v : Bits H) (l : Letter) :
    0 ≤ loss S v l :=
  sq_nonneg _

theorem loss_le_all (S : Finset (Bits H)) (v : Bits H) (l : Letter) :
    loss S v l ≤ ∑ j, loss S v j :=
  single_le_sum (fun j _ => loss_nonneg S v j) (mem_univ l)

theorem early_loss (S : Finset (Bits H)) (v : Bits H) (hv : v ≠ blank) (he : ¬ Deep v) :
    4 * mass S v ^ 2 ≤ ∑ j, loss S v j := by
  have h : ¬ ∀ i : Fin H, i.val < 2 → v i = false := fun h => he ⟨hv,h⟩
  push Not at h
  obtain ⟨i, hi, hi'⟩ := h
  have hbit : v i = true := by simpa using hi'
  apply le_trans _ (loss_le_all S v (some (.inl ⟨i.val, hi⟩)))
  change 4 * mass S v ^ 2 ≤ (mass S v - mass (S.image (flipPerm i.val)) v)^2
  rw [mass_flip S v i hbit]
  exact le_of_eq (by ring)

noncomputable def pushed (S : Finset (Bits H)) (v : Bits H) : ℝ := by
  classical
  exact if Deep v then ∑ r : Fin 2, mass S (send (v,r)) ^ 2 else 0

theorem move_loss (S : Finset (Bits H)) (v : Bits H) (r : Fin 2) :
    3 * mass S v ^ 2 ≤ 4 * mass S (send (v,r)) ^ 2 + 12 * ∑ j, loss S v j := by
  let s := selectShift v r
  have h := loss_le_all S v (some (.inr s))
  change (mass S v - mass (S.image (shearPerm s)) v)^2 ≤ _ at h
  rw [mass_shear] at h
  change (mass S v - mass S (send (v,r)))^2 ≤ _ at h
  linarith only [h, sq_nonneg (3 * mass S v - 4 * mass S (send (v,r)))]

theorem pointwise (S : Finset (Bits H)) (v : Bits H) (hv : v ≠ blank) :
    6 * mass S v ^ 2 ≤ 4 * pushed S v + 24 * ∑ j, loss S v j := by
  classical
  unfold pushed
  by_cases he : Deep v
  · rw [ite_eq_left he, Fin.sum_univ_two]
    linarith only [move_loss S v 0, move_loss S v 1]
  · rw [ite_eq_right he]
    linarith only [early_loss S v hv he, sq_nonneg (mass S v)]

def active (H : ℕ) : Finset (Bits H) := univ.erase blank

theorem active_iff (v : Bits H) : v ∈ active H ↔ v ≠ blank := by
  simp [active]

theorem pushed_bound (S : Finset (Bits H)) :
    ∑ v ∈ active H, pushed S v ≤ ∑ v ∈ active H, mass S v ^ 2 := by
  classical
  let A := ((active H).filter Deep) ×ˢ (univ : Finset (Fin 2))
  have hd {z : Bits H × Fin 2} (hz : z ∈ A) : Deep z.1 :=
    (mem_filter.mp (mem_product.mp hz).1).2
  have hinj : Set.InjOn send (↑A : Set (Bits H × Fin 2)) := by
    rintro ⟨v,r⟩ hv ⟨w,t⟩ hw hh
    exact send_inj (hd hv) (hd hw) r t hh
  have hsub : A.image send ⊆ active H := by
    intro w hw
    obtain ⟨⟨v,r⟩,h,rfl⟩ := mem_image.mp hw
    exact (active_iff _).mpr (send_nonblank v (hd h) r)
  calc
    _ = ∑ w ∈ A.image send, mass S w ^ 2 := by
      rw [sum_image hinj]
      unfold A
      rw [sum_product, sum_filter]
      rfl
    _ ≤ ∑ v ∈ active H, mass S v ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

theorem mass_active (S : Finset (Bits H)) :
    ∑ v ∈ active H, mass S v ^ 2 = (2 : ℝ)^H * S.card - (S.card : ℝ)^2 := by
  have h := add_sum_erase univ (fun v => mass S v ^ 2) (mem_univ blank)
  rw [blank_mass] at h
  have hm : ∑ v, mass S v ^ 2 = (2 : ℝ)^H * S.card := by
    simp only [pow_two, mass_pair, inter_self]
  rw [hm] at h
  unfold active
  linarith only [h]

theorem energy (S : Finset (Bits H)) :
    (2 : ℝ)^H * S.card - (S.card : ℝ)^2 ≤ 12 * ∑ j, ∑ v, loss S v j := by
  have h : ∑ v ∈ active H, 6 * mass S v ^ 2 ≤
      ∑ v ∈ active H, (4 * pushed S v + 24 * ∑ j, loss S v j) := by
    apply sum_le_sum
    intro v hv
    exact pointwise S v ((active_iff v).mp hv)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h
  have hl : ∑ v ∈ active H, ∑ j, loss S v j ≤ ∑ j, ∑ v, loss S v j := by
    rw [sum_comm (s := active H)]
    apply sum_le_sum
    intro j _
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => loss_nonneg S v j)
  rw [← mass_active]
  linarith only [h, hl, pushed_bound S]

end E611.XTower

end

section

namespace E611.XTower

open Finset

variable {H : ℕ}

def grow (S : Finset (Bits H)) : Finset (Bits H) :=
  univ.biUnion fun j : Letter => S.image (step j)

theorem image_subset_grow (S : Finset (Bits H)) (j : Letter) :
    S.image (step j) ⊆ grow S := by
  intro x hx
  exact mem_biUnion.mpr ⟨j, mem_univ _, hx⟩

theorem subset_grow (S : Finset (Bits H)) : S ⊆ grow S := by
  intro x hx
  exact image_subset_grow S none (mem_image.mpr ⟨x,hx,rfl⟩)

theorem loss_sum (S : Finset (Bits H)) (j : Letter) :
    ∑ v, loss S v j ≤ 2 * (2 : ℝ)^H * ((grow S).card - (S.card : ℝ)) := by
  let T := S.image (step j)
  have ht : T.card = S.card := card_image_of_injective _ (step j).injective
  have hu : S ∪ T ⊆ grow S := union_subset (subset_grow S) (image_subset_grow S j)
  have hc : S.card + S.card ≤ (grow S).card + (S ∩ T).card := by
    have h := card_union_add_card_inter S T
    have := card_le_card hu
    omega
  have hcr : (S.card : ℝ) + S.card ≤ (grow S).card + ((S ∩ T).card : ℝ) := by
    exact_mod_cast hc
  calc
    _ = ∑ v, (mass S v * mass S v + mass T v * mass T v -
        2 * (mass S v * mass T v)) := by
      apply sum_congr rfl
      intro v _
      change (mass S v - mass T v)^2 = _
      ring
    _ ≤ 2 * (2 : ℝ)^H * ((grow S).card - (S.card : ℝ)) := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, mass_pair, mass_pair, mass_pair,
        inter_self, inter_self, ht]
      linarith only [mul_le_mul_of_nonneg_left hcr (show 0 ≤ (2 : ℝ)^H by positivity)]

theorem total_loss (S : Finset (Bits H)) :
    ∑ j, ∑ v, loss S v j ≤ 18 * (2 : ℝ)^H * ((grow S).card - (S.card : ℝ)) := by
  have h := sum_le_card_nsmul univ (fun j => ∑ v, loss S v j)
    _ (fun j _ => loss_sum S j)
  have hc : Fintype.card Letter = 9 := by simp [Letter, Shift]
  rw [card_univ, hc, nsmul_eq_mul] at h
  exact h.trans_eq (by norm_num; ring)

theorem growth (S : Finset (Bits H)) (hs : 2 * S.card ≤ 2^H) :
    433 * S.card ≤ 432 * (grow S).card := by
  have hs' : 2 * (S.card : ℝ) ≤ (2 : ℝ)^H := by exact_mod_cast hs
  have hsq := mul_le_mul_of_nonneg_right hs' (show 0 ≤ (S.card : ℝ) by positivity)
  have hpow : 0 < (2 : ℝ)^H := by positivity
  have h : 433 * (S.card : ℝ) ≤ 432 * ((grow S).card : ℝ) := by
    apply le_of_mul_le_mul_left _ hpow
    linarith only [hsq, energy S, total_loss S]
  exact_mod_cast h

end E611.XTower

end

section

namespace E611

open Finset

namespace XTower

variable {H : ℕ}

def spread (S : Finset (Bits H)) : ℕ → Finset (Bits H)
  | 0 => S
  | n+1 => grow (spread S n)

/- Before reaching half the leaves, each step adds at least |S| / 432 leaves. -/

theorem spread_rate (S : Finset (Bits H)) (n : ℕ)
    (h : 2 * (spread S n).card ≤ 2^H) :
    S.card ≤ (spread S n).card ∧ (432 + n) * S.card ≤ 432 * (spread S n).card := by
  induction n with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    rw [spread] at h ⊢
    have hsub := card_le_card (subset_grow (spread S n))
    have hprev := le_trans (Nat.mul_le_mul_left 2 hsub) h
    obtain ⟨ha, hb⟩ := ih hprev
    have hstep := growth (spread S n) hprev
    rw [Nat.add_succ, Nat.succ_mul]
    exact ⟨ha.trans hsub, by omega⟩

theorem enough (S : Finset (Bits H)) (n : ℕ) (hn : 63 * 432 ≤ n) :
    min (2^H) (128 * S.card) ≤ 2 * (spread S n).card := by
  by_cases h : 2 * (spread S n).card ≤ 2^H
  · apply le_trans (min_le_right _ _)
    have hle := (Nat.mul_le_mul_right S.card (Nat.add_le_add_left hn 432)).trans
      (spread_rate S n h).2
    omega
  · exact (min_le_left _ _).trans (le_of_not_ge h)

theorem words (n : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ H : ℕ, ∃ p : Fin d → Equiv.Perm (Bits H),
      (∀ i, Preserves (p i)) ∧
      ∀ S : Finset (Bits H), spread S n ⊆ univ.biUnion fun i => S.image (p i) := by
  induction n with
  | zero =>
    refine ⟨1, Nat.one_pos, fun H => ⟨fun _ => Equiv.refl _, fun _ _ _ _ => Iff.rfl, ?_⟩⟩
    intro S x hx
    exact mem_biUnion.mpr ⟨0, mem_univ _, mem_image.mpr ⟨x, hx, rfl⟩⟩
  | succ n ih =>
    obtain ⟨d, hd, h⟩ := ih
    let A := Letter × Fin d
    let e := Fintype.equivFin A
    refine ⟨Fintype.card A, Fintype.card_pos_iff.mpr ⟨(none, ⟨0, hd⟩)⟩, ?_⟩
    intro H
    obtain ⟨p, hp, him⟩ := h H
    refine ⟨fun i => (p (e.symm i).2).trans (step (e.symm i).1), ?_, ?_⟩
    · intro i k x y
      exact (hp _ k x y).trans (step_preserves _ k _ _)
    · intro S y hy
      rw [spread] at hy
      obtain ⟨l, _, hy'⟩ := mem_biUnion.mp hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy'
      obtain ⟨j, _, hx'⟩ := mem_biUnion.mp (him S hx)
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hx'
      refine mem_biUnion.mpr ⟨e (l,j), mem_univ _, mem_image.mpr ⟨z, hz, ?_⟩⟩
      exact congrArg (fun c : A => step c.1 (p c.2 z)) (e.symm_apply_apply (l,j))

end XTower

theorem hasExpander : HasExpander := by
  obtain ⟨d, hd, h⟩ := XTower.words (63 * 432)
  refine ⟨d, hd, ?_⟩
  intro H
  obtain ⟨p, hp, him⟩ := h H
  refine ⟨p, hp, ?_⟩
  intro S
  exact (XTower.enough S _ le_rfl).trans (Nat.mul_le_mul_left 2 (card_le_card (him S)))

end E611

end
