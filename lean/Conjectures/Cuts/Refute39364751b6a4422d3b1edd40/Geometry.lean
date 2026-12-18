import Mathlib.Data.Nat.Log
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

/- Signed jumps, integer lifts of the cycle, and dyadic blocks. -/
namespace Veto
open Finset

abbrev Step := ℕ × Bool

def jump (p : Step) : ℤ := if p.2 then 2 ^ p.1 else -(2 ^ p.1)

theorem jump_size (p : Step) : (jump p).natAbs = 2 ^ p.1 := by
  unfold jump
  split <;> simp [Int.natAbs_pow]

theorem jump_dvd (p : Step) (i : ℕ) :
    (2 : ℤ) ^ i ∣ jump p ↔ i ≤ p.1 := by
  rw [← Int.natAbs_dvd_natAbs, jump_size, Int.natAbs_pow]
  exact Nat.pow_dvd_pow_iff_le_right (by decide)

theorem sep {p q : Step} {j : ℕ} (hne : p.1 ≠ q.1)
    (hp : p.1 < j) : ¬ (jump p ≡ jump q [ZMOD 2 ^ j]) := by
  intro h
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · have hq := Int.modEq_zero_iff_dvd.mpr ((jump_dvd q (p.1+1)).mpr hlt)
    have hb := (h.of_dvd (pow_dvd_pow 2 hp)).trans hq
    have := (jump_dvd p _).mp (Int.modEq_zero_iff_dvd.mp hb)
    omega
  · have he := Int.modEq_zero_iff_dvd.mpr ((jump_dvd p (q.1+1)).mpr hlt)
    have hb := (h.symm.of_dvd (pow_dvd_pow 2 (show q.1+1 ≤ j by omega))).trans he
    have := (jump_dvd q _).mp (Int.modEq_zero_iff_dvd.mp hb)
    omega

def disp (l : List Step) : ℤ := (l.map jump).sum

@[simp] theorem disp_nil : disp [] = 0 := rfl

@[simp] theorem disp_cons (p : Step) (l : List Step) :
    disp (p :: l) = jump p + disp l := by simp [disp]

theorem disp_append (l m : List Step) : disp (l ++ m) = disp l + disp m := by
  simp [disp]

def reverseSteps (l : List Step) := l.map fun p => (p.1, !p.2)

@[simp] theorem reverse_len (l : List Step) : (reverseSteps l).length = l.length :=
  List.length_map _

@[simp] theorem reverse_disp (l : List Step) : disp (reverseSteps l) = -disp l := by
  induction l with
  | nil => simp [reverseSteps]
  | cons p l ih =>
    change disp ((p.1, !p.2) :: reverseSteps l) = _
    simp only [disp_cons, ih, jump]
    cases p.2 <;> simp <;> omega

def usage (S : Finset ℕ) (l : List Step) : ℕ :=
  l.countP fun p => decide (p.1 ∈ S)

theorem usage_le (S : Finset ℕ) (l : List Step) : usage S l ≤ l.length :=
  List.countP_le_length

@[simp] theorem usage_nil (S : Finset ℕ) : usage S [] = 0 := rfl

@[simp] theorem usage_cons (S : Finset ℕ) (p : Step) (l : List Step) :
    usage S (p::l) = usage S l + if p.1 ∈ S then 1 else 0 := by
  simp [usage, List.countP_cons]

theorem usage_disjoint {S T : Finset ℕ} (hd : Disjoint S T) (l : List Step) :
    usage (S ∪ T) l = usage S l + usage T l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hh : p.1 ∈ S → p.1 ∉ T := fun h => disjoint_left.mp hd h
    simp only [usage_cons, mem_union, ih]
    split_ifs <;> grind

theorem usage_mono {S T : Finset ℕ} (h : S ⊆ T) (l : List Step) :
    usage S l ≤ usage T l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have := @h p.1
    rw [usage_cons, usage_cons]
    split_ifs <;> grind

inductive Live (P : ℤ → Prop) : ℕ → ℤ → Prop
  | root {x} : P x → Live P 0 x
  | hold {t x} : Live P t x → Live P (t+1) x
  | meet {t x} (p q : Step) : p.1 ≠ q.1 → Live P t (x + jump p) →
      Live P t (x + jump q) → Live P (t+1) x

variable {P Q : ℤ → Prop} {t : ℕ} {x : ℤ}

theorem Live.lift (h : Live P t x) (hPQ : ∀ z, P z → Q z) : Live Q t x := by
  induction h with
  | root hp => exact .root (hPQ _ hp)
  | hold _ ih => exact .hold ih
  | meet p q hne _ _ h₁ h₂ => exact .meet p q hne h₁ h₂

theorem Live.trail (h : Live P t x) :
    ∃ l : List Step, l.length ≤ t ∧ P (x + disp l) := by
  induction h with
  | root hp => exact ⟨[], le_rfl, by simpa using hp⟩
  | hold _ ih =>
    obtain ⟨l,hl,he⟩ := ih
    exact ⟨l,Nat.le_succ_of_le hl,he⟩
  | meet p _ _ _ _ h₁ _ =>
    obtain ⟨l,hl,he⟩ := h₁
    exact ⟨p::l,Nat.succ_le_succ hl, by simpa [add_assoc] using he⟩

theorem Live.common (h : Live P t x) {j : ℕ} {v : ℤ}
    (hc : ∀ z, P z → z ≡ v [ZMOD 2 ^ j]) : x ≡ v [ZMOD 2 ^ j] := by
  induction h with
  | root hp => exact hc _ hp
  | hold _ ih => exact ih
  | @meet t y p q hn _ _ h₁ h₂ =>
    have hpq : jump p ≡ jump q [ZMOD 2 ^ j] := by
      simpa using (h₁.trans h₂.symm).sub (Int.ModEq.refl y)
    have hp := le_of_not_gt (fun hp => sep hn hp hpq)
    have hz : jump p ≡ 0 [ZMOD 2 ^ j] :=
      Int.modEq_zero_iff_dvd.mpr ((jump_dvd p j).mpr hp)
    exact (by simpa using ((Int.ModEq.refl y).add hz).symm.trans h₁)

end Veto

/- A backward path must spend a jump for each successive doubling in a bit interval. -/
namespace Veto
open Finset

def Near (j : ℕ) (x : ℤ) (r : ℕ) : Prop :=
  ∃ u : ℤ, x ≡ u [ZMOD 2 ^ j] ∧ u.natAbs ≤ r

variable {j i r s n c t : ℕ} {x y z v : ℤ} {p q : Step} {P : ℤ → Prop}

theorem Near.self (j : ℕ) (x : ℤ) : Near j x x.natAbs :=
  ⟨x, Int.ModEq.refl _, le_rfl⟩

theorem Near.of_mod (h : x ≡ 0 [ZMOD 2 ^ j]) : Near j x 0 := ⟨0,h,le_rfl⟩

theorem Near.mono (h : Near j x r) (hr : r ≤ s) : Near j x s := by
  obtain ⟨u, hu, hu'⟩ := h
  exact ⟨u, hu, hu'.trans hr⟩

theorem Near.reduce (h : Near j x r) (hi : i ≤ j) : Near i x r := by
  obtain ⟨u, hu, hu'⟩ := h
  exact ⟨u, hu.of_dvd (pow_dvd_pow 2 hi), hu'⟩

theorem Near.add (h : Near j x r) (h' : Near j y s) : Near j (x+y) (r+s) := by
  obtain ⟨u, hu, hu'⟩ := h
  obtain ⟨w, hw, hw'⟩ := h'
  exact ⟨u+w, hu.add hw, (Int.natAbs_add_le _ _).trans (Nat.add_le_add hu' hw')⟩

theorem Near.sub (h : Near j x r) (h' : Near j y s) : Near j (x-y) (r+s) := by
  obtain ⟨u, hu, hu'⟩ := h
  obtain ⟨w, hw, hw'⟩ := h'
  exact ⟨u-w, hu.sub hw, (Int.natAbs_sub_le _ _).trans (Nat.add_le_add hu' hw')⟩

theorem Near.shift (h : Near j x r) (he : y ≡ x [ZMOD 2 ^ j]) : Near j y r := by
  obtain ⟨u, hu, hu'⟩ := h
  exact ⟨u, he.trans hu, hu'⟩

theorem price_outside (hp : p.1 ∉ Ico i j) : Near j (jump p) (2 ^ i) := by
  by_cases hj : j ≤ p.1
  · exact (Near.of_mod (Int.modEq_zero_iff_dvd.mpr ((jump_dvd p _).mpr hj))).mono
      (Nat.zero_le _)
  · have hi : p.1 ≤ i := by rw [mem_Ico] at hp; omega
    exact (Near.self _ _).mono (by rw [jump_size]; exact Nat.pow_le_pow_right (by decide) hi)

theorem two_landings (hp : p.1 < j) (hne : p.1 ≠ q.1)
    (h₁ : x + jump p ≡ y [ZMOD 2 ^ j]) (h₂ : x + jump q ≡ z [ZMOD 2 ^ j])
    (hy : y.natAbs < 2 ^ n) (hz : z.natAbs < 2 ^ n) :
    p.1 ≤ n ∨ q.1 ≤ n := by
  by_contra! hn
  have he : jump p - jump q ≡ y-z [ZMOD 2 ^ j] := by
    simpa using h₁.sub h₂
  have hneq : y-z ≠ 0 := by
    intro h
    have hh : y = z := sub_eq_zero.mp h
    subst z
    apply sep hne hp
    simpa using (h₁.trans h₂.symm).sub (Int.ModEq.refl x)
  have hd := he.of_dvd (pow_dvd_pow 2 (show n + 1 ≤ j from by omega))
  have hh : (2:ℤ) ^ (n+1) ∣ y-z := by
    apply Int.modEq_zero_iff_dvd.mp
    apply hd.symm.trans
    apply Int.modEq_zero_iff_dvd.mpr
    exact dvd_sub ((jump_dvd p _).mpr hn.1) ((jump_dvd q _).mpr hn.2)
  have hu := Nat.le_of_dvd (Int.natAbs_pos.mpr hneq) (Int.natAbs_dvd_natAbs.mpr hh)
  rw [Int.natAbs_pow, show (2:ℤ).natAbs = 2 by decide, pow_succ] at hu
  have := Int.natAbs_sub_le y z
  omega

def Reach (P : ℤ → Prop) (x v : ℤ) (t i j c s : ℕ) : Prop :=
  ∃ l : List Step, l.length ≤ t ∧ P (x + disp l) ∧
    ∃ u : ℤ, x-v ≡ u [ZMOD 2 ^ j] ∧
      u.natAbs + s * 2 ^ i < 2 ^ (i+c+usage (Ico i j) l)

theorem Reach.outside (h : Reach P (x + jump p) v t i j c (s+1))
    (hp : p.1 ∉ Ico i j) : Reach P x v (t+1) i j c s := by
  obtain ⟨l, hl, hh, u, hu, hw⟩ := h
  obtain ⟨y,hy,hy'⟩ := price_outside hp
  refine ⟨p::l, Nat.succ_le_succ hl, by simpa [add_assoc] using hh, u-y, ?_, ?_⟩
  · simpa [add_sub_right_comm] using hu.sub hy
  · simp only [usage_cons, ite_eq_right hp, Nat.add_zero]
    rw [Nat.succ_mul] at hw
    have := Int.natAbs_sub_le u y
    omega

theorem reach_step (_hp : p.1 ∈ Ico i j) {u : ℤ} {l : List Step}
    (_hl : l.length ≤ t) (_hh : P (x+jump p+disp l))
    (hu : x+jump p-v ≡ u [ZMOD 2 ^ j]) (hw : u.natAbs + (s+1)*2^i < 2^(i+c+n))
    (hs : p.1 ≤ i+c+n) (m : List Step) (hm : m.length ≤ t)
    (he : P (x+jump q+disp m)) (ht : n ≤ usage (Ico i j) m)
    (hq : q.1 ∈ Ico i j) : Reach P x v (t+1) i j c s := by
  refine ⟨q::m, Nat.succ_le_succ hm, by simpa [add_assoc] using he, u-jump p, ?_, ?_⟩
  · simpa [add_sub_right_comm] using hu.sub (Int.ModEq.refl (jump p))
  · simp only [usage_cons, ite_eq_left hq]
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show i+c+n+1 ≤ i+c+(usage (Ico i j) m+1) from by omega))
    rw [pow_succ]
    rw [Nat.succ_mul] at hw
    have he' := Int.natAbs_sub_le u (jump p)
    rw [jump_size] at he'
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hs
    linarith only [hw, he', this, Nat.zero_le (2^i)]

theorem Live.barrier (h : Live P t x) {s : ℕ}
    (hP : ∀ z, P z → ∃ u : ℤ, z-v ≡ u [ZMOD 2 ^ j] ∧
      u.natAbs + (s+t)*2^i < 2^(i+c)) : Reach P x v t i j c s := by
  induction h generalizing s with
  | root h =>
    obtain ⟨u,hu,hb⟩ := hP _ h
    exact ⟨[],le_rfl,by simpa using h,u,hu,hb⟩
  | @hold t x _ ih =>
    obtain ⟨l,hl,hh,u,hu,hw⟩ := ih (s := s+1) (by
      rw [show s+1+t = s+(t+1) by omega]; exact hP)
    rw [Nat.succ_mul] at hw
    exact ⟨l,Nat.le_succ_of_le hl,hh,u,hu,by linarith only [hw, Nat.zero_le (2^i)]⟩
  | @meet t x p q hn _ _ hp hq =>
    rw [show s+(t+1) = s+1+t by omega] at hP
    specialize hp hP
    specialize hq hP
    by_cases h₁ : p.1 ∈ Ico i j
    · by_cases h₂ : q.1 ∈ Ico i j
      · obtain ⟨l,hl,hh,u,hu,hw⟩ := hp
        obtain ⟨m,hm,he,w,hw',hb⟩ := hq
        let a := max (usage (Ico i j) l) (usage (Ico i j) m)
        have ha : usage (Ico i j) l ≤ a := le_max_left _ _
        have ha' : usage (Ico i j) m ≤ a := le_max_right _ _
        have hA := hw.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
          (Nat.add_le_add_left ha (i+c)))
        have hB := hb.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
          (Nat.add_le_add_left ha' (i+c)))
        rw [add_sub_right_comm] at hu hw'
        have hd := two_landings (mem_Ico.mp h₁).2 hn hu hw' (n := i+c+a)
          (by omega) (by omega)
        rw [← add_sub_right_comm] at hu hw'
        rcases le_total (usage (Ico i j) l) (usage (Ico i j) m) with h|h
        · have ha'' : a ≤ usage (Ico i j) m := max_le h le_rfl
          rcases hd with h'|h'
          · exact reach_step h₁ hl hh hu hA h' m hm he ha'' h₂
          · exact reach_step h₂ hm he hw' hB h' m hm he ha'' h₂
        · have ha'' : a ≤ usage (Ico i j) l := max_le le_rfl h
          rcases hd with h'|h'
          · exact reach_step h₁ hl hh hu hA h' l hl hh ha'' h₁
          · exact reach_step h₂ hm he hw' hB h' l hl hh ha'' h₁
      · exact hq.outside h₂
    · exact hp.outside h₁

end Veto

/- Peeling off one even digit or a signed digit followed by zero. -/
namespace Veto
open Finset

def Light (w : ℕ) (x : ℤ) : Prop :=
  ∃ l : List Step, l.length ≤ w ∧ x = disp l

variable {w u n i : ℕ} {x y : ℤ}

theorem Light.zero (n : ℕ) : Light n 0 := ⟨[],Nat.zero_le _,rfl⟩
theorem Light.one (p : Step) : Light 1 (jump p) :=
  ⟨[p], le_rfl, by simp⟩

theorem Light.small (h : x = 1 ∨ x = -1) : Light 1 x := by
  rcases h with h|h
  · rw [h]; exact Light.one (0,true)
  · rw [h]; exact Light.one (0,false)

theorem Light.add (h : Light w x) (hy : Light u y) : Light (w+u) (x+y) := by
  obtain ⟨l,hl,rfl⟩ := h
  obtain ⟨m,hm,rfl⟩ := hy
  exact ⟨l++m,by simpa using Nat.add_le_add hl hm,(disp_append _ _).symm⟩

theorem Light.mono (h : Light w x) (h' : w ≤ u) : Light u x := by
  obtain ⟨l,hl,he⟩ := h
  exact ⟨l,hl.trans h',he⟩

theorem Light.neg (h : Light w x) : Light w (-x) := by
  obtain ⟨l,hl,rfl⟩ := h
  exact ⟨reverseSteps l, by simpa, by simp⟩

theorem Light.shift (i : ℕ) (h : Light w x) : Light w (2^i*x) := by
  obtain ⟨l,hl,rfl⟩ := h
  refine ⟨l.map (fun p => (i+p.1,p.2)),by simpa,?_⟩
  clear hl
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, disp_cons, disp_cons, mul_add, ih]
    simp [jump,pow_add,apply_ite]

theorem Light.short_nat {a : ℕ} (ha : a < 2 ^ n) : Light n (a:ℤ) := by
  induction n generalizing a with
  | zero =>
    have := Nat.eq_zero_of_le_zero (show a ≤ 0 by simpa using ha)
    subst a
    exact Light.zero 0
  | succ n ih =>
    rw [pow_succ] at ha
    have h := (ih (a := a/2) (by omega)).shift 1
    norm_num at h
    rcases (show (a:ℤ) = 2 * ((a/2:ℕ):ℤ) ∨ (a:ℤ) = 2 * ((a/2:ℕ):ℤ) + 1 by omega)
      with he|he
    · rw [he]; exact h.mono (Nat.le_succ _)
    · rw [he]; exact h.add (Light.small (.inl rfl))

theorem Light.short (h : x.natAbs < 2 ^ n) : Light n x := by
  have ha := Light.short_nat h
  rcases (show x = (x.natAbs:ℤ) ∨ x = -(x.natAbs:ℤ) by omega) with he|he
  · rw [he]; exact ha
  · rw [he]; exact ha.neg

private theorem halving (p : Step) :
    jump p = 1 ∨ jump p = -1 ∨ ∃ z, Light 1 z ∧ jump p = 2*z := by
  rcases p with ⟨i,b⟩
  cases i with
  | zero => cases b <;> simp [jump]
  | succ i =>
    exact Or.inr (Or.inr ⟨jump (i,b), Light.one _, by cases b <;> simp [jump,pow_succ']⟩)

private def Peel (w : ℕ) (x : ℤ) :=
  (∃ y, Light w y ∧ x = 2*y) ∨
  (∃ y d : ℤ, 0 < w ∧ Light (w-1) y ∧ (d = 1 ∨ d = -1) ∧ x = 2*y+d)

private theorem Peel.step (p : Step) (h : Peel w x) : Peel (w+1) (jump p+x) := by
  rcases halving p with hd|hd
  · rcases h with ⟨y,hy,rfl⟩ | ⟨y,d,hw,hy,hd',rfl⟩
    · exact Or.inr ⟨y,_,Nat.succ_pos _,hy,Or.inl hd,add_comm _ _⟩
    · rcases hd' with rfl|rfl
      · exact Or.inl ⟨y+1, (hy.add (Light.small (Or.inl rfl))).mono (by omega), by omega⟩
      · exact Or.inl ⟨y, hy.mono (by omega), by omega⟩
  rcases hd with hd | ⟨z,hz,he⟩
  · rcases h with ⟨y,hy,rfl⟩ | ⟨y,d,hw,hy,hd',rfl⟩
    · exact Or.inr ⟨y,_,Nat.succ_pos _,hy,Or.inr hd,add_comm _ _⟩
    · rcases hd' with rfl|rfl
      · exact Or.inl ⟨y,hy.mono (by omega),by omega⟩
      · exact Or.inl ⟨y+(-1),(hy.add (Light.small (Or.inr rfl))).mono (by omega),by omega⟩
  · rcases h with ⟨y,hy,rfl⟩ | ⟨y,d,hw,hy,hd',rfl⟩
    · exact Or.inl ⟨y+z,hy.add hz,by omega⟩
    · exact Or.inr ⟨y+z,d,Nat.succ_pos _, (hy.add hz).mono (by omega),hd',by omega⟩

private theorem Light.peel (h : Light w x) : Peel w x := by
  obtain ⟨l,hl,rfl⟩ := h
  induction l generalizing w with
  | nil => exact Or.inl ⟨0,Light.zero _,by simp⟩
  | cons p l ih =>
    cases w with
    | zero => simp at hl
    | succ w =>
      rw [disp_cons]
      exact (ih (by simpa using hl : l.length ≤ w)).step p

theorem Light.recoding (h : Light w x) :
    (∃ y, Light w y ∧ x = 2*y) ∨
    (∃ y, 0 < w ∧ Light (w-1) y ∧ (x = 4*y+1 ∨ x = 4*y-1)) := by
  rcases h.peel with h|⟨y,d,hw,hy,hd,rfl⟩
  · exact Or.inl h
  right
  rcases hy.peel with ⟨z,hz,he⟩ | ⟨z,e,hw',hz,he,hy'⟩
  · exact ⟨z,hw,hz,by omega⟩
  by_cases h' : d = e
  · exact ⟨z+d,hw,(hz.add (Light.small hd)).mono (by omega),by omega⟩
  · exact ⟨z,hw,hz.mono (by omega),by omega⟩

end Veto

/- A weighted finite cover for each length of a signed expansion. -/
namespace Veto
open Finset

def words : ℕ → ℕ → Finset ℤ
  | 0, _ => {0}
  | 1, _ => {0,1}
  | n+2, w =>
    ((words (n+1) w).image (fun y => 2*y)) ∪
      (if w = 0 then ∅ else
        ((words n (w-1)).image (fun y => 4*y+1)) ∪
        ((words n (w-1)).image (fun y => 4*y-1)))

variable {n w : ℕ} {x y : ℤ}

theorem Light.cover (h : Light w x) (n : ℕ) :
    ∃ z ∈ words n w, x ≡ z [ZMOD 2 ^ n] := by
  induction n using Nat.strong_induction_on generalizing x w with
  | ind n ih =>
    match n with
    | 0 => exact ⟨0, by simp [words], by simp [Int.ModEq]⟩
    | 1 =>
      refine ⟨x % 2, ?_, ?_⟩
      · simp only [words, mem_insert, mem_singleton]; omega
      · simp [Int.ModEq]
    | n+2 =>
      rw [words]
      rcases h.recoding with ⟨y,hy,rfl⟩|⟨y,hw,hy,he⟩
      · obtain ⟨z,hz,he⟩ := ih (n+1) (by omega) hy
        refine ⟨2*z, mem_union_left _ (mem_image_of_mem _ hz), ?_⟩
        rw [pow_succ']
        exact he.mul_left'
      · rw [ite_eq_right (by omega : w ≠ 0)]
        obtain ⟨z,hz,hm⟩ := ih n (by omega) hy
        have hm' : 4*y ≡ 4*z [ZMOD 2 ^ (n+2)] := by
          rw [pow_add, mul_comm, show (2:ℤ)^2 = 4 by decide]
          exact hm.mul_left'
        rcases he with rfl|rfl
        · exact ⟨_,mem_union_right _ (mem_union_left _ (mem_image_of_mem _ hz)),
            hm'.add_right 1⟩
        · exact ⟨_,mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hz)),
            hm'.sub_right 1⟩

theorem words_step (n w : ℕ) :
    (words (n+2) w).card ≤ (words (n+1) w).card +
      if w = 0 then 0 else 2 * (words n (w-1)).card := by
  rw [words]
  apply (card_union_le _ _).trans
  apply Nat.add_le_add card_image_le
  split
  · simp
  · apply (card_union_le _ _).trans
    rw [two_mul]
    exact Nat.add_le_add card_image_le card_image_le

/-- B charges one nonzero digit and A charges one bit. -/
structure Price (A B : ℝ) : Prop where
  len : 1 ≤ A
  wt : 1 ≤ B
  recBound : 2 + A*B ≤ A^2*B

theorem words_card {A B : ℝ} (h : Price A B) (n w : ℕ) :
    ((words n w).card : ℝ) ≤ 2 * A^n * B^w := by
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one h.len
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one h.wt
  have hW := one_le_pow₀ (n := w) h.wt
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [words,card_singleton, Nat.cast_one,pow_zero, mul_one]
      linarith
    | 1 =>
      have hu : (words 1 w).card ≤ 2 := by simp [words]
      have hu' : ((words 1 w).card : ℝ) ≤ 2 := by exact_mod_cast hu
      apply hu'.trans
      calc
        (2:ℝ) = 2 * 1 ^ (1:ℕ) * 1 := by norm_num
        _ ≤ 2 * A^1 * B^w := by gcongr; exact h.len
    | n+2 =>
      have ht := words_step n w
      have h₁ := ih (n+1) (by omega) w hW
      rcases w with _|w
      · simp only [ite_true,add_zero] at ht
        have ht' : ((words (n+2) 0).card : ℝ) ≤ (words (n+1) 0).card :=
          Nat.cast_le.mpr ht
        exact ht'.trans (h₁.trans (by gcongr <;> first | exact h.len | omega))
      · have h₂ := ih n (by omega) w (one_le_pow₀ h.wt)
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at ht
        have ht' : ((words (n+2) (w+1)).card : ℝ) ≤ (words (n+1) (w+1)).card +
            2 * ((words n w).card : ℝ) := by exact_mod_cast ht
        apply ht'.trans
        apply (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2))).trans
        calc
          _ = 2 * A^n * B^w * (2 + A*B) := by ring
          _ ≤ 2 * A^n * B^w * (A^2*B) := by gcongr; exact h.recBound
          _ = 2 * A^(n+2) * B^(w+1) := by ring

def book (n w : ℕ) : Finset ℤ :=
  (words n w).image fun z => z % 2 ^ n

theorem book_mem (h : Light w y) (he : x ≡ y [ZMOD 2 ^ n]) :
    x % 2 ^ n ∈ book n w := by
  obtain ⟨z,hz,hz'⟩ := h.cover n
  exact mem_image.mpr ⟨z,hz,(he.trans hz').symm⟩

theorem book_card {A B : ℝ} (h : Price A B) (n w : ℕ) :
    ((book n w).card : ℝ) ≤ 2 * A^n * B^w :=
  (Nat.cast_le.mpr card_image_le).trans (words_card h n w)

end Veto

/- Signed weight of a string of consecutive bits. The carry from lower bits is charged separately. -/
namespace Veto
open Finset

def slice (i j : ℕ) (x : ℤ) := x / 2 ^ i % 2 ^ (j-i)

variable {i j r w n t : ℕ} {x y : ℤ}

theorem div_congr (h : x ≡ y [ZMOD 2 ^ j]) (hij : i ≤ j) :
    x / 2 ^ i ≡ y / 2 ^ i [ZMOD 2 ^ (j-i)] := by
  rw [Int.modEq_iff_dvd] at *
  obtain ⟨a,ha⟩ := h
  have he : y = x + 2^i * (2^(j-i) * a) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hij]
    omega
  rw [he, Int.add_ediv_of_dvd_right (dvd_mul_right _ _),
    Int.mul_ediv_cancel_left _ (by positivity), add_sub_cancel_left]
  exact dvd_mul_right _ _

theorem div_small (h : x.natAbs ≤ 2^i * r) :
    (x / 2^i).natAbs ≤ r := by
  have ha : 0 < (2:ℤ)^i := by positivity
  have hu : (x.natAbs:ℤ) ≤ (2:ℤ)^i * (r:ℤ) := by exact_mod_cast h
  have h₁ : -(r:ℤ) ≤ x / 2^i := by
    rw [Int.le_ediv_iff_mul_le ha,neg_mul,mul_comm]; omega
  have h₂ : x / 2^i < (r:ℤ)+1 := by
    rw [Int.ediv_lt_iff_lt_mul ha,add_mul,one_mul,mul_comm]; omega
  omega

theorem slice_restore (hij : i ≤ j) (x : ℤ) :
    x % 2^j = x % 2^i + 2^i * slice i j x := by
  let d := x / 2^i
  have ht : (2:ℤ)^i * 2^(j-i) = 2^j := by
    rw [← pow_add,Nat.add_sub_of_le hij]
  have hn : 0 < (2:ℤ)^i := by positivity
  have hu := Int.emod_lt_of_pos d (by positivity : 0 < (2:ℤ)^(j-i))
  have hd : 2^i * (d % 2^(j-i)+1) ≤ (2:ℤ)^j :=
    (mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hu) hn.le).trans_eq ht
  rw [mul_add,mul_one] at hd
  have hl := Int.emod_lt_of_pos x hn
  have he := Int.emod_nonneg x hn.ne'
  have hm : 0 ≤ d % 2^(j-i) := Int.emod_nonneg _ (by positivity)
  unfold slice
  apply ((Int.ediv_emod_unique (a := x) (q := d / 2^(j-i)) (by positivity : 0 < (2:ℤ)^j)).mpr ?_).2
  change x % 2^i + 2^i * (d % 2^(j-i)) + _ = x ∧ _
  refine ⟨?_, add_nonneg he (mul_nonneg hn.le hm), by unfold d at *; omega⟩
  rw [add_assoc, ← ht, mul_assoc, ← mul_add, Int.emod_add_mul_ediv]
  exact Int.emod_add_mul_ediv _ _

theorem disp_parts (l : List Step) (h : Near j y (2^i * r)) :
    ∃ z a, (y + disp l) ≡ z + 2^i*a [ZMOD 2^j] ∧
      z.natAbs ≤ 2^i * (r + l.length) ∧ Light (usage (Ico i j) l) a := by
  induction l with
  | nil =>
    obtain ⟨z,hz,hb⟩ := h
    exact ⟨z,0,by simpa,hb,.zero _⟩
  | cons p l ih =>
    obtain ⟨z,a,he,hz,ha⟩ := ih
    rw [disp_cons, ← add_assoc, add_right_comm, List.length_cons, usage_cons]
    by_cases hp : p.1 ∈ Ico i j
    · rw [ite_eq_left hp]
      have hi := (mem_Ico.mp hp).1
      let q : Step := (p.1-i,p.2)
      have hd : jump p = 2^i * jump q := by
        unfold q jump
        simp [mul_ite,← pow_add,Nat.add_sub_of_le hi]
      refine ⟨z,a+jump q,?_,hz.trans (by gcongr; omega),ha.add (.one q)⟩
      rw [hd,mul_add,← add_assoc]
      exact he.add_right _
    · rw [ite_eq_right hp, Nat.add_zero]
      obtain ⟨u,hu,hw⟩ := price_outside hp
      refine ⟨z+u,a,?_,?_,ha⟩
      · rw [add_right_comm z]
        exact he.add hu
      · rw [← Nat.add_assoc,Nat.mul_succ]
        exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add hz hw)

open scoped Classical

theorem weight_exists (i j : ℕ) (x : ℤ) :
    ∃ w, ∃ y : ℤ, Light w y ∧ x / 2 ^ i ≡ y [ZMOD 2 ^ (j-i)] :=
    ⟨(x/2^i).natAbs+1,x/2^i,Light.short (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))),Int.ModEq.refl _⟩

noncomputable def weight (i j : ℕ) (x : ℤ) := Nat.find (weight_exists i j x)

theorem weight_spec (i j : ℕ) (x : ℤ) :
    ∃ y : ℤ, Light (weight i j x) y ∧ x / 2 ^ i ≡ y [ZMOD 2 ^ (j-i)] := by
  exact Nat.find_spec (weight_exists i j x)

theorem weight_le (hij : i ≤ j) {l : List Step}
    (h : Near j y (2^i*r)) (hx : x = y + disp l) (hc : r+l.length < 2^t) :
    weight i j x ≤ usage (Ico i j) l + t := by
  subst x
  obtain ⟨z,a,he,hz,ha⟩ := disp_parts l h
  have hl := Light.short ((div_small hz).trans_lt hc)
  unfold weight
  apply Nat.find_min'
  refine ⟨a+z/2^i, ha.add hl, ?_⟩
  have hu := div_congr he hij
  rw [Int.add_ediv_of_dvd_right (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ (by positivity)] at hu
  rw [add_comm (z/2^i)] at hu
  exact hu

end Veto

/- Covering a block when its upper bits are determined by a sign. -/
namespace Veto
open Finset

def window (n m w : ℕ) : Finset ℤ :=
  if n ≤ m then book n w else
    ((book m w).image (fun a => a % 2^n)) ∪
      ((book m w).image (fun a => (a-2^m) % 2^n))

variable {i j m n w : ℕ} {x : ℤ}

theorem slice_book (i j : ℕ) (x : ℤ) : slice i j x ∈ book (j-i) (weight i j x) := by
  obtain ⟨a,ha,he⟩ := weight_spec i j x
  exact book_mem ha he

theorem slice_window (h : i ≤ j) (hn : Near j x (2^i*2^m)) :
    slice i j x ∈ window (j-i) (m+1) (weight i j x) := by
  unfold window
  split
  · exact slice_book _ _ _
  rename_i ht
  obtain ⟨a,ha,he⟩ := weight_spec i j x
  have hi : x / 2^i % 2^(m+1) ∈ book (m+1) (weight i j x) :=
    book_mem ha (he.of_dvd (pow_dvd_pow 2 (by omega)))
  obtain ⟨u,hu,hb⟩ := hn
  have hz := div_congr hu h
  let z := u/2^i
  have h₁ : slice i j x = z % 2^(j-i) := hz
  have h₂ : x / 2^i % 2^(m+1) = z % 2^(m+1) :=
    hz.of_dvd (pow_dvd_pow 2 (show m+1 ≤ j-i by omega))
  rw [h₁]
  rw [h₂] at hi
  have hb' : z.natAbs ≤ 2^m := div_small hb
  have hb'' : (z.natAbs : ℤ) ≤ 2^m := by exact_mod_cast hb'
  have hpos : (0:ℤ) < 2^m := by positivity
  by_cases hp : 0 ≤ z
  · exact mem_union_left _ (mem_image.mpr ⟨_,hi,by
      rw [Int.emod_eq_of_lt hp (show z < 2^(m+1) by rw [pow_succ]; omega)]⟩)
  · have hk : z % 2^(m+1) = z + 2^(m+1) := by
      apply ((Int.ediv_emod_unique (a := z) (q := -1)
        (by positivity : (0:ℤ) < 2^(m+1))).mpr ?_).2
      rw [pow_succ]; constructor
      · ring
      omega
    exact mem_union_right _ (mem_image.mpr ⟨_,hi,by rw [hk, add_sub_cancel_right]⟩)

theorem window_card {A B : ℝ} (h : Price A B) (n m w : ℕ) :
    ((window n m w).card:ℝ) ≤ 4*A^m*B^w := by
  unfold window
  have hA := h.len
  have hB := h.wt
  split
  · rename_i hn
    exact (book_card h n w).trans (by gcongr; norm_num)
  · refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
    rw [Nat.cast_add]
    apply (add_le_add (Nat.cast_le.mpr card_image_le) (Nat.cast_le.mpr card_image_le)).trans
    apply (add_le_add (book_card h m w) (book_card h m w)).trans
    exact le_of_eq (by ring)

end Veto

/- Contiguous blocks in which initial digits can vary. -/
namespace Veto
open Finset

abbrev Zone := Finset (ℕ × ℕ)

def strip (e : ℕ × ℕ) := Icc e.1 (e.1+e.2)
def ink (S : Zone) : Finset ℕ := S.biUnion strip
def grow (S : Zone) (t : ℕ) : Zone :=
  S.image fun e => (e.1,e.2+t)
def mark (p q : Step) : Zone := {(p.1,0),(q.1,0)}

variable {S D : Zone} {i j t L a c b : ℕ} {x y v : ℤ} {P : ℤ → Prop}

theorem mark_card (p q : Step) : (mark p q).card ≤ 2 := by
  apply (card_insert_le _ _).trans
  simp

theorem ink_mono (h : S ⊆ D) : ink S ⊆ ink D := by
  intro x hx
  obtain ⟨d,hd,hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨d,h hd,hx⟩

@[simp] theorem ink_union (S D : Zone) : ink (S ∪ D) = ink S ∪ ink D := by
  ext x
  simp only [ink, mem_biUnion, mem_union]
  grind

theorem ink_mark (p q : Step) : ink (mark p q) = {p.1,q.1} := by
  ext x
  simp [ink,mark,strip]

theorem mark_len (p q : Step) : (ink (mark p q)).card ≤ 2 := by
  rw [ink_mark]
  exact (card_insert_le _ _).trans (by simp)

theorem grow_card (S : Zone) (t : ℕ) : (grow S t).card ≤ S.card := card_image_le

theorem grow_len (p q : Step) (t : ℕ) :
    (ink (grow (mark p q) t)).card ≤ 2*(t+1) := by
  apply card_biUnion_le.trans
  calc
    _ = ∑ _e ∈ grow (mark p q) t, (t+1) := by
      apply sum_congr rfl
      intro e he
      obtain ⟨d,hd,rfl⟩ := mem_image.mp he
      have hd' : d.2 = 0 := by
        simp only [mark,mem_insert,mem_singleton] at hd
        rcases hd with rfl|rfl <;> rfl
      simp [strip, Nat.card_Icc,hd',add_assoc]
    _ ≤ _ := by
      simp only [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((grow_card _ _).trans (mark_card _ _))

@[simp] theorem grow_union (S D : Zone) (t : ℕ) :
    grow (S ∪ D) t = grow S t ∪ grow D t := by simp [grow,image_union]

@[simp] theorem grow_twice (S : Zone) (t r : ℕ) :
    grow (grow S t) r = grow S (t+r) := by
  simp [grow, image_image, Function.comp_def,add_assoc]

theorem disjoint_earlier (h : Disjoint (Ico i j) (ink (grow S t))) (hj : i < j) :
    Disjoint (Ico (i-t) j) (ink S) := by
  rw [disjoint_left] at *
  intro u hu hm
  obtain ⟨d,hd,hw⟩ := mem_biUnion.mp hm
  rw [strip,mem_Icc] at hw
  rw [mem_Ico] at hu
  apply h (a := max u i) (mem_Ico.mpr (by omega))
  apply mem_biUnion.mpr
  exact ⟨_,mem_image_of_mem _ hd,mem_Icc.mpr (by dsimp; omega)⟩

def Quiet (L : ℕ) (S : Zone) (a : ℕ) (x : ℤ) : Prop :=
  ∀ i j, i < j → j ≤ L → Disjoint (Ico i j) (ink S) →
    Near j x (2^i*a) ∧ (i = 0 → x ≡ 0 [ZMOD 2^j])

theorem Quiet.zero (L : ℕ) (S : Zone) (a : ℕ) : Quiet L S a 0 :=
  fun _ _ _ _ _ => ⟨(Near.of_mod (Int.ModEq.refl _)).mono (Nat.zero_le _),fun _ => .refl _⟩

theorem Quiet.of_mod (he : x ≡ 0 [ZMOD 2^L]) : Quiet L S a x := by
  intro i j _ hj _
  have hm := he.of_dvd (pow_dvd_pow 2 hj)
  exact ⟨(Near.of_mod hm).mono (Nat.zero_le _), fun _ => hm⟩

theorem Quiet.mono (h : Quiet L S a x) (hd : S ⊆ D) (hab : a ≤ b) : Quiet L D b x := by
  intro i j hi hj h'
  obtain ⟨hn,he⟩ := h i j hi hj (h'.mono_right (ink_mono hd))
  exact ⟨hn.mono (Nat.mul_le_mul_left _ hab),he⟩

theorem Quiet.shift (h : Quiet L S a x) (he : y ≡ x [ZMOD 2^L]) : Quiet L S a y := by
  intro i j hi hj hd
  obtain ⟨hn,hu⟩ := h i j hi hj hd
  have hm := he.of_dvd (pow_dvd_pow 2 hj)
  exact ⟨hn.shift hm, fun h₀ => hm.trans (hu h₀)⟩

theorem Quiet.add (h : Quiet L S a x) (h' : Quiet L S b y) : Quiet L S (a+b) (x+y) := by
  intro i j hi hj hd
  obtain ⟨hn,he⟩ := h i j hi hj hd
  obtain ⟨hn',he'⟩ := h' i j hi hj hd
  rw [mul_add]
  exact ⟨hn.add hn',fun hz => by simpa using (he hz).add (he' hz)⟩

theorem Quiet.sub (h : Quiet L S a x) (h' : Quiet L S b y) : Quiet L S (a+b) (x-y) := by
  intro i j hi hj hd
  obtain ⟨hn,he⟩ := h i j hi hj hd
  obtain ⟨hn',he'⟩ := h' i j hi hj hd
  rw [mul_add]
  exact ⟨hn.sub hn',fun hz => by simpa using (he hz).sub (he' hz)⟩

theorem Quiet.jump (p : Step) (hp : p.1 ∈ ink S) : Quiet L S 1 (Veto.jump p) := by
  intro i j _ _ hd
  have hu : p.1 ∉ Ico i j := fun hw => disjoint_left.mp hd hw hp
  rw [mul_one]
  refine ⟨price_outside hu, fun hz => ?_⟩
  rw [mem_Ico] at hu
  exact Int.modEq_zero_iff_dvd.mpr ((jump_dvd p _).mpr (by omega))

theorem Live.spend (h : Live P t x) (hP : ∀ z, P z → Quiet L S a (z-v))
    (hc : a+t < 2^c) (hi : i < j) (hj : j ≤ L) (hd : Disjoint (Ico i j) (ink S)) :
    ∃ l : List Step, l.length ≤ t ∧ P (x+disp l) ∧
      Near j (x-v) (2^i * 2^(c + usage (Ico i j) l)) := by
  have hr : Reach P x v t i j c 0 := by
    apply h.barrier
    intro u hu
    obtain ⟨z,hz,hb⟩ := (hP u hu i j hi hj hd).1
    refine ⟨z,hz,?_⟩
    rw [pow_add, zero_add, mul_comm t]
    exact (Nat.add_le_add_right hb _).trans_lt (by
      rw [← mul_add]; exact Nat.mul_lt_mul_of_pos_left hc (by positivity))
  obtain ⟨l,hl,he,u,hu,hw⟩ := hr
  refine ⟨l,hl,he,u,hu,?_⟩
  simpa [← pow_add, add_assoc] using hw.le

theorem Live.spread (h : Live P t x) (hP : ∀ z, P z → Quiet L S a (z-v))
    (hc : a+t < 2^c) : Quiet L (grow S (c+t)) 1 (x-v) := by
  intro i j hi hj hd
  have hh := disjoint_earlier hd hi
  by_cases ht : i ≤ c+t
  · rw [Nat.sub_eq_zero_of_le ht] at hh
    have hm : x ≡ v [ZMOD 2^j] := by
      apply h.common
      intro z hz
      have he := (hP z hz 0 j (by omega) hj hh).2 rfl
      simpa using he.add_right v
    have h₀ : x-v ≡ 0 [ZMOD 2^j] := by simpa using hm.sub_right v
    exact ⟨(Near.of_mod h₀).mono (Nat.zero_le _), fun _ => h₀⟩
  obtain ⟨l,hl,_,hn⟩ := h.spend hP hc (by omega) hj hh
  refine ⟨hn.mono ?_,by omega⟩
  rw [mul_one,← pow_add]
  have hu := usage_le (Ico (i-(c+t)) j) l
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Veto

/- Partition the digits at the endpoints of all occupied intervals. -/
namespace Veto
open Finset

def cuts (L : ℕ) (S : Zone) : Finset ℕ :=
  (S.image Prod.fst ∪ S.image (fun e => e.1+e.2+1)) ∩ range L

def edge (L : ℕ) (S : Zone) (i : ℕ) : ℕ :=
  (insert L ((cuts L S).filter (i < ·))).min' (insert_nonempty _ _)

def bits (L : ℕ) (S : Zone) (i : ℕ) := Ico i (edge L S i)
def free (L : ℕ) (S A : Zone) := cuts L S ∩ ink A
def gaps (L : ℕ) (S : Zone) := cuts L S \ ink S

variable {L i j k : ℕ} {S A D : Zone}

theorem cut_lt (h : i ∈ cuts L S) : i < L := mem_range.mp (mem_inter.mp h).2

theorem cuts_card (L : ℕ) (S : Zone) : (cuts L S).card ≤ 2*S.card := by
  apply (card_le_card inter_subset_left).trans
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem gaps_card (L : ℕ) (S : Zone) : (gaps L S).card ≤ S.card := by
  apply le_trans _ (card_image_le (f := fun e : ℕ × ℕ => e.1 + e.2 + 1) (s := S))
  apply card_le_card
  intro i hi
  obtain ⟨hi,hf⟩ := mem_sdiff.mp hi
  rcases mem_union.mp (mem_inter.mp hi).1 with h|h
  · obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact False.elim (hf (mem_biUnion.mpr ⟨e,he,mem_Icc.mpr ⟨le_rfl,Nat.le_add_right _ _⟩⟩))
  · exact h

theorem edge_le (L : ℕ) (S : Zone) (i : ℕ) : edge L S i ≤ L :=
  min'_le _ _ (mem_insert_self _ _)

theorem lt_edge (h : i ∈ cuts L S) : i < edge L S i := by
  have he : edge L S i ∈ insert L ((cuts L S).filter (i < ·)) := min'_mem _ _
  rcases mem_insert.mp he with he|he
  · rw [he]; exact cut_lt h
  · exact (mem_filter.mp he).2

theorem edge_next (h : j ∈ cuts L S) (hij : i < j) : edge L S i ≤ j :=
  min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨h,hij⟩))

theorem edge_split (L : ℕ) (S : Zone) (i : ℕ) :
    edge L S i = L ∨ edge L S i ∈ cuts L S := by
  have he : edge L S i ∈ insert L ((cuts L S).filter (i < ·)) := min'_mem _ _
  exact (mem_insert.mp he).imp_right fun h => (mem_filter.mp h).1

theorem bits_disjoint (L : ℕ) (S : Zone) :
    (cuts L S : Set ℕ).PairwiseDisjoint (bits L S) := by
  intro i hi j hj hne
  change Disjoint (bits L S i) (bits L S j)
  refine disjoint_left.mpr ?_
  intro u hui huj
  have h := mem_Ico.mp hui
  have h' := mem_Ico.mp huj
  rcases lt_or_gt_of_ne hne with hh|hh
  · have := edge_next hj hh
    omega
  · have := edge_next hi hh
    omega

theorem bits_class (ha : A ⊆ S) (hk : k ∈ bits L S i) :
    k ∈ ink A ↔ i ∈ ink A := by
  obtain ⟨hik,hk'⟩ := mem_Ico.mp hk
  have hle := edge_le L S i
  constructor
  · intro h
    obtain ⟨e,he,her⟩ := mem_biUnion.mp h
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp her
    refine mem_biUnion.mpr ⟨e,he,mem_Icc.mpr ⟨?_,by omega⟩⟩
    by_contra! h
    have he' : e.1 ∈ cuts L S := mem_inter.mpr
      ⟨mem_union_left _ (mem_image_of_mem _ (ha he)),mem_range.mpr (by omega)⟩
    have := edge_next he' h
    omega
  · intro h
    obtain ⟨e,he,her⟩ := mem_biUnion.mp h
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp her
    refine mem_biUnion.mpr ⟨e,he,mem_Icc.mpr ⟨by omega,?_⟩⟩
    by_contra! h
    have he' : e.1+e.2+1 ∈ cuts L S := mem_inter.mpr
      ⟨mem_union_right _ (mem_image_of_mem _ (ha he)),mem_range.mpr (by omega)⟩
    have := edge_next he' (show i < e.1+e.2+1 by omega)
    omega

theorem bits_avoid (ha : A ⊆ S) (hi : i ∉ ink A) : Disjoint (bits L S i) (ink A) :=
  disjoint_left.mpr (fun _ h h' => hi ((bits_class ha h).mp h'))

theorem free_len {F : Finset ℕ} (ha : A ⊆ S) (hf : F ⊆ free L S A) :
    ∑ i ∈ F, (edge L S i - i) ≤ (ink A).card := by
  have hs : F ⊆ cuts L S := hf.trans inter_subset_left
  have hd : (F : Set ℕ).PairwiseDisjoint (bits L S) :=
    (bits_disjoint L S).subset hs
  have hb : F.biUnion (bits L S) ⊆ ink A := by
    intro k hk
    obtain ⟨i,hi,hk⟩ := mem_biUnion.mp hk
    exact (bits_class ha hk).mpr (mem_inter.mp (hf hi)).2
  have hc := card_le_card hb
  rw [card_biUnion hd] at hc
  simpa only [bits,Nat.card_Ico] using hc

theorem sum_use {F : Finset ℕ} (hf : F ⊆ cuts L S) (l : List Step) :
    (∑ i ∈ F, usage (bits L S i) l) ≤ l.length := by
  suffices ∑ i ∈ F, usage (bits L S i) l = usage (F.biUnion (bits L S)) l from
    this.le.trans (usage_le _ _)
  induction F using Finset.induction_on with
  | empty => simp [usage]
  | @insert i F hi ih =>
    rw [sum_insert hi,biUnion_insert,ih ((subset_insert _ _).trans hf)]
    apply Eq.symm
    apply usage_disjoint
    apply disjoint_left.mpr
    intro k hki hk
    obtain ⟨j,hj,hkj⟩ := mem_biUnion.mp hk
    have hd := bits_disjoint L S (show i ∈ cuts L S from hf (by simp))
      (show j ∈ cuts L S from hf (by simp [hj])) (by intro h; subst j; contradiction)
    exact disjoint_left.mp hd hki hkj

theorem front_empty (hk : k < L) (hn : ∀ i ∈ cuts L S, k < i) :
    Disjoint (Ico 0 (k+1)) (ink S) := by
  apply disjoint_left.mpr
  intro i hi hw
  obtain ⟨e,he,he'⟩ := mem_biUnion.mp hw
  have h := mem_Icc.mp he'
  have hh := mem_Ico.mp hi
  have hc : e.1 ∈ cuts L S := mem_inter.mpr
    ⟨mem_union_left _ (mem_image_of_mem _ he),mem_range.mpr (by omega)⟩
  have := hn e.1 hc
  omega

end Veto

/- The paths used for different gaps need not be the same. Every path nevertheless pays for the other occupied digits. -/
namespace Veto
open Finset

open scoped Classical

theorem Live.translate {P : ℤ → Prop} {t : ℕ} {x : ℤ} (h : Live P t x) (v : ℤ) :
    Live (fun z => P (z+v)) t (x-v) := by
  induction h with
  | root h => exact .root (by simpa)
  | hold _ ih => exact .hold ih
  | meet p q he _ _ h₁ h₂ =>
    rw [add_sub_right_comm] at h₁ h₂
    exact .meet p q he h₁ h₂

structure Cloud (L t : ℕ) (A B : Zone) (x : ℤ) : Prop where
  walk : Live (fun z => Quiet L A 8 z ∨ Quiet L B 8 z) t x
  anchor : ∃ l : List Step, l.length ≤ t+2 ∧ x ≡ disp l [ZMOD 2^L]

def exclusive (L : ℕ) (S A B : Zone) := free L S A \ ink B

variable {A B S : Zone} {F G : Finset ℕ} {L i t c K : ℕ} {x : ℤ}

theorem Cloud.swap (h : Cloud L t A B x) : Cloud L t B A x :=
  ⟨h.walk.lift fun _ hh => Or.symm hh,h.anchor⟩

theorem Cloud.front (h : Cloud L t A B x) (hx : S = A ∪ B)
    {k : ℕ} (hk : k < L) (hn : ∀ i ∈ cuts L S, k < i) :
    x ≡ 0 [ZMOD 2^(k+1)] := by
  subst S
  have hd := front_empty hk hn
  rw [ink_union, disjoint_union_right] at hd
  apply h.walk.common
  rintro z (hz|hz)
  · exact (hz 0 (k+1) (by omega) hk hd.1).2 rfl
  · exact (hz 0 (k+1) (by omega) hk hd.2).2 rfl

noncomputable def priceAt (L : ℕ) (S : Zone) (x : ℤ) (i : ℕ) :=
  weight i (edge L S i) x

noncomputable def mass (L : ℕ) (S : Zone) (x : ℤ) (F : Finset ℕ) :=
  ∑ i ∈ F, priceAt L S x i

theorem mass_union (hd : Disjoint F G) :
    mass L S x (F ∪ G) = mass L S x F + mass L S x G := sum_union hd

theorem sum_charge (hf : F ⊆ cuts L S) (l : List Step)
    (hu : ∀ i ∈ F, priceAt L S x i ≤ usage (bits L S i) l + c) :
    mass L S x F ≤ l.length + (cuts L S).card*c := by
  have hs := sum_le_sum hu
  rw [sum_add_distrib, sum_const,smul_eq_mul] at hs
  exact hs.trans (Nat.add_le_add (sum_use hf _) (Nat.mul_le_mul_right _ (card_le_card hf)))

theorem Cloud.total (h : Cloud L t A B x) (hc : t+8 < 2^c) (S : Zone) :
    mass L S x (cuts L S) ≤ t+2+(cuts L S).card*c := by
  obtain ⟨l,hl,he⟩ := h.anchor
  apply le_trans _ (Nat.add_le_add_right hl _)
  apply sum_charge (Subset.rfl : cuts L S ⊆ cuts L S) l
  intro i hi
  have hn : Near (edge L S i) (x-disp l) (2^i*0) := by
    rw [mul_zero]
    apply Near.of_mod
    simpa using (he.of_dvd (pow_dvd_pow 2 (edge_le L S i))).sub_right (disp l)
  exact weight_le (lt_edge hi).le hn (sub_add_cancel _ _).symm (by omega)

theorem reverse_use (F : Finset ℕ) (l : List Step) :
    usage F (reverseSteps l) = usage F l := by
  simp [usage,reverseSteps,List.countP_map,Function.comp_def]

theorem path_cost {l : List Step} (hq : Quiet L A 8 (x+disp l)) (ha : A ⊆ S)
    (hf : F ⊆ cuts L S) (hF : Disjoint F (ink A))
    (hc : l.length+8 < 2^c) (hi : i ∈ F) :
    usage (bits L S i) l + mass L S x F ≤
      l.length + (cuts L S).card*c + priceAt L S x i := by
  let a := fun j => usage (bits L S j) l
  have hp : ∀ j ∈ F, priceAt L S x j ≤ a j + c := by
    intro j hj
    have hlt := lt_edge (hf hj)
    have hd := bits_avoid (L := L) ha (disjoint_left.mp hF hj)
    have hn := (hq j _ hlt (edge_le _ _ _) hd).1
    have he : x = x + disp l + disp (reverseSteps l) := by simp
    have hu := weight_le hlt.le hn he (t := c) (by rw [reverse_len]; omega)
    rw [reverse_use] at hu
    exact hu
  have hh := sum_le_sum (s := F.erase i) (fun j hj => hp j (mem_of_mem_erase hj))
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hh
  have hw := sum_erase_add F (priceAt L S x) hi
  have ha' := sum_erase_add F a hi
  have hul : (∑ j ∈ F, a j) ≤ l.length := sum_use hf l
  have hm := Nat.mul_le_mul_right c (card_le_card ((erase_subset i F).trans hf))
  change a i + (∑ j ∈ F, priceAt L S x j) ≤ _
  omega

theorem extra_cost {l : List Step} (hq : Quiet L A 8 (x+disp l)) (hs : S = A ∪ B)
    (hc : l.length+8 < 2^c) (hi : i ∈ gaps L S) :
    usage (bits L S i) l + mass L S x (gaps L S) + mass L S x (exclusive L S B A) ≤
      l.length + (cuts L S).card*c + priceAt L S x i := by
  have hd : Disjoint (gaps L S) (exclusive L S B A) := by
    subst S
    simp only [disjoint_left,gaps,exclusive,free,mem_sdiff,mem_inter,ink_union,mem_union]
    tauto
  rw [add_assoc,←mass_union hd]
  apply path_cost hq _ _ _ hc (mem_union_left _ hi)
  · exact hs ▸ subset_union_left
  · simp only [gaps,exclusive,free,subset_iff,mem_sdiff,mem_union,mem_inter]
    tauto
  · subst S
    simp only [disjoint_left,gaps,exclusive,free,mem_union,mem_sdiff,mem_inter,ink_union]
    tauto

theorem Cloud.height (h : Cloud L t A B x) (hs : S = A ∪ B) (hc : t+8 < 2^c)
    (horder : mass L S x (exclusive L S B A) ≤ mass L S x (exclusive L S A B))
    (hi : i ∈ gaps L S) :
    ∃ u : ℕ, u ≤ t ∧ Near (edge L S i) x (2^i * 2^(c+u)) ∧
      u + mass L S x (gaps L S) + mass L S x (exclusive L S B A) ≤
        t + (cuts L S).card*c + priceAt L S x i := by
  have hz : ∀ z, (Quiet L A 8 z ∨ Quiet L B 8 z) → Quiet L S 8 (z-0) := by
    intro z h'
    rw [sub_zero,hs]
    exact h'.elim (fun ha => ha.mono subset_union_left le_rfl)
      (fun hb => hb.mono subset_union_right le_rfl)
  obtain ⟨hcut,hnot⟩ := mem_sdiff.mp hi
  obtain ⟨l,hl,he,hn⟩ := h.walk.spend hz (show 8+t < 2^c by omega)
    (lt_edge hcut) (edge_le _ _ _) (bits_avoid Subset.rfl hnot)
  rw [sub_zero] at hn
  refine ⟨usage (bits L S i) l,(usage_le _ _).trans hl,hn,?_⟩
  rcases he with ha|hb
  · have := extra_cost ha hs (by omega : l.length+8 < 2^c) hi
    omega
  · have := extra_cost hb (hs.trans (union_comm _ _)) (by omega : l.length+8 < 2^c) hi
    omega

end Veto

/- All rate comparisons below are integer inequalities. One bit is between 9999 and 10000 units. -/
namespace Veto
open Finset

noncomputable def base : ℝ := 25001733 / 25000000

theorem base_one : 1 < base := by unfold base; norm_num
theorem base_pos : 0 < base := zero_lt_one.trans base_one
theorem base_lo : base^9999 ≤ 2 := by
  unfold base
  rw [div_pow,div_le_iff₀ (by positivity)]
  exact_mod_cast (show (25001733:ℕ)^9999 ≤ 2*25000000^9999 by decide +kernel)

theorem base_hi : 2 ≤ base^10000 := by
  unfold base
  rw [div_pow,le_div_iff₀ (by positivity)]
  exact_mod_cast (show 2*(25000000:ℕ)^10000 ≤ 25001733^10000 by decide +kernel)

theorem one_base (n : ℕ) : 1 ≤ base^n := one_le_pow₀ base_one.le

theorem base_mono {a b : ℕ} (h : a ≤ b) : base^a ≤ base^b :=
  pow_le_pow_right₀ base_one.le h

theorem pow2_upper (n : ℕ) : (2:ℝ)^n ≤ base^(10000*n) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) base_hi _

theorem pow2_lower (n : ℕ) : base^(9999*n) ≤ (2:ℝ)^n := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg base_pos.le _) base_lo _

def Valid (a b : ℕ) := Price (base^a) (base^b)

theorem checkRate (a b : ℕ)
    (h : 2 * (25000000:ℕ)^(a+a+b) + 25000000^a * 25001733^(a+b) ≤ 25001733^(a+a+b)) :
    Valid a b := by
  refine ⟨one_base _,one_base _,?_⟩
  rw [sq, ← pow_add, ← pow_add, ← pow_add]
  unfold base
  rw [div_pow,div_pow,le_div_iff₀ (by positivity)]
  have eqn (x y : ℝ) (hy : y ≠ 0) :
      (2 + x^(a+b) / y^(a+b)) * y^(a+a+b) =
        2*y^(a+a+b) + y^a*x^(a+b) := by
    rw [add_mul,add_assoc a, pow_add y a]
    field_simp
  rw [eqn _ _ (by norm_num)]
  exact_mod_cast h

theorem pair_rate : Valid 7620 7620 := checkRate _ _ (by decide +kernel)
theorem rate12761 : Valid 6204 12761 := checkRate _ _ (by decide +kernel)
theorem rate23927 : Valid 3722 23927 := checkRate _ _ (by decide +kernel)
theorem rate28860 : Valid 2888 28860 := checkRate _ _ (by decide +kernel)
theorem rate37710 : Valid 1770 37710 := checkRate _ _ (by decide +kernel)
theorem rate39480 : Valid 1586 39480 := checkRate _ _ (by decide +kernel)
theorem rate25350 : Valid 3466 25350 := checkRate _ _ (by decide +kernel)
theorem rate35450 : Valid 2020 35450 := checkRate _ _ (by decide +kernel)
theorem rate41140 : Valid 1436 41140 := checkRate _ _ (by decide +kernel)
theorem rate27660 : Valid 3076 27660 := checkRate _ _ (by decide +kernel)
theorem rate42900 : Valid 1292 42900 := checkRate _ _ (by decide +kernel)
theorem rate55320 : Valid 589 55320 := checkRate _ _ (by decide +kernel)
theorem rate39600 : Valid 1576 39600 := checkRate _ _ (by decide +kernel)
theorem rate54840 : Valid 608 54840 := checkRate _ _ (by decide +kernel)
theorem rate67260 : Valid 268 67260 := checkRate _ _ (by decide +kernel)
theorem rate79200 : Valid 120 79200 := checkRate _ _ (by decide +kernel)
theorem rate0 : Valid 10000 0 := checkRate _ _ (by decide +kernel)

end Veto

/- Each bit interval is accounted for exactly once. Shared low digits are counted on the unrestricted side. -/
namespace Veto
open Finset

noncomputable section

def packet (L : ℕ) (S : Zone) (x : ℤ) (F : Finset ℕ) :=
  F.image (fun i => (i, slice i (edge L S i) x))

def spanLen (L : ℕ) (S : Zone) (F : Finset ℕ) :=
  ∑ i ∈ F, (edge L S i - i)

def allowance (K t c : ℕ) := t+2+2*K*c

structure Diagram (L t c K r s : ℕ) (S : Zone) (F E : Finset ℕ)
    (h : ℕ → ℕ) (x : ℤ) : Prop where
  limit : S.card ≤ K
  front : ∀ k < L, (∀ i ∈ cuts L S, k < i) → x ≡ 0 [ZMOD 2^(k+1)]
  split : F ∪ E ∪ gaps L S = cuts L S
  large : spanLen L S F ≤ r
  small : spanLen L S E ≤ s
  total : mass L S x F + mass L S x E + mass L S x (gaps L S) ≤ allowance K t c
  bound : ∀ i ∈ gaps L S, h i ≤ t ∧
    Near (edge L S i) x (2^i * 2^(c+h i))
  charges : (∑ i ∈ gaps L S, h i) + (K-1)*mass L S x (gaps L S) + K*mass L S x E ≤
    K * allowance K t c

variable {A B S : Zone} {F E : Finset ℕ} {L t c K r s : ℕ} {x : ℤ}

theorem height_sum {h : ℕ → ℕ} {R : ℕ}
    (hk : (gaps L S).card ≤ K)
    (ht : mass L S x (gaps L S) + mass L S x E ≤ R)
    (hh : ∀ i ∈ gaps L S, h i + mass L S x (gaps L S) + mass L S x E ≤
        R + priceAt L S x i) :
    (∑ i ∈ gaps L S, h i) + (K-1)*mass L S x (gaps L S) + K*mass L S x E ≤ K * R := by
  cases K with
  | zero =>
    have hg : gaps L S = ∅ := card_eq_zero.mp (by omega)
    simp [hg]
  | succ K =>
    have hs := sum_le_sum hh
    simp only [sum_add_distrib,sum_const,smul_eq_mul] at hs
    let G := gaps L S
    let w := mass L S x G
    let d := mass L S x E
    change (∑ i ∈ G, h i) + G.card*w + G.card*d ≤ G.card*R + w at hs
    have hd : G.card + (K+1-G.card) = K+1 := Nat.add_sub_of_le hk
    have hu := Nat.mul_le_mul_left (K+1-G.card) ht
    change (K+1-G.card)*(w+d) ≤ (K+1-G.card)*R at hu
    have hm : (∑ i ∈ G, h i) + (K+1)*(w+d) ≤ (K+1)*R + w := by
      conv_lhs => rhs; lhs; rw [← hd]
      conv_rhs => lhs; lhs; rw [← hd]
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_add G.card]
      omega
    change (∑ i ∈ G, h i) + K*w + (K+1)*d ≤ (K+1)*R
    rw [Nat.mul_add, Nat.succ_mul _ w] at hm
    omega

theorem diagram_ordered (a : Cloud L t A B x) (hs : S = A ∪ B) (hc : t+8 < 2^c)
    (hk : S.card ≤ K)
    (hr : (ink A).card ≤ r)
    (he : spanLen L S (exclusive L S B A) ≤ s)
    (hm : mass L S x (exclusive L S B A) ≤ mass L S x (exclusive L S A B)) :
    ∃ h, Diagram L t c K r s S (free L S A) (exclusive L S B A) h x := by
  let G := gaps L S
  let U := free L S A
  let V := exclusive L S B A
  have hU : A ⊆ S := hs ▸ subset_union_left
  have heq : U ∪ V ∪ G = cuts L S := by
    subst S
    ext i
    simp only [U,V,G,free,exclusive,gaps,mem_union,mem_sdiff,mem_inter,ink_union]
    tauto
  have hd : Disjoint U V := by
    simp only [U,V,free,exclusive,disjoint_left,mem_inter,mem_sdiff]
    tauto
  have hd' : Disjoint (U ∪ V) G := by
    subst S
    simp only [U,V,G,free,exclusive,gaps,disjoint_left,mem_inter,mem_sdiff,mem_union,ink_union]
    tauto
  have hcard := (cuts_card L S).trans (Nat.mul_le_mul_left 2 hk)
  have hcost : mass L S x U + mass L S x V + mass L S x G ≤ allowance K t c := by
    rw [←mass_union hd, ←mass_union hd', heq]
    exact (a.total hc S).trans (Nat.add_le_add_left (Nat.mul_le_mul_right c hcard) _)
  choose! f hb hnear hf using fun i hi => a.height hs hc hm (i := i) hi
  refine ⟨f,hk,fun _ => a.front hs,heq,?_,he,hcost,fun i hi => ⟨hb i hi,hnear i hi⟩,?_⟩
  · exact (free_len hU Subset.rfl).trans hr
  · apply height_sum ((gaps_card _ _).trans hk)
    · change mass L S x G + mass L S x V ≤ _
      omega
    intro i hi
    apply (hf i hi).trans
    apply Nat.add_le_add_right
    unfold allowance
    have := Nat.mul_le_mul_right c hcard
    omega

theorem Cloud.diagram (a : Cloud L t A B x) (hc : t+8 < 2^c)
    (hk : (A ∪ B).card ≤ K) (hA : (ink A).card ≤ r) (hB : (ink B).card ≤ r)
    (he : r ≤ s ∨ A = B) :
    ∃ F E h, Diagram L t c K r s (A ∪ B) F E h x := by
  let S := A ∪ B
  have he' : spanLen L S (exclusive L S B A) ≤ s ∧
      spanLen L S (exclusive L S A B) ≤ s := by
    rcases he with he|he
    · exact ⟨(free_len (show B ⊆ S from subset_union_right)
        (sdiff_subset : exclusive L S B A ⊆ free L S B)).trans (hB.trans he),
        (free_len (show A ⊆ S from subset_union_left)
        (sdiff_subset : exclusive L S A B ⊆ free L S A)).trans (hA.trans he)⟩
    · have hee (D : Zone) : exclusive L S D D = ∅ := by
        ext i; simp [exclusive,free]
      rw [he,hee]
      simp [spanLen]
  rcases le_total (mass L S x (exclusive L S B A)) (mass L S x (exclusive L S A B)) with h|h
  · exact ⟨_,_,diagram_ordered a rfl hc hk hA he'.1 h⟩
  · exact ⟨_,_,diagram_ordered a.swap (union_comm A B) hc hk hB he'.2 h⟩

end
end Veto

/- Recovering a residue from the packets containing its low and high blocks. -/
namespace Veto
open Finset

theorem packet_union (L : ℕ) (S : Zone) (x : ℤ) (F E : Finset ℕ) :
    packet L S x (F ∪ E) = packet L S x F ∪ packet L S x E := by
  exact image_union _ _

variable {L t c K r s : ℕ} {S : Zone} {x y : ℤ} {F E : Finset ℕ} {h : ℕ → ℕ}

theorem packet_slice (he : packet L S x (cuts L S) = packet L S y (cuts L S))
    {i : ℕ} (hi : i ∈ cuts L S) :
    slice i (edge L S i) x = slice i (edge L S i) y := by
  have he' : (i,slice i (edge L S i) x) ∈ packet L S y (cuts L S) := by
    rw [←he]
    exact mem_image_of_mem _ hi
  obtain ⟨j,_,he''⟩ := mem_image.mp he'
  simp only [Prod.mk.injEq] at he''
  rw [he''.1] at he''
  exact he''.2.symm

def Bare (L : ℕ) (S : Zone) (x : ℤ) :=
  ∀ k < L, (∀ i ∈ cuts L S, k < i) → x ≡ 0 [ZMOD 2^(k+1)]

theorem packet_det (hx : Bare L S x) (hy : Bare L S y)
    (he : packet L S x (cuts L S) = packet L S y (cuts L S)) :
    x ≡ y [ZMOD 2^L] := by
  suffices ∀ j ≤ L, x ≡ y [ZMOD 2^j] from this L le_rfl
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases h : ((cuts L S).filter (· < j)).Nonempty
    · let M := ((cuts L S).filter (· < j))
      let i := M.max' h
      have hm : i ∈ M := max'_mem _ h
      obtain ⟨hi,hij⟩ := mem_filter.mp hm
      have hge : j ≤ edge L S i := by
        by_contra! hn
        rcases edge_split L S i with ht|ht
        · omega
        have hb : edge L S i ≤ i := le_max' M _ (mem_filter.mpr ⟨ht,hn⟩)
        have := lt_edge hi
        omega
      have h₁ : x % 2^i = y % 2^i := ih i hij (by omega)
      have h₂ : x ≡ y [ZMOD 2^(edge L S i)] := by
        unfold Int.ModEq
        rw [slice_restore (lt_edge hi).le, slice_restore (lt_edge hi).le y,
          h₁, packet_slice he hi]
      exact h₂.of_dvd (pow_dvd_pow 2 hge)
    · cases j with
      | zero => simp [Int.ModEq]
      | succ k =>
        have hf : ∀ i ∈ cuts L S, k < i := by
          intro i hi
          by_contra! h'
          exact h ⟨i,mem_filter.mpr ⟨hi,by omega⟩⟩
        exact (hx _ hj hf).trans (hy _ hj hf).symm

noncomputable def readPacket (L : ℕ) (S : Zone) (P : Finset (ℕ × ℤ)) : ℤ :=
  open scoped Classical in
  if h : ∃ x : ℤ, Bare L S x ∧ packet L S x (cuts L S) = P then h.choose % 2^L else 0

theorem Diagram.read_back (d : Diagram L t c K r s S F E h x) :
    readPacket L S (packet L S x F ∪ packet L S x E ∪ packet L S x (gaps L S)) =
      x % 2^L := by
  have hf : Bare L S x := d.front
  rw [← packet_union,← packet_union,d.split]
  unfold readPacket
  have hh : ∃ z, Bare L S z ∧ packet L S z (cuts L S) = packet L S x (cuts L S) := ⟨x,hf,rfl⟩
  rw [dite_eq_left hh]
  exact packet_det hh.choose_spec.1 hf hh.choose_spec.2

end Veto
