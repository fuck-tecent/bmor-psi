import Conjectures.Goldbach.PcSphericalMobiusParity.Marks

open Finset CarryGap PCDist
noncomputable section
namespace SpherePC.Cfg

variable {h : ℕ} (a : Cfg h)

theorem zero_mem {r} (hr : r ∈ grid a.mdl.plans) :
    (fun _ => 0) ∈ grid (a.mdl.digits r) :=
  mem.mpr fun i => mem_range.mpr (a.len_pos hr i)

theorem dest_inj (σ) {r r'} (hr : r ∈ grid a.mdl.plans) (hs : r' ∈ grid a.mdl.plans)
    (e : a.dest σ r (fun _ => 0) = a.dest σ r' (fun _ => 0)) : r = r' := by
  have hv := val_inj (by have := a.hb; omega : 0 < a.b)
    (a.move_lt σ (a.zero_mem hr)) (a.move_lt σ (a.zero_mem hs)) e
  funext i
  have he := congrFun hv i
  dsimp only [move,orient] at he
  have h1 := a.len_pos hr i
  have h2 := a.len_pos hs i
  unfold len at *
  rcases a.hd with hd|hd <;> rw [hd] at he h1 h2 <;> split at he <;> omega

variable {a} (L : Blocks a)
include L

theorem shifted_dest (σ) {r} (hr : r ∈ grid a.mdl.plans) {u v}
    (hu : u ∈ L.marks) (hv : v ∈ L.marks)
    {w} (hw : w ∈ grid (a.mdl.digits r)) (hx : w ∈ grid (a.mdl.digits (trial r u)))
    (hy : w ∈ grid (a.mdl.digits (trial r v))) :
    (a.dest σ (trial r v) w:ℤ) = a.diff σ r u v + (a.dest σ (trial r u) w:ℤ) := by
  rw [a.dest_trial σ hr (L.distinct hv hv) hy hw,
    a.dest_trial σ hr (L.distinct hu hu) hx hw,diff]
  ring

theorem diff_size (σ) {r} (hr : r ∈ grid a.mdl.plans) {u v}
    (hu : u ∈ L.marks) (hv : v ∈ L.marks) :
    (a.diff σ r u v).natAbs ≤ 2*a.b^h ∧ (a.diff σ r u v = 0 ↔ u = v) := by
  have h1 := a.trial_ok hr u
  have h2 := a.trial_ok hr v
  have h₁ := a.zero_mem h1
  have h₂ := a.zero_mem h2
  have he := shifted_dest L σ hr hu hv (a.zero_mem hr) h₁ h₂
  refine ⟨by have := a.dest_lt σ h₁; have := a.dest_lt σ h₂; omega,?_,?_⟩
  · intro hz
    rw [hz,zero_add] at he
    exact L.trial_inj hu hv (a.dest_inj σ h1 h2 (Int.ofNat_inj.mp he.symm))
  · rintro rfl; exact sub_self _

theorem shift_even (σ r) {u} (hu : u ∈ L.marks) : Even (a.shift σ r u) := by
  rw [shift,jump,jump,mul_assoc,mul_assoc,← mul_add]
  apply Even.mul_left
  rcases Nat.even_or_odd a.b with he|ho
  · have he' : Even (a.b:ℤ) := by exact_mod_cast he
    exact ((he'.pow_of_ne_zero (L.pos hu).1.ne').mul_left _).add
      ((he'.pow_of_ne_zero (L.pos hu).2.ne').mul_left _)
  · have ho' : Odd (a.b:ℤ) := by exact_mod_cast ho
    have odd (i) : Odd (stepSign (σ i) (r i)) := by
      unfold stepSign
      split_ifs <;> norm_num
    exact ((odd _).mul ho'.pow).add_odd ((odd _).mul ho'.pow)

theorem diff_even (σ r) {u v} (hu : u ∈ L.marks) (hv : v ∈ L.marks) :
    Even (a.diff σ r u v) := (shift_even L σ r hv).sub (shift_even L σ r hu)

theorem diff_dvd (σ r) {u v} (hu : u ∈ L.marks) (hv : v ∈ L.marks) :
    (a.b:ℤ) ∣ a.diff σ r u v := by
  have hh (i : Fin h) (hi : 0 < i.val) : (a.b:ℤ) ∣ a.jump σ r i :=
    dvd_mul_of_dvd_right (dvd_pow_self _ hi.ne') _
  exact dvd_sub (dvd_add (hh _ (L.pos hv).1) (hh _ (L.pos hv).2))
    (dvd_add (hh _ (L.pos hu).1) (hh _ (L.pos hu).2))

end SpherePC.Cfg
