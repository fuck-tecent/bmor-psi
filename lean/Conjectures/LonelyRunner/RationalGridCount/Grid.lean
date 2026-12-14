import Mathlib

/- Problem and counting scheme: lXiaoSel1, RationalGridCount.
Background: https://arxiv.org/abs/2409.20160v3.
The modular and finite set arguments below are formalized here. -/

namespace GridCount
open Finset
noncomputable section

def rho (x : ℝ) := min (Int.fract x) (1 - Int.fract x)

def residue (M : ℕ) [NeZero M] (a : ℤ) : Fin M :=
  ⟨(a : ZMod M).val, (a : ZMod M).val_lt⟩

theorem res_eq {M : ℕ} [NeZero M] (a b : ℤ)
    (h : residue M a = residue M b) : (a : ZMod M) = (b : ZMod M) := by
  apply ZMod.val_injective M
  exact congrArg Fin.val h

theorem cast_eq {M : ℕ} [NeZero M] {a b : Fin M}
    (h : (a.val : ZMod M) = (b.val : ZMod M)) : a = b := by
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] using
    congrArg ZMod.val h

variable {M : ℕ} [NeZero M] {L q : ℕ}

def window (L M : ℕ) := univ.filter fun a : Fin M => L ≤ a.val ∧ a.val + L ≤ M

omit [NeZero M] in
theorem window_card (hL : 0 < L) (hM : 2 * L ≤ M) :
    (window L M).card = M + 1 - 2 * L := by
  let a : Fin M := ⟨L, by omega⟩
  let b : Fin M := ⟨M-L, by omega⟩
  have he : window L M = Icc a b := by
    ext i
    simp only [window,mem_filter, mem_univ,true_and,mem_Icc,Fin.le_def,a,b]
    omega
  rw [he,Fin.card_Icc]
  dsimp only [a,b]
  omega

theorem window_iff (t : ℤ) :
    residue M t ∈ window L M ↔ (L:ℝ) / M ≤ rho ((t:ℝ) / M) := by
  have hp : 0 < (M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  simp only [window,mem_filter,mem_univ,true_and,residue,rho,
    Int.fract_div_intCast_eq_div_intCast_mod,← ZMod.val_intCast,Int.cast_natCast]
  rw [le_min_iff,div_le_div_iff_of_pos_right hp,le_sub_iff_add_le,
    ← add_div,div_le_iff₀ hp,one_mul]
  norm_cast
  rw [Nat.add_comm L]

theorem unit_of_lattice (hm : q*L = M+1) {t : ℤ} (ht : t.natAbs ∣ L) :
    IsUnit (t : ZMod M) := by
  have hd : t ∣ (L:ℤ) := Int.natAbs_dvd_natAbs.mp (by simpa using ht)
  have hu : IsUnit (L : ZMod M) := by
    apply IsUnit.of_mul_eq_one (q : ZMod M)
    rw [mul_comm,← Nat.cast_mul,hm,Nat.cast_add,ZMod.natCast_self,Nat.cast_one,zero_add]
  apply isUnit_of_dvd_unit _ hu
  obtain ⟨w, hw⟩ := hd
  refine ⟨(w : ZMod M),?_⟩
  simpa only [Int.cast_natCast,Int.cast_mul] using congrArg (fun z : ℤ => (z : ZMod M)) hw

def scaled (D L M : ℕ) [NeZero M] :=
  univ.filter fun x : Fin M => residue M ((D:ℤ) * x.val) ∈ window L M

theorem scaled_card {D : ℕ} (hD : D ∣ L) (hm : q*L = M+1) :
    (scaled D L M).card = (window L M).card := by
  let f : Fin M → Fin M := fun a => residue M ((D:ℤ)*a.val)
  have hu := unit_of_lattice hm (t := (D:ℤ)) (by simpa using hD)
  have hf : Function.Injective f := by
    intro a b he
    have h := res_eq _ _ he
    rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast a.val,Int.cast_natCast b.val] at h
    exact cast_eq (hu.mul_left_cancel h)
  refine card_bij (fun a _ => f a) (fun a ha => (mem_filter.mp ha).2)
    (fun _ _ _ _ h => hf h) ?_
  intro b hb
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hf b
  exact ⟨a,mem_filter.mpr ⟨mem_univ _,show f a ∈ window L M from ha.symm ▸ hb⟩,ha⟩

variable {r : ℕ}

def score (c : Fin r → ℤ) (x : Fin r → Fin M) : ℤ :=
  ∑ j, c j * (x j).val

theorem score_unique (c : Fin r → ℤ) (k : Fin r)
    (hu : IsUnit (c k : ZMod M)) {x y : Fin r → Fin M}
    (he : residue M (score c x) = residue M (score c y))
    (ho : ∀ j, j ≠ k → x j = y j) : x = y := by
  have hz := res_eq _ _ he
  unfold score at hz
  rw [← add_sum_erase _ _ (mem_univ k), ← add_sum_erase _ (fun j => c j * ((y j).val:ℤ))
    (mem_univ k)] at hz
  have hsum : (∑ j ∈ univ.erase k, c j * ((x j).val:ℤ)) =
      ∑ j ∈ univ.erase k, c j * ((y j).val:ℤ) := by
    refine sum_congr rfl fun j hj => ?_
    rw [ho j (mem_erase.mp hj).1]
  rw [hsum,Int.cast_add,Int.cast_add,add_left_inj,Int.cast_mul,Int.cast_mul,
    Int.cast_natCast,Int.cast_natCast] at hz
  funext j
  by_cases hj : j = k
  · subst j
    exact cast_eq (hu.mul_left_cancel hz)
  exact ho j hj

def cube (r : ℕ) (s : Finset (Fin M)) := Fintype.piFinset fun _ : Fin r => s

def rejected (s : Finset (Fin M)) (L : ℕ) (c : Fin r → ℤ) :=
  (cube r s).filter fun x => residue M (score c x) ∉ window L M

theorem rejected_card (s : Finset (Fin M)) (hs : 0 < s.card)
    (c : Fin r → ℤ) (k : Fin r) (hu : IsUnit (c k : ZMod M)) :
    (rejected s L c).card ≤ s.card ^ (r - 1) * ((window L M)ᶜ).card := by
  obtain ⟨u,hu'⟩ := card_pos.mp hs
  let slice := (cube r s).filter fun x => x k = u
  have hsize : slice.card = s.card ^ (r - 1) := by
    simpa only [slice,cube,Fintype.card_fin] using Fintype.card_filter_piFinset_const_eq_of_mem s k hu'
  rw [← hsize,← card_product]
  apply card_le_card_of_injOn (fun x => (Function.update x k u,residue M (score c x)))
  · intro x hx
    obtain ⟨hc,hb⟩ := mem_filter.mp hx
    refine mem_product.mpr ⟨mem_filter.mpr ⟨?_,Function.update_self _ _ _⟩,mem_compl.mpr hb⟩
    apply Fintype.mem_piFinset.mpr
    intro j
    by_cases hj : j = k
    · subst j
      simpa using hu'
    change Function.update x k u j ∈ s
    rw [Function.update_of_ne hj]
    exact (Fintype.mem_piFinset.mp hc) j
  · intro x _ y _ he
    have hp := Prod.mk.inj he
    refine score_unique c k hu hp.2 ?_
    intro j hj
    simpa only [Function.update_of_ne hj] using congrFun hp.1 j

variable {m : ℕ}

def survivors (s : Finset (Fin M)) (L : ℕ) (C : Fin m → Fin r → ℤ) :=
  cube r s \ univ.biUnion (fun i => rejected s L (C i))

theorem survivors_card (s : Finset (Fin M)) (hs : 0 < s.card)
    (hr : 1 ≤ r) (C : Fin m → Fin r → ℤ) (k : Fin m → Fin r)
    (hu : ∀ i, IsUnit (C i (k i) : ZMod M)) :
    s.card ^ (r - 1) * (s.card - m * ((window L M)ᶜ).card) ≤
      (survivors s L C).card := by
  let bad := univ.biUnion fun i => rejected s L (C i)
  have hbad : bad ⊆ cube r s := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hi).1
  have hb : bad.card ≤ m * (s.card ^ (r - 1) * ((window L M)ᶜ).card) := by
    calc
      bad.card ≤ ∑ i, (rejected s L (C i)).card := card_biUnion_le
      _ ≤ ∑ _i : Fin m, s.card ^ (r - 1) * ((window L M)ᶜ).card :=
        sum_le_sum fun i _ => rejected_card s hs (C i) (k i) (hu i)
      _ = _ := by simp
  have hcc : (cube r s).card = s.card ^ (r - 1) * s.card := by
    rw [cube,Fintype.card_piFinset_const,← pow_succ,Nat.sub_add_cancel hr]
  have ht := card_sdiff_add_card_eq_card hbad
  rw [hcc] at ht
  rw [Nat.mul_sub, mul_left_comm (s.card ^ (r-1)) m]
  change _ ≤ (cube r s \ bad).card
  omega

end
end GridCount
