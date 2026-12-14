import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMean01

open Finset
open Erdos287.ClassicalDI.IntervalMean
open scoped Classical

namespace Chen1715.Li

noncomputable section

 
structure Row where
  e : ℕ
  pos : 0 < e
  coeff : ℤ → ℂ
  period : ∀ n, coeff (n + e) = coeff n
  small : ∀ n, ‖coeff n‖ ≤ 1 / (2 * (e:ℝ)^2)

abbrev Cell := Σ q : ℕ+, (ZMod (q : ℕ))ˣ

def pair (e : ℕ) {q : ℕ} (u : (ZMod q)ˣ) : ℤ × ℤ :=
  (((e:ZMod q)*u).valMinAbs, ((e:ZMod q)*(↑u⁻¹ : ZMod q)).valMinAbs)

def tag (e : ℕ) (x : Cell) : ℕ :=
  (e * (x.2 : ZMod (x.1 : ℕ)).val) / x.1.val

def bad (e : ℕ) (x : Cell) : Prop :=
  x.1.val ≤ e ∨ (pair e x.2).1 * (pair e x.2).2 = (e:ℤ)^2

def exceptional (e : ℕ) (S : Finset ℕ+) := (inverseIndices S).filter (bad e)

def regular (e : ℕ) (S : Finset ℕ+) := (inverseIndices S).filter (fun x => ¬bad e x)

theorem tag_lt {e : ℕ} (he : 0 < e) (x : Cell) : tag e x < e :=
  (Nat.div_lt_iff_lt_mul x.1.pos).mpr (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) he)

theorem tag_injective {e : ℕ} (he : 0 < e) {x y : Cell} (hq : x.1 = y.1)
    (hp : (pair e x.2).1 = (pair e y.2).1) (ht : tag e x = tag e y) : x = y := by
  obtain ⟨q,u⟩ := x
  obtain ⟨r,v⟩ := y
  change q = r at hq
  subst r
  have hu : (e:ZMod (q : ℕ))*u = (e:ZMod (q : ℕ))*v := ZMod.injective_valMinAbs hp
  have hm : e * (u:ZMod (q:ℕ)).val % q.val = e * (v:ZMod (q:ℕ)).val % q.val := by
    rw [← ZMod.val_natCast,← ZMod.val_natCast,Nat.cast_mul,Nat.cast_mul,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,hu]
  have h : u = v := by
    apply Units.ext
    apply ZMod.val_injective
    apply Nat.mul_left_cancel he
    exact (Nat.mod_add_div _ _).symm.trans
      ((congrArg₂ (· + ·) hm (congrArg (q.val * ·) ht)).trans (Nat.mod_add_div _ _))
  subst v
  rfl

theorem pair_dvd (e : ℕ) {q : ℕ} (u : (ZMod q)ˣ) :
    (q : ℤ) ∣ (pair e u).1 * (pair e u).2 - (e:ℤ)^2 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, pair,
    ZMod.coe_valMinAbs]
  rw [mul_mul_mul_comm,Units.mul_inv,mul_one,sq,sub_self]

theorem scaled_unit_ne_zero {e q : ℕ} (he : 0 < e) (hq : e < q) (u : (ZMod q)ˣ) :
    (e:ZMod q)*u ≠ 0 := by
  have he' : (e:ZMod q) ≠ 0 := by
    intro h
    have hz := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hq,ZMod.val_zero] at hz
    omega
  intro h
  apply he'
  simpa only [mul_assoc,Units.mul_inv,mul_one,zero_mul] using
    congrArg (· * (↑u⁻¹ : ZMod q)) h

theorem pair_nonzero {e q : ℕ} (he : 0 < e) (hq : e < q) (u : (ZMod q)ˣ) :
    (pair e u).1 ≠ 0 ∧ (pair e u).2 ≠ 0 :=
  ⟨(ZMod.valMinAbs_eq_zero _).not.mpr (scaled_unit_ne_zero he hq u),
    (ZMod.valMinAbs_eq_zero _).not.mpr (scaled_unit_ne_zero he hq u⁻¹)⟩

theorem pair_bound (e : ℕ) {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    (pair e u).1.natAbs ≤ q / 2 ∧ (pair e u).2.natAbs ≤ q / 2 :=
  ⟨ZMod.natAbs_valMinAbs_le _,ZMod.natAbs_valMinAbs_le _⟩

theorem exceptional_bound {e : ℕ} (he : 0 < e) {x : Cell} (hx : bad e x) :
    (pair e x.2).1.natAbs ≤ e^2 := by
  rcases hx with h | h
  · have hu := (pair_bound e x.2).1
    exact hu.trans (by nlinarith [Nat.div_le_self x.1.val 2])
  · have hu : (pair e x.2).1.natAbs * (pair e x.2).2.natAbs = e^2 := by
      rw [← Int.natAbs_mul,h,Int.natAbs_pow,Int.natAbs_natCast]
    exact Nat.le_of_dvd (by positivity) (dvd_of_mul_right_eq _ hu)

theorem exceptional_fibre {e : ℕ} (he : 0 < e) (S : Finset ℕ+) (q : ℕ+) :
    ((exceptional e S).filter (fun x => x.1 = q)).card ≤ 4 * e^3 := by
  refine (card_le_card_of_injOn (fun x : Cell => ((pair e x.2).1, tag e x))
    (t := Icc (-(e:ℤ)^2) ((e:ℤ)^2) ×ˢ range e) ?_ ?_).trans ?_
  · intro x hx
    have h := exceptional_bound he (mem_filter.mp (mem_filter.mp hx).1).2
    refine mem_product.mpr ⟨mem_Icc.mpr ?_,mem_range.mpr (tag_lt he x)⟩
    dsimp only
    rw [← Nat.cast_pow]
    omega
  · intro x hx y hy h
    exact tag_injective he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      (Prod.mk.inj h).1 (Prod.mk.inj h).2
  · rw [card_product,Int.card_Icc,card_range,← Nat.cast_pow]
    calc
      _ ≤ 4 * e^2 * e := Nat.mul_le_mul_right _ (by
        have : 0 < e^2 := by positivity
        omega)
      _ = _ := by ring

theorem regular_fibre {e : ℕ} (he : 0 < e) (S : Finset ℕ+) (p : ℤ × ℤ)
    (hp : p.1 * p.2 ≠ (e:ℤ)^2) :
    ((regular e S).filter (fun x => pair e x.2 = p)).card ≤
      (p.1 * p.2 - (e:ℤ)^2).natAbs.divisors.card * e := by
  refine (card_le_card_of_injOn (fun x : Cell => (x.1.val,tag e x))
    (t := (p.1 * p.2 - (e:ℤ)^2).natAbs.divisors ×ˢ range e) ?_ ?_).trans_eq
      (by rw [card_product,card_range])
  · intro x hx
    have hh : (x.1.val:ℤ) ∣ p.1 * p.2 - (e:ℤ)^2 := by
      rw [← (mem_filter.mp hx).2]
      exact pair_dvd e x.2
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr
      ⟨Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hh),
       Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hp)⟩, mem_range.mpr (tag_lt he x)⟩
  · intro x hx y hy h
    exact tag_injective he (PNat.coe_injective (congrArg Prod.fst h))
      (congrArg Prod.fst ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
      (congrArg Prod.snd h)

end
end Chen1715.Li
