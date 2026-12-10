import Mathlib

open Finset

namespace Kepler.ZeroMode

private noncomputable def addTerm (q b : ℕ) (f : ℤ) : ℂ :=
  if h : q = 0 then 0 else
    let : NeZero q := ⟨h⟩
    ZMod.stdAddChar ((b : ZMod q)*(f : ZMod q))

private theorem addTerm_apply (q b : ℕ) [NeZero q] (f : ℤ) :
    addTerm q b f = ZMod.stdAddChar ((b : ZMod q)*(f : ZMod q)) := by
  simp only [addTerm, dite_eq_right (NeZero.ne q)]

private theorem addTerm_exp (q b : ℕ) [NeZero q] (f : ℤ) :
    addTerm q b f = Complex.exp (2*(Real.pi:ℂ)*Complex.I*(b:ℂ)*(f:ℂ)/(q:ℂ)) := by
  rw [addTerm_apply]
  rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

private theorem unit_sum (q : ℕ) [NeZero q] (f : ℤ) :
    (∑ b : (ZMod q)ˣ, ZMod.stdAddChar ((b : ZMod q)*(f : ZMod q))) =
    ∑ b ∈ (range q).filter (fun b => b.Coprime q), addTerm q b f := by
  classical
  refine sum_bij (fun b _ => (b : ZMod q).val) ?_ ?_ ?_ ?_
  · intro b _
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime b⟩
  · intro a _ b _ h
    apply Units.ext
    rw [← ZMod.natCast_zmod_val (a : ZMod q), ← ZMod.natCast_zmod_val (b : ZMod q), h]
  · intro b hb
    obtain ⟨hbq,hc⟩ := mem_filter.mp hb
    exact ⟨ZMod.unitOfCoprime b hc, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hbq)⟩
  · intro b _
    rw [addTerm_apply, ZMod.natCast_zmod_val]

private theorem additive_scaling {g q k b : ℕ} (hkg : k*q = g) (hq : 0 < q)
    (hg : 0 < g) (f : ℤ) : addTerm q b f = addTerm g (k*b) f := by
  have hk : k ≠ 0 := by rintro rfl; simp at hkg; omega
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have hkg' : (g:ℂ) = k*q := by exact_mod_cast hkg.symm
  let : NeZero q := ⟨hq.ne'⟩
  let : NeZero g := ⟨hg.ne'⟩
  rw [addTerm_exp, addTerm_exp, Nat.cast_mul, hkg']
  congr 1
  field_simp [hq',hk']

private theorem divisor_scale {g q : ℕ} (hg : 0 < g) (hq : q ∈ g.divisors) :
    0 < q ∧ 0 < g/q ∧ g/q*q = g := by
  have hd := (Nat.mem_divisors.mp hq).1
  have h := Nat.div_mul_cancel hd
  refine ⟨Nat.pos_of_mem_divisors hq, ?_, h⟩
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, zero_mul] at h
  omega

private theorem image_gcd {g q b : ℕ} (hg : 0 < g) (hq : q ∈ g.divisors) (hb : b.Coprime q) :
    Nat.gcd ((g/q)*b) g = g/q := by
  calc
    _ = Nat.gcd ((g/q)*b) ((g/q)*q) := by congr 1; exact (divisor_scale hg hq).2.2.symm
    _ = _ := by rw [Nat.gcd_mul_left, Nat.coprime_iff_gcd_eq_one.mp hb, mul_one]

private theorem reduced_partition {g : ℕ} (hg : 0 < g) (f : ℤ) :
    (∑ q ∈ g.divisors, ∑ b ∈ (range q).filter (fun b => b.Coprime q), addTerm q b f) =
    ∑ a ∈ range g, addTerm g a f := by
  let B (q : ℕ) := (range q).filter (fun b => b.Coprime q)
  rw [Finset.sum_sigma' g.divisors B (fun q b => addTerm q b f)]
  refine sum_bij (fun i _ => (g/i.1)*i.2) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hq,hb⟩ := mem_sigma.mp hi
    obtain ⟨hbq,_⟩ := mem_filter.mp hb
    obtain ⟨_,hk,he⟩ := divisor_scale hg hq
    exact mem_range.mpr ((Nat.mul_lt_mul_of_pos_left (mem_range.mp hbq) hk).trans_eq he)
  · rintro ⟨q,b⟩ hi ⟨r,c⟩ hj h
    obtain ⟨hq,hb⟩ := mem_sigma.mp hi
    obtain ⟨hr,hc⟩ := mem_sigma.mp hj
    have hbc := congrArg (fun a => Nat.gcd a g) h
    rw [image_gcd hg hq (mem_filter.mp hb).2, image_gcd hg hr (mem_filter.mp hc).2] at hbc
    have hqr : q = r := by
      apply Nat.eq_of_mul_eq_mul_left (divisor_scale hg hq).2.1
      exact (divisor_scale hg hq).2.2.trans (hbc.symm ▸ (divisor_scale hg hr).2.2.symm)
    subst r
    have he := Nat.eq_of_mul_eq_mul_left (divisor_scale hg hq).2.1 h
    change b = c at he
    subst c
    rfl
  · intro a ha
    let k := Nat.gcd a g
    let q := g/k
    let b := a/k
    have hk : 0 < k := Nat.gcd_pos_of_pos_right a hg
    have hkg : k*q = g := Nat.mul_div_cancel' (Nat.gcd_dvd_right a g)
    have hkb : k*b = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a g)
    have hq : 0 < q := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, mul_zero] at hkg
      omega
    have hb : b < q := by
      apply (Nat.mul_lt_mul_left hk).mp
      rw [hkb,hkg]
      exact mem_range.mp ha
    have hcop : b.Coprime q := by
      apply Nat.coprime_iff_gcd_eq_one.mpr
      apply Nat.eq_of_mul_eq_mul_left hk
      rw [← Nat.gcd_mul_left, hkb,hkg,mul_one]
    have hdvd : q ∣ g := ⟨k, by rw [mul_comm, hkg]⟩
    have he : g/q = k := by
      rw [← hkg, Nat.mul_div_cancel _ hq]
    exact ⟨⟨q,b⟩, mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd,hg.ne'⟩,
      mem_filter.mpr ⟨mem_range.mpr hb,hcop⟩⟩, by change (g/q)*b = a; rw [he,hkb]⟩
  · intro i hi
    have hq := (mem_sigma.mp hi).1
    obtain ⟨hq0,_,he⟩ := divisor_scale hg hq
    exact additive_scaling he hq0 hg f

private theorem complete_sum {g : ℕ} (hg : 0 < g) (f : ℤ) :
    (∑ a ∈ range g, addTerm g a f) = if (g:ℤ) ∣ f then (g:ℂ) else 0 := by
  classical
  let : NeZero g := ⟨hg.ne'⟩
  have he : (∑ a ∈ range g, addTerm g a f) =
      ∑ b : ZMod g, ZMod.stdAddChar (b*(f : ZMod g)) := by
    refine sum_bij (fun a _ => (a : ZMod g)) ?_ ?_ ?_ ?_
    · simp
    · intro x hx y hy hh
      have hv := congrArg ZMod.val hh
      rw [ZMod.val_natCast_of_lt (mem_range.mp hx), ZMod.val_natCast_of_lt (mem_range.mp hy)] at hv
      exact hv
    · intro b _
      exact ⟨b.val, mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩
    · intro a _
      exact addTerm_apply g a f
  rw [he, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar g)]
  simp [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.card]

end Kepler.ZeroMode

theorem Conjectures.Goldbach.AlpogeWangZeroModeRamanujanPartition : (by
  classical
  exact
    let c (q : ℕ) (f : ℤ) : ℂ :=
      if h : q = 0 then 0 else
        letI : NeZero q := ⟨h⟩
        ∑ b : (ZMod q)ˣ, ZMod.stdAddChar ((b : ZMod q) * (f : ZMod q))
    ∀ (g : ℕ), 0 < g → ∀ f : ℤ,
      (∑ q ∈ g.divisors, c q f) = if (g : ℤ) ∣ f then (g : ℂ) else 0) := by
  classical
  intro c g hg f
  rw [← Kepler.ZeroMode.complete_sum hg f, ← Kepler.ZeroMode.reduced_partition hg f]
  apply sum_congr rfl
  intro q hq
  have hq0 : q ≠ 0 := (Nat.pos_of_mem_divisors hq).ne'
  let : NeZero q := ⟨hq0⟩
  simp only [c, dite_eq_right hq0]
  exact Kepler.ZeroMode.unit_sum q f
