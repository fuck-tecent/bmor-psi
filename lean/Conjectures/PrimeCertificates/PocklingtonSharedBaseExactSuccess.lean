import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

open Finset Function
open scoped BigOperators

namespace PocklingtonCount

private theorem val_cast_eq {p : ℕ} [NeZero p] (x : ZMod p) :
    (x.val : ZMod p) = x := ZMod.natCast_zmod_val x

private def expBase {p : ℕ} [NeZero p] [Fact p.Prime] (g : (ZMod p)ˣ) (e : Fin (p - 1)) :
    Fin (p - 1) :=
  ⟨((g ^ e.val : (ZMod p)ˣ) : ZMod p).val - 1, by
    have hv := ZMod.val_lt ((g ^ e.val : (ZMod p)ˣ) : ZMod p)
    have hn : ((g ^ e.val : (ZMod p)ˣ) : ZMod p).val ≠ 0 := by
      intro h
      apply (g ^ e.val).ne_zero
      rw [← val_cast_eq ((g ^ e.val : (ZMod p)ˣ) : ZMod p), h, Nat.cast_zero]
    omega⟩

private theorem succ_expBase {p : ℕ} [NeZero p] [Fact p.Prime] (g : (ZMod p)ˣ) (e : Fin (p - 1)) :
    (expBase g e).val.succ = ((g ^ e.val : (ZMod p)ˣ) : ZMod p).val := by
  have hn : ((g ^ e.val : (ZMod p)ˣ) : ZMod p).val ≠ 0 := by
    intro h
    apply (g ^ e.val).ne_zero
    rw [← val_cast_eq ((g ^ e.val : (ZMod p)ˣ) : ZMod p), h, Nat.cast_zero]
  change ( _ - 1).succ = _
  omega

private theorem expBase_inj {p : ℕ} [NeZero p] [Fact p.Prime] (g : (ZMod p)ˣ)
    (hg : orderOf g = p - 1) : Function.Injective (expBase g) := by
  intro e f hef
  have hv := congrArg (fun x : Fin (p - 1) => x.val.succ) hef
  rw [succ_expBase, succ_expBase] at hv
  have hh : g ^ e.val = g ^ f.val :=
    Units.ext (ZMod.val_injective p hv)
  apply Fin.ext
  exact (pow_eq_pow_iff_modEq.mp hh).eq_of_lt_of_lt (by simp [hg])
    (by simp [hg])

private theorem expBase_power {p : ℕ} [NeZero p] [Fact p.Prime] (hp : Nat.Prime p) (g : (ZMod p)ˣ)
    (hg : orderOf g = p - 1) (e : Fin (p - 1)) {q : ℕ}
    (hq : q ∣ p - 1) :
    (expBase g e).val.succ ^ ((p - 1) / q) % p = 1 ↔ q ∣ e.val := by
  have hd : 0 < (p - 1) / q := by
    have := Nat.div_mul_cancel hq
    have hn : 0 < p - 1 := by have := hp.one_lt; omega
    by_contra! hh
    simp [Nat.eq_zero_of_le_zero hh] at this
    omega
  have hcast : ((expBase g e).val.succ : ZMod p) = (g ^ e.val : (ZMod p)ˣ) := by
    rw [succ_expBase, val_cast_eq]
  calc
    _ ↔ (g ^ e.val : (ZMod p)ˣ) ^ ((p - 1) / q) = 1 := by
      have hmod := ZMod.natCast_eq_natCast_iff ((expBase g e).val.succ ^ ((p - 1) / q)) 1 p
      simp only [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hmod
      rw [← hmod]
      simp only [Nat.cast_pow, Nat.cast_one]
      rw [hcast]
      symm
      rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
    _ ↔ (p - 1) ∣ e.val * ((p - 1) / q) := by
      rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hg]
    _ ↔ q ∣ e.val := by
      nth_rw 1 [← Nat.div_mul_cancel hq]
      rw [mul_comm e.val, Nat.mul_dvd_mul_iff_left hd]


private theorem finEquiv_val {r : ℕ} [NeZero r] (e : Fin r) :
    (ZMod.finEquiv r e).val = e.val := by
  cases r with
  | zero => exact (Fin.elim0 e)
  | succ r => rfl

private noncomputable abbrev splitExp {n : ℕ} {ι : Type} [Fintype ι] (a : ι → ℕ)
    (hc : Pairwise (Nat.Coprime on a))
    (hn : n = (n / (∏ i, a i)) * (∏ i, a i)) [NeZero (∏ i, a i)] :
    Fin n ≃ Fin (n / (∏ i, a i)) × (∀ i, ZMod (a i)) :=
  (finCongr hn).trans (finProdFinEquiv.symm.trans
    (Equiv.prodCongr (Equiv.refl _)
      ((ZMod.finEquiv _).toEquiv.trans (ZMod.prodEquivPi a hc).toEquiv)))

private theorem splitExp_apply {n : ℕ} {ι : Type} [Fintype ι] (a : ι → ℕ)
    (hc : Pairwise (Nat.Coprime on a))
    (hn : n = (n / (∏ i, a i)) * (∏ i, a i)) [NeZero (∏ i, a i)]
    (e : Fin n) (i : ι) :
    (splitExp a hc hn e).2 i = (e.val : ZMod (a i)) := by
  change ZMod.prodEquivPi a hc
    (ZMod.finEquiv _ (finProdFinEquiv.symm (finCongr hn e)).2) i = _
  rw [ZMod.prodEquivPi_apply, ZMod.castHom_apply, ZMod.cast_eq_val, finEquiv_val,
    finProdFinEquiv_symm_apply]
  change ((e.val % (∏ j, a j) : ℕ) : ZMod (a i)) = (e.val : ZMod (a i))
  rw [ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_mod_of_dvd _ (Finset.dvd_prod_of_mem a (mem_univ i))


private def acrossTrials {n d t : ℕ} {ι : Type} (a : ι → ℕ)
    (split : Fin n ≃ Fin d × (∀ i, ZMod (a i)))
    (hs : ∀ e i, (split e).2 i = (e.val : ZMod (a i))) :
    {f : Fin t → Fin n // ∀ i, ∃ j, ¬ a i ∣ (f j).val} ≃
      (Fin t → Fin d) × (∀ i, {g : Fin t → ZMod (a i) // g ≠ 0}) where
  toFun f := ⟨fun j => (split (f.val j)).1, fun i =>
    ⟨fun j => (split (f.val j)).2 i, by
      intro he
      obtain ⟨j, hj⟩ := f.property i
      apply hj
      have hz : (split (f.val j)).2 i = 0 := congrFun he j
      rw [hs, ZMod.natCast_eq_zero_iff] at hz
      exact hz⟩⟩
  invFun g := ⟨fun j => split.symm (g.1 j, fun i => (g.2 i).val j), by
    intro i
    by_contra! he
    apply (g.2 i).property
    funext j
    have hz : (split (split.symm (g.1 j, fun k => (g.2 k).val j))).2 i = 0 := by
      rw [hs, ZMod.natCast_eq_zero_iff]
      exact he j
    simpa using hz⟩
  left_inv f := by
    apply Subtype.ext
    funext j
    change split.symm ((split (f.val j)).1, fun i => (split (f.val j)).2 i) = f.val j
    exact split.symm_apply_apply (f.val j)
  right_inv g := by
    apply Prod.ext
    · funext j
      change (split (split.symm (g.1 j, fun i => (g.2 i).val j))).1 = g.1 j
      rw [split.apply_symm_apply]
    · funext i
      apply Subtype.ext
      funext j
      change (split (split.symm (g.1 j, fun k => (g.2 k).val j))).2 i = (g.2 i).val j
      rw [split.apply_symm_apply]

private theorem nonzeroTrials (q t : ℕ) [NeZero q] :
    (by classical exact
      Fintype.card {g : Fin t → ZMod q // g ≠ 0} = q ^ t - 1) := by
  classical
  rw [Fintype.card_subtype_compl (fun g : Fin t → ZMod q => g = 0),
    Fintype.card_subtype_eq, Fintype.card_fun, ZMod.card, Fintype.card_fin]

private theorem countTrials {n d t : ℕ} {ι : Type} [Fintype ι] (a : ι → ℕ)
    [∀ i, NeZero (a i)] (split : Fin n ≃ Fin d × (∀ i, ZMod (a i)))
    (hs : ∀ e i, (split e).2 i = (e.val : ZMod (a i))) :
    (by classical exact
      Fintype.card {f : Fin t → Fin n // ∀ i, ∃ j, ¬ a i ∣ (f j).val} =
      d ^ t * ∏ i, (a i ^ t - 1)) := by
  classical
  rw [Fintype.card_congr (acrossTrials a split hs),
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_pi]
  simp_rw [nonzeroTrials]

private theorem probOfCount {n d t : ℕ} {ι : Type} [Fintype ι] (a : ι → ℕ)
    (ha : ∀ i, 0 < a i) (hd : 0 < d) (hn : n = d * ∏ i, a i) :
    ((d ^ t * ∏ i, (a i ^ t - 1) : ℕ) : ℚ) / (n : ℚ) ^ t =
      ∏ i, (1 - (1 / (a i : ℚ)) ^ t) := by
  rw [hn, Nat.cast_mul, Nat.cast_mul, mul_pow, Nat.cast_pow,
    Nat.cast_prod, Nat.cast_prod, ← Finset.prod_pow]
  have hdn : (d : ℚ) ^ t ≠ 0 := pow_ne_zero _ (by exact_mod_cast hd.ne')
  rw [mul_div_mul_left _ _ hdn, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.cast_sub (by simpa using (Nat.one_le_pow t (a i) (ha i))), Nat.cast_pow,
    Nat.cast_one, div_pow, one_pow, sub_div]
  have hq : (a i : ℚ) ^ t ≠ 0 := pow_ne_zero _ (by exact_mod_cast (ha i).ne')
  rw [div_self hq]

end PocklingtonCount

open PocklingtonCount in
theorem Conjectures.PrimeCertificates.PocklingtonSharedBaseExactSuccess : (
by
  classical
  exact
    ∀ p F : ℕ, p.Prime → Odd p → F ∣ (p-1) → p < F^2 →
      ∀ t : ℕ,
      let good := (Finset.univ : Finset (Fin t → Fin (p-1))).filter fun a =>
        ∀ q ∈ F.primeFactors, ∃ i, (a i).val.succ^((p-1)/q) % p ≠ 1
      (good.card:ℚ) / ((p-1:ℕ):ℚ)^t =
        ∏ q ∈ F.primeFactors, (1-(1/(q:ℚ))^t)
) := by
  classical
  intro p F hp _ hF _ t
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let n := p - 1
  have hn : 0 < n := Nat.sub_pos_of_lt hp.one_lt
  let s := F.primeFactors
  let a : s → ℕ := fun i => i.val
  have hap : ∀ i, (a i).Prime := fun i => (Nat.mem_primeFactors.mp i.property).1
  have ha : ∀ i, 0 < a i := fun i => (hap i).pos
  have hdiv : ∀ i, a i ∣ n := fun i => (Nat.dvd_of_mem_primeFactors i.property).trans hF
  have hcop : Pairwise (Nat.Coprime on a) := by
    intro i j hij
    apply (Nat.coprime_primes (hap i) (hap j)).mpr
    exact fun h => hij (Subtype.ext h)
  let _ : ∀ i, NeZero (a i) := fun i => ⟨(ha i).ne'⟩
  have hprod : (∏ i, a i) ∣ n := by
    change (∏ i : s, ((i : ℕ))) ∣ n
    have hs : (∏ i : s, (i : ℕ)) = ∏ q ∈ s, q := Finset.prod_coe_sort s id
    rw [hs]
    exact (Nat.prod_primeFactors_dvd F).trans hF
  let _ : NeZero (∏ i, a i) := ⟨(Nat.pos_of_dvd_of_pos hprod hn).ne'⟩
  have hdecomp : n = (n / (∏ i, a i)) * (∏ i, a i) :=
    (Nat.div_mul_cancel hprod).symm
  have hd : 0 < n / (∏ i, a i) :=
    Nat.div_pos (Nat.le_of_dvd hn hprod) (Nat.pos_of_dvd_of_pos hprod hn)
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (ZMod.isCyclic_units_prime hp)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  let b : Fin n ≃ Fin n := Equiv.ofBijective (expBase g)
    (Finite.injective_iff_bijective.mp (expBase_inj g hg))
  let baseGood : (Fin t → Fin n) → Prop := fun f =>
    ∀ q ∈ F.primeFactors, ∃ j, (f j).val.succ ^ (n / q) % p ≠ 1
  have eb : {f : Fin t → Fin n // ∀ i : s, ∃ j, ¬ a i ∣ (f j).val} ≃
      {f : Fin t → Fin n // baseGood f} :=
    Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl (Fin t)) b) (by
      intro f
      change (∀ i : s, ∃ j, ¬ a i ∣ (f j).val) ↔
        ∀ q ∈ F.primeFactors, ∃ j, (expBase g (f j)).val.succ ^ (n / q) % p ≠ 1
      constructor
      · intro h q hq
        obtain ⟨j, hj⟩ := h ⟨q, hq⟩
        exact ⟨j, (expBase_power hp g hg (f j) (hdiv ⟨q, hq⟩)).not.mpr hj⟩
      · intro h i
        obtain ⟨j, hj⟩ := h i.val i.property
        exact ⟨j, (expBase_power hp g hg (f j) (hdiv i)).not.mp hj⟩)
  have hcount :
      ((Finset.univ : Finset (Fin t → Fin n)).filter baseGood).card =
        (n / (∏ i, a i)) ^ t * ∏ i, (a i ^ t - 1) := by
    rw [← Fintype.card_subtype baseGood, ← Fintype.card_congr eb]
    exact countTrials a (splitExp a hcop hdecomp) (splitExp_apply a hcop hdecomp)
  change (((Finset.univ : Finset (Fin t → Fin n)).filter baseGood).card : ℚ) /
    (n : ℚ) ^ t = _
  rw [hcount]
  exact (probOfCount (t := t) a ha hd hdecomp).trans
    (Finset.prod_coe_sort s (fun q : ℕ => (1 - (1 / (q : ℚ)) ^ t)))
