import Mathlib.Basic.NNReal.Basic
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Torsion
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.RingTheory.Valuation.Basic
import Conjectures.QuantumProblems.SicAllDimensions.P003
import Conjectures.QuantumProblems.SicAllDimensions.P044

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
open scoped NNReal
namespace SIC
variable {G : Type*} [AddCommGroup G] [Fintype G] {L : Type*} [Field L]
private def pPowerKernel {A : Type*} [AddCommGroup A] (p k : ℕ) : AddSubgroup A :=
  (nsmulAddMonoidHom (α := A) (p ^ k)).ker
private def pPowerKernelMap {A : Type*} [AddCommGroup A] (p k : ℕ) :
    pPowerKernel (A := A) p (k + 1) →+ pPowerKernel (A := A) p k where
  toFun x := ⟨p • (x : A), by
    have hx : p ^ (k + 1) • (x : A) = 0 := x.property
    change p ^ k • (p • (x : A)) = 0
    simpa only [pow_succ, mul_smul] using hx⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [smul_add]
open scoped Classical in
private theorem pPowerKernelMap_ker_card_le {A : Type*} [AddCommGroup A] [Finite A]
    (p : ℕ) (hp : Nat.card (pPowerKernel (A := A) p 1) ≤ p) (k : ℕ) :
    Nat.card (pPowerKernelMap (A := A) p k).ker ≤ p := by
  let _ : Fintype A := Fintype.ofFinite A
  let q := pPowerKernelMap (A := A) p k
  let φ : q.ker → pPowerKernel (A := A) p 1 := fun x =>
    ⟨(x.1 : A), by
      have hx : q x.1 = 0 := x.property
      have hx' := congrArg Subtype.val hx
      change p • (x.1 : A) = 0 at hx'
      change p ^ 1 • (x.1 : A) = 0
      simpa only [pow_one] using hx'⟩
  have hi : Function.Injective φ := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : pPowerKernel (A := A) p 1 => (z : A)) h
  simpa only [Nat.card_eq_fintype_card] using
    (Fintype.card_le_of_injective φ hi).trans
      (by simpa only [Nat.card_eq_fintype_card] using hp)
open scoped Classical in
private theorem pPowerKernel_card_le {A : Type*} [AddCommGroup A] [Finite A] (p : ℕ)
    (hp : Nat.card (pPowerKernel (A := A) p 1) ≤ p) (k : ℕ) :
    Nat.card (pPowerKernel (A := A) p k) ≤ p ^ k := by
  let _ : Fintype A := Fintype.ofFinite A
  induction k with
  | zero =>
    have h : Subsingleton (pPowerKernel (A := A) p 0) := by
      constructor
      intro a b
      apply Subtype.ext
      have ha : (a : A) = 0 := by simpa [pPowerKernel] using a.property
      have hb : (b : A) = 0 := by simpa [pPowerKernel] using b.property
      simp [ha, hb]
    simpa only [Nat.card_eq_fintype_card, pow_zero] using
      (Fintype.card_le_one_iff_subsingleton.mpr h)
  | succ k ih =>
    let q := pPowerKernelMap (A := A) p k
    have hk : Nat.card q.ker ≤ p := pPowerKernelMap_ker_card_le p hp k
    have hr : Nat.card q.range ≤ Nat.card (pPowerKernel (A := A) p k) := by
      simpa only [Nat.card_eq_fintype_card] using
        Fintype.card_le_of_injective (fun x : q.range => (x : pPowerKernel (A := A) p k))
          (fun x y h => Subtype.ext h)
    have hc : Nat.card (pPowerKernel (A := A) p (k + 1)) =
        Nat.card q.ker * Nat.card q.range := by
      rw [← q.ker.card_mul_index, AddSubgroup.index_ker]
    calc
      Nat.card (pPowerKernel (A := A) p (k + 1)) =
          Nat.card q.ker * Nat.card q.range := hc
      _ ≤ p * p ^ k := mul_le_mul' hk (hr.trans ih)
      _ = p ^ (k + 1) := (pow_succ' p k).symm
open scoped Classical in
private theorem isAddCyclic_of_card_pPowerKernel_le {A : Type*} [AddCommGroup A]
    [Finite A] {p : ℕ} (hp : p.Prime) (s : ℕ) (hcard : Nat.card A = p ^ s)
    (hker : Nat.card (pPowerKernel (A := A) p 1) ≤ p) : IsAddCyclic A := by
  have he : AddMonoid.exponent A ∣ p ^ s := hcard ▸ AddGroup.exponent_dvd_nat_card
  obtain ⟨k, hks, heq⟩ := (Nat.dvd_prime_pow hp).mp he
  have htop : pPowerKernel (A := A) p k = ⊤ := by
    apply eq_top_iff.mpr
    intro x hx
    change p ^ k • x = 0
    rw [← heq]
    exact AddMonoid.exponent_nsmul_eq_zero x
  have hle : p ^ s ≤ p ^ k := by
    calc
      p ^ s = Nat.card A := hcard.symm
      _ = Nat.card (pPowerKernel (A := A) p k) := by rw [htop, AddSubgroup.card_top]
      _ ≤ p ^ k := pPowerKernel_card_le p hker k
  apply IsAddCyclic.of_exponent_eq_card
  calc
    AddMonoid.exponent A = p ^ k := heq
    _ = p ^ s := Nat.le_antisymm (Nat.pow_le_pow_right hp.pos hks) hle
    _ = Nat.card A := hcard.symm
open scoped Classical in
theorem primaryComponent_cyclic_of_card_torsion {A : Type*} [AddCommGroup A]
    [Fintype A] [DecidableEq A] {p : ℕ} [Fact p.Prime]
    (hA : (Finset.univ.filter fun u : A => p • u = 0).card = p) :
    ∃ s : ℕ, Nat.card (AddCommGroup.primaryComponent A p) = p ^ s ∧
      IsAddCyclic (AddCommGroup.primaryComponent A p) := by
  let H := AddCommGroup.primaryComponent A p
  have hP : IsPGroup p (Multiplicative H) := by
    rw [isPGroup_iff_pow_pow_eq_one]
    intro x
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp x.toAdd.property
    refine ⟨k, ?_⟩
    change (p ^ k • (x.toAdd : H)) = 0
    exact Subtype.ext hk
  obtain ⟨s, hs⟩ := IsPGroup.iff_card.mp hP
  have hcard : Nat.card H = p ^ s := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_multiplicative] using hs
  have hker : Nat.card (pPowerKernel (A := H) p 1) ≤ p := by
    let φ : pPowerKernel (A := H) p 1 → {u : A // p • u = 0} := fun x =>
      ⟨(x : H).1, by
        have hx : p • (x : H) = 0 := by simpa [pPowerKernel] using x.property
        exact congrArg Subtype.val hx⟩
    have hi : Function.Injective φ := by
      intro x y h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : {u : A // p • u = 0} => z.1) h
    calc
      Nat.card (pPowerKernel (A := H) p 1) = Fintype.card (pPowerKernel (A := H) p 1) :=
        Nat.card_eq_fintype_card
      _ ≤ Fintype.card {u : A // p • u = 0} := Fintype.card_le_of_injective φ hi
      _ = p := by simpa only [Fintype.card_subtype] using hA
  exact ⟨s, hcard, isAddCyclic_of_card_pPowerKernel_le Fact.out s hcard hker⟩
open scoped Classical in
theorem primaryComponent_exponent_pos {A : Type*} [AddCommGroup A]
    [Fintype A] [DecidableEq A] {p s : ℕ} [Fact p.Prime]
    (hA : (Finset.univ.filter fun u : A => p • u = 0).card = p)
    (hcard : Nat.card (AddCommGroup.primaryComponent A p) = p ^ s) : 1 ≤ s := by
  let H := AddCommGroup.primaryComponent A p
  let φ : {u : A // p • u = 0} → H := fun x =>
    ⟨x.1, AddCommGroup.mem_primaryComponent.mpr ⟨1, by simpa using x.property⟩⟩
  have hi : Function.Injective φ := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : H => (z : A)) h
  have hle : p ≤ p ^ s := by
    calc
      p = Fintype.card {u : A // p • u = 0} := by
        simpa only [Fintype.card_subtype] using hA.symm
      _ ≤ Fintype.card H := Fintype.card_le_of_injective φ hi
      _ = p ^ s := by rw [← Nat.card_eq_fintype_card, hcard]
  by_contra hs
  have hs0 : s = 0 := by omega
  simp only [hs0, pow_zero] at hle
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  omega
open scoped Classical in
theorem primaryComponent_index_coprime {A : Type*} [AddCommGroup A]
    [Finite A] {p : ℕ} [Fact p.Prime] :
    Nat.Coprime p (AddCommGroup.primaryComponent A p).index := by
  let H := AddCommGroup.primaryComponent A p
  apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
  intro hdiv
  have hdiv' : p ∣ Nat.card (A ⧸ H) := by simpa only [← H.index_eq_card] using hdiv
  obtain ⟨q, hq⟩ := exists_prime_addOrderOf_dvd_card' p hdiv'
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hpy : p • y ∈ H := by
    apply (QuotientAddGroup.eq_zero_iff (x := p • y)).mp
    rw [QuotientAddGroup.mk_nsmul, ← hq]
    exact addOrderOf_nsmul_eq_zero _
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hpy
  have hy : p ^ (k + 1) • y = 0 := by
    simpa only [pow_succ, mul_smul] using hk
  have hmem : y ∈ H := AddCommGroup.mem_primaryComponent.mpr ⟨k + 1, hy⟩
  have hzero : (QuotientAddGroup.mk y : A ⧸ H) = 0 :=
    (QuotientAddGroup.eq_zero_iff (x := y)).mpr hmem
  have hqone : addOrderOf (QuotientAddGroup.mk y : A ⧸ H) = 1 := by simp [hzero]
  have hpone : p = 1 := hq.symm.trans hqone
  exact (Fact.out : p.Prime).ne_one hpone
open scoped Classical in
private theorem sum_filter_coset {A : Type*} [AddCommGroup A] [Fintype A]
    (H : AddSubgroup A) (c : A) {R : Type*} [AddCommMonoid R] (F : A → R) :
    (∑ x : A with x - c ∈ H, F x) = ∑ h : H, F (c + h) := by
  classical
  let e : H ≃ {x : A // x - c ∈ H} := {
    toFun := fun h => ⟨c + h, by simpa only [add_sub_cancel_left] using h.property⟩
    invFun := fun x => ⟨x.1 - c, x.property⟩
    left_inv := by intro h; apply Subtype.ext; simp
    right_inv := by intro x; apply Subtype.ext; simp }
  have hs : (∑ x : A with x - c ∈ H, F x) =
      ∑ x : {x : A // x - c ∈ H}, F x.1 := by
    simpa using (Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
      (p := fun x : A => x - c ∈ H) (f := F)).symm
  rw [hs]
  exact (Fintype.sum_equiv e (fun h : H => F (c + h))
    (fun x : {x : A // x - c ∈ H} => F x.1) (by intro h; rfl)).symm
def zmodTorsionCoord {p s : ℕ} (u : ZMod p) : ZMod (p ^ s) :=
  ((p ^ (s - 1) * u.val : ℕ) : ZMod (p ^ s))
theorem zmodTorsionCoord_nsmul {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (u : ZMod p) : p • zmodTorsionCoord (s := s) u = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  change p • ((p ^ (t + 1 - 1) * u.val : ℕ) : ZMod (p ^ (t + 1))) = 0
  simp only [nsmul_eq_mul, ← Nat.cast_mul]
  apply (ZMod.natCast_eq_zero_iff _ _).mpr
  refine ⟨u.val, ?_⟩
  simp [pow_succ', mul_assoc]
theorem zmodTorsionCoord_injective {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s) :
    Function.Injective (zmodTorsionCoord (p := p) (s := s)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  intro u w huw
  have hu : p ^ t * u.val < p ^ (t + 1) := by
    calc
      p ^ t * u.val < p ^ t * p :=
        Nat.mul_lt_mul_of_pos_left u.val_lt (pow_pos (Fact.out : p.Prime).pos t)
      _ = p ^ (t + 1) := (pow_succ p t).symm
  have hw : p ^ t * w.val < p ^ (t + 1) := by
    calc
      p ^ t * w.val < p ^ t * p :=
        Nat.mul_lt_mul_of_pos_left w.val_lt (pow_pos (Fact.out : p.Prime).pos t)
      _ = p ^ (t + 1) := (pow_succ p t).symm
  have hval := congrArg ZMod.val huw
  have ht : t.succ - 1 = t := by omega
  simp only [zmodTorsionCoord, ht, ZMod.val_natCast,
    Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hw] at hval
  apply ZMod.val_injective p
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos t) hval
theorem pi_nat_decompose {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    [NeZero n] (x : ι → ZMod n) :
    x = ∑ i, (x i).val • Pi.single i (1 : ZMod n) := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  simp
private theorem zmodTorsionCoord_surjective {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (x : ZMod (p ^ s)) (hx : p • x = 0) :
    ∃ u : ZMod p, ((p ^ (s - 1) * u.val : ℕ) : ZMod (p ^ s)) = x := by
  let q := p ^ (s - 1)
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  have hn : p ^ s = p * q := by
    have h : s - 1 + 1 = s := by omega
    calc
      p ^ s = p ^ (s - 1 + 1) := by rw [h]
      _ = q * p := pow_succ _ _
      _ = p * q := mul_comm _ _
  have hdiv : p ^ s ∣ p * x.val := by
    have hxcast : ((p * x.val : ℕ) : ZMod (p ^ s)) = 0 := by
      simpa only [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val] using hx
    exact (ZMod.natCast_eq_zero_iff _ _).mp hxcast
  have hqdiv : q ∣ x.val := by
    apply (Nat.mul_dvd_mul_iff_left (Fact.out : p.Prime).pos).mp
    rw [← hn]
    exact hdiv
  have hlt : x.val / q < p := by
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    rw [← hn]
    exact x.val_lt
  let u : ZMod p := (x.val / q : ℕ)
  refine ⟨u, ?_⟩
  have hu : u.val = x.val / q := by simp [u, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  apply ZMod.val_injective (p ^ s)
  rw [hu, ZMod.val_natCast, Nat.mul_div_cancel' hqdiv]
  exact Nat.mod_eq_of_lt x.val_lt
def torsionHom {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s) :
    ZMod p →+ ZMod (p ^ s) := by
  let q := p ^ (s - 1)
  have hn : q * p = p ^ s := by
    have h : s - 1 + 1 = s := by omega
    rw [← h, pow_succ]
  let F : ℤ →+ ZMod (p ^ s) :=
    (nsmulAddMonoidHom (α := ZMod (p ^ s)) q).comp (Int.castAddHom _)
  have hF : F (p : ℤ) = 0 := by
    simp only [F, AddMonoidHom.coe_comp, Function.comp_apply, nsmulAddMonoidHom_apply]
    simp [Int.castAddHom, nsmul_eq_mul, ← Nat.cast_mul, hn]
  exact ZMod.lift p ⟨F, hF⟩
theorem torsionHom_apply {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (u : ZMod p) : torsionHom hs u = ((p ^ (s - 1) * u.val : ℕ) : ZMod (p ^ s)) := by
  have hp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val u]
  have hcast : ((u.val : ℕ) : ZMod p) = ((u.val : ℤ) : ZMod p) := by norm_cast
  unfold torsionHom
  rw [hcast, ZMod.lift_coe]
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, nsmulAddMonoidHom_apply]
  dsimp [Int.castAddHom]
  simp only [Int.cast_natCast, nsmul_eq_mul, Nat.cast_mul]
private theorem torsionHom_injective {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s) :
    Function.Injective (torsionHom (p := p) hs) := by
  intro u w h
  apply zmodTorsionCoord_injective hs
  simpa only [torsionHom_apply, zmodTorsionCoord] using h
noncomputable def primaryModelEquiv {G : Type*} [AddCommGroup G] [Fintype G]
    {p s : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    (e : (ι → ZMod (p ^ s)) →+ G) (he : Function.Injective e)
    (hH : ∀ (x : G) (n : ℕ), p ^ n • x = 0 → x ∈ Set.range e) :
    (ι → ZMod (p ^ s)) ≃+ AddCommGroup.primaryComponent G p := by
  classical
  let H := AddCommGroup.primaryComponent G p
  let E : (ι → ZMod (p ^ s)) →+ H := e.codRestrict H (by
    intro x
    apply AddCommGroup.mem_primaryComponent.mpr
    refine ⟨s, ?_⟩
    have hz : p ^ s • x = 0 := by
      ext i
      simp [nsmul_eq_mul]
    rw [← map_nsmul e, hz, map_zero])
  apply AddEquiv.ofBijective E
  constructor
  · intro x y h
    apply he
    exact congrArg Subtype.val h
  · intro y
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp y.property
    obtain ⟨x, hx⟩ := hH y.1 k hk
    exact ⟨x, Subtype.ext hx⟩
theorem primaryModelEquiv_card {G : Type*} [AddCommGroup G]
    {p s : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    (E : (ι → ZMod (p ^ s)) ≃+ AddCommGroup.primaryComponent G p) :
    Nat.card (AddCommGroup.primaryComponent G p) = p ^ (s * Fintype.card ι) := by
  classical
  rw [Nat.card_congr E.symm.toEquiv]
  simp [Nat.card_eq_fintype_card, ZMod.card, pow_mul]
def unitModelEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) : (Unit → A) ≃+ B where
  toFun x := e (x ())
  invFun h _ := e.symm h
  left_inv x := by funext i; cases i; simp
  right_inv h := by simp
  map_add' x y := by simp
open scoped Classical in
private def torsionModelHom {G : Type*} [AddCommGroup G] [Fintype G]
    {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (E : (Fin 2 → ZMod (p ^ s)) ≃+ AddCommGroup.primaryComponent G p) :
    (Fin 2 → ZMod p) →+ (nsmulAddMonoidHom (α := G) p).ker := {
  toFun u := ⟨(E (fun i => torsionHom hs (u i)) : G), by
    have hz : p • (fun i : Fin 2 => torsionHom hs (u i)) = 0 := by
      ext i
      change p • torsionHom hs (u i) = 0
      rw [← map_nsmul (torsionHom hs)]
      simp [nsmul_eq_mul]
    have he : p • (E (fun i => torsionHom hs (u i)) : G) = 0 := by
      have hh := congrArg Subtype.val (congrArg E hz)
      simpa only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, map_nsmul, map_zero]
        using hh
    exact he⟩
  map_zero' := by
    apply Subtype.ext
    have hz : (fun i : Fin 2 => torsionHom hs (0 : ZMod p)) = 0 := by
      funext i
      simp
    change (E (fun i : Fin 2 => torsionHom hs (0 : ZMod p)) : G) = 0
    rw [hz, map_zero]
    rfl
  map_add' := by
    intro u w
    apply Subtype.ext
    have hadd : (fun i => torsionHom hs (u i + w i)) =
        (fun i => torsionHom hs (u i)) + (fun i => torsionHom hs (w i)) := by
      funext i
      simp
    change (E (fun i => torsionHom hs (u i + w i)) : G) =
      (E (fun i => torsionHom hs (u i)) : G) +
        (E (fun i => torsionHom hs (w i)) : G)
    rw [hadd, map_add]
    rfl }
private theorem torsionModelHom_injective {G : Type*} [AddCommGroup G] [Fintype G]
    {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (E : (Fin 2 → ZMod (p ^ s)) ≃+ AddCommGroup.primaryComponent G p) :
    Function.Injective (torsionModelHom hs E) := by
  intro u w huw
  have hG := congrArg Subtype.val huw
  change (E (fun i => torsionHom hs (u i)) : G) =
    (E (fun i => torsionHom hs (w i)) : G) at hG
  have hE : E (fun i => torsionHom hs (u i)) =
      E (fun i => torsionHom hs (w i)) := Subtype.ext hG
  have hh := E.injective hE
  funext i
  exact torsionHom_injective hs (congrFun hh i)
private theorem torsionModelHom_surjective {G : Type*} [AddCommGroup G] [Fintype G]
    {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (E : (Fin 2 → ZMod (p ^ s)) ≃+ AddCommGroup.primaryComponent G p) :
    Function.Surjective (torsionModelHom hs E) := by
  intro t
  have ht : p • (t : G) = 0 := t.property
  let h : AddCommGroup.primaryComponent G p :=
    ⟨t.1, AddCommGroup.mem_primaryComponent.mpr ⟨1, by simpa using ht⟩⟩
  let x := E.symm h
  have hx : p • x = 0 := by
    apply E.injective
    have hh : p • h = 0 := Subtype.ext ht
    simpa only [map_nsmul, map_zero, E.apply_symm_apply, x] using hh
  have hxi (i : Fin 2) : p • x i = 0 := congrFun hx i
  let u : Fin 2 → ZMod p := fun i => Classical.choose
    (zmodTorsionCoord_surjective hs (x i) (hxi i))
  have hu (i : Fin 2) : torsionHom hs (u i) = x i := by
    rw [torsionHom_apply]
    exact Classical.choose_spec (zmodTorsionCoord_surjective hs (x i) (hxi i))
  refine ⟨u, ?_⟩
  apply Subtype.ext
  have he : (fun i => torsionHom hs (u i)) = x := by funext i; exact hu i
  change (E (fun i => torsionHom hs (u i)) : G) = t.1
  rw [he, E.apply_symm_apply]
noncomputable def torsionModelEquiv {G : Type*} [AddCommGroup G] [Fintype G]
    {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (E : (Fin 2 → ZMod (p ^ s)) ≃+ AddCommGroup.primaryComponent G p) :
    (Fin 2 → ZMod p) ≃+ (nsmulAddMonoidHom (α := G) p).ker :=
  AddEquiv.ofBijective (torsionModelHom hs E)
    ⟨torsionModelHom_injective hs E, torsionModelHom_surjective hs E⟩
theorem torsionModelEquiv_apply {G : Type*} [AddCommGroup G] [Fintype G]
    {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (E : (Fin 2 → ZMod (p ^ s)) ≃+ AddCommGroup.primaryComponent G p)
    (u : Fin 2 → ZMod p) :
    ((torsionModelEquiv hs E u : (nsmulAddMonoidHom (α := G) p).ker) : G) =
      (E (fun i => torsionHom hs (u i)) : G) := rfl
namespace MetricGroup
variable (M : MetricGroup G L) (v : Valuation L ℝ≥0)
theorem primary_bichar_nondegenerate {p s : ℕ} [Fact p.Prime]
    (hcard : Nat.card (AddCommGroup.primaryComponent G p) = p ^ s)
    {x : G} (hx : x ∈ AddCommGroup.primaryComponent G p)
    (horth : ∀ h ∈ AddCommGroup.primaryComponent G p, M.bichar x h = 1) : x = 0 := by
  classical
  let H := AddCommGroup.primaryComponent G p
  let m := H.index
  have hcop : (p ^ s).Coprime m :=
    (primaryComponent_index_coprime (A := G) (p := p)).pow_left s
  have hnx : p ^ s • x = 0 := by
    let xx : H := ⟨x, hx⟩
    have hh : Fintype.card H • xx = 0 := card_nsmul_eq_zero
    have hh' := congrArg Subtype.val hh
    change Fintype.card H • x = 0 at hh'
    rw [← Nat.card_eq_fintype_card, hcard] at hh'
    exact hh'
  apply M.nondegenerate x
  intro y
  have hmy : m • y ∈ H := by
    apply AddCommGroup.mem_primaryComponent.mpr
    refine ⟨s, ?_⟩
    calc
      p ^ s • (m • y) = (p ^ s * m) • y := (mul_smul ..).symm
      _ = Nat.card G • y := by rw [← hcard, H.card_mul_index]
      _ = 0 := by simpa only [Nat.card_eq_fintype_card] using
        (card_nsmul_eq_zero : Fintype.card G • y = 0)
  have hn : M.bichar x y ^ p ^ s = 1 := by
    rw [← M.bichar_nsmul_left, hnx, M.bichar_zero_left]
  have hm : M.bichar x y ^ m = 1 := by
    rw [← M.bichar_nsmul_right, horth (m • y) hmy]
  have ho : orderOf (M.bichar x y) = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one hn)
      (orderOf_dvd_of_pow_eq_one hm)
  exact orderOf_eq_one_iff.mp ho
theorem primary_bichar_primitive {p s : ℕ} [Fact p.Prime]
    (hcard : Nat.card (AddCommGroup.primaryComponent G p) = p ^ s)
    (e : ZMod (p ^ s) ≃+ AddCommGroup.primaryComponent G p) :
    IsPrimitiveRoot (M.bichar (e 1 : G) (e 1 : G)) (p ^ s) := by
  classical
  let H := AddCommGroup.primaryComponent G p
  let n := p ^ s
  let g : G := (e 1 : H)
  let ζ : L := M.bichar g g
  have hn : n ≠ 0 := pow_ne_zero s (Fact.out : p.Prime).ne_zero
  let _ : NeZero n := ⟨hn⟩
  have hg : n • g = 0 := by
    have hh : Fintype.card H • (e 1) = 0 := card_nsmul_eq_zero
    have hh' := congrArg Subtype.val hh
    change Fintype.card H • g = 0 at hh'
    rw [← Nat.card_eq_fintype_card, hcard] at hh'
    exact hh'
  have hζn : ζ ^ n = 1 := by
    rw [← M.bichar_nsmul_left, hg, M.bichar_zero_left]
  have hcoord (a : ZMod n) : e a = a.val • e 1 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    rw [← nsmul_one, map_nsmul]
  let d := orderOf ζ
  have hζd : ζ ^ d = 1 := pow_orderOf_eq_one ζ
  have hdg : d • g = 0 := by
    have hx : d • g ∈ H := by
      change d • (e 1 : G) ∈ H
      exact H.nsmul_mem (e 1).property _
    apply M.primary_bichar_nondegenerate hcard hx
    intro h hh
    obtain ⟨a, ha⟩ := e.surjective ⟨h, hh⟩
    have hh' : h = a.val • g := by
      change h = a.val • (e 1 : G)
      exact congrArg Subtype.val (ha.symm.trans (hcoord a))
    rw [hh', M.bichar_nsmul_left, M.bichar_nsmul_right, ← pow_mul,
      mul_comm a.val d, pow_mul, show M.bichar g g = ζ from rfl, hζd, one_pow]
  have hdn : n ∣ d := by
    have hde : d • (1 : ZMod n) = 0 := by
      apply e.injective
      rw [map_nsmul, map_zero]
      exact Subtype.ext hdg
    have hcast : (d : ZMod n) = 0 := by simpa only [nsmul_one] using hde
    exact (ZMod.natCast_eq_zero_iff d n).mp hcast
  have hnd : d ∣ n := orderOf_dvd_of_pow_eq_one hζn
  exact IsPrimitiveRoot.iff_orderOf.mpr (dvd_antisymm hnd hdn)
theorem primary_bichar_coordinates {p s : ℕ} [Fact p.Prime]
    (e : ZMod (p ^ s) ≃+ AddCommGroup.primaryComponent G p)
    (a x : ZMod (p ^ s)) :
    M.bichar (e x : G) (e a : G) =
      M.bichar (e 1 : G) (e 1 : G) ^ (a.val * x.val) := by
  have hn : p ^ s ≠ 0 := pow_ne_zero s (Fact.out : p.Prime).ne_zero
  let _ : NeZero (p ^ s) := ⟨hn⟩
  have hcoord (t : ZMod (p ^ s)) : e t = t.val • e 1 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val t]
    rw [← nsmul_one, map_nsmul]
  have hx : (e x : G) = x.val • (e 1 : G) := congrArg Subtype.val (hcoord x)
  have ha : (e a : G) = a.val • (e 1 : G) := congrArg Subtype.val (hcoord a)
  rw [hx, ha, M.bichar_nsmul_left, M.bichar_nsmul_right, ← pow_mul]
private theorem primary_basis_nsmul_ne_zero {G : Type*} [AddCommGroup G]
    {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (E : (Fin 2 → ZMod (p ^ s)) ≃+ AddCommGroup.primaryComponent G p) :
    p ^ (s - 1) • ((E (Pi.single 0 1) : AddCommGroup.primaryComponent G p) : G) ≠ 0 := by
  let H := AddCommGroup.primaryComponent G p
  let b0 : Fin 2 → ZMod (p ^ s) := Pi.single 0 1
  let g : G := E b0
  have hq : p ^ (s - 1) < p ^ s := by
    have h : s - 1 + 1 = s := by omega
    calc
      p ^ (s - 1) < p ^ (s - 1) * p := by
        simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left
          (Fact.out : p.Prime).one_lt (pow_pos (Fact.out : p.Prime).pos _)
      _ = p ^ (s - 1 + 1) := (pow_succ _ _).symm
      _ = p ^ s := congrArg (p ^ ·) h
  have hx : p ^ (s - 1) • g ≠ 0 := by
    intro hz
    have hzE : p ^ (s - 1) • E b0 = (0 : H) := by
      apply Subtype.ext
      exact hz
    have heq : p ^ (s - 1) • b0 = 0 := by
      apply E.injective
      simpa only [map_nsmul, map_zero] using hzE
    have hcoord := congrFun heq (0 : Fin 2)
    have hzero : ((p ^ (s - 1) : ℕ) : ZMod (p ^ s)) = 0 := by
      simpa [b0, Pi.single_apply, nsmul_eq_mul] using hcoord
    have hdiv := (ZMod.natCast_eq_zero_iff (p ^ (s - 1)) (p ^ s)).mp hzero
    have hle := Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos _) hdiv
    omega
  exact hx
theorem exists_primary_root {G L : Type*} [AddCommGroup G] [Fintype G] [Field L]
    {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s) (M : MetricGroup G L)
    (E : (Fin 2 → ZMod (p ^ s)) ≃+ AddCommGroup.primaryComponent G p)
    (hnondeg : ∀ x : G, x ∈ AddCommGroup.primaryComponent G p →
      (∀ h ∈ AddCommGroup.primaryComponent G p, M.bichar x h = 1) → x = 0) :
    ∃ ζ : L, IsPrimitiveRoot ζ (p ^ s) := by
  classical
  let H := AddCommGroup.primaryComponent G p
  let b0 : Fin 2 → ZMod (p ^ s) := Pi.single 0 1
  let g : G := E b0
  have hx : p ^ (s - 1) • g ≠ 0 := primary_basis_nsmul_ne_zero hs E
  have hmem : p ^ (s - 1) • g ∈ H := H.nsmul_mem (E b0).property _
  obtain ⟨y, hy⟩ : ∃ y : H, M.bichar (p ^ (s - 1) • g) y ≠ 1 := by
    by_contra hh
    push Not at hh
    exact hx (hnondeg _ hmem (fun z hz => hh ⟨z, hz⟩))
  let ζ := M.bichar g y
  have hζq : ζ ^ p ^ (s - 1) ≠ 1 := by
    simpa only [ζ, M.bichar_nsmul_left] using hy
  have hng : p ^ s • g = 0 := by
    have hzero : p ^ s • b0 = 0 := by ext i; simp [nsmul_eq_mul]
    have hh := congrArg Subtype.val (congrArg E hzero)
    simpa only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, map_nsmul, map_zero, g]
      using hh
  have hζn : ζ ^ (p ^ s) = 1 := by
    rw [← M.bichar_nsmul_left, hng, M.bichar_zero_left]
  have hnot : ¬orderOf ζ ∣ p ^ (s - 1) := by
    intro hd
    exact hζq ((orderOf_dvd_iff_pow_eq_one).mp hd)
  have hdiv : orderOf ζ ∣ p ^ s := orderOf_dvd_of_pow_eq_one hζn
  have hpow : s - 1 + 1 = s := by omega
  have horder : orderOf ζ = p ^ s := by
    have hh := Nat.eq_prime_pow_of_dvd_least_prime_pow (Fact.out : p.Prime) hnot
      (by simpa only [hpow] using hdiv)
    simpa only [hpow] using hh
  exact ⟨ζ, IsPrimitiveRoot.iff_orderOf.mpr horder⟩
private theorem pairing_coordinates {G L : Type*} [AddCommGroup G] [Fintype G] [Field L]
    {p s : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : MetricGroup G L)
    (E : (ι → ZMod (p ^ s)) ≃+ AddCommGroup.primaryComponent G p)
    (ζ : L) (a : ι → ZMod (p ^ s)) (y : AddCommGroup.primaryComponent G p)
    (hbasis : ∀ i, M.bichar (E (Pi.single i 1) : G) y = ζ ^ (a i).val)
    (x : ι → ZMod (p ^ s)) :
    M.bichar (E x : G) y = ζ ^ (∑ i, (a i).val * (x i).val) := by
  have hn : p ^ s ≠ 0 := pow_ne_zero s (Fact.out : p.Prime).ne_zero
  let _ : NeZero (p ^ s) := ⟨hn⟩
  have hx : (E x : G) = ∑ i, (x i).val • (E (Pi.single i 1) : G) := by
    conv_lhs => rw [pi_nat_decompose x]
    simp only [map_sum, map_nsmul]
    change (AddSubgroup.subtype (AddCommGroup.primaryComponent G p))
      (∑ i, (x i).val • E (Pi.single i 1)) = _
    rw [map_sum]
    simp only [map_nsmul, AddSubgroup.subtype_apply]
  have hsum (t : Finset ι) :
      M.bichar (∑ i ∈ t, (x i).val • (E (Pi.single i 1) : G)) y =
        ∏ i ∈ t, M.bichar (E (Pi.single i 1) : G) y ^ (x i).val := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi, Finset.prod_insert hi]
      rw [M.bichar_add_left, M.bichar_nsmul_left, ih]
  rw [hx, hsum Finset.univ]
  simp_rw [hbasis, ← pow_mul]
  exact Finset.prod_pow_eq_pow_sum Finset.univ (fun i => (a i).val * (x i).val) ζ
private theorem pairing_frequency_injective {G L : Type*} [AddCommGroup G] [Fintype G]
    [Field L] {p s : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι] [DecidableEq ι]
    (M : MetricGroup G L)
    (E : (ι → ZMod (p ^ s)) ≃+ AddCommGroup.primaryComponent G p)
    (ζ : L) (D : AddCommGroup.primaryComponent G p → (ι → ZMod (p ^ s)))
    (hD : ∀ y i, ζ ^ (D y i).val = M.bichar (E (Pi.single i 1) : G) y)
    (hnondeg : ∀ x : G, x ∈ AddCommGroup.primaryComponent G p →
      (∀ h ∈ AddCommGroup.primaryComponent G p, M.bichar x h = 1) → x = 0) :
    Function.Injective D := by
  let : Fintype ι := Fintype.ofFinite ι
  let H := AddCommGroup.primaryComponent G p
  intro y z hyz
  have heq (x : ι → ZMod (p ^ s)) :
      M.bichar (E x : G) y = M.bichar (E x : G) z := by
    rw [pairing_coordinates M E ζ (D y) y (fun i => (hD y i).symm) x,
      pairing_coordinates M E ζ (D z) z (fun i => (hD z i).symm) x, hyz]
  have hzero : ((y - z : H) : G) = 0 := by
    apply hnondeg
    · exact (y - z).property
    · intro h hh
      obtain ⟨x, hx⟩ := E.surjective ⟨h, hh⟩
      have hxh : (E x : G) = h := congrArg Subtype.val hx
      rw [← hxh]
      change M.bichar ((y : G) - (z : G)) (E x : G) = 1
      rw [sub_eq_add_neg, M.bichar_add_left, M.bichar_neg_left,
        M.bichar_comm (y : G), M.bichar_comm (z : G), heq x]
      exact mul_inv_cancel₀ (M.bichar_ne_zero (E x : G) z)
  exact sub_eq_zero.mp (Subtype.ext hzero)
theorem exists_pairing_frequency {G L : Type*} [AddCommGroup G] [Fintype G] [Field L]
    {p s : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    (M : MetricGroup G L)
    (E : (ι → ZMod (p ^ s)) ≃+ AddCommGroup.primaryComponent G p)
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ s))
    (hnondeg : ∀ x : G, x ∈ AddCommGroup.primaryComponent G p →
      (∀ h ∈ AddCommGroup.primaryComponent G p, M.bichar x h = 1) → x = 0) :
    ∀ a : ι → ZMod (p ^ s), ∃ y : AddCommGroup.primaryComponent G p,
      ∀ x, M.bichar (E x : G) y = ζ ^ (∑ i, (a i).val * (x i).val) := by
  classical
  let H := AddCommGroup.primaryComponent G p
  have hn : p ^ s ≠ 0 := pow_ne_zero s (Fact.out : p.Prime).ne_zero
  let _ : NeZero (p ^ s) := ⟨hn⟩
  have hroot (y : H) (i : ι) : M.bichar (E (Pi.single i 1) : G) y ^ (p ^ s) = 1 := by
    rw [← M.bichar_nsmul_left]
    have hz : p ^ s • (Pi.single i (1 : ZMod (p ^ s)) : ι → ZMod (p ^ s)) = 0 := by
      ext j
      simp [nsmul_eq_mul]
    have he : p ^ s • (E (Pi.single i 1) : G) = 0 := by
      have hh := congrArg Subtype.val (congrArg E hz)
      simpa only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, map_nsmul, map_zero] using hh
    rw [he, M.bichar_zero_left]
  let D : H → (ι → ZMod (p ^ s)) := fun y i =>
    ((hζ.eq_pow_of_pow_eq_one (hroot y i)).choose : ZMod (p ^ s))
  have hD (y : H) (i : ι) : ζ ^ (D y i).val = M.bichar (E (Pi.single i 1) : G) y := by
    dsimp only [D]
    obtain ⟨hlt, heq⟩ := (hζ.eq_pow_of_pow_eq_one (hroot y i)).choose_spec
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] using heq
  have hDi : Function.Injective D :=
    pairing_frequency_injective M E ζ D hD hnondeg
  have hcard : Fintype.card H = Fintype.card (ι → ZMod (p ^ s)) :=
    Fintype.card_congr E.symm.toEquiv
  have hDs : Function.Surjective D :=
    ((Fintype.bijective_iff_injective_and_card D).mpr ⟨hDi, hcard⟩).2
  intro a
  obtain ⟨y, hy⟩ := hDs a
  refine ⟨y, ?_⟩
  intro x
  simpa only [hy] using pairing_coordinates M E ζ (D y) y (fun i => (hD y i).symm) x
private theorem bichar_coset_kernel (c x a u : G) :
    M.bichar c u * M.bichar x (-(a + u)) =
      M.bichar x (-a) * M.bichar (c - x) u := by
  rw [neg_add, M.bichar_add_right, sub_eq_add_neg, M.bichar_add_left]
  have h : M.bichar x (-u) = M.bichar (-x) u := by
    rw [M.bichar_neg_right, M.bichar_neg_left]
  rw [h]
  ring
open scoped Classical in
private theorem coset_fourier_indicator (H : AddSubgroup G) (f : G → L) (c a : G) :
    (Nat.card H : L) * M.sqrtCard *
        (∑ u with u ∈ M.orthogonal H,
          M.bichar c u * M.fourier f (a + u)) =
      ∑ x : G, f x * M.bichar x (-a) *
        (if c - x ∈ H then (Fintype.card G : L) else 0) := by
  classical
  have hscaled (u : G) :
      M.sqrtCard * (M.bichar c u * M.fourier f (a + u)) =
        ∑ x : G, f x * (M.bichar c u * M.bichar x (-(a + u))) := by
    simp only [fourier, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    field_simp [M.sqrtCard_ne_zero]
  calc
    _ = (Nat.card H : L) *
        ∑ u with u ∈ M.orthogonal H,
          ∑ x : G, f x * (M.bichar c u * M.bichar x (-(a + u))) := by
        rw [mul_assoc, Finset.mul_sum]
        simp_rw [hscaled]
    _ = ∑ x : G, f x * M.bichar x (-a) *
        ((Nat.card H : L) *
          ∑ u with u ∈ M.orthogonal H, M.bichar (c - x) u) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro u _
        rw [M.bichar_coset_kernel]
        ring
    _ = ∑ x : G, f x * M.bichar x (-a) *
        (if c - x ∈ H then (Fintype.card G : L) else 0) := by
        simp_rw [M.card_mul_sum_orthogonal_bichar H]
open scoped Classical in
theorem coset_fourier_identity (H : AddSubgroup G) (f : G → L) (c a : G) :
    (Nat.card H : L) * M.sqrtCard *
        (∑ u with u ∈ M.orthogonal H,
          M.bichar c u * M.fourier f (a + u)) =
      (Fintype.card G : L) * M.bichar c (-a) *
        (∑ h : H, f (c + h) * M.bichar h (-a)) := by
  classical
  calc
    _ = ∑ x : G, f x * M.bichar x (-a) *
        (if c - x ∈ H then (Fintype.card G : L) else 0) :=
      M.coset_fourier_indicator H f c a
    _ = (Fintype.card G : L) *
        ∑ x : G with x - c ∈ H, f x * M.bichar x (-a) := by
        have hmem (x : G) : c - x ∈ H ↔ x - c ∈ H := by
          rw [← neg_sub x c, H.neg_mem_iff]
        simp only [hmem, mul_ite, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
    _ = (Fintype.card G : L) * M.bichar c (-a) *
        (∑ h : H, f (c + h) * M.bichar h (-a)) := by
        rw [sum_filter_coset H c]
        simp_rw [M.bichar_add_left]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        ring
open scoped Classical in
theorem model_fourier_sq_le {G L : Type*} [AddCommGroup G] [Fintype G] [Field L]
    {p s : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : MetricGroup G L) (v : Valuation L ℝ≥0)
    (E : (ι → ZMod (p ^ s)) ≃+ AddCommGroup.primaryComponent G p)
    (ζ : L) (hfreq : ∀ a : ι → ZMod (p ^ s),
      ∃ y : AddCommGroup.primaryComponent G p,
        ∀ x, M.bichar (E x : G) y = ζ ^ (∑ i, (a i).val * (x i).val))
    (f : G → L) (hcoset : ∀ (c a : G),
      v (∑ h : AddCommGroup.primaryComponent G p,
        f (c + h) * M.bichar h (-a)) ^ 2 ≤ v (p : L) ^ (s * Fintype.card ι))
    (c : G) (a : ι → ZMod (p ^ s)) :
    v (∑ x : ι → ZMod (p ^ s), f (c + (E x : G)) *
      ζ ^ (∑ i, (a i).val * (x i).val)) ^ 2 ≤
      v (p : L) ^ (s * Fintype.card ι) := by
  classical
  obtain ⟨y, hy⟩ := hfreq a
  have hsum : (∑ x : ι → ZMod (p ^ s), f (c + (E x : G)) *
      ζ ^ (∑ i, (a i).val * (x i).val)) =
      ∑ h : AddCommGroup.primaryComponent G p,
        f (c + h) * M.bichar h y := by
    apply Fintype.sum_equiv E.toEquiv
    intro x
    change f (c + (E x : G)) * ζ ^ (∑ i, (a i).val * (x i).val) =
      f (c + (E x : G)) * M.bichar (E x : G) y
    rw [hy x]
  rw [hsum]
  simpa only [neg_neg] using hcoset c (-(y : G))
end MetricGroup
end SIC
end

section
open scoped NNReal
namespace SIC
variable {L : Type*} [Field L] (v : Valuation L ℝ≥0)
private lemma digit_add_pow_mul {p t b u i : ℕ} [Fact p.Prime] (hi : i < t) :
    (b + p ^ t * u) / p ^ i % p = b / p ^ i % p := by
  have hpow : p ^ t = p ^ i * p ^ (t - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi.le]
  rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (pow_pos (Fact.out : p.Prime).pos _)]
  have hdvd : p ∣ p ^ (t - i) * u := by
    apply dvd_mul_of_dvd_left
    exact dvd_pow_self p (by omega)
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd]
  simp
private lemma choose_add_pow_mul_modEq {p t b c u r : ℕ} [Fact p.Prime]
    (hb : b < p ^ t) (hc : c < p ^ t) :
    (b + p ^ t * u).choose (c + p ^ t * r) ≡ b.choose c * u.choose r [MOD p] := by
  have hbig := (Choose.choose_modEq_choose_mul_prod_range_choose (p := p) (n := b + p^t*u)
    (k := c + p^t*r) t)
  have hlow := (Choose.choose_modEq_prod_range_choose (p := p) hb hc)
  have hdivb : (b + p^t*u) / p^t = u := by
    rw [Nat.add_mul_div_left _ _ (pow_pos (Fact.out : p.Prime).pos _), Nat.div_eq_of_lt hb,
      zero_add]
  have hdivc : (c + p^t*r) / p^t = r := by
    rw [Nat.add_mul_div_left _ _ (pow_pos (Fact.out : p.Prime).pos _), Nat.div_eq_of_lt hc,
      zero_add]
  have hprod : (∏ i ∈ Finset.range t,
      ((b + p ^ t * u) / p ^ i % p).choose ((c + p ^ t * r) / p ^ i % p)) =
      ∏ i ∈ Finset.range t, (b / p ^ i % p).choose (c / p ^ i % p) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [digit_add_pow_mul (Finset.mem_range.mp hi), digit_add_pow_mul (Finset.mem_range.mp hi)]
  rw [hdivb, hdivc, hprod] at hbig
  simp only [← Nat.cast_prod] at hlow
  have h : ((b + p ^ t * u).choose (c + p ^ t * r) : ℤ) ≡
      (b.choose c : ℤ) * (u.choose r : ℤ) [ZMOD p] := by
    convert hbig.trans (hlow.symm.mul_left (u.choose r : ℤ)) using 1; ring
  exact Int.natCast_modEq_iff.mp (by simpa only [Nat.cast_mul] using h)
private def coordEquiv {p q : ℕ} [Fact p.Prime] (hq : 0 < q) :
    (Fin q × ZMod p) ≃ ZMod (q * p) := by
  letI : NeZero (q * p) := ⟨by exact Nat.ne_of_gt (Nat.mul_pos hq (Fact.out : p.Prime).pos)⟩
  refine {
    toFun := fun z => ((z.1.val + q * z.2.val : ℕ) : ZMod (q * p))
    invFun := fun x => (⟨x.val % q, Nat.mod_lt _ hq⟩, ((x.val / q : ℕ) : ZMod p))
    left_inv := ?_
    right_inv := ?_
  }
  · rintro ⟨b, u⟩
    have hu : u.val < p := ZMod.val_lt u
    have hn : b.val + q * u.val < q * p := by
      have h : u.val + 1 ≤ p := hu
      nlinarith [b.isLt, Nat.mul_le_mul_left q h]
    apply Prod.ext
    · apply Fin.ext
      change (↑(b.val + q * u.val) : ZMod (q * p)).val % q = b.val
      rw [ZMod.val_natCast_of_lt hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
    · change (((↑(b.val + q * u.val) : ZMod (q * p)).val / q : ℕ) : ZMod p) = u
      rw [ZMod.val_natCast_of_lt hn, Nat.add_mul_div_left _ _ hq,
        Nat.div_eq_of_lt b.isLt, zero_add, ZMod.natCast_zmod_val]
  · intro x
    apply ZMod.val_injective
    have hdiv : x.val / q < p := (Nat.div_lt_iff_lt_mul hq).2 (by
      simpa [mul_comm] using ZMod.val_lt x)
    change (↑(x.val % q + q * (↑(x.val / q) : ZMod p).val) : ZMod (q * p)).val = x.val
    rw [ZMod.val_natCast_of_lt hdiv, Nat.mod_add_div]
    exact ZMod.val_natCast_of_lt (ZMod.val_lt x)
private lemma val_choose_offdiag {q : ℕ} {ι : Type*} [Fintype ι]
    (S : (ι → Fin q) → L) (b x : ι → Fin q) (hxb : x ≠ b)
    (ih : ∀ y : ι → Fin q,
      Finset.univ.sum (fun i => q - (y i).val) <
        Finset.univ.sum (fun i => q - (b i).val) → v (S y) < 1) :
    v (S x * ∏ i, (((x i).val.choose (b i).val : ℕ) : L)) < 1 := by
  classical
  by_cases hle : ∀ i, (b i).val ≤ (x i).val
  · have hstrict : ∃ i, (b i).val < (x i).val := by
      by_contra hn
      push Not at hn
      apply hxb
      funext i
      exact Fin.ext (le_antisymm (hn i) (hle i))
    have hμ : Finset.univ.sum (fun i => q - (x i).val) <
        Finset.univ.sum (fun i => q - (b i).val) := by
      apply Finset.sum_lt_sum
      · intro i hi
        have hle_i := hle i
        omega
      · obtain ⟨i, hi⟩ := hstrict
        exact ⟨i, Finset.mem_univ _, by omega⟩
    rw [map_mul]
    have hC : v (∏ i, (((x i).val.choose (b i).val : ℕ) : L)) ≤ 1 := by
      rw [map_prod]
      apply Finset.prod_le_one
      intro i hi
      exact valuation_natCast_le_one v _
    calc
      v (S x) * v (∏ i, (((x i).val.choose (b i).val : ℕ) : L)) ≤ v (S x) * 1 :=
        mul_le_mul_of_nonneg_left hC (by positivity)
      _ = v (S x) := mul_one _
      _ < 1 := ih x hμ
  · push Not at hle
    obtain ⟨i, hi⟩ := hle
    have hz : (∏ i, (((x i).val.choose (b i).val : ℕ) : L)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [Nat.choose_eq_zero_of_lt hi]
    simp [hz]
private lemma val_of_choose_moments {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : (ι → Fin q) → L)
    (h : ∀ c : ι → Fin q,
      v (∑ b : ι → Fin q, S b * ∏ i, (((b i).val.choose (c i).val : ℕ) : L)) < 1)
    (b : ι → Fin q) : v (S b) < 1 := by
  classical
  let μ : (ι → Fin q) → ℕ := fun x => Finset.univ.sum (fun i => q - (x i).val)
  refine (measure μ).wf.induction (C := fun x => v (S x) < 1) b ?_
  intro b ih
  let C : (ι → Fin q) → L := fun x => ∏ i, (((x i).val.choose (b i).val : ℕ) : L)
  have hdiag : C b = 1 := by simp [C]
  have hother (x : ι → Fin q) (hxb : x ≠ b) : v (S x * C x) < 1 := by
    exact val_choose_offdiag v S b x hxb (fun y hy => ih y hy)
  have htail : v (∑ x ∈ (Finset.univ : Finset (ι → Fin q)).erase b, S x * C x) < 1 := by
    apply v.map_sum_lt' (by positivity)
    intro x hx
    exact hother x (Finset.ne_of_mem_erase hx)
  have hall : v (∑ x : ι → Fin q, S x * C x) < 1 := h b
  have heq : S b = (∑ x : ι → Fin q, S x * C x) -
      ∑ x ∈ (Finset.univ : Finset (ι → Fin q)).erase b, S x * C x := by
    rw [← Finset.sum_erase_add Finset.univ (fun x => S x * C x) (Finset.mem_univ b)]
    simp [hdiag]
  rw [heq]
  exact v.map_sub_lt hall htail
private lemma pow_eq_sum_stirling_choose (n r : ℕ) :
    n ^ r = ∑ j ∈ Finset.range (r + 1), r.stirlingSecond j * j.factorial * n.choose j := by
  rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  ring
private lemma sum_prod_expansion {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] (g : (ι → α) → L) (r : ι → ℕ)
    (P : ι → α → L) (Q : ι → ℕ → α → L) (C : ι → ℕ → L)
    (hP : ∀ i x, P i x = ∑ j ∈ Finset.range (r i + 1), C i j * Q i j x) :
    (∑ u : ι → α, g u * ∏ i, P i (u i)) =
      ∑ j ∈ Fintype.piFinset (fun i => Finset.range (r i + 1)),
        (∏ i, C i (j i)) * ∑ u : ι → α, g u * ∏ i, Q i (j i) (u i) := by
  classical
  let J : Finset (ι → ℕ) := Fintype.piFinset (fun i => Finset.range (r i + 1))
  have hprod (u : ι → α) : (∏ i, P i (u i)) =
      ∑ j ∈ J, ∏ i, C i (j i) * Q i (j i) (u i) := by
    calc
      (∏ i, P i (u i)) =
          ∏ i, ∑ j ∈ Finset.range (r i + 1), C i j * Q i j (u i) := by
            apply Finset.prod_congr rfl
            intro i hi
            exact hP i (u i)
      _ = ∑ j ∈ J, ∏ i, C i (j i) * Q i (j i) (u i) :=
        Finset.prod_univ_sum _ _
  have hid : (∑ u : ι → α, g u * ∏ i, P i (u i)) =
      ∑ j ∈ J, (∏ i, C i (j i)) *
        ∑ u : ι → α, g u * ∏ i, Q i (j i) (u i) := by
    calc
      _ = ∑ u : ι → α, g u * ∑ j ∈ J, ∏ i, C i (j i) * Q i (j i) (u i) := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [hprod]
      _ = ∑ u : ι → α, ∑ j ∈ J, g u * ∏ i, C i (j i) * Q i (j i) (u i) := by
        simp_rw [Finset.mul_sum]
      _ = ∑ j ∈ J, ∑ u : ι → α, g u * ∏ i, C i (j i) * Q i (j i) (u i) :=
        Finset.sum_comm
      _ = ∑ j ∈ J, (∏ i, C i (j i)) *
          ∑ u : ι → α, g u * ∏ i, Q i (j i) (u i) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.prod_mul_distrib]
        ring
  exact hid
private lemma val_moment_of_expansion {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] (g : (ι → α) → L) (r : ι → ℕ)
    (P : ι → α → L) (Q : ι → ℕ → α → L) (C : ι → ℕ → L)
    (hP : ∀ i x, P i x = ∑ j ∈ Finset.range (r i + 1), C i j * Q i j x)
    (hC : ∀ i j, j ≤ r i → v (C i j) ≤ 1)
    (hQ : ∀ j : ι → ℕ, (∀ i, j i ≤ r i) →
      v (∑ u : ι → α, g u * ∏ i, Q i (j i) (u i)) < 1) :
    v (∑ u : ι → α, g u * ∏ i, P i (u i)) < 1 := by
  classical
  rw [sum_prod_expansion g r P Q C hP]
  apply v.map_sum_lt' (by positivity)
  intro j hj
  have hjr (i : ι) : j i ≤ r i := by
    have := (Fintype.mem_piFinset.mp hj) i
    simpa using this
  rw [map_mul]
  have hcoeff : v (∏ i, C i (j i)) ≤ 1 := by
    rw [map_prod]
    apply Finset.prod_le_one
    intro i hi
    exact hC i (j i) (hjr i)
  calc
    v (∏ i, C i (j i)) * v (∑ u : ι → α, g u * ∏ i, Q i (j i) (u i)) ≤
        1 * v (∑ u : ι → α, g u * ∏ i, Q i (j i) (u i)) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = v (∑ u : ι → α, g u * ∏ i, Q i (j i) (u i)) := one_mul _
    _ < 1 := hQ j hjr
private lemma val_pow_moment_of_choose_moments {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [Fintype α] (g : (ι → α) → L) (z : α → ℕ) (r : ι → ℕ)
    (h : ∀ j : ι → ℕ, (∀ i, j i ≤ r i) →
      v (∑ u : ι → α, g u * ∏ i, (((z (u i)).choose (j i) : ℕ) : L)) < 1) :
    v (∑ u : ι → α, g u * ∏ i, ((z (u i) : ℕ) : L) ^ r i) < 1 := by
  apply val_moment_of_expansion v g r
    (fun i x => (z x : L) ^ r i)
    (fun _ j x => (((z x).choose j : ℕ) : L))
    (fun i j => (((r i).stirlingSecond j * j.factorial : ℕ) : L))
  · intro i x
    have hcast := congrArg (fun n : ℕ => (n : L))
      (pow_eq_sum_stirling_choose (z x) (r i))
    simpa only [Nat.cast_pow, Nat.cast_sum, Nat.cast_mul] using hcast
  · intro i j hj
    exact valuation_natCast_le_one v _
  · intro j hj
    exact h j hj
private lemma coset_index_bound {d p q C R : ℕ} (hd : d ≤ 2) (hp : 2 ≤ p) (hq : 1 ≤ q)
    (hC : C ≤ d * (q - 1)) (hR : 2 * R < d * (p - 1)) :
    2 * (C + q * R) < d * (q * p - 1) := by
  interval_cases d
  · omega
  · have hR' : 2 * R ≤ p - 2 := by omega
    have hmul := Nat.mul_le_mul_left q hR'
    have hq' : q - 1 + 1 = q := Nat.sub_add_cancel hq
    have hp' : p - 2 + 2 = p := Nat.sub_add_cancel hp
    have hqp : q * p - 1 + 1 = q * p :=
      Nat.sub_add_cancel (by nlinarith : 1 ≤ q * p)
    nlinarith
  · have hR' : R ≤ p - 2 := by omega
    have hmul := Nat.mul_le_mul_left q hR'
    have hq' : q - 1 + 1 = q := Nat.sub_add_cancel hq
    have hp' : p - 2 + 2 = p := Nat.sub_add_cancel hp
    have hqp : q * p - 1 + 1 = q * p :=
      Nat.sub_add_cancel (by nlinarith : 1 ≤ q * p)
    nlinarith
private lemma coord_val {p q : ℕ} [Fact p.Prime] (b : Fin q) (u : ZMod p) :
    (↑(b.val + q * u.val) : ZMod (q * p)).val = b.val + q * u.val := by
  have hu : u.val < p := ZMod.val_lt u
  have h : b.val + q * u.val < q * p := by
    have hh : u.val + 1 ≤ p := hu
    nlinarith [b.isLt, Nat.mul_le_mul_left q hh]
  exact ZMod.val_natCast_of_lt h
private def cosetPiEquiv {p q : ℕ} [Fact p.Prime] {ι : Type*} (hq : 0 < q) :
    ((ι → Fin q) × (ι → ZMod p)) ≃ (ι → ZMod (q * p)) :=
  (Equiv.arrowProdEquivProdArrow ι (fun _ => Fin q) (fun _ => ZMod p)).symm.trans
    (Equiv.piCongrRight (fun _ => coordEquiv hq))
private lemma val_lucas_prod {p t : ℕ} [Fact p.Prime] (hvp : v (p : L) < 1)
    {ι : Type*} [Fintype ι] (b c : ι → Fin (p ^ t))
    (u : ι → ZMod p) (r : ι → ℕ) :
    v ((∏ i, ((Nat.choose ((b i).val + p ^ t * (u i).val)
        ((c i).val + p ^ t * r i) : ℕ) : L)) -
      ∏ i, ((Nat.choose (b i).val (c i).val * Nat.choose (u i).val (r i) : ℕ) : L)) < 1 := by
  apply valuation_prod_sub_prod_lt_one v _
  · intro i hi
    exact valuation_natCast_le_one v _
  · intro i hi
    exact valuation_natCast_le_one v _
  · intro i hi
    exact valuation_natCast_sub_lt_one_of_modEq v hvp
      (choose_add_pow_mul_modEq (b i).isLt (c i).isLt)
private lemma cosetPiEquiv_val {p q : ℕ} [Fact p.Prime] {ι : Type*}
    (hq : 0 < q) (z : (ι → Fin q) × (ι → ZMod p)) (i : ι) :
    ((cosetPiEquiv hq z) i).val = (z.1 i).val + q * (z.2 i).val := by
  change (↑((z.1 i).val + q * (z.2 i).val) : ZMod (q * p)).val = _
  exact coord_val (z.1 i) (z.2 i)
private lemma val_raw_choose_moment {p t : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hd : Fintype.card ι ≤ 2) (f : (ι → ZMod (p ^ t * p)) → L)
    (hchoose : ∀ j : ι → ℕ,
      2 * ∑ i, j i < Fintype.card ι * (p ^ t * p - 1) →
      v (∑ x, f x * ∏ i, (((x i).val.choose (j i) : ℕ) : L)) < 1)
    (r : ι → ℕ) (hr : 2 * ∑ i, r i < Fintype.card ι * (p - 1))
    (c : ι → Fin (p ^ t)) :
    v (∑ z : (ι → Fin (p ^ t)) × (ι → ZMod p),
      f (cosetPiEquiv (pow_pos (Fact.out : p.Prime).pos t) z) *
        ∏ i, ((Nat.choose ((z.1 i).val + p ^ t * (z.2 i).val)
          ((c i).val + p ^ t * r i) : ℕ) : L)) < 1 := by
  classical
  let q := p ^ t
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos t
  let e : ((ι → Fin q) × (ι → ZMod p)) ≃ (ι → ZMod (q * p)) := cosetPiEquiv hq
  let j : ι → ℕ := fun i => (c i).val + q * r i
  let A : ((ι → Fin q) × (ι → ZMod p)) → L := fun z =>
    ∏ i, ((Nat.choose ((z.1 i).val + q * (z.2 i).val) (j i) : ℕ) : L)
  have hC : (∑ i, (c i).val) ≤ Fintype.card ι * (q - 1) := by
    calc
      (∑ i, (c i).val) ≤ ∑ i : ι, (q - 1) := by
        apply Finset.sum_le_sum
        intro i hi
        have := (c i).isLt
        omega
      _ = Fintype.card ι * (q - 1) := by simp
  have hjsum : (∑ i, j i) = (∑ i, (c i).val) + q * ∑ i, r i := by
    simp [j, Finset.sum_add_distrib, Finset.mul_sum]
  have hj : 2 * ∑ i, j i < Fintype.card ι * (q * p - 1) := by
    rw [hjsum]
    exact coset_index_bound hd (Fact.out : p.Prime).two_le (by omega) hC hr
  have h := hchoose j hj
  rw [← Equiv.sum_comp e (fun x : ι → ZMod (q * p) =>
    f x * ∏ i, (((x i).val.choose (j i) : ℕ) : L))] at h
  have heq : (∑ z : (ι → Fin q) × (ι → ZMod p), f (e z) * A z) =
      ∑ z : (ι → Fin q) × (ι → ZMod p),
        f (e z) * ∏ i, (((e z i).val.choose (j i) : ℕ) : L) := by
    apply Fintype.sum_congr
    intro z
    congr 1
    dsimp [A]
    apply Finset.prod_congr rfl
    intro i hi
    rw [cosetPiEquiv_val hq z i]
  change v (∑ z : (ι → Fin q) × (ι → ZMod p), f (e z) * A z) < 1
  rw [heq]
  exact h
private lemma val_choose_matrix_moment {p t : ℕ} [Fact p.Prime]
    (hvp : v (p : L) < 1) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hd : Fintype.card ι ≤ 2) (f : (ι → ZMod (p ^ t * p)) → L)
    (hf : ∀ x, v (f x) ≤ 1)
    (hchoose : ∀ j : ι → ℕ,
      2 * ∑ i, j i < Fintype.card ι * (p ^ t * p - 1) →
      v (∑ x, f x * ∏ i, (((x i).val.choose (j i) : ℕ) : L)) < 1)
    (r : ι → ℕ) (hr : 2 * ∑ i, r i < Fintype.card ι * (p - 1))
    (c : ι → Fin (p ^ t)) :
    v (∑ b : ι → Fin (p ^ t),
      (∑ u : ι → ZMod p,
        f (cosetPiEquiv (pow_pos (Fact.out : p.Prime).pos t) (b, u)) *
          ∏ i, (((u i).val.choose (r i) : ℕ) : L)) *
        ∏ i, (((b i).val.choose (c i).val : ℕ) : L)) < 1 := by
  classical
  let q := p ^ t
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos t
  let e : ((ι → Fin q) × (ι → ZMod p)) ≃ (ι → ZMod (q * p)) := cosetPiEquiv hq
  let j : ι → ℕ := fun i => (c i).val + q * r i
  let A : ((ι → Fin q) × (ι → ZMod p)) → L := fun z =>
    ∏ i, ((Nat.choose ((z.1 i).val + q * (z.2 i).val) (j i) : ℕ) : L)
  let B : ((ι → Fin q) × (ι → ZMod p)) → L := fun z =>
    ∏ i, ((Nat.choose (z.1 i).val (c i).val * Nat.choose (z.2 i).val (r i) : ℕ) : L)
  have hraw : v (∑ z : (ι → Fin q) × (ι → ZMod p), f (e z) * A z) < 1 :=
    val_raw_choose_moment v hd f hchoose r hr c
  have hnear : v ((∑ z : (ι → Fin q) × (ι → ZMod p), f (e z) * A z) -
      ∑ z : (ι → Fin q) × (ι → ZMod p), f (e z) * B z) < 1 := by
    apply valuation_sum_mul_sub_lt_one v (fun z => f (e z)) A B
    · intro z
      exact hf (e z)
    · rintro ⟨b, u⟩
      exact val_lucas_prod v hvp b c u r
  have hB : v (∑ z : (ι → Fin q) × (ι → ZMod p), f (e z) * B z) < 1 := by
    have heq : (∑ z : (ι → Fin q) × (ι → ZMod p), f (e z) * B z) =
        (∑ z : (ι → Fin q) × (ι → ZMod p), f (e z) * A z) -
        ((∑ z : (ι → Fin q) × (ι → ZMod p), f (e z) * A z) -
          ∑ z : (ι → Fin q) × (ι → ZMod p), f (e z) * B z) := by ring
    rw [heq]
    exact v.map_sub_lt hraw hnear
  have heq : (∑ b : ι → Fin q,
      (∑ u : ι → ZMod p, f (e (b, u)) *
        ∏ i, (((u i).val.choose (r i) : ℕ) : L)) *
        ∏ i, (((b i).val.choose (c i).val : ℕ) : L)) =
      ∑ z : (ι → Fin q) × (ι → ZMod p), f (e z) * B z := by
    rw [Fintype.sum_prod_type]
    apply Fintype.sum_congr
    intro b
    rw [Finset.sum_mul]
    apply Fintype.sum_congr
    intro u
    dsimp [B]
    simp only [Nat.cast_mul, Finset.prod_mul_distrib]
    ring
  rw [heq]
  exact hB
private lemma val_sub_pow_moment_of_pow_moments {p : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ZMod p) → L) (a : ι → ZMod p) (r : ι → ℕ)
    (hmono : ∀ j : ι → ℕ, (∀ i, j i ≤ r i) →
      v (∑ w : ι → ZMod p, g w * ∏ i, (((w i).val : ℕ) : L) ^ j i) < 1) :
    v (∑ w : ι → ZMod p, g w *
      ∏ i, (((w i).val : L) - ((a i).val : L)) ^ r i) < 1 := by
  apply val_moment_of_expansion v g r
    (fun i x => ((x.val : L) - ((a i).val : L)) ^ r i)
    (fun _ j x => (x.val : L) ^ j)
    (fun i j => (-((a i).val : L)) ^ (r i - j) * ((r i).choose j : L))
  · intro i x
    rw [sub_eq_add_neg, add_pow]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  · intro i j hj
    rw [map_mul, map_pow, v.map_neg]
    have hA : v ((a i).val : L) ^ (r i - j) ≤ 1 :=
      pow_le_one₀ (by positivity) (valuation_natCast_le_one v _)
    have hC : v ((r i).choose j : L) ≤ 1 := valuation_natCast_le_one v _
    calc
      v ((a i).val : L) ^ (r i - j) * v ((r i).choose j : L) ≤ 1 * 1 :=
        mul_le_mul hA hC (by positivity) (by positivity)
      _ = 1 := one_mul _
  · intro j hj
    exact hmono j hj
private lemma val_translate_weight_congr {p : ℕ} [Fact p.Prime]
    (hvp : v (p : L) < 1) {ι : Type*} [Fintype ι]
    (a w : ι → ZMod p) (r : ι → ℕ) :
    v ((∏ i, ((((w - a) i).val : ℕ) : L) ^ r i) -
      ∏ i, (((w i).val : L) - ((a i).val : L)) ^ r i) < 1 := by
  apply valuation_prod_sub_prod_lt_one v _
  · intro i hi
    rw [map_pow]
    exact pow_le_one₀ (by positivity) (valuation_natCast_le_one v _)
  · intro i hi
    rw [map_pow]
    have hsub : v (((w i).val : L) - ((a i).val : L)) ≤ 1 :=
      v.map_sub_le (valuation_natCast_le_one v _) (valuation_natCast_le_one v _)
    exact pow_le_one₀ (by positivity) hsub
  · intro i hi
    exact valuation_pow_sub_pow_lt_one v (valuation_natCast_le_one v _)
      (v.map_sub_le (valuation_natCast_le_one v _) (valuation_natCast_le_one v _))
      (valuation_zmod_sub_val_lt_one v hvp (w i) (a i)) (r i)
private lemma val_translate_moment {p : ℕ} [Fact p.Prime] (hvp : v (p : L) < 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ZMod p) → L) (hg : ∀ w, v (g w) ≤ 1)
    (a : ι → ZMod p) (r : ι → ℕ)
    (hmono : ∀ j : ι → ℕ, (∀ i, j i ≤ r i) →
      v (∑ w : ι → ZMod p, g w * ∏ i, (((w i).val : ℕ) : L) ^ j i) < 1) :
    v (∑ u : ι → ZMod p, g (a + u) *
      ∏ i, (((u i).val : ℕ) : L) ^ r i) < 1 := by
  classical
  let P (u : ι → ZMod p) : L := ∏ i, (((u i).val : ℕ) : L) ^ r i
  let Q (w : ι → ZMod p) : L :=
    ∏ i, ((((w i).val : ℕ) : L) - (((a i).val : ℕ) : L)) ^ r i
  have hpoly : v (∑ w : ι → ZMod p, g w * Q w) < 1 :=
    val_sub_pow_moment_of_pow_moments v g a r hmono
  have hdiff : v ((∑ w : ι → ZMod p, g w * P (w - a)) -
      ∑ w : ι → ZMod p, g w * Q w) < 1 := by
    apply valuation_sum_mul_sub_lt_one v g (fun w => P (w - a)) Q hg
    intro w
    exact val_translate_weight_congr v hvp a w r
  have hshift : v (∑ w : ι → ZMod p, g w * P (w - a)) < 1 := by
    have heq : (∑ w : ι → ZMod p, g w * P (w - a)) =
        (∑ w : ι → ZMod p, g w * Q w) +
        ((∑ w : ι → ZMod p, g w * P (w - a)) -
          ∑ w : ι → ZMod p, g w * Q w) := by ring
    rw [heq]
    exact v.map_add_lt hpoly hdiff
  have hreindex : (∑ u : ι → ZMod p, g (a + u) * P u) =
      ∑ w : ι → ZMod p, g w * P (w - a) := by
    have h := Equiv.sum_comp (Equiv.addLeft a) (fun w => g w * P (w - a))
    convert h using 1
    apply Fintype.sum_congr
    intro u
    simp [Equiv.addLeft, add_sub_cancel_left]
  change v (∑ u : ι → ZMod p, g (a + u) * P u) < 1
  rw [hreindex]
  exact hshift
private lemma coord_add {p q : ℕ} [Fact p.Prime] (b : Fin q) (a u : ZMod p) :
    (↑(b.val + q * a.val) : ZMod (q * p)) + (↑(q * u.val) : ZMod (q * p)) =
      (↑(b.val + q * (a + u).val) : ZMod (q * p)) := by
  have hmod : (a + u).val ≡ a.val + u.val [MOD p] := by
    rw [ZMod.val_add]
    exact Nat.mod_modEq _ _
  have hmod' : b.val + q * (a + u).val ≡ b.val + q * a.val + q * u.val [MOD q * p] := by
    convert (hmod.mul_left' q).add_left b.val using 1; ring
  have hcast := (ZMod.natCast_eq_natCast_iff
    (b.val + q * (a + u).val) (b.val + q * a.val + q * u.val) (q * p)).2 hmod'
  simpa only [Nat.cast_add, Nat.cast_mul, add_assoc] using hcast.symm
private lemma val_reduced_pow_moment {p t : ℕ} [Fact p.Prime] (hvp : v (p : L) < 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hd : Fintype.card ι ≤ 2)
    (f : (ι → ZMod (p ^ t * p)) → L) (hf : ∀ x, v (f x) ≤ 1)
    (hchoose : ∀ j : ι → ℕ,
      2 * ∑ i, j i < Fintype.card ι * (p ^ t * p - 1) →
      v (∑ x, f x * ∏ i, (((x i).val.choose (j i) : ℕ) : L)) < 1)
    (b : ι → Fin (p ^ t)) (r : ι → ℕ)
    (hr : 2 * ∑ i, r i < Fintype.card ι * (p - 1)) :
    v (∑ u : ι → ZMod p,
      f (cosetPiEquiv (pow_pos (Fact.out : p.Prime).pos t) (b, u)) *
      ∏ i, (((u i).val : ℕ) : L) ^ r i) < 1 := by
  classical
  apply val_pow_moment_of_choose_moments v
    (g := fun u => f (cosetPiEquiv (pow_pos (Fact.out : p.Prime).pos t) (b, u)))
    (z := ZMod.val) r
  intro j hj
  have hsum : (∑ i, j i) ≤ ∑ i, r i :=
    Finset.sum_le_sum (by intro i hi; exact hj i)
  have hj : 2 * ∑ i, j i < Fintype.card ι * (p - 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 hsum) hr
  apply val_of_choose_moments v
    (S := fun b => ∑ u : ι → ZMod p,
      f (cosetPiEquiv (pow_pos (Fact.out : p.Prime).pos t) (b, u)) *
      ∏ i, (((u i).val.choose (j i) : ℕ) : L))
    (b := b)
  intro c
  exact val_choose_matrix_moment v hvp hd f hf hchoose j hj c
theorem valuation_sum_coset_mul_prod_pow_lt_one {p s : ℕ} [Fact p.Prime] (hvp : v (p : L) < 1)
    (hs : 1 ≤ s) {ι : Type*} [Fintype ι] [DecidableEq ι] (hd : Fintype.card ι ≤ 2)
    (f : (ι → ZMod (p ^ s)) → L) (hf : ∀ x, v (f x) ≤ 1)
    (hchoose : ∀ j : ι → ℕ, 2 * ∑ i, j i < Fintype.card ι * (p ^ s - 1) →
      v (∑ x, f x * ∏ i, (((x i).val.choose (j i) : ℕ) : L)) < 1)
    (b : ι → ZMod (p ^ s)) (r : ι → ℕ) (hr : 2 * ∑ i, r i < Fintype.card ι * (p - 1)) :
    v (∑ u : ι → ZMod p, f (b + fun i => ((p ^ (s - 1) * (u i).val : ℕ) : ZMod (p ^ s))) *
      ∏ i, (((u i).val : ℕ) : L) ^ (r i)) < 1 := by
  cases s with
  | zero => omega
  | succ t =>
    change (ι → ZMod (p ^ t * p)) → L at f
    change ι → ZMod (p ^ t * p) at b
    simp only [pow_succ] at hchoose
    change v (∑ u : ι → ZMod p,
      f (b + fun i => ((p ^ t * (u i).val : ℕ) : ZMod (p ^ t * p))) *
        ∏ i, (((u i).val : ℕ) : L) ^ r i) < 1
    let q := p ^ t
    have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos t
    let e : ((ι → Fin q) × (ι → ZMod p)) ≃ (ι → ZMod (q * p)) := cosetPiEquiv hq
    let z := e.symm b
    have hz : e z = b := e.apply_symm_apply b
    let g : (ι → ZMod p) → L := fun w => f (e (z.1, w))
    have hg (w : ι → ZMod p) : v (g w) ≤ 1 := hf _
    have hmono (j : ι → ℕ) (hj : ∀ i, j i ≤ r i) :
        v (∑ w : ι → ZMod p, g w * ∏ i, (((w i).val : ℕ) : L) ^ j i) < 1 := by
      have hsum : (∑ i, j i) ≤ ∑ i, r i :=
        Finset.sum_le_sum (by intro i hi; exact hj i)
      have hjr : 2 * ∑ i, j i < Fintype.card ι * (p - 1) :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 hsum) hr
      exact val_reduced_pow_moment v hvp hd f hf hchoose z.1 j hjr
    have htranslated := val_translate_moment v hvp g hg z.2 r hmono
    have hcoord (u : ι → ZMod p) :
        b + (fun i => ((q * (u i).val : ℕ) : ZMod (q * p))) = e (z.1, z.2 + u) := by
      rw [← hz]
      funext i
      change (↑((z.1 i).val + q * (z.2 i).val) : ZMod (q * p)) +
        (↑(q * (u i).val) : ZMod (q * p)) =
        (↑((z.1 i).val + q * ((z.2 + u) i).val) : ZMod (q * p))
      simpa only [Pi.add_apply] using coord_add (z.1 i) (z.2 i) (u i)
    have heq : (∑ u : ι → ZMod p,
        f (b + fun i => ((q * (u i).val : ℕ) : ZMod (q * p))) *
          ∏ i, (((u i).val : ℕ) : L) ^ r i) =
        ∑ u : ι → ZMod p, g (z.2 + u) *
          ∏ i, (((u i).val : ℕ) : L) ^ r i := by
      apply Fintype.sum_congr
      intro u
      rw [hcoord]
    rw [heq]
    exact htranslated
end SIC
end

section
open scoped NNReal
open Polynomial
namespace SIC
variable {L : Type*} [Field L] (v : Valuation L ℝ≥0)
theorem valuation_eq_one_of_pow_eq_one {ζ : L} {n : ℕ} (hn : n ≠ 0) (hζ : ζ ^ n = 1) :
    v ζ = 1 := by
  have h : v ζ ^ n = 1 := by simpa only [← v.map_pow, hζ] using v.map_one
  exact (pow_eq_one_iff_of_nonneg (by positivity) hn).mp h
private theorem valuation_add_pow_sub_lt_one {p s : ℕ} [Fact p.Prime]
    (hp : v (p : L) < 1) {a b : L} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v ((a + b) ^ p ^ s - (a ^ p ^ s + b ^ p ^ s)) < 1 := by
  rw [add_pow_prime_pow_eq' (Fact.out : p.Prime) a b s, add_sub_cancel_left, v.map_mul]
  have hs : v (∑ k ∈ Finset.Ioo 0 (p ^ s),
      a ^ k * b ^ (p ^ s - k) * (((p ^ s).choose k / p : ℕ) : L)) ≤ 1 := by
    apply v.map_sum_le
    intro k _
    simp only [v.map_mul, v.map_pow]
    exact mul_le_one'
      (mul_le_one' (pow_le_one₀ zero_le ha) (pow_le_one₀ zero_le hb))
      (valuation_natCast_le_one v _)
  calc
    v (p : L) * v (∑ k ∈ Finset.Ioo 0 (p ^ s),
        a ^ k * b ^ (p ^ s - k) * (((p ^ s).choose k / p : ℕ) : L)) ≤
        v (p : L) * 1 := mul_le_mul_of_nonneg_left hs zero_le
    _ = v (p : L) := mul_one _
    _ < 1 := hp
theorem valuation_one_sub_lt_one {p s : ℕ} [Fact p.Prime] (hp : v (p : L) < 1) {ζ : L}
    (hζ : ζ ^ p ^ s = 1) : v (1 - ζ) < 1 := by
  have hn : p ^ s ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hunit := valuation_eq_one_of_pow_eq_one v hn hζ
  have h := valuation_add_pow_sub_lt_one v (s := s) hp
    (v.map_sub_le (le_of_eq v.map_one) hunit.le) hunit.le
  have heq : ((1 - ζ) + ζ) ^ p ^ s - ((1 - ζ) ^ p ^ s + ζ ^ p ^ s) =
      -((1 - ζ) ^ p ^ s) := by rw [sub_add_cancel, hζ]; ring
  rw [heq, v.map_neg, v.map_pow] at h
  exact (pow_lt_one_iff_of_nonneg zero_le hn).mp h
theorem valuation_sub_one_lt_one_of_pow {p : ℕ} [Fact p.Prime] (hp : v (p : L) < 1) {x : L}
    (hx : v x ≤ 1) (hxp : v (x ^ p - 1) < 1) : v (x - 1) < 1 := by
  have hc := valuation_add_pow_sub_lt_one v (s := 1) hp
    (v.map_sub_le hx (le_of_eq v.map_one)) (le_of_eq v.map_one)
  have heq : ((x - 1) + 1) ^ p ^ 1 - ((x - 1) ^ p ^ 1 + 1 ^ p ^ 1) =
      (x ^ p - 1) - (x - 1) ^ p := by simp only [sub_add_cancel, pow_one]; ring
  rw [heq] at hc
  have hpow : v ((x - 1) ^ p) < 1 := by
    have heq' : (x - 1) ^ p = (x ^ p - 1) - ((x ^ p - 1) - (x - 1) ^ p) := by ring
    rw [heq']
    exact v.map_sub_lt hxp hc
  rw [v.map_pow] at hpow
  exact (pow_lt_one_iff_of_nonneg zero_le (Fact.out : p.Prime).ne_zero).mp hpow
def finiteQPochhammer (q : L) (j : ℕ) : L :=
  ∏ r ∈ Finset.range j, (1 - q ^ (r + 1))
theorem finiteQPochhammer_ne_zero {ζ : L} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) {j : ℕ} (hj : j < n) :
    finiteQPochhammer ζ j ≠ 0 := by
  unfold finiteQPochhammer
  apply Finset.prod_ne_zero_iff.mpr
  intro r hr
  have hrj := Finset.mem_range.mp hr
  have hrn : r + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hrj) hj
  exact sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero r) hrn).symm
private theorem valuation_one_sub_pow_reflect {ζ : L} {n r : ℕ} (hζ : IsPrimitiveRoot ζ n)
    (hrn : r < n) : v (1 - ζ ^ (n - r)) = v (1 - ζ ^ r) := by
  have hunit : v (ζ ^ r) = 1 := by
    rw [v.map_pow, valuation_eq_one_of_pow_eq_one v (ne_of_gt (lt_of_le_of_lt
      (Nat.zero_le r) hrn)) hζ.pow_eq_one, one_pow]
  have hpow : ζ ^ (n - r) * ζ ^ r = 1 := by
    rw [← pow_add, Nat.sub_add_cancel (le_of_lt hrn), hζ.pow_eq_one]
  have heq : (1 - ζ ^ (n - r)) * ζ ^ r = ζ ^ r - 1 := by
    rw [sub_mul, one_mul, hpow]
  calc
    v (1 - ζ ^ (n - r)) = v (1 - ζ ^ (n - r)) * v (ζ ^ r) := by rw [hunit, mul_one]
    _ = v ((1 - ζ ^ (n - r)) * ζ ^ r) := (v.map_mul _ _).symm
    _ = v (ζ ^ r - 1) := congrArg v heq
    _ = v (1 - ζ ^ r) := v.map_sub_swap _ _
theorem valuation_finiteQPochhammer_mul {ζ : L} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) {j : ℕ}
    (hj : j < n) : v (finiteQPochhammer ζ j) * v (finiteQPochhammer ζ (n - 1 - j)) = v (n : L) := by
  let m := n - 1 - j
  let f : ℕ → ℝ≥0 := fun r => v (1 - ζ ^ (r + 1))
  have hn : n ≠ 0 := ne_of_gt (lt_of_le_of_lt (Nat.zero_le j) hj)
  have hnm : n - 1 = j + m := by dsimp [m]; omega
  have hv (t : ℕ) : v (finiteQPochhammer ζ t) = ∏ r ∈ Finset.range t, f r := by
    simp only [finiteQPochhammer, f, map_prod]
  have htotal : (∏ r ∈ Finset.range (n - 1), f r) = v (n : L) := by
    have hpred : n - 1 + 1 = n := by omega
    have hroot : IsPrimitiveRoot ζ (n - 1 + 1) := hpred ▸ hζ
    have h := hroot.prod_one_sub_pow_eq_order
    have h' := congrArg v h
    have hc : ((n - 1 : ℕ) : L) + 1 = (n : L) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        congrArg (fun t : ℕ => (t : L)) hpred
    simpa only [f, map_prod, hc] using h'
  have htail : (∏ r ∈ Finset.range m, f (j + r)) = ∏ r ∈ Finset.range m, f r := by
    calc
      _ = ∏ r ∈ Finset.range m, f (m - 1 - r) := by
        apply Finset.prod_congr rfl
        intro r hr
        have hrm := Finset.mem_range.mp hr
        have hra : j + r + 1 < n := by omega
        have heq : n - (j + r + 1) = m - 1 - r + 1 := by omega
        simpa only [f, heq] using
          (valuation_one_sub_pow_reflect v hζ hra).symm
      _ = _ := Finset.prod_range_reflect f m
  rw [hv, hv]
  calc
    (∏ r ∈ Finset.range j, f r) * (∏ r ∈ Finset.range m, f r) =
        (∏ r ∈ Finset.range j, f r) * (∏ r ∈ Finset.range m, f (j + r)) := by rw [htail]
    _ = ∏ r ∈ Finset.range (j + m), f r := (Finset.prod_range_add f j m).symm
    _ = v (n : L) := by rw [← hnm, htotal]
theorem valuation_finiteQPochhammer_succ_lt {p s : ℕ} [Fact p.Prime] (hp : v (p : L) < 1) {ζ : L}
    (hζ : IsPrimitiveRoot ζ (p ^ s)) {j : ℕ} (hj : j + 1 < p ^ s) :
    v (finiteQPochhammer ζ (j + 1)) < v (finiteQPochhammer ζ j) := by
  have hroot : (ζ ^ (j + 1)) ^ p ^ s = 1 := by
    rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  have hfactor := valuation_one_sub_lt_one v hp hroot
  have hprod : 0 < v (finiteQPochhammer ζ j) :=
    (v.pos_iff).mpr (finiteQPochhammer_ne_zero (L := L) hζ (lt_trans (Nat.lt_succ_self j) hj))
  calc
    v (finiteQPochhammer ζ (j + 1)) =
        v (finiteQPochhammer ζ j) * v (1 - ζ ^ (j + 1)) := by
      simp only [finiteQPochhammer, Finset.prod_range_succ, v.map_mul]
    _ < v (finiteQPochhammer ζ j) * 1 := mul_lt_mul_of_pos_left hfactor hprod
    _ = v (finiteQPochhammer ζ j) := mul_one _
private theorem valuation_natCast_eq_pow {p : ℕ} [Fact p.Prime] (hp : v (p : L) < 1) {n : ℕ}
    (hn : n ≠ 0) : ∃ t : ℕ, v (n : L) = v (p : L) ^ t := by
  obtain ⟨t, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p
    (Fact.out : p.Prime).ne_one
  refine ⟨t, ?_⟩
  simp only [Nat.cast_mul, Nat.cast_pow, v.map_mul, v.map_pow,
    valuation_natCast_eq_one v hp hu, mul_one]
private theorem valuation_intCast_eq_pow {p : ℕ} [Fact p.Prime] (hp : v (p : L) < 1) {c : ℤ}
    (hc : c ≠ 0) : ∃ t : ℕ, v (c : L) = v (p : L) ^ t := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg c
  · simpa only [Int.cast_natCast] using valuation_natCast_eq_pow v hp (by exact_mod_cast hc)
  · obtain ⟨t, ht⟩ := valuation_natCast_eq_pow v hp (by simpa using hc)
    exact ⟨t, by simpa only [Int.cast_neg, Int.cast_natCast, v.map_neg] using ht⟩
private theorem valuation_sub_pow_eq_of_coprime {ζ : L} {n a : ℕ} (hζ : IsPrimitiveRoot ζ n)
    (hn : 1 < n) (ha : a.Coprime n) : v (ζ ^ a - 1) = v (ζ - 1) := by
  have hζv : v ζ = 1 := valuation_eq_one_of_pow_eq_one v (by omega) hζ.pow_eq_one
  have hpowv : v (ζ ^ a) = 1 := by rw [v.map_pow, hζv, one_pow]
  have hsum_le (x : L) (hx : v x = 1) (m : ℕ) :
      v (∑ j ∈ Finset.range m, x ^ j) ≤ 1 := by
    apply v.map_sum_le
    intro j hj
    rw [v.map_pow, hx, one_pow]
  have hfwd : v (ζ ^ a - 1) ≤ v (ζ - 1) := by
    rw [← mul_geom_sum ζ a, v.map_mul]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hsum_le ζ hζv a) (by positivity)
  obtain ⟨b, -, hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime ha hn
  have hpow : (ζ ^ a) ^ b = ζ := by
    rw [← pow_mul, ← pow_mod_orderOf, ← hζ.eq_orderOf, hb, pow_one]
  have hrev : v (ζ - 1) ≤ v (ζ ^ a - 1) := by
    calc
      v (ζ - 1) = v ((ζ ^ a) ^ b - 1) := by rw [hpow]
      _ = v (ζ ^ a - 1) * v (∑ j ∈ Finset.range b, (ζ ^ a) ^ j) := by
        rw [← mul_geom_sum, v.map_mul]
      _ ≤ v (ζ ^ a - 1) * 1 :=
        mul_le_mul_of_nonneg_left (hsum_le (ζ ^ a) hpowv b) (by positivity)
      _ = v (ζ ^ a - 1) := mul_one _
  exact le_antisymm hfwd hrev
private theorem valuation_sub_one_pow_totient {p e : ℕ} [Fact p.Prime] {ζ : L}
    (hζ : IsPrimitiveRoot ζ (p ^ (e + 1))) :
    v (ζ - 1) ^ (p ^ (e + 1)).totient = v (p : L) := by
  have hn : 1 < p ^ (e + 1) := by
    exact one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
  have hcycl := Polynomial.eval_one_cyclotomic_prime_pow (R := L) (p := p) e
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ] at hcycl
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at hcycl
  have hvprod := congrArg v hcycl
  simp only [map_prod] at hvprod
  calc
    v (ζ - 1) ^ (p ^ (e + 1)).totient =
        ∏ μ ∈ primitiveRoots (p ^ (e + 1)) L, v (ζ - 1) := by
      rw [Finset.prod_const, hζ.card_primitiveRoots]
    _ = ∏ μ ∈ primitiveRoots (p ^ (e + 1)) L, v (1 - μ) := by
      apply Finset.prod_congr rfl
      intro μ hμ
      have hμroot : IsPrimitiveRoot μ (p ^ (e + 1)) :=
        (mem_primitiveRoots (by omega)).mp hμ
      obtain ⟨a, _, ha⟩ := hζ.eq_pow_of_pow_eq_one hμroot.pow_eq_one
      have hacoprime : a.Coprime (p ^ (e + 1)) :=
        (hζ.pow_iff_coprime (by omega) a).mp (ha ▸ hμroot)
      calc
        v (ζ - 1) = v (ζ ^ a - 1) := (valuation_sub_pow_eq_of_coprime v hζ hn hacoprime).symm
        _ = v (1 - ζ ^ a) := v.map_sub_swap _ _
        _ = v (1 - μ) := by rw [ha]
    _ = v (p : L) := hvprod
private theorem valuation_poly_terms_distinct {p φ : ℕ} [Fact p.Prime]
    (hp : v (p : L) < 1) {π : L} (hπpos : 0 < v π) (hπlt : v π < 1)
    (hπpow : v π ^ φ = v (p : L)) (f : ℤ[X]) (hf : f.natDegree < φ)
    {i j : ℕ} (hi : i ∈ f.support) (hj : j ∈ f.support) (hij : i ≠ j) :
    v ((f.coeff i : L) * π ^ i) ≠ v ((f.coeff j : L) * π ^ j) := by
  have hip : i < φ := lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp i hi) hf
  have hjp : j < φ := lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp j hj) hf
  obtain ⟨a, ha⟩ := valuation_intCast_eq_pow v hp (Polynomial.mem_support_iff.mp hi)
  obtain ⟨b, hb⟩ := valuation_intCast_eq_pow v hp (Polynomial.mem_support_iff.mp hj)
  have hv_i : v ((f.coeff i : L) * π ^ i) = v π ^ (φ * a + i) := by
    rw [v.map_mul, v.map_pow, ha, pow_add, pow_mul, hπpow]
  have hv_j : v ((f.coeff j : L) * π ^ j) = v π ^ (φ * b + j) := by
    rw [v.map_mul, v.map_pow, hb, pow_add, pow_mul, hπpow]
  intro heq
  have heqexp : φ * a + i = φ * b + j :=
    pow_right_injective₀ hπpos (ne_of_lt hπlt)
      (hv_i.symm.trans (heq.trans hv_j))
  have hmod := congrArg (· % φ) heqexp
  have : i = j := by
    simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hip,
      Nat.mod_eq_of_lt hjp] using hmod
  exact hij this
private theorem valuation_eval₂_eq {p φ : ℕ} [Fact p.Prime]
    (hp : v (p : L) < 1) {π π' : L} (hπpos : 0 < v π)
    (hπlt : v π < 1) (hπ' : v π' = v π)
    (hπpow : v π ^ φ = v (p : L)) (f : ℤ[X]) (hf : f.natDegree < φ) :
    v (f.eval₂ (Int.castRingHom L) π) = v (f.eval₂ (Int.castRingHom L) π') := by
  classical
  by_cases hf0 : f = 0
  · simp [hf0]
  have hterm (i : ℕ) :
      v ((f.coeff i : L) * π ^ i) = v ((f.coeff i : L) * π' ^ i) := by
    simp only [v.map_mul, v.map_pow, hπ']
  obtain ⟨i, hi, hmax⟩ := f.support.exists_max_image
    (fun j => v ((f.coeff j : L) * π ^ j))
    ⟨f.natDegree, f.natDegree_mem_support_of_ne_zero hf0⟩
  have hlt (j : ℕ) (hj : j ∈ f.support \ {i}) :
      v ((f.coeff j : L) * π ^ j) < v ((f.coeff i : L) * π ^ i) := by
    have hj' := Finset.mem_sdiff.mp hj
    exact lt_of_le_of_ne (hmax j hj'.1)
      (valuation_poly_terms_distinct v hp hπpos hπlt hπpow f hf
        hj'.1 hi (by simpa using hj'.2))
  have hlt' (j : ℕ) (hj : j ∈ f.support \ {i}) :
      v ((f.coeff j : L) * π' ^ j) < v ((f.coeff i : L) * π' ^ i) := by
    simpa only [← hterm] using hlt j hj
  calc
    v (f.eval₂ (Int.castRingHom L) π) =
        v ((f.coeff i : L) * π ^ i) := by
      simpa [Polynomial.eval₂_eq_sum, Polynomial.sum_def] using
        v.map_sum_eq_of_lt hi hlt
    _ = v ((f.coeff i : L) * π' ^ i) := hterm i
    _ = v (f.eval₂ (Int.castRingHom L) π') := by
      symm
      simpa [Polynomial.eval₂_eq_sum, Polynomial.sum_def] using
        v.map_sum_eq_of_lt hi hlt'
private theorem valuation_shifted_cyclotomic_root {p e : ℕ} [Fact p.Prime]
    {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ (e + 1))) :
    ((cyclotomic (p ^ (e + 1)) ℤ).comp (X + C 1)).eval₂
      (Int.castRingHom L) (ζ - 1) = 0 := by
  have hcycl : (cyclotomic (p ^ (e + 1)) ℤ).eval₂ (Int.castRingHom L) ζ = 0 := by
    rw [← eval_map, map_cyclotomic_int]
    exact hζ.isRoot_cyclotomic (pow_pos (Fact.out : p.Prime).pos _)
  rw [eval₂_comp]
  have hxadd : (X + C 1 : ℤ[X]).eval₂ (Int.castRingHom L) (ζ - 1) = ζ := by
    simp [eval₂_add, eval₂_one]
  rw [hxadd]
  exact hcycl
private theorem valuation_cyclotomic_remainder {p e : ℕ} [Fact p.Prime]
    {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ (e + 1))) (P : ℤ[X]) :
    ∃ Q : ℤ[X], Q.natDegree < (p ^ (e + 1)).totient ∧
      Q.eval₂ (Int.castRingHom L) (ζ - 1) = P.eval₂ (Int.castRingHom L) ζ ∧
      Q.eval₂ (Int.castRingHom L) (ζ⁻¹ - 1) = P.eval₂ (Int.castRingHom L) ζ⁻¹ := by
  let n := p ^ (e + 1)
  let D : ℤ[X] := (cyclotomic n ℤ).comp (X + C 1)
  let Q : ℤ[X] := (P.comp (X + C 1)) %ₘ D
  have hDmonic : D.Monic :=
    (cyclotomic.monic n ℤ).comp (monic_X_add_C 1) (by simp)
  have hDdegree : D.natDegree = n.totient := by
    simp only [D, natDegree_comp, natDegree_X_add_C, mul_one,
      natDegree_cyclotomic]
  have hDne : D ≠ 1 := by
    intro h
    have hφ : 0 < n.totient :=
      Nat.totient_pos.mpr (pow_pos (Fact.out : p.Prime).pos _)
    rw [h, natDegree_one] at hDdegree
    omega
  have hQdegree : Q.natDegree < n.totient := by
    simpa only [Q, hDdegree] using
      (natDegree_modByMonic_lt (P.comp (X + C 1)) hDmonic hDne)
  refine ⟨Q, hQdegree, ?_, ?_⟩
  · calc
      _ = (P.comp (X + C 1)).eval₂ (Int.castRingHom L) (ζ - 1) :=
        eval₂_modByMonic_eq_self_of_root (valuation_shifted_cyclotomic_root hζ)
      _ = P.eval₂ (Int.castRingHom L) ζ := by
        rw [eval₂_comp]
        simp [eval₂_add]
  · calc
      _ = (P.comp (X + C 1)).eval₂ (Int.castRingHom L) (ζ⁻¹ - 1) :=
        eval₂_modByMonic_eq_self_of_root (valuation_shifted_cyclotomic_root hζ.inv)
      _ = P.eval₂ (Int.castRingHom L) ζ⁻¹ := by
        rw [eval₂_comp]
        simp [eval₂_add]
private theorem valuation_int_poly_eval_inv_eq {p e : ℕ} [Fact p.Prime]
    (hp : v (p : L) < 1) {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ (e + 1)))
    (P : ℤ[X]) :
    v (P.eval₂ (Int.castRingHom L) ζ⁻¹) = v (P.eval₂ (Int.castRingHom L) ζ) := by
  obtain ⟨Q, hQdegree, hQζ, hQζinv⟩ := valuation_cyclotomic_remainder hζ P
  have hn : 1 < p ^ (e + 1) :=
    one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
  have hζval : v ζ = 1 := valuation_eq_one_of_pow_eq_one v (by omega) hζ.pow_eq_one
  have hζne : ζ ≠ 0 := by
    intro h
    simp [h] at hζval
  have hπval : v (ζ⁻¹ - 1) = v (ζ - 1) := by
    have heq : ζ⁻¹ - 1 = -ζ⁻¹ * (ζ - 1) := by
      field_simp
      ring
    rw [heq, v.map_mul, v.map_neg, v.map_inv, hζval, inv_one, one_mul]
  have hπpos : 0 < v (ζ - 1) :=
    (v.pos_iff).mpr (sub_ne_zero.mpr (hζ.ne_one hn))
  have hπlt : v (ζ - 1) < 1 := by
    rw [v.map_sub_swap]
    exact valuation_one_sub_lt_one v hp hζ.pow_eq_one
  have hπpow : v (ζ - 1) ^ (p ^ (e + 1)).totient = v (p : L) :=
    valuation_sub_one_pow_totient v hζ
  rw [← hQζinv, ← hQζ]
  exact (valuation_eval₂_eq v hp hπpos hπlt hπval hπpow Q hQdegree).symm
private theorem valuation_sum_inv_eq_primitive {p e : ℕ} [Fact p.Prime]
    (hp : v (p : L) < 1) {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ (e + 1)))
    {ι : Type*} (s : Finset ι) (z : ι → L)
    (hz : ∀ i ∈ s, z i ^ p ^ (e + 1) = 1) :
    v (∑ i ∈ s, (z i)⁻¹) = v (∑ i ∈ s, z i) := by
  classical
  let a (i : ι) : ℕ := if hi : i ∈ s then
    (hζ.eq_pow_of_pow_eq_one (hz i hi)).choose else 0
  have ha (i : ι) (hi : i ∈ s) : ζ ^ a i = z i := by
    simp only [a, dite_eq_left hi]
    exact (hζ.eq_pow_of_pow_eq_one (hz i hi)).choose_spec.2
  let P : ℤ[X] := ∑ i ∈ s, X ^ a i
  have hPζ : P.eval₂ (Int.castRingHom L) ζ = ∑ i ∈ s, z i := by
    simp only [P, eval₂_finsetSum, eval₂_pow, eval₂_X]
    exact Finset.sum_congr rfl ha
  have hPζinv : P.eval₂ (Int.castRingHom L) ζ⁻¹ = ∑ i ∈ s, (z i)⁻¹ := by
    simp only [P, eval₂_finsetSum, eval₂_pow, eval₂_X]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inv_pow, ha i hi]
  rw [← hPζinv, ← hPζ]
  exact valuation_int_poly_eval_inv_eq v hp hζ P
private theorem rootsOfUnity_pow_card {n : ℕ} [NeZero n] {z : L} (hz : z ^ n = 1) :
    z ^ Nat.card (rootsOfUnity n L) = 1 := by
  let G := rootsOfUnity n L
  let u : G := rootsOfUnity.mkOfPowEq z hz
  have hu : u ^ Nat.card G = 1 := by
    simpa only [@Nat.card_eq_fintype_card G (Fintype.ofFinite G)] using
      (@pow_card_eq_one G _ (Fintype.ofFinite G) u)
  have hcoe : ((u : Lˣ) : L) = z := rootsOfUnity.coe_mkOfPowEq hz
  have hc : ((u : Lˣ) : L) ^ Nat.card G = 1 := by
    calc
      _ = (((u ^ Nat.card G : G) : Lˣ) : L) := (rootsOfUnity.coe_pow u _).symm
      _ = (((1 : G) : Lˣ) : L) := by rw [hu]
      _ = 1 := rfl
  rw [hcoe] at hc
  exact hc
private theorem exists_primitive_root_power {p k : ℕ} [Fact p.Prime] :
    ∃ e ≤ k, ∃ ζ : L, IsPrimitiveRoot ζ (p ^ e) ∧
      (∀ {z : L}, z ^ p ^ k = 1 → z ^ p ^ e = 1) := by
  let G := rootsOfUnity (p ^ k) L
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  let ζ : L := ((g : Lˣ) : L)
  have hζpow : ζ ^ p ^ k = 1 := by
    change (((g : Lˣ) : L) ^ p ^ k) = 1
    exact (mem_rootsOfUnity' (p ^ k) (g : Lˣ)).mp g.property
  have horder : orderOf ζ = Nat.card G := by
    calc
      orderOf ζ = orderOf (g : Lˣ) := orderOf_units
      _ = orderOf g := Subgroup.orderOf_coe g
      _ = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
  have hdiv : Nat.card G ∣ p ^ k := by
    rw [← horder]
    exact orderOf_dvd_of_pow_eq_one hζpow
  obtain ⟨e, he, hcard⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdiv
  refine ⟨e, he, ζ, ?_, ?_⟩
  · rw [← hcard, ← horder]
    exact IsPrimitiveRoot.orderOf ζ
  · intro z hz
    rw [← hcard]
    exact rootsOfUnity_pow_card hz
theorem valuation_sum_inv_eq {p : ℕ} [Fact p.Prime] (hp : v (p : L) < 1) {ι : Type*}
    (s : Finset ι) (z : ι → L) {k : ℕ} (hz : ∀ i ∈ s, z i ^ p ^ k = 1) :
    v (∑ i ∈ s, (z i)⁻¹) = v (∑ i ∈ s, z i) := by
  classical
  obtain ⟨e, -, ζ, hζ, hzall⟩ := exists_primitive_root_power (L := L) (p := p) (k := k)
  cases e with
  | zero =>
      have hzi (i : ι) (hi : i ∈ s) : z i = 1 := by
        simpa using hzall (hz i hi)
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      simp [hzi i hi]
  | succ e =>
      have hζ' : IsPrimitiveRoot ζ (p ^ (e + 1)) := by
        simpa only [Nat.succ_eq_add_one] using hζ
      have hz' (i : ι) (hi : i ∈ s) : z i ^ p ^ (e + 1) = 1 := by
        simpa only [Nat.succ_eq_add_one] using hzall (hz i hi)
      exact valuation_sum_inv_eq_primitive v hp hζ' s z hz'
end SIC
end
