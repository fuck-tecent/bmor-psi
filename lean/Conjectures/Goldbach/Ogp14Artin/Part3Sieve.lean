import Mathlib
import Conjectures.Goldbach.Ogp14Artin.Part1Base

-- Adapted from the local OGP14 sieve reductions 9249, 3951 and 2216.
section
-- Sieve
open Finset FiniteLevel
open scoped Classical
noncomputable section
namespace Cutoff

abbrev F := Finset ℕ

def modN (A : F) : ℕ := ∏ i ∈ A, i

def primes (A : F) : Prop := ∀ p ∈ A, p.Prime

lemma card_bound {S : F} (hs : primes S) {Z : ℝ} (hZ : 1 ≤ Z) :
    ((S.powerset.filter fun A => (modN A : ℝ) ≤ Z).card : ℝ) ≤ Z := by
  have h : (S.powerset.filter fun A => (modN A : ℝ) ≤ Z).card ≤ (Icc 1 ⌊Z⌋₊).card := by
    apply card_le_card_of_injOn modN
    · intro a ha
      obtain ⟨ha,hle⟩ := mem_filter.mp ha
      exact mem_Icc.mpr ⟨prod_pos (fun p hp => (hs p (mem_powerset.mp ha hp)).pos),Nat.le_floor hle⟩
    · intro a ha b hb h
      have ea : (modN a).primeFactors = a :=
        Nat.primeFactors_prod (fun p hp => hs p (mem_powerset.mp (mem_filter.mp ha).1 hp))
      have eb : (modN b).primeFactors = b :=
        Nat.primeFactors_prod (fun p hp => hs p (mem_powerset.mp (mem_filter.mp hb).1 hp))
      exact ea.symm.trans ((congrArg Nat.primeFactors h).trans eb)
  simp [Nat.card_Icc] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by linarith))

open Filter Topology
variable {r : ℕ} {W : WeierstrassCurve ℤ} (P : Fin r → (Curve W).Point)

def ok (l p : ℕ) : Prop :=
  ∃ h : p.Prime, letI : Fact p.Prime := ⟨h⟩; onto (fun i => canonical p (P i)) l

def event (A S : F) (p : ℕ) :=
  pass P 0 p ∧ (∀ l ∈ A, ¬ok P l p) ∧ ∀ l ∈ S, ok P l p

lemma clear (n : ℕ) : event P ∅ (primesTo n) = pass P n := by
  funext p
  apply propext
  by_cases h : p.Prime
  · let : Fact p.Prime := ⟨h⟩
    have he (l) : ok P l p ↔ onto (fun i => canonical p (P i)) l :=
      ⟨fun ⟨_,s⟩ => s,fun s => ⟨h,s⟩⟩
    simp only [event,pass_iff,notMem_empty,IsEmpty.forall_iff,implies_true,true_and,
      primesTo,mem_filter,mem_Icc,he]
    constructor
    · rintro ⟨⟨a,b,_⟩,c⟩
      exact ⟨a,b,fun l hl hle => c l ⟨⟨hl.two_le,hle⟩,hl⟩⟩
    · rintro ⟨a,b,c⟩
      exact ⟨⟨a,b,fun l hl hle => c l hl (by omega)⟩,fun l e => c l e.2 e.1.2⟩
  · exact ⟨fun e => (h e.1.choose).elim,fun e => (h e.choose).elim⟩

def mass (A S : F) (n : ℕ) := (((primesTo n).filter (event P A S)).card : ℝ)

lemma split (A S : F) (p n : ℕ) : mass P A (insert p S) n =
    mass P A S n - mass P (insert p A) S n := by
  let t := (primesTo n).filter (event P A S)
  have h1 : t.filter (ok P p) = (primesTo n).filter (event P A (insert p S)) := by
    ext q
    simp only [t,mem_filter,event,forall_mem_insert]
    tauto
  have h2 : t.filter (fun q => ¬ok P p q) = (primesTo n).filter (event P (insert p A) S) := by
    ext q
    simp only [t,mem_filter,event,forall_mem_insert]
    tauto
  have e := card_filter_add_card_filter_not (s := t) (ok P p)
  rw [h1,h2] at e
  exact eq_sub_iff_add_eq.mpr (by unfold mass; exact_mod_cast e)

def dens (A S : F) := limUnder atTop (ratio (event P A S))

lemma divsplit (A S : F) (p n : ℕ) : ratio (event P A (insert p S)) n =
    ratio (event P A S) n - ratio (event P (insert p A) S) n := by
  change mass P A (insert p S) n / _ = mass P A S n / _ - mass P (insert p A) S n / _
  rw [split,sub_div]

def HasLimits := ∀ A : F, primes A → Tendsto (ratio (event P A ∅)) atTop (𝓝 (dens P A ∅))

lemma mixed (h : HasLimits P) (A S : F) (pa : primes A) (ps : primes S) :
    Tendsto (ratio (event P A S)) atTop (𝓝 (dens P A S)) := by
  induction S using Finset.induction_on generalizing A with
  | empty => exact h A pa
  | @insert p S hp ih =>
    have ps' : primes S := fun i hi => ps i (mem_insert_of_mem hi)
    have pa' : primes (insert p A) := by
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ps _ (mem_insert_self ..)
      · exact pa i hi
    have k := ((ih A pa ps').sub (ih (insert p A) pa' ps')).congr'
      (Eventually.of_forall (fun n => (divsplit P A S p n).symm))
    unfold dens; rw [k.limUnder_eq]; exact k

lemma dens_split (h : HasLimits P) (A S : F) (p : ℕ) (pa : primes A)
    (ps : primes S) (hp : p.Prime) :
    dens P A (insert p S) = dens P A S - dens P (insert p A) S := by
  have pa' : primes (insert p A) := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact hp
    · exact pa i hi
  exact Tendsto.limUnder_eq (((mixed P h A S pa ps).sub (mixed P h _ S pa' ps)).congr'
    (Eventually.of_forall fun n => (divsplit P A S p n).symm))

lemma smaller (A S : F) (n : ℕ) : mass P A S n ≤ mass P A ∅ n := by
  exact Nat.cast_le.mpr (card_le_card (monotone_filter_right _
    (fun _ _ h => ⟨h.1,h.2.1,by simp⟩)))

lemma smaller_dens (h : HasLimits P) (A S : F) (pa : primes A) (ps : primes S) :
    0 ≤ dens P A S ∧ dens P A S ≤ dens P A ∅ := by
  have ha := mixed P h A S pa ps
  constructor
  · exact ge_of_tendsto' ha (fun n => by unfold ratio; positivity)
  · apply le_of_tendsto_of_tendsto' ha (h A pa)
    intro n
    exact div_le_div_of_nonneg_right (smaller P A S n) (by positivity)
end Cutoff
end
end

section
-- Joint
open Filter Topology FiniteLevel
open scoped Classical
noncomputable section
namespace Cutoff
variable {r : ℕ} {W : WeierstrassCurve ℤ} (P : Fin r → (Curve W).Point)

def joint (A : F) (m : ℕ) (i : Input (Slots r m)) : Prop :=
  (red W (primeOf i)).Δ ≠ 0 ∧ (∀ j, valid (primeOf i) (P j)) ∧
    ∀ s : FiniteLevel.Small m, ell s ∉ A ∨ ∃ a, witness P s a i

lemma joint_test (A : F) (m : ℕ) : Test (coord (Slots r m)) (joint P A m) :=
  .and (.neg testDelta) (.and (.all fun j => testValid (P j))
    (.all fun s => .or (.const _) (.ex fun a => testWitness P s a)))

set_option maxHeartbeats 1000000 in
lemma joint_density (A : F) (pa : primes A) (div : DivisionFiber P) :
    HasDensity (event P A ∅) := by
  let m := A.sup id
  obtain ⟨f,hf,h⟩ := box_of_fibers P div m
  have : Finite (geom (box (Slots r m) f)) := box_finite f hf
  refine prime_congr ?_ (restricted_density (joint_test P A m) (box (Slots r m) f))
  intro p
  let : Fact p.val.Prime := ⟨p.property⟩
  let : Finite (Pt W p.val) := ptFinite W p.val
  have eq (l : ℕ) : ok P l p.val ↔ onto (fun i => canonical p.val (P i)) l :=
    ⟨fun ⟨_,s⟩ => s,fun s => ⟨p.property,s⟩⟩
  unfold event
  rw [pass_iff]
  constructor
  · rintro ⟨_,x,_,hd,hv,hw⟩
    refine ⟨⟨hd,hv,fun l hl hle => False.elim (by have := hl.two_le; omega)⟩,?_,by simp⟩
    intro l hl
    have le : l ≤ m := Finset.le_sup (f := id) hl
    let : NeZero l := ⟨(pa l hl).ne_zero⟩
    let s : FiniteLevel.Small m := ⟨⟨l,Nat.lt_succ_of_le le⟩,pa l hl⟩
    obtain ⟨a,hi,he⟩ := (hw s).resolve_left (fun hn => hn hl)
    rw [eq]
    exact (fails_iff (l := ell s) _).mpr ⟨_,hi,he⟩
  rintro ⟨⟨hd,hv,_⟩,hn,_⟩
  obtain ⟨h0,h1,hp⟩ := h p
  have aux (s : FiniteLevel.Small m) : ∃ x : Slots r m → ZMod p.val,
      (∀ i, Polynomial.aeval (x i) f = 0) ∧ (ell s ∉ A ∨ ∃ a, witness P s a ⟨p,x⟩) := by
    by_cases e : ell s ∈ A
    · have no := mt (eq (ell s)).mpr (hn _ e)
      obtain ⟨t,ht,he⟩ := (fails_iff (l := ell s) _).mp no
      obtain ⟨x,hx,ex⟩ := read_box s p (fun j => (t j).2) f h0 h1
        (fun j => hp s (t j).1 (t j).2 (he j))
      refine ⟨x,hx,Or.inr ⟨fun j => (t j).1,?_⟩⟩
      unfold witness
      simp only [ex, Prod.mk.eta]
      exact ⟨ht,he⟩
    exact ⟨0,fun _ => h0,Or.inl e⟩
  choose x hx hw using aux
  let y : Slots r m → ZMod p.val := fun i => x i.1.1 i
  refine ⟨p.property,y,(box_iff _ _).mpr (fun i => hx i.1.1 i),hd,hv,fun s => ?_⟩
  exact hw s

theorem all_limits (hr : 1 ≤ r)
    (hind : ∀ a : Fin r → ℤ, (∑ i, a i • P i) = 0 → ∀ i, a i = 0) : HasLimits P := by
  intro A pa
  obtain ⟨d,hd⟩ := joint_density P A pa (division_of_almost P (Generic.almostDivision P hr hind))
  unfold dens
  rw [hd.limUnder_eq]
  exact hd
end Cutoff
end
end

section
-- Divisibility
open FiniteLevel SieveIndex Finset
open scoped Classical
noncomputable section
namespace Cutoff
variable {r : ℕ}

lemma obstructed {G : Type} [AddCommGroup G] [Finite G]
    (Q : Fin r → G) {l : ℕ} (hl : l.Prime) :
    ¬ onto Q l ↔ l ∣ (comb Q).range.index := by
  let H := (comb Q).range
  let q := QuotientAddGroup.mk' H
  have eq : onto Q l ↔ Function.Surjective (fun x : G ⧸ H => l • x) := by
    constructor
    · intro hh y
      obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective H y
      obtain ⟨a,u,e⟩ := hh z
      have ha : q (∑ i, a i • Q i) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr ⟨a,rfl⟩
      refine ⟨q u,?_⟩
      change l • q u = q z
      rw [← e,map_add,ha,zero_add,map_nsmul]
    · intro hh z
      obtain ⟨v,he⟩ := hh (q z)
      obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective H v
      have hz : q (z - l • u) = 0 := by
        rw [map_sub,map_nsmul]
        exact sub_eq_zero.mpr he.symm
      obtain ⟨a,ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp hz
      exact ⟨a,u,eq_sub_iff_add_eq.mp ha⟩
  rw [eq,← Finite.injective_iff_surjective,AddSubgroup.index_eq_card]
  constructor
  · intro hno
    by_contra hn
    apply hno
    intro x y he
    change l • x = l • y at he
    have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (show l • (x-y) = 0 by rw [smul_sub,he,sub_self])
    rcases (Nat.dvd_prime hl).mp hd with a|a
    · have h := addOrderOf_nsmul_eq_zero (x-y)
      rwa [a,one_smul,sub_eq_zero] at h
    · exact (hn (a ▸ addOrderOf_dvd_natCard (x-y))).elim
  · intro hd inj
    let : Fact l.Prime := ⟨hl⟩
    obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' l hd
    have he : x = 0 := inj (show l • x = l • (0 : G ⧸ H) by
      rw [smul_zero,← hx,addOrderOf_nsmul_eq_zero])
    rw [he,addOrderOf_zero] at hx
    exact hl.ne_one hx.symm

theorem event_iff_index {W : WeierstrassCurve ℤ} (P : Fin r → (Curve W).Point)
    {A : F} (pa : primes A) (p : ℕ) [hp : Fact p.Prime] :
    event P A ∅ p ↔ pass P 0 p ∧ modN A ∣ (comb (fun i => canonical p (P i))).range.index := by
  let := ptFinite W p
  let Q := fun i => canonical p (P i)
  let n := (comb Q).range.index
  have hn : n ≠ 0 := by unfold n; rw [AddSubgroup.index_eq_card]; exact Nat.card_pos.ne'
  have eq (l : ℕ) : ok P l p ↔ onto Q l :=
    ⟨fun ⟨_,s⟩ => s,fun s => ⟨hp.out,s⟩⟩
  simp only [event,eq,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
  apply and_congr_right
  intro _
  constructor
  · intro h
    have sub : A ⊆ n.primeFactors := fun l hl =>
      Nat.mem_primeFactors.mpr ⟨pa l hl,(obstructed Q (pa l hl)).mp (h l hl),hn⟩
    exact (prod_dvd_prod_of_subset A _ id sub).trans (Nat.prod_primeFactors_dvd n)
  · intro hd l hl
    exact (obstructed Q (pa l hl)).mpr ((dvd_prod_of_mem id hl).trans hd)

end Cutoff
end
end
