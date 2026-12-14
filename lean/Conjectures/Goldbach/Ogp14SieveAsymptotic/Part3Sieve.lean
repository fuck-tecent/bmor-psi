import Mathlib
import Conjectures.Goldbach.Ogp14SieveAsymptotic.Part1Base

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

def cost (Z K : ℝ) (A : F) : ℝ := if (modN A : ℝ) ≤ Z then K else 0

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

/- Split in descending prime order. A branch stops as soon as its product
    exceeds the square root of the sieve level. -/
set_option maxHeartbeats 800000 in
lemma tree {Z K : ℝ} (hz : 1 ≤ Z) (hk : 0 ≤ K) (f : F → F → ℝ)
    (step : ∀ A S : F, ∀ p : ℕ, primes A → primes S → p.Prime → f A (insert p S) = f A S - f (insert p A) S)
    (leaf : ∀ A S : F, primes A → primes S → (modN A:ℝ) ≤ Z →
      (S = ∅ ∨ Real.sqrt Z < (modN A:ℝ)) → |f A S| ≤ K)
    (S : F) (hs : primes S) (hle : ∀ i ∈ S, (i:ℝ) ≤ Z) :
    |f ∅ S| ≤ Z*K := by
  have aux (s a : F) (pa : primes a) (ps : primes s) (dis : Disjoint a s)
      (ha : (modN a:ℝ) ≤ Z) (cap : ∀ i ∈ s, (i:ℝ) ≤ Z)
      (small : a = ∅ ∨ Real.sqrt Z < (modN a:ℝ) ∨ ∀ i ∈ s, (i:ℝ) ≤ Real.sqrt Z) :
      |f a s| ≤ ∑ b ∈ s.powerset, cost Z K (a ∪ b) := by
    induction s using Finset.strongInductionOn generalizing a with
    | _ s ih =>
      by_cases stop : s = ∅ ∨ Real.sqrt Z < (modN a:ℝ)
      · have low := single_le_sum (s := s.powerset) (f := fun b => cost Z K (a ∪ b))
          (fun b _ => by unfold cost; split <;> first | exact hk | exact le_rfl)
          (mem_powerset.mpr (empty_subset s))
        rw [union_empty,cost,ite_eq_left ha] at low
        exact (leaf a s pa ps ha stop).trans low
      push Not at stop
      let p := s.max' stop.1
      have hp : p ∈ s := max'_mem _ _
      have hpa : p ∉ a := fun e => disjoint_left.mp dis e hp
      let t := s.erase p
      have ht : t ⊂ s := erase_ssubset hp
      have pt : primes t := fun i hi => ps i (ht.1 hi)
      have ct : ∀ i ∈ t, (i:ℝ) ≤ Z := fun i hi => cap i (ht.1 hi)
      have r1 := ih t ht a pa pt (dis.mono_right ht.1) ha ct
        (small.imp_right fun u => u.imp_right fun e i hi => e i (ht.1 hi))
      have pa' : primes (insert p a) := by
        intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · exact ps _ hp
        · exact pa i hi
      have ds : Disjoint (insert p a) t := disjoint_insert_left.mpr
        ⟨notMem_erase _ _,dis.mono_right ht.1⟩
      have hnew : (modN (insert p a):ℝ) ≤ Z ∧
          (insert p a = ∅ ∨ Real.sqrt Z < (modN (insert p a):ℝ) ∨ ∀ i ∈ t, (i:ℝ) ≤ Real.sqrt Z) := by
        by_cases big : Real.sqrt Z < (p:ℝ)
        · have ea := small.resolve_right (fun u => big.not_ge (u.resolve_left stop.2.not_gt p hp))
          exact ⟨by simpa [ea,modN] using cap p hp, Or.inr (Or.inl (by simpa [ea,modN] using big))⟩
        · have hpp := le_of_not_gt big
          refine ⟨?_,Or.inr (Or.inr (fun i hi => le_trans ?_ hpp))⟩
          · rw [modN,prod_insert hpa,Nat.cast_mul]
            exact (mul_le_mul hpp stop.2 (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).trans
              (by rw [← sq,Real.sq_sqrt (by linarith)])
          · exact_mod_cast (s.le_max' i (ht.1 hi))
      have r2 := ih t ht (insert p a) pa' pt ds hnew.1 ct hnew.2
      have st : s = insert p t := (insert_erase hp).symm
      rw [st,step a t p pa pt (ps p hp),sum_powerset_insert (show p ∉ t from notMem_erase _ _)]
      simp only [union_insert]
      exact (abs_sub _ _).trans (add_le_add r1 (by simpa only [insert_union] using r2))
  have h := aux S ∅ (by simp [primes]) hs (by simp) (by simpa [modN] using hz) hle (Or.inl rfl)
  simp only [empty_union,cost,← sum_filter,sum_const,nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (card_bound hs hz) hk)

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
-- Uniform
open Filter Topology Finset FiniteLevel SieveBalance SieveIndex
open scoped Classical
noncomputable section
namespace Cutoff

variable {r : ℕ} {W : WeierstrassCurve ℤ} (P : Fin r → (Curve W).Point)

/-- The two inputs for simultaneous failure at a fixed set of primes.
    The factor log 2 is a harmless normalization of the constant. -/
def Estimates : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ A : F, primes A → (modN A:ℝ) ≤ 2*X^alpha r →
      dens P A ∅ * (modN A:ℝ)^4 ≤ C * Real.log 2 ∧
      |mass P A ∅ ⌊X⌋₊ - dens P A ∅ * li X| ≤
        C * X^ε * X^((1:ℝ)/2) * (modN A:ℝ)

def Composite := HasLimits P ∧ Estimates P

lemma leaf_estimate {X Z C e : ℝ} (hx : 4 ≤ X) (hz : 1 ≤ Z)
    (hc : 0 < C) (he : 0 < e) (h : HasLimits P)
    (A S : F) (pa : primes A) (ps : primes S) (ha : (modN A:ℝ) ≤ Z)
    (hden : dens P A ∅ * (modN A:ℝ)^4 ≤ C * Real.log 2)
    (herr : |mass P A ∅ ⌊X⌋₊ - dens P A ∅ * li X| ≤
        C * X^e * X^((1:ℝ)/2) * (modN A:ℝ))
    (stop : S = ∅ ∨ Real.sqrt Z < (modN A:ℝ)) :
    |mass P A S ⌊X⌋₊ - dens P A S * li X| ≤ C*X^e*(X/Z^2 + X^((1:ℝ)/2)*Z) := by
  have x : 0 < X := by linarith
  have z : 0 < Z := by linarith
  have hh := herr.trans (mul_le_mul_of_nonneg_left ha (by positivity))
  rw [mul_add, ← mul_assoc (C*X^e)]
  rcases stop with rfl|big
  · exact hh.trans (le_add_of_nonneg_left (by positivity))
  have l2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have lx := Real.log_pos (show 1 < X by linarith)
  have L : 0 ≤ li X := le_trans (by positivity) (li_bounds hx).1
  have ds := smaller_dens P h A S pa ps
  have d := ds.1.trans ds.2
  have hm : Z^2 ≤ (modN A:ℝ)^4 := by
    have t := pow_le_pow_left₀ (Real.sqrt_nonneg Z) big.le 4
    rwa [show Real.sqrt Z ^4 = Z^2 by rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt z.le]] at t
  have h1 := (mul_le_mul_of_nonneg_left hm d).trans hden
  have md : dens P A ∅ * li X ≤ C*X^e*(X/Z^2) := by
    calc
      _ ≤ dens P A ∅ * (X/Real.log 2) := mul_le_mul_of_nonneg_left (li_bounds hx).2 d
      _ ≤ C*(X/Z^2) := by
        field_simp
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hc.le (Real.one_le_rpow (by linarith) he.le)) (by positivity)
  have ms := smaller P A S ⌊X⌋₊
  have mn : 0 ≤ mass P A S ⌊X⌋₊ := by unfold mass; positivity
  have md' := (mul_le_mul_of_nonneg_right ds.2 L).trans md
  have u := mul_nonneg ds.1 L
  have v : 0 ≤ C*X^e*X^((1:ℝ)/2)*Z := by positivity
  exact abs_le.mpr ⟨by linarith,by linarith [(abs_le.mp hh).2]⟩

lemma finite_estimate (hr : 7 ≤ r) (h : Composite P)
    (d : ℕ → ℝ) (hd : ∀ n, Tendsto (ratio (pass P n)) atTop (𝓝 (d n))) :
    FiniteEstimate r (finiteCount P) d := by
  intro e he
  obtain ⟨C,hC,hc⟩ := h.2 e he
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,eventually_ge_atTop 4] with X hX hx
  intro Z hlow hhigh
  have x : 0 < X := by linarith
  have hz : 1 ≤ Z := (Real.one_le_rpow (by linarith : 1 ≤ X)
    (exponents (r := (r:ℝ)) (by exact_mod_cast hr)).1.le).trans hlow
  have z : 0 < Z := by linarith
  let K := C*X^e*(X/Z^2 + X^((1:ℝ)/2)*Z)
  let f := fun A S => mass P A S ⌊X⌋₊ - dens P A S * li X
  have recu (A S : F) (p : ℕ) (pa : primes A) (ps : primes S) (hp : p.Prime) :
      f A (insert p S) = f A S - f (insert p A) S := by
    unfold f
    rw [split,dens_split P h.1 A S p pa ps hp]
    ring
  have stop (A S : F) (pa : primes A) (ps : primes S) (ha : (modN A:ℝ) ≤ Z) :
      (S = ∅ ∨ Real.sqrt Z < (modN A:ℝ)) → |f A S| ≤ K := by
    obtain ⟨u,v⟩ := hX A pa (ha.trans hhigh)
    exact leaf_estimate P hx hz hC he h.1 A S pa ps ha u v
  have ps : primes (primesTo ⌊Z⌋₊) := fun i hi => (mem_filter.mp hi).2
  have cap (i : ℕ) (hi : i ∈ primesTo ⌊Z⌋₊) : (i:ℝ) ≤ Z :=
    (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hi).1).2).trans (Nat.floor_le z.le)
  have ht := tree hz (show 0 ≤ K by unfold K; positivity) f recu stop _ ps cap
  unfold f mass dens at ht
  rw [clear,(hd _).limUnder_eq] at ht
  have eq : Z*K = C*X^e*(X/Z + X^((1:ℝ)/2)*Z^2) := by
    unfold K
    field_simp
  rw [eq] at ht
  exact ht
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
