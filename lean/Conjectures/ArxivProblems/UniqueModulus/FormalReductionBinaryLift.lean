import Conjectures.ArxivProblems.UniqueModulus.FormalReductionProjection
import Conjectures.ArxivProblems.UniqueModulus.BinaryOrbit
import Conjectures.ArxivProblems.UniqueModulus.FormalReductionDeletion
import Conjectures.ArxivProblems.UniqueModulus.FormalReductionBalance

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- FormalReduction.BinaryLift
namespace Research.Modulus
open Finset

variable {N m r j : ℕ}

theorem mem_binaryCoins {x : ZMod N} :
    x ∈ binaryCoins r N ↔ ∃ i < r, (2 : ZMod N)^i = x := by
  simp [binaryCoins,mem_image]

theorem binary_wrap (eq : m + 2^j = 2^r) :
    (2 : ZMod m)^r = 2^j := by
  have he := congrArg (fun k : ℕ => (k : ZMod m)) eq
  simpa using he.symm

theorem binary_closed (eq : m + 2^j = 2^r) (hj : j < r) :
    ∀ x ∈ binaryCoins r m, x+x-0 ∈ binaryCoins r m := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_binaryCoins.mp hx
  rw [sub_zero, ← two_mul, ← pow_succ']
  apply mem_binaryCoins.mpr
  by_cases h : i+1 = r
  · exact ⟨j,hj,by rw [h,binary_wrap eq]⟩
  · exact ⟨i+1,by omega,rfl⟩

theorem isUnit_of_foldMap [NeZero m] {x : ZMod (2*m)}
    (hu : IsUnit (foldMap m x)) (h : x*(m : ZMod (2*m)) = m) : IsUnit x := by
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨V,rfl⟩ := ZMod.castHom_surjective (dvd_mul_left m 2) v
  have hk : foldMap m (x*V-1) = 0 := by
    rw [map_sub,map_mul,map_one,sub_eq_zero]
    exact hv
  apply isUnit_iff_exists_inv.mpr
  rcases foldMap_kernel _ hk with e | e
  · exact ⟨V,sub_eq_zero.mp e⟩
  · exact ⟨V+m, by rw [mul_add,h,sub_eq_iff_eq_add.mp e, add_right_comm, half_add_half, zero_add]⟩

theorem half_mul_two_pow (m k : ℕ) (hk : 0 < k) :
    (m : ZMod (2*m)) * 2^k = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [pow_succ', ← mul_assoc, mul_two, half_add_half, zero_mul]

theorem half_square (eq : m + 2^j = 2^r) (hj : j < r) :
    (m : ZMod (2*m))*m = if j = 0 then (m : ZMod (2*m)) else 0 := by
  have rel : (m : ZMod (2*m)) + 2^j = 2^r := by
    simpa using congrArg (fun k : ℕ => (k : ZMod (2*m))) eq
  have hz : (m : ZMod (2*m))*m + m*2^j = 0 := by
    rw [← mul_add, rel, half_mul_two_pow m r (by omega)]
  by_cases h : j = 0
  · rw [ite_eq_left h]
    apply add_right_cancel (b := (m : ZMod (2*m)))
    rw [half_add_half]
    simpa [h] using hz
  · rw [ite_eq_right h]
    rwa [half_mul_two_pow m j (by omega), add_zero] at hz

theorem unit_in_cycle_lift [NeZero m] {A : Finset (ZMod (2*m))}
    (h : ¬ DoubleInj A) (eq : m + 2^0 = 2^r) (hr : 0 < r)
    (proj : A.image (foldMap m) = binaryCoins r m) :
    ∃ x ∈ A, IsUnit x := by
  let D := fun x : ZMod (2*m) => x+x
  have outside : ¬ A ⊆ A.image D := by
    intro sub
    apply h
    exact card_image_iff.mp (le_antisymm card_image_le (card_le_card sub))
  obtain ⟨x,hx,hout⟩ := not_subset.mp outside
  have xmem : foldMap m x ∈ binaryCoins r m := proj ▸ mem_image_of_mem _ hx
  obtain ⟨i,hi,hxval⟩ := mem_binaryCoins.mp xmem
  have cycle := binary_wrap eq
  rw [pow_zero] at cycle
  have hunit : IsUnit (2 : ZMod m) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
    rw [hk,pow_succ'] at cycle
    exact isUnit_iff_exists_inv.mpr ⟨_,cycle⟩
  obtain ⟨k,hk,pre⟩ : ∃ k < r, (2 : ZMod m)^(k+1) = foldMap m x := by
    cases i with
    | zero => exact ⟨r-1,by omega,by rw [show r-1+1 = r by omega, cycle, ← hxval, pow_zero]⟩
    | succ i => exact ⟨i,by omega,hxval⟩
  have inBase : (2 : ZMod m)^k ∈ A.image (foldMap m) := by
    rw [proj]
    exact mem_binaryCoins.mpr ⟨k,hk,rfl⟩
  obtain ⟨y,hy,hyval⟩ := mem_image.mp inBase
  have kernel : foldMap m (x - (y+y)) = 0 := by
    rw [map_sub, map_add, hyval, ← two_mul, ← pow_succ', pre, sub_self]
  have alt : x - (y+y) = (m : ZMod (2*m)) := by
    rcases foldMap_kernel _ kernel with e | e
    · exact (hout (mem_image.mpr ⟨y,hy,(sub_eq_zero.mp e).symm⟩)).elim
    · exact e
  refine ⟨x,hx,isUnit_of_foldMap ?_ ?_⟩
  · rw [← hxval]
    exact hunit.pow i
  · rw [sub_eq_iff_eq_add.mp alt, add_mul, half_square eq hr, ite_eq_left rfl,
      ← two_mul y, mul_comm (2 : ZMod (2*m)) y, mul_assoc, two_mul (m : ZMod (2*m)), half_add_half,
      mul_zero, add_zero]

theorem unit_in_even_lift [NeZero m] {A : Finset (ZMod (2*m))}
    (eq : m + 2^j = 2^r) (hj : j < r) (hj0 : j ≠ 0)
    (proj : A.image (foldMap m) = binaryCoins r m) :
    ∃ x ∈ A, IsUnit x := by
  have one : (1 : ZMod m) ∈ A.image (foldMap m) := by
    rw [proj]
    exact mem_binaryCoins.mpr ⟨0,by omega,pow_zero _⟩
  obtain ⟨x,hx,he⟩ := mem_image.mp one
  have kernel : foldMap m (x-1) = 0 := by rw [map_sub,he,map_one,sub_self]
  refine ⟨x,hx,isUnit_of_foldMap (by rw [he]; exact isUnit_one) ?_⟩
  rcases foldMap_kernel _ kernel with e | e
  · rw [sub_eq_zero.mp e, one_mul]
  · rw [sub_eq_iff_eq_add.mp e, add_mul, one_mul, half_square eq hj, ite_eq_right hj0, zero_add]

theorem affine_binary_of_unit_closed {A : Finset (ZMod N)}
    (large : 2^(r-1) ≤ N) (size : A.card = r)
    (unit : ∃ x ∈ A, IsUnit x)
    (closed : ∀ x ∈ A, x+x ∈ A) :
    AffineEquivalent (binaryCoins r N) A := by
  obtain ⟨u,hu,unit⟩ := unit
  have iter (i : ℕ) : u*2^i ∈ A := by
    induction i with
    | zero => simpa
    | succ i ih =>
      rw [pow_succ, ← mul_assoc, mul_two]
      exact closed _ ih
  refine ⟨u,0,unit,?_⟩
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨i,_,rfl⟩ := mem_binaryCoins.mp hx
    simpa using iter i
  · rw [card_image_of_injective _ (affine_injective unit 0), binaryCoins_card_of_large large,size]

theorem normalize_closed_lift [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (hn : ¬ DoubleInj A)
    (closed : ∀ x ∈ A.image (foldMap m), x+x-0 ∈ A.image (foldMap m)) :
    ∃ B, AffineEquivalent A B ∧ B.image (foldMap m) = A.image (foldMap m) ∧
      ∀ x ∈ B, x+x ∈ B := by
  obtain ⟨c,hc,stable⟩ := fold_lifts_closure hv hn closed
  let f := fun x : ZMod (2*m) => x-c
  refine ⟨A.image f, ⟨1,-c,isUnit_one,by simp [f,sub_eq_add_neg]⟩, ?_, ?_⟩
  · rw [image_image]
    congr 1
    funext x
    simp [f,map_sub,hc]
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨_,stable x hx,by dsimp [f]; abel⟩

theorem large_doubled_modulus (eq : m + 2^j = 2^r) (hj : j < r) :
    2^((r+1)-1) ≤ 2*m := by
  have sub : 2^(j+1) ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  rw [pow_succ] at sub
  rw [Nat.add_sub_cancel]
  omega

theorem binary_lift [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (size : A.card = r+1)
    (eq : m + 2^j = 2^r) (hj : j < r)
    (down : AffineEquivalent (A.image (foldMap m)) (binaryCoins r m)) :
    AffineEquivalent A (binaryCoins (r+1) (2*m)) := by
  obtain ⟨A',ae,proj⟩ := lift_affine_equivalence (dvd_mul_left m 2) down
  change A'.image (foldMap m) = binaryCoins r m at proj
  have hn : ¬ DoubleInj A' := by
    intro hd
    have inj : Set.InjOn (foldMap m) ↑A' := by
      intro x hx y hy he
      exact hd hx hy ((foldMap_eq_iff x y).mp he)
    have less : (A'.image (foldMap m)).card ≤ r := by
      rw [proj]
      exact le_trans card_image_le (le_of_eq (card_range _))
    rw [card_image_of_injOn inj, ← ae.card_eq, size] at less
    omega
  have closed : ∀ x ∈ A'.image (foldMap m), x+x-0 ∈ A'.image (foldMap m) := by
    rw [proj]
    exact binary_closed eq hj
  obtain ⟨B,be,proj',stable⟩ := normalize_closed_lift (ae.valid hv) hn closed
  have hunit : ∃ x ∈ B, IsUnit x := by
    by_cases h : j = 0
    · subst j
      exact unit_in_cycle_lift (fun b => hn (be.symm.doubleInj b)) eq hj (proj'.trans proj)
    · exact unit_in_even_lift eq hj h (proj'.trans proj)
  have size' : B.card = r+1 := by rw [← be.card_eq, ← ae.card_eq, size]
  have final := affine_binary_of_unit_closed (large_doubled_modulus eq hj) size' hunit stable
  exact (ae.trans be).trans final.symm
end Research.Modulus
end

section
-- FormalReduction.Deficit
namespace Research.Modulus
open Finset

variable {N m n r j : ℕ}

theorem powers_sum_add_one (R : Type*) [CommSemiring R] (k : ℕ) :
    (∑ i ∈ range k, (2 : R)^i) + 1 = 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,add_right_comm,ih,pow_succ,mul_two]

theorem binary_target_word (low : j ≤ n) (high : n < 2^j) :
    ∃ w : Multiset ℕ, w.card = n ∧ w.sum + 1 = 2^j ∧
        ∀ x ∈ w, ∃ i < j, 2^i = x := by
  induction n, low using Nat.le_induction with
  | base =>
    refine ⟨(range j).val.map (fun i => 2^i), ?_, ?_, ?_⟩
    · rw [Multiset.card_map]
      exact card_range _
    · exact powers_sum_add_one ℕ j
    · intro x hx
      obtain ⟨i,hi,he⟩ := Multiset.mem_map.mp hx
      exact ⟨i,mem_range.mp hi,he⟩
  | succ n _ ih =>
    obtain ⟨w, size, total, support⟩ := ih (by omega)
    have h : ∃ x ∈ w, x ≠ 1 := by
      by_contra! h
      have allOnes (v : Multiset ℕ) (ones : ∀ x ∈ v, x = 1) : v.sum = v.card := by
        induction v using Multiset.induction_on with
        | empty => simp
        | @cons x v ih =>
          have e := ones x (Multiset.mem_cons_self _ _)
          have v1 := ih (fun y hy => ones y (Multiset.mem_cons_of_mem hy))
          rw [Multiset.sum_cons, Multiset.card_cons, v1, e, Nat.add_comm]
      have := allOnes w h
      omega
    obtain ⟨x,hx,hne⟩ := h
    obtain ⟨i,hi,rfl⟩ := support x hx
    cases i with
    | zero => exact (hne rfl).elim
    | succ i =>
      obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem hx
      refine ⟨2^i ::ₘ 2^i ::ₘ v,?_,?_,?_⟩
      · simp only [Multiset.card_cons] at size ⊢
        omega
      · rw [Multiset.sum_cons, pow_succ] at total
        simp only [Multiset.sum_cons]
        omega
      · intro x hx
        simp only [Multiset.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact ⟨i,by omega,rfl⟩
        · exact ⟨i,by omega,rfl⟩
        · exact support _ (Multiset.mem_cons_of_mem hx)

theorem binary_sum_add_one (large : 2^(n-1) ≤ N) :
    (binaryCoins n N).val.sum + 1 = (2 : ZMod N)^n := by
  have inj : Set.InjOn (fun i => (2 : ZMod N)^i) ↑(range n) := by
    apply card_image_iff.mp
    exact (binaryCoins_card_of_large large).trans (card_range _).symm
  have s : (binaryCoins n N).val.sum = ∑ x ∈ binaryCoins n N, x := by
    change _ = ((binaryCoins n N).val.map id).sum
    rw [Multiset.map_id]
  rw [s,binaryCoins,sum_image inj]
  exact powers_sum_add_one (ZMod N) n

theorem large_binary_modulus (eq : N + 2^j = 2^n) (hj : j < n) :
    2^(n-1) ≤ N := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [Nat.succ_sub_one]
  rw [pow_succ] at eq
  have smaller := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ r by omega)
  omega

theorem valid_binary_deficit (eq : N + 2^j = 2^n) (hj : j < n)
    (hv : Valid (binaryCoins n N)) : 2^j ≤ n := by
  by_contra! high
  have large := large_binary_modulus eq hj
  have card := binaryCoins_card_of_large large
  obtain ⟨w,size,total,support⟩ := binary_target_word hj.le high
  let v : Multiset (ZMod N) := w.map (↑)
  have short : ∀ y ∈ v, y ∈ binaryCoins j N := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
    obtain ⟨i,hi,rfl⟩ := support x hx
    exact mem_binaryCoins.mpr ⟨i,hi,by simp⟩
  have within : ∀ y ∈ v, y ∈ binaryCoins n N := by
    intro y hy
    obtain ⟨i,hi,e⟩ := mem_binaryCoins.mp (short y hy)
    exact mem_binaryCoins.mpr ⟨i,hi.trans hj,e⟩
  have len : v.card = (binaryCoins n N).card := by simp [v,size,card]
  have sums : v.sum = (binaryCoins n N).val.sum := by
    apply add_right_cancel (b := (1 : ZMod N))
    rw [binary_sum_add_one large, binary_wrap eq]
    simpa [v] using congrArg (fun k : ℕ => (k : ZMod N)) total
  have same := word_eq_of_valid hv within len sums
  have sub : binaryCoins n N ⊆ binaryCoins j N := by
    intro x hx
    apply short
    rw [same]
    exact hx
  have bound : (binaryCoins j N).card ≤ j :=
    le_trans card_image_le (le_of_eq (card_range _))
  have := card_le_card sub
  omega

theorem binary_lift_with_deficit [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (size : A.card = r+1)
    (eq : m + 2^j = 2^r) (hj : j < r)
    (down : AffineEquivalent (A.image (foldMap m)) (binaryCoins r m)) :
    AffineEquivalent A (binaryCoins (r+1) (2*m)) ∧
      2*m + 2^(j+1) = 2^(r+1) ∧ 2^(j+1) ≤ r+1 := by
  have lifted := binary_lift hv size eq hj down
  have next : 2*m + 2^(j+1) = 2^(r+1) := by
    rw [pow_succ, pow_succ]
    omega
  exact ⟨lifted, next, valid_binary_deficit next (Nat.succ_lt_succ hj) (lifted.valid hv)⟩

end Research.Modulus
end

section
-- FormalReduction.EvenCycle
namespace Research.Modulus
open Finset

variable {N h r : ℕ}

def evenCycle (r N : ℕ) : Finset (ZMod N) :=
  (binaryCoins r N).image (fun x => 2*x)

theorem mem_evenCycle {x : ZMod N} :
    x ∈ evenCycle r N ↔ ∃ i < r, (2 : ZMod N)^(i+1) = x := by
  simp [evenCycle,binaryCoins,mem_image,pow_succ']

theorem evenCycle_card (large : 2^r ≤ N) : (evenCycle r N).card = r := by
  have large' : 2^((r+1)-1) ≤ N := by simpa
  have inj : Set.InjOn (fun i => (2 : ZMod N)^i) ↑(range (r+1)) :=
    card_image_iff.mp ((binaryCoins_card_of_large large').trans (card_range _).symm)
  have e : evenCycle r N = (range r).image (fun i => (2 : ZMod N)^(i+1)) := by
    ext x
    simp [mem_evenCycle,mem_image]
  rw [e, card_image_of_injOn,card_range]
  intro i hi j hj he
  exact Nat.succ.inj (inj (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hi)))
                            (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hj))) he)

theorem evenCycle_stable (eq : N + 2 = 2^(r+1)) (hr : 0 < r) :
    (evenCycle r N).image (fun x => x+x) = evenCycle r N := by
  have wrap : (2 : ZMod N)^(r+1) = 2 := by
    simpa using binary_wrap (m := N) (j := 1) (r := r+1) (by simpa)
  symm
  apply eq_of_subset_of_card_le _ card_image_le
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_evenCycle.mp hx
  cases i with
  | zero =>
    have last : (2 : ZMod N)^r ∈ evenCycle r N :=
      mem_evenCycle.mpr ⟨r-1,by omega,by rw [Nat.sub_add_cancel hr]⟩
    exact mem_image.mpr ⟨_,last,by rw [← two_mul, ← pow_succ',wrap,pow_one]⟩
  | succ i =>
    have prev : (2 : ZMod N)^(i+1) ∈ evenCycle r N :=
      mem_evenCycle.mpr ⟨i,by omega,rfl⟩
    exact mem_image.mpr ⟨_,prev,by rw [← two_mul, ← pow_succ']⟩

theorem involution_outside_stable {C : Finset (ZMod N)}
    (cycle : C.image (fun x => x+x) = C)
    {t : ZMod N} (order : t+t = 0) (hn : t ≠ 0) : t ∉ C := by
  intro ht
  have z : (0 : ZMod N) ∈ C := by
    rw [← cycle]
    exact mem_image.mpr ⟨t,ht,order⟩
  have inj : Set.InjOn (fun x : ZMod N => x+x) ↑C := card_image_iff.mp (by rw [cycle])
  exact hn (inj ht z (by simpa))

theorem even_exception_terminal [NeZero h]
    {A : Finset (ZMod (2*(2*h)))} (hv : Valid A) (hn : ¬ DoubleInj A)
    (eq : h+1 = 2^r) (hr : 3 ≤ r)
    (down : AffineEquivalent (A.image (foldMap (2*h)))
      (insert (h : ZMod (2*h)) (evenCycle r (2*h)))) : False := by
  have mod : 2*h + 2 = 2^(r+1) := by rw [pow_succ]; omega
  have large : 2^r ≤ 2*h := by have := NeZero.pos h; omega
  have stable := evenCycle_stable mod (by omega)
  have out := involution_outside_stable stable (half_add_half h) half_ne_zero
  obtain ⟨A',ae,proj⟩ := lift_affine_equivalence (dvd_mul_left (2*h) 2) down
  exact cycle_involution_terminal (ae.valid hv) (fun hd => hn (ae.symm.doubleInj hd))
    half_ne_zero (half_add_half h) out (by rw [evenCycle_card large]; exact hr) stable proj

theorem cycleWithInvolution_terminal {n : ℕ} (hn : 4 ≤ n)
    {A : Finset (ZMod (2*(2*(2^(n-1)-1))))} (hv : Valid A) (nd : ¬ DoubleInj A)
    (down : AffineEquivalent (A.image (foldMap (2*(2^(n-1)-1))))
      (cycleWithInvolution n)) : False := by
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ n-1 by omega)
  have : NeZero (2^(n-1)-1) := ⟨by omega⟩
  exact even_exception_terminal hv nd (r := n-1) (by omega) (by omega) down

end Research.Modulus
end

section
-- FormalReduction.Reduction
namespace Research.Modulus
open Finset

def BinaryForm {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∃ j : ℕ, j < A.card ∧ N + 2^j = 2^A.card ∧ 2^j ≤ A.card ∧
    AffineEquivalent A (binaryCoins A.card N)

def EvenException {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  Even A.card ∧ ∃ h : ℕ, N = 2*h ∧ h+1 = 2^(A.card-1) ∧
    AffineEquivalent A (insert (h : ZMod N) (evenCycle (A.card-1) N))

def InjectiveBaseTheorem : Prop :=
  ∀ (N : ℕ) (A : Finset (ZMod N)), 0 < N → 6 ≤ A.card → N < 2^A.card →
    Valid A → DoubleInj A →
      (N+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card N)) ∨ EvenException A

def SmallReduction : Prop :=
  (∀ (N : ℕ) (A : Finset (ZMod N)), 0 < N → 2 ≤ A.card → A.card ≤ 5 →
    N < 2^A.card → Valid A → threshold A.card ≤ N) ∧
  (∀ (m : ℕ) (A : Finset (ZMod (2*m))), 0 < m → m < 32 → A.card = 6 →
    Valid A → ¬ DoubleInj A → BinaryForm (A.image (foldMap m)))

theorem classified_lift {m : ℕ} [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (hn : ¬ DoubleInj A) (size : 6 ≤ A.card)
    (down : BinaryForm (A.image (foldMap m)) ∨ EvenException (A.image (foldMap m))) :
    BinaryForm A := by
  obtain ⟨_,card⟩ := fold_preserves hv hn
  rcases down with ⟨j,hj,eq,_,aff⟩ | ⟨_,h,rfl,eq,aff⟩
  · obtain ⟨lifted,mod,bound⟩ := binary_lift_with_deficit hv card.symm eq hj aff
    refine ⟨j+1,by omega,?_,by omega,?_⟩
    · rwa [← card]
    · rwa [← card]
  · have hh := NeZero.pos (2*h)
    have : NeZero h := ⟨by omega⟩
    exact (even_exception_terminal hv hn eq (by omega) aff).elim

theorem classification_of_injective_base (base : InjectiveBaseTheorem)
    (small : SmallReduction) {N : ℕ} {A : Finset (ZMod N)}
    (hN : 0 < N) (size : 6 ≤ A.card) (short : N < 2^A.card)
    (hv : Valid A) : BinaryForm A ∨ EvenException A := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases inj : DoubleInj A
    · rcases base N A hN size short hv inj with ⟨mod,aff⟩ | exc
      · exact Or.inl ⟨0,by omega,by simpa,by rw [pow_zero]; omega,aff⟩
      · exact Or.inr exc
    obtain ⟨m,rfl⟩ := even_of_not_doubleInj inj
    have hm : 0 < m := by omega
    have : NeZero m := ⟨by omega⟩
    obtain ⟨vb,card⟩ := fold_preserves hv inj
    have smallM : m < 2^(A.image (foldMap m)).card := by
      rw [← card,pow_succ] at short
      omega
    apply Or.inl
    apply classified_lift hv inj size
    by_cases six : A.card = 6
    · have eq : (A.image (foldMap m)).card = 5 := by omega
      rw [eq] at smallM
      exact Or.inl (small.2 m A hm smallM six hv inj)
    · exact ih m (by omega) hm (by omega) smallM vb

theorem threshold_of_deficit {n N j : ℕ} (eq : N + 2^j = 2^n) (bound : 2^j ≤ n) :
    threshold n ≤ N := by
  have step := Nat.le_log_of_pow_le (by decide : 1 < 2) bound
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) step
  unfold threshold
  omega

theorem threshold_of_classified {N : ℕ} {A : Finset (ZMod N)}
    (size : 2 ≤ A.card) (forms : BinaryForm A ∨ EvenException A) :
    threshold A.card ≤ N := by
  rcases forms with ⟨j,_,eq,bound,_⟩ | ⟨_,h,rfl,eq,_⟩
  · exact threshold_of_deficit eq bound
  · apply threshold_of_deficit (j := 1) _ (by simpa)
    have p : 2^A.card = 2^(A.card-1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ A.card)]
    rw [p,pow_one]
    omega

theorem minimum_of_injective_base (base : InjectiveBaseTheorem)
    (small : SmallReduction) : MinimumConjecture := by
  intro n N hn hN lt A card hv
  subst n
  have short : N < 2^A.card := lt.trans_le (Nat.sub_le _ _)
  apply (not_lt_of_ge _ lt)
  by_cases size : A.card ≤ 5
  · exact small.1 N A hN hn size short hv
  · exact threshold_of_classified hn
      (classification_of_injective_base base small hN (by omega) short hv)

end Research.Modulus
end

section
-- FormalReduction.Generators
namespace Research.Modulus
open Finset

variable {N m : ℕ}

theorem gcd_of_order [NeZero N] {g : ZMod N} {d : ℕ}
    (eq : N = d * addOrderOf g) : N.gcd g.val = d := by
  have product := Nat.div_mul_cancel (Nat.gcd_dvd_left N g.val)
  rw [← ZMod.addOrderOf_coe _ (NeZero.ne N),ZMod.natCast_zmod_val] at product
  have pos : 0 < addOrderOf g := by
    have := NeZero.pos N
    by_contra! h
    rw [show addOrderOf g = 0 by omega,mul_zero] at eq
    omega
  exact Nat.mul_left_cancel pos (product.trans (eq.trans (Nat.mul_comm ..)))

theorem unit_of_order [NeZero N] {g : ZMod N} (eq : addOrderOf g = N) :
    IsUnit g := by
  have gcd := gcd_of_order (g := g) (d := 1) (by rw [one_mul,eq])
  have unit := (ZMod.isUnit_iff_coprime g.val N).mpr
    (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm,gcd]))
  rwa [ZMod.natCast_zmod_val] at unit

theorem twice_unit_of_order [NeZero m] {g : ZMod (2*m)}
    (eq : addOrderOf g = m) : ∃ u : ZMod (2*m), IsUnit u ∧ 2*u = g := by
  have gcd := gcd_of_order (g := g) (d := 2) (by rw [eq])
  have div := Nat.gcd_dvd_right (2*m) g.val
  rw [gcd] at div
  obtain ⟨k,hk⟩ := div
  rw [hk,Nat.gcd_mul_left] at gcd
  have cop : m.gcd k = 1 := Nat.mul_left_cancel (by decide : 0 < 2)
    (gcd.trans (by simp))
  have small : IsUnit (k : ZMod m) :=
    (ZMod.isUnit_iff_coprime k m).mpr (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm,cop]))
  obtain ⟨u,hu,proj⟩ := exists_unit_lift (dvd_mul_left m 2) small
  have same : foldMap m u = foldMap m (k : ZMod (2*m)) := by rw [map_natCast]; exact proj
  refine ⟨u,hu,?_⟩
  rw [two_mul u,(foldMap_eq_iff ..).mp same,← Nat.cast_add,← two_mul k,← hk,ZMod.natCast_zmod_val]

theorem unit_fixes_half [NeZero m] {u : ZMod (2*m)} (unit : IsUnit u) :
    u * (m : ZMod (2*m)) = m := by
  apply (foldMap_kernel _ (by rw [map_mul,map_natCast,ZMod.natCast_self,mul_zero])).resolve_left
  intro zero
  exact half_ne_zero (unit.mul_right_injective (zero.trans (mul_zero _).symm))

namespace Orbit

variable [NeZero N] {A C : Finset (ZMod N)} {g t : ZMod N}

theorem order_divides (g : ZMod N) : addOrderOf g ∣ N := by
  have h := addOrderOf_dvd_card (x := g)
  rwa [ZMod.card] at h

theorem Stable.binary (h : Stable A A) (inj : DoubleInj A)
    (hg : g ∈ A) (short : N < 2^A.card) :
    N+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card N) := by
  have ord := h.order inj hg
  have hn := NeZero.pos N
  have eq := Nat.eq_of_dvd_of_lt_two_mul (NeZero.ne N) (order_divides g) (by omega)
  have size := card_pos.mpr (show A.Nonempty from ⟨g,hg⟩)
  have large := large_binary_modulus (N := N) (j := 0) (n := A.card) (by rw [pow_zero]; omega) size
  exact ⟨by omega,(affine_binary_of_unit_closed large rfl
    ⟨g,hg,unit_of_order eq.symm⟩ (fun _ hx => h.closed hx)).symm⟩

theorem modulus_with_involution {p : ℕ} (size : 2 ≤ p) (ord : addOrderOf g + 1 = 2^p)
    (nz : t ≠ 0) (order : t+t = 0) (short : N < 2^(p+1)) :
    ∃ m : ℕ, addOrderOf g = m ∧ N = 2*m := by
  have half := double_collision (x := t) (y := 0) (by simpa) nz
  rw [sub_zero] at half
  have dp : 2 ∣ N := ⟨t.val,half.symm⟩
  have odd : Odd (addOrderOf g) := by
    have eq : 2^p = 2^(p-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)]
    exact ⟨2^(p-1)-1,by omega⟩
  have dvd := (Nat.coprime_two_left.mpr odd).mul_dvd_of_dvd_of_dvd dp (order_divides g)
  have floor := Nat.pow_le_pow_right (by decide : 0 < 2) size
  rw [pow_succ] at short
  exact ⟨addOrderOf g,rfl,Nat.eq_of_dvd_of_lt_two_mul (NeZero.ne N) dvd (by omega)⟩

theorem Stable.even_normalization [NeZero m]
    {A C : Finset (ZMod (2*m))} {g : ZMod (2*m)}
    (h : Stable A C) (inj : DoubleInj A) (hg : g ∈ C) (ord : addOrderOf g = m)
    (full : A = insert (m : ZMod (2*m)) C) :
    AffineEquivalent A (insert (m : ZMod (2*m)) (evenCycle C.card (2*m))) := by
  obtain ⟨u,unit,mult⟩ := twice_unit_of_order ord
  have e : (evenCycle C.card (2*m)).image (fun x => u*x+0) = C := by
    have orbit := (h.orbit inj hg).2
    rw [evenCycle,binaryCoins,image_image,image_image]
    apply Eq.trans _ orbit
    congr 1
    funext k
    simp only [Function.comp_apply,iterate,← mult]
    ring
  apply AffineEquivalent.symm
  refine ⟨u,0,unit,?_⟩
  rw [image_insert,e,add_zero,unit_fixes_half unit]
  exact full.symm

theorem Stable.even (h : Stable A C) (large : 2 ≤ C.card)
    (inj : DoubleInj A) (hg : g ∈ C) (short : N < 2^A.card)
    (out : t ∉ C) (nz : t ≠ 0) (order : t+t = 0) (eq : A = insert t C)
    (odd : Odd C.card) : EvenException A := by
  have size : A.card = C.card+1 := by rw [eq,card_insert_of_notMem out]
  rw [size] at short
  have ord := h.order inj hg
  obtain ⟨m,hm,mod⟩ := modulus_with_involution large ord nz order short
  subst N
  have : NeZero m := ⟨by have := NeZero.pos (2*m); omega⟩
  have half : t = (m : ZMod (2*m)) :=
    (foldMap_kernel _ ((foldMap_eq_zero_iff _).mpr order)).resolve_left nz
  have normal := h.even_normalization inj hg hm (by rw [← half]; exact eq)
  have parity : Even (C.card+1) := by
    obtain ⟨k,hk⟩ := odd
    exact ⟨k+1,by omega⟩
  unfold EvenException
  rw [size,Nat.add_sub_cancel]
  exact ⟨parity,m,rfl,by omega,normal⟩

end Orbit
end Research.Modulus
end

section
-- FormalReduction.Path
namespace Research.Modulus
open Finset

variable {N : ℕ} [NeZero N] {A C : Finset (ZMod N)} {g c : ZMod N}

theorem Orbit.Stable.basic (h : Orbit.Stable A C) (large : 4 ≤ C.card)
    (short : N < 2^A.card) (inj : DoubleInj A) :
    (N+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card N)) ∨ EvenException A := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < C.card)
  have closed := h.closure large short inj
  rcases h.shape (by omega) inj closed with equal | ⟨t,out,nz,order,eq,odd⟩
  · subst C
    exact Or.inl (h.binary inj hx short)
  · exact Or.inr (h.even (by omega) inj hx short out nz order eq odd)

theorem four_path_basic_zero (short : N < 2^A.card) (hv : Valid A) (inj : DoubleInj A)
    (path : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A) (nd : [g,2*g,4*g,8*g].Nodup) :
    (N+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card N)) ∨ EvenException A := by
  obtain ⟨C,sub,large,cycle⟩ := four_path_cycle short hv inj path nd
  exact Orbit.Stable.basic ⟨hv,sub,cycle⟩ large short inj

theorem four_path_classification (short : N < 2^A.card) (hv : Valid A) (inj : DoubleInj A)
    (path : ∀ x ∈ [g,2*g,4*g,8*g], x+c ∈ A) (nd : [g,2*g,4*g,8*g].Nodup) :
    (N+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card N)) ∨ EvenException A := by
  let B := A.image (fun x => 1*x+(-c))
  have aff : AffineEquivalent A B := ⟨1,-c,isUnit_one,rfl⟩
  have inside (x) (hx : x ∈ [g,2*g,4*g,8*g]) : x ∈ B :=
    mem_image.mpr ⟨x+c,path x hx,by simp⟩
  have small : N < 2^B.card := by rwa [← aff.card_eq]
  have result := four_path_basic_zero small (aff.valid hv) (aff.doubleInj inj) inside nd
  unfold EvenException at result ⊢
  rw [← aff.card_eq] at result
  rcases result with ⟨mod,pow⟩ | ⟨even,h,eq,mersenne,cyc⟩
  · exact Or.inl ⟨mod,aff.trans pow⟩
  · exact Or.inr ⟨even,h,eq,mersenne,aff.trans cyc⟩

theorem four_path_basic (_size : 6 ≤ A.card)
    (short : N < 2^A.card) (hv : Valid A) (inj : DoubleInj A)
    {c g : ZMod N} (path : ∀ x ∈ [g,2*g,4*g,8*g], x+c ∈ A)
    (nd : [g,2*g,4*g,8*g].Nodup) :
    (N+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card N)) ∨ EvenException A :=
  four_path_classification short hv inj path nd

end Research.Modulus
end
