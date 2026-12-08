import Conjectures.Goldbach.BenderTwoIrreducibles.Core

open scoped BigOperators

namespace BenderTrack3

open BenderCore

section MooreMatrix

private lemma p3_sum_pow_char {R α : Type*} [CommSemiring R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (s : Finset α) (f : α → R) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]

private lemma p3_X_pow_sub_X_ne_zero {F : Type*} [Field F] {m : ℕ} (hm : 2 ≤ m) :
    (Polynomial.X ^ m - Polynomial.X : Polynomial F) ≠ 0 := by
  intro h
  have hc := congr_arg (fun p : Polynomial F => p.coeff m) h
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_X,
    Polynomial.coeff_zero] at hc
  have hm1 : 1 ≠ m := by omega
  simp [hm1] at hc

private lemma p3_X_pow_sub_X_natDegree {F : Type*} [Field F] {m : ℕ} (hm : 2 ≤ m) :
    (Polynomial.X ^ m - Polynomial.X : Polynomial F).natDegree = m := by
  have hlt : (Polynomial.X : Polynomial F).natDegree < (Polynomial.X ^ m : Polynomial F).natDegree := by
    simp only [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
    omega
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

private lemma p3_mem_range_algebraMap_iff_pow_eq (q : ℕ) [Fact q.Prime]
    (x : AlgebraicClosure (ZMod q)) :
    x ^ q = x ↔ ∃ a : ZMod q, algebraMap (ZMod q) (AlgebraicClosure (ZMod q)) a = x := by
  classical
  let K := AlgebraicClosure (ZMod q)
  constructor
  · intro hx
    have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
    let P : Polynomial K := Polynomial.X ^ q - Polynomial.X
    have hPne : P ≠ 0 := p3_X_pow_sub_X_ne_zero hq2
    have hPdeg : P.natDegree = q := p3_X_pow_sub_X_natDegree hq2
    let img : Finset K := Finset.univ.image (algebraMap (ZMod q) K)
    have hsub : img ⊆ P.roots.toFinset := by
      intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨a, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        ← map_pow, ZMod.pow_card, sub_self]
    have hcard_img : img.card = q := by
      rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ, ZMod.card]
    have hcard_roots : P.roots.toFinset.card ≤ q := by
      calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ = q := hPdeg
    have heq : img = P.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hxmem : x ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      simp [P, hx]
    rw [← heq, Finset.mem_image] at hxmem
    rcases hxmem with ⟨a, _, ha⟩
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    rw [← map_pow, ZMod.pow_card]

private lemma p3_exists_frob_cycle_basis (q : ℕ) [Fact q.Prime] (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    let K := AlgebraicClosure (ZMod q)
    ∃ b : Fin ℓ → K,
      (∀ k, (b k) ^ (q ^ ℓ) = b k) ∧
      (∀ w : Fin ℓ → K, (∀ k, ∑ r : Fin ℓ, (b k) ^ (q ^ r.1) * w r = 0) → w = 0) := by
  classical
  let K := AlgebraicClosure (ZMod q)
  have hqp : q.Prime := Fact.out
  have hq2 : 2 ≤ q := hqp.two_le
  have hqℓ2 : 2 ≤ q ^ ℓ := le_trans hq2 (Nat.le_self_pow (by omega) q)
  let P : Polynomial K := Polynomial.X ^ (q ^ ℓ) - Polynomial.X
  have hPne : P ≠ 0 := p3_X_pow_sub_X_ne_zero hqℓ2
  have hPdeg : P.natDegree = q ^ ℓ := p3_X_pow_sub_X_natDegree hqℓ2
  have : CharP K q := charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod q) K)) q
  have hderiv : Polynomial.derivative P = -1 := by
    simp only [P, map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    have hq0 : ((q ^ ℓ : ℕ) : K) = 0 := by
      rw [CharP.cast_eq_zero_iff K q]
      exact dvd_pow_self q (by omega)
    simp [hq0]
  have hPsep : P.Separable := by
    rw [Polynomial.Separable]
    refine ⟨0, -1, ?_⟩
    rw [hderiv]
    ring
  have hPsplit : P.Splits := IsAlgClosed.splits P
  have hPcard : P.roots.toFinset.card = q ^ ℓ := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hPsep),
      Polynomial.splits_iff_card_roots.mp hPsplit, hPdeg]
  have hchar : ∀ (m : ℕ) (a b : K), (a + b) ^ (q ^ m) = a ^ (q ^ m) + b ^ (q ^ m) := by
    intro m
    induction m with
    | zero => intro a b; simp
    | succ m ih =>
      intro a b
      rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_pow_char]
  let S : Subalgebra (ZMod q) K :=
    Subalgebra.mk
      (Subsemiring.mk
        (Submonoid.mk
          (Subsemigroup.mk {x : K | x ^ (q ^ ℓ) = x} fun {a b} ha hb => by
            change (a * b) ^ (q ^ ℓ) = a * b
            rw [mul_pow, ha, hb])
          (by change (1 : K) ^ (q ^ ℓ) = 1; simp))
        (fun {a b} ha hb => by
          change (a + b) ^ (q ^ ℓ) = a + b
          rw [hchar ℓ, ha, hb])
        (by change (0 : K) ^ (q ^ ℓ) = 0; exact zero_pow (by positivity)))
      (fun r => by
        change (algebraMap (ZMod q) K r) ^ (q ^ ℓ) = algebraMap (ZMod q) K r
        rw [← map_pow]
        have hpow : ∀ m : ℕ, r ^ (q ^ m) = r := by
          intro m
          induction m with
          | zero => simp
          | succ m ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
        rw [hpow ℓ])
  have hS_eq : (S : Set K) = (P.roots.toFinset : Set K) := by
    ext x
    simp only [SetLike.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots hPne, Polynomial.IsRoot.def, P, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    rfl
  let eS : S ≃ P.roots.toFinset :=
    Equiv.subtypeEquivRight (fun x => by
      change x ∈ (S : Set K) ↔ x ∈ (P.roots.toFinset : Set K)
      rw [hS_eq])
  let _ : Fintype S := Fintype.ofEquiv P.roots.toFinset eS.symm
  have hcardS : Fintype.card S = q ^ ℓ := by
    rw [Fintype.card_congr eS, Fintype.card_coe, hPcard]
  have hfinrank : Module.finrank (ZMod q) S = ℓ := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod q) (V := S)
    rw [hcardS, ZMod.card] at h1
    exact (Nat.pow_right_injective hq2 h1).symm
  let bas : Module.Basis (Fin ℓ) (ZMod q) S := Module.finBasisOfFinrankEq (ZMod q) S hfinrank
  refine ⟨fun k => (bas k : K), fun k => (bas k).2, ?_⟩
  intro w hw
  let Lpoly : Polynomial K := ∑ r : Fin ℓ, Polynomial.C (w r) * Polynomial.X ^ (q ^ r.1)
  have hL_eval : ∀ x : K, Lpoly.eval x = ∑ r : Fin ℓ, w r * x ^ (q ^ r.1) := by
    intro x
    change Polynomial.evalRingHom x (∑ r : Fin ℓ, Polynomial.C (w r) * Polynomial.X ^ (q ^ r.1)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => by simp
  have hL_add : ∀ x y : K, Lpoly.eval (x + y) = Lpoly.eval x + Lpoly.eval y := by
    intro x y
    simp only [hL_eval]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hchar r.1, mul_add]
  have hL_smul : ∀ (c : ZMod q) (x : K),
      Lpoly.eval (algebraMap (ZMod q) K c * x) = algebraMap (ZMod q) K c * Lpoly.eval x := by
    intro c x
    simp only [hL_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_pow, ← map_pow]
    have hpow : ∀ m : ℕ, c ^ (q ^ m) = c := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
    rw [hpow r.1]
    ring
  have hL_zero_on_S : ∀ x : S, Lpoly.eval (x : K) = 0 := by
    intro x
    have hx := (bas.sum_repr x).symm
    rw [hx]
    have hcoe : ((∑ k : Fin ℓ, bas.repr x k • bas k : S) : K) =
        ∑ k : Fin ℓ, algebraMap (ZMod q) K (bas.repr x k) * (bas k : K) := by
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (bas.repr x k • (bas k : K)) = _
      rw [Algebra.smul_def]
    rw [hcoe]
    have hsum : ∀ (s : Finset (Fin ℓ)) (g : Fin ℓ → K),
        Lpoly.eval (∑ k ∈ s, g k) = ∑ k ∈ s, Lpoly.eval (g k) := by
      intro s g
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty, hL_eval]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [zero_pow (by positivity), mul_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, hL_add, ih, Finset.sum_insert ha]
    rw [hsum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hL_smul]
    have hbk : Lpoly.eval (bas k : K) = 0 := by
      rw [hL_eval]
      have hcomm := hw k
      convert hcomm using 1
      refine Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [hbk, mul_zero]
  have hL_eq_zero : Lpoly = 0 := by
    by_contra hLne
    have hsub : P.roots.toFinset ⊆ Lpoly.roots.toFinset := by
      intro x hx
      have hxS : x ∈ (S : Set K) := by rw [hS_eq]; exact hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hLne, Polynomial.IsRoot.def]
      exact hL_zero_on_S ⟨x, hxS⟩
    have hdeg_le : Lpoly.natDegree ≤ q ^ (ℓ - 1) := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ => ?_
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      rw [Polynomial.natDegree_X_pow]
      exact Nat.pow_le_pow_right (by omega) (Nat.le_sub_one_of_lt r.2)
    have hcard_le : q ^ ℓ ≤ q ^ (ℓ - 1) := by
      calc q ^ ℓ = P.roots.toFinset.card := hPcard.symm
        _ ≤ Lpoly.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Lpoly.roots.card := Multiset.toFinset_card_le _
        _ ≤ Lpoly.natDegree := Polynomial.card_roots' Lpoly
        _ ≤ q ^ (ℓ - 1) := hdeg_le
    have hlt : q ^ (ℓ - 1) < q ^ ℓ := Nat.pow_lt_pow_right hq2 (by omega)
    omega
  ext r
  have hc := congr_arg (fun p : Polynomial K => p.coeff (q ^ r.1)) hL_eq_zero
  simp only [Lpoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single r] at hc
  · simpa using hc
  · intro r' _ hr'
    have hne : q ^ r.1 ≠ q ^ r'.1 := fun h =>
      hr' (Fin.ext (Nat.pow_right_injective hq2 h).symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ r) h

private lemma p3_exists_moore_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) [Fact q.Prime] (π : Equiv.Perm ι) :
    let K := AlgebraicClosure (ZMod q)
    ∃ A : Matrix ι ι K,
      (∀ k i, (A k i) ^ q = A k (π i)) ∧
      (∀ w : ι → K, A.mulVec w = 0 → w = 0) := by
  classical
  let K := AlgebraicClosure (ZMod q)
  let setoid : Setoid ι := {
    r := π.SameCycle
    iseqv := ⟨Equiv.Perm.SameCycle.refl π, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  }
  let Orb := Quotient setoid
  let rep : Orb → ι := fun o => Quotient.out o
  have hrep_mem : ∀ i : ι, π.SameCycle (rep (Quotient.mk setoid i)) i := fun i =>
    Quotient.exact (Quotient.out_eq (Quotient.mk setoid i))
  have hper : ∀ x : ι, x ∈ Function.periodicPts (π : ι → ι) := by
    intro x
    refine Function.mk_mem_periodicPts (orderOf_pos π) ?_
    change (π : ι → ι)^[orderOf π] x = x
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.one_apply]
  let len : Orb → ℕ := fun o => Function.minimalPeriod (π : ι → ι) (rep o)
  have hlen_pos : ∀ o : Orb, 1 ≤ len o := fun o =>
    Function.minimalPeriod_pos_of_mem_periodicPts (hper (rep o))
  let basisFor : ∀ o : Orb, Fin (len o) → K := fun o =>
    Classical.choose (p3_exists_frob_cycle_basis q (len o) (hlen_pos o))
  have hbasis_pow : ∀ (o : Orb) (k : Fin (len o)), (basisFor o k) ^ (q ^ len o) = basisFor o k :=
    fun o => (Classical.choose_spec (p3_exists_frob_cycle_basis q (len o) (hlen_pos o))).1
  have hbasis_inv : ∀ (o : Orb) (w : Fin (len o) → K),
      (∀ k, ∑ r : Fin (len o), (basisFor o k) ^ (q ^ r.1) * w r = 0) → w = 0 :=
    fun o => (Classical.choose_spec (p3_exists_frob_cycle_basis q (len o) (hlen_pos o))).2
  have hpos_exists : ∀ i : ι, ∃ r : ℕ, r < len (Quotient.mk setoid i) ∧
      (π ^ r) (rep (Quotient.mk setoid i)) = i := by
    intro i
    rcases hrep_mem i with ⟨k, hk⟩
    let N := orderOf π
    have hN : 0 < N := orderOf_pos π
    let m : ℕ := (k + (k.natAbs * N : ℤ)).toNat
    have hm_coe : (m : ℤ) = k + (k.natAbs * N : ℤ) := by
      apply Int.toNat_of_nonneg
      have h1 : -(k.natAbs : ℤ) ≤ k := by omega
      have h2 : (k.natAbs : ℤ) ≤ (k.natAbs : ℤ) * (N : ℤ) := by
        exact le_mul_of_one_le_right (Int.natCast_nonneg _) (by omega)
      linarith
    have hm_eq : (π ^ m) (rep (Quotient.mk setoid i)) = i := by
      have hpow : (π ^ m : Equiv.Perm ι) = π ^ k := by
        rw [← zpow_natCast, hm_coe, zpow_add, mul_comm (k.natAbs : ℤ) (N : ℤ),
          zpow_mul, zpow_natCast, zpow_natCast, pow_orderOf_eq_one, one_pow, mul_one]
      rw [hpow, hk]
    let o := Quotient.mk setoid i
    have hlp : 0 < len o := hlen_pos o
    refine ⟨Nat.mod m (len o), Nat.mod_lt m hlp, ?_⟩
    have hiter : ∀ r, (π ^ r) (rep o) = (π : ι → ι)^[r] (rep o) := fun r => by
      simp [Equiv.Perm.coe_pow]
    rw [hiter] at hm_eq ⊢
    exact (Function.iterate_mod_minimalPeriod_eq (f := (π : ι → ι)) (x := rep o) (n := m)).trans hm_eq
  let pos : ι → ℕ := fun i => Classical.choose (hpos_exists i)
  have hpos_lt : ∀ i : ι, pos i < len (Quotient.mk setoid i) :=
    fun i => (Classical.choose_spec (hpos_exists i)).1
  have hpos_spec : ∀ i : ι, (π ^ pos i) (rep (Quotient.mk setoid i)) = i :=
    fun i => (Classical.choose_spec (hpos_exists i)).2
  have horb_pi : ∀ i : ι, Quotient.mk setoid (π i) = Quotient.mk setoid i := fun i =>
    Quotient.sound ⟨-1, by simp⟩
  have hpos_inj : ∀ (o : Orb) {r1 r2 : ℕ}, r1 < len o → r2 < len o →
      (π ^ r1) (rep o) = (π ^ r2) (rep o) → r1 = r2 := by
    intro o r1 r2 hr1 hr2 h
    have hiter : ∀ k, (π ^ k) (rep o) = (π : ι → ι)^[k] (rep o) := fun k => by
      simp [Equiv.Perm.coe_pow]
    rw [hiter, hiter] at h
    exact Function.iterate_injOn_Iio_minimalPeriod hr1 hr2 h
  let A : Matrix ι ι K := fun k i =>
    if Quotient.mk setoid k = Quotient.mk setoid i then
      (basisFor (Quotient.mk setoid k) ⟨pos k, hpos_lt k⟩) ^ (q ^ pos i)
    else 0
  refine ⟨A, ?_, ?_⟩
  · intro k i
    simp only [A, horb_pi i]
    split_ifs with h
    · let o := Quotient.mk setoid k
      have hi_orb : Quotient.mk setoid i = o := h.symm
      rw [← pow_mul, ← pow_succ]
      by_cases hlt : pos i + 1 < len (Quotient.mk setoid i)
      · have hpos_next : pos (π i) = pos i + 1 := by
          have h1 : (π ^ pos (π i)) (rep (Quotient.mk setoid i)) = π i := by
            have := hpos_spec (π i)
            rwa [horb_pi i] at this
          have h2 : (π ^ (pos i + 1)) (rep (Quotient.mk setoid i)) = π i := by
            rw [pow_succ', Equiv.Perm.mul_apply, hpos_spec i]
          exact hpos_inj (Quotient.mk setoid i) (by rw [← horb_pi i]; exact hpos_lt (π i)) hlt
            (h1.trans h2.symm)
        rw [hpos_next]
      · have heq : pos i + 1 = len (Quotient.mk setoid i) := by
          have := hpos_lt i
          omega
        have hpos_next : pos (π i) = 0 := by
          have h1 : (π ^ pos (π i)) (rep (Quotient.mk setoid i)) = π i := by
            have := hpos_spec (π i)
            rwa [horb_pi i] at this
          have h2 : (π ^ 0) (rep (Quotient.mk setoid i)) = π i := by
            have hper_eq : (π ^ len (Quotient.mk setoid i)) (rep (Quotient.mk setoid i)) =
                rep (Quotient.mk setoid i) := by
              rw [Equiv.Perm.coe_pow]
              exact Function.iterate_minimalPeriod
            rw [pow_zero, Equiv.Perm.one_apply, ← hper_eq, ← heq, pow_succ',
              Equiv.Perm.mul_apply, hpos_spec i]
          exact hpos_inj (Quotient.mk setoid i) (by rw [← horb_pi i]; exact hpos_lt (π i))
            (hlen_pos _) (h1.trans h2.symm)
        rw [hpos_next, pow_zero, pow_one, heq, hi_orb]
        exact hbasis_pow o ⟨pos k, hpos_lt k⟩
    · exact zero_pow (Fact.out : q.Prime).ne_zero
  · intro w hw
    funext i0
    let o := Quotient.mk setoid i0
    let w_o : Fin (len o) → K := fun r => w ((π ^ r.1) (rep o))
    have hwo_zero : w_o = 0 := by
      apply hbasis_inv o
      intro k
      let idx : ι := (π ^ k.1) (rep o)
      have hidx_orb : Quotient.mk setoid idx = o := by
        rw [← Quotient.out_eq o]
        apply Quotient.sound
        refine ⟨-(k.1 : ℤ), ?_⟩
        change (π ^ (-(k.1 : ℤ))) ((π ^ k.1) (rep o)) = rep o
        rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero,
          Equiv.Perm.one_apply]
      have hidx_pos : pos idx = k.1 := by
        have h1 : (π ^ pos idx) (rep o) = (π ^ k.1) (rep o) := by
          have := hpos_spec idx
          rwa [hidx_orb] at this
        exact hpos_inj o (by rw [← hidx_orb]; exact hpos_lt idx) k.2 h1
      have hrow := congr_fun hw idx
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
      have hsum_eq : ∑ i : ι, A idx i * w i =
          ∑ r : Fin (len o), (basisFor o k) ^ (q ^ r.1) * w_o r := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : ι => Quotient.mk setoid idx = Quotient.mk setoid i)]
        have hzero_out : ∑ i ∈ Finset.univ.filter
            (fun i : ι => ¬ (Quotient.mk setoid idx = Quotient.mk setoid i)), A idx i * w i = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Finset.mem_filter] at hi
          simp [A, hi.2]
        rw [hzero_out, add_zero]
        refine Finset.sum_bij (fun i hi => ⟨pos i, by
          have hoi : Quotient.mk setoid i = o := hidx_orb ▸ (Finset.mem_filter.mp hi).2.symm
          rw [← hoi]; exact hpos_lt i⟩) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_univ _
        · intro i1 hi1 i2 hi2 hval
          rw [Finset.mem_filter] at hi1 hi2
          have ho1 : Quotient.mk setoid i1 = o := hidx_orb ▸ hi1.2.symm
          have ho2 : Quotient.mk setoid i2 = o := hidx_orb ▸ hi2.2.symm
          have hv : pos i1 = pos i2 := congr_arg Fin.val hval
          calc i1 = (π ^ pos i1) (rep (Quotient.mk setoid i1)) := (hpos_spec i1).symm
            _ = (π ^ pos i1) (rep o) := by rw [ho1]
            _ = (π ^ pos i2) (rep o) := by rw [hv]
            _ = (π ^ pos i2) (rep (Quotient.mk setoid i2)) := by rw [ho2]
            _ = i2 := hpos_spec i2
        · intro r _
          let j : ι := (π ^ r.1) (rep o)
          have hj_orb : Quotient.mk setoid j = o := by
            rw [← Quotient.out_eq o]
            apply Quotient.sound
            refine ⟨-(r.1 : ℤ), ?_⟩
            change (π ^ (-(r.1 : ℤ))) ((π ^ r.1) (rep o)) = rep o
            rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero,
              Equiv.Perm.one_apply]
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_orb.trans hj_orb.symm⟩, ?_⟩
          apply Fin.ext
          dsimp
          have h1 : (π ^ pos j) (rep o) = (π ^ r.1) (rep o) := by
            have := hpos_spec j
            rwa [hj_orb] at this
          exact hpos_inj o (by rw [← hj_orb]; exact hpos_lt j) r.2 h1
        · intro i hi
          rw [Finset.mem_filter] at hi
          have hoi : Quotient.mk setoid i = o := hidx_orb ▸ hi.2.symm
          simp only [A, hi.2, ↓reduceIte, w_o]
          have hrep_eq : (π ^ pos i) (rep o) = i := by
            rw [← hoi]; exact hpos_spec i
          rw [hrep_eq]
          congr 2
          have heq_f : ∀ (o1 o2 : Orb) (he : o1 = o2) (k1 : Fin (len o1)) (k2 : Fin (len o2)),
              k1.1 = k2.1 → basisFor o1 k1 = basisFor o2 k2 := by
            rintro o1 _ rfl k1 k2 hk
            congr 1; exact Fin.ext hk
          exact heq_f _ _ hidx_orb ⟨pos idx, hpos_lt idx⟩ k hidx_pos
      rw [← hsum_eq]
      exact hrow
    have hval := congr_fun hwo_zero ⟨pos i0, hpos_lt i0⟩
    simp only [w_o, Pi.zero_apply] at hval
    rw [hpos_spec i0] at hval
    exact hval

end MooreMatrix

section SeparatingVector

private lemma p3_exists_separating_frob_vec {ι Γ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Γ] [DecidableEq Γ]
    (hι : 1 ≤ Fintype.card ι)
    (q : ℕ) [Fact q.Prime]
    (hq : Fintype.card Γ * (Fintype.card Γ - 1) / 2 < q)
    (π : Equiv.Perm ι)
    (r : Γ → ι → AlgebraicClosure (RatFunc (AlgebraicClosure (ZMod q))))
    (hr_inj : Function.Injective r) :
    let K := AlgebraicClosure (ZMod q)
    let L := AlgebraicClosure (RatFunc K)
    let algKL : K →+* L := (algebraMap (RatFunc K) L).comp RatFunc.C
    ∃ u : ι → K,
      (∀ i, (u i) ^ q = u (π i)) ∧
      Function.Injective (fun μ : Γ => ∑ i : ι, algKL (u i) * r μ i) := by
  classical
  let K := AlgebraicClosure (ZMod q)
  let L := AlgebraicClosure (RatFunc K)
  let algKL : K →+* L := (algebraMap (RatFunc K) L).comp RatFunc.C
  let algqL : ZMod q →+* L := algKL.comp (algebraMap (ZMod q) K)
  obtain ⟨A, hAfrob, hAker⟩ := p3_exists_moore_matrix q π
  have hAdet : A.det ≠ 0 := by
    intro hdet
    have hbot : LinearMap.ker A.mulVecLin ≠ ⊥ := by
      rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet
      rcases hdet with ⟨v, hv_ne, hv_zero⟩
      intro hbot
      have : v ∈ LinearMap.ker A.mulVecLin := hv_zero
      rw [hbot, Submodule.mem_bot] at this
      exact hv_ne this
    obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    exact hv_ne (hAker v hv_ker)
  let AL : Matrix ι ι L := A.map algKL
  have hALdet : AL.det ≠ 0 := by
    have hdet_eq : AL.det = algKL A.det := (RingHom.map_det algKL A).symm
    rw [hdet_eq]
    exact fun h0 => hAdet (RingHom.injective algKL (by simpa using h0))
  have hALker : ∀ w : ι → L, AL.mulVec w = 0 → w = 0 := by
    intro w hw
    by_contra hwne
    exact hALdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hwne, hw⟩)
  let badPair : Finset Γ → Finset (ι → ZMod q) := fun s =>
    Finset.univ.filter fun c =>
      ∃ μ1 ∈ s, ∃ μ2 ∈ s, μ1 ≠ μ2 ∧
        ∑ k : ι, algqL (c k) * (AL.mulVec (fun i => r μ1 i - r μ2 i) k) = 0
  have hbad_card : ∀ s ∈ (Finset.univ : Finset Γ).powersetCard 2,
      (badPair s).card ≤ q ^ (Fintype.card ι - 1) := by
    intro s hs
    rw [Finset.mem_powersetCard] at hs
    rcases Finset.card_eq_two.mp hs.2 with ⟨μ1, μ2, hne, rfl⟩
    let v : ι → L := AL.mulVec (fun i => r μ1 i - r μ2 i)
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hdiff0 := hALker _ hv0
      apply hne
      apply hr_inj
      funext i
      exact sub_eq_zero.mp (congr_fun hdiff0 i)
    obtain ⟨k0, hk0⟩ : ∃ k0 : ι, v k0 ≠ 0 := Function.ne_iff.mp hv_ne
    let proj : (ι → ZMod q) → ({k : ι // k ≠ k0} → ZMod q) := fun c k => c k.1
    have hproj_inj : Set.InjOn proj (badPair {μ1, μ2}) := by
      intro c1 hc1 c2 hc2 hpeq
      have hlin : ∀ c ∈ badPair {μ1, μ2}, ∑ k : ι, algqL (c k) * v k = 0 := by
        intro c hc
        rw [Finset.mem_filter] at hc
        rcases hc.2 with ⟨a, ha, b, hb, hab, heq⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact absurd (ha.trans hb.symm) hab
        · rw [ha, hb] at heq; exact heq
        · rw [ha, hb] at heq
          have hneg : AL.mulVec (fun i => r μ2 i - r μ1 i) = -v := by
            funext k
            simp only [v, Matrix.mulVec, dotProduct, Pi.neg_apply, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hneg] at heq
          have : -(∑ k : ι, algqL (c k) * v k) = 0 := by
            rw [← Finset.sum_neg_distrib]
            convert heq using 1
            refine Finset.sum_congr rfl fun k _ => by simp
          exact neg_eq_zero.mp this
        · exact absurd (ha.trans hb.symm) hab
      have h1 := hlin c1 hc1
      have h2 := hlin c2 hc2
      funext k
      by_cases hk : k = k0
      · rw [hk]
        have hdiff : ∑ j : ι, algqL (c1 j - c2 j) * v j = 0 := by
          have : ∑ j : ι, algqL (c1 j - c2 j) * v j =
              (∑ j : ι, algqL (c1 j) * v j) - (∑ j : ι, algqL (c2 j) * v j) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by rw [map_sub]; ring
          rw [this, h1, h2, sub_self]
        rw [Finset.sum_eq_single k0] at hdiff
        · have hc0 : algqL (c1 k0 - c2 k0) = 0 := (mul_eq_zero.mp hdiff).resolve_right hk0
          exact sub_eq_zero.mp (RingHom.injective algqL (by simpa using hc0))
        · intro j _ hj
          have : c1 j = c2 j := congr_fun hpeq ⟨j, hj⟩
          simp [this]
        · intro h; exact absurd (Finset.mem_univ k0) h
      · exact congr_fun hpeq ⟨k, hk⟩
    calc (badPair {μ1, μ2}).card
        = ((badPair {μ1, μ2}).image proj).card := (Finset.card_image_of_injOn hproj_inj).symm
      _ ≤ (Finset.univ : Finset ({k : ι // k ≠ k0} → ZMod q)).card := Finset.card_le_univ _
      _ = q ^ (Fintype.card ι - 1) := by
          rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl,
            Fintype.card_subtype_eq]
  let badAll : Finset (ι → ZMod q) :=
    ((Finset.univ : Finset Γ).powersetCard 2).biUnion badPair
  have hbadAll_lt : badAll.card < (Finset.univ : Finset (ι → ZMod q)).card := by
    have h1 : badAll.card ≤ ((Finset.univ : Finset Γ).powersetCard 2).card *
        q ^ (Fintype.card ι - 1) := by
      calc badAll.card ≤ ∑ s ∈ (Finset.univ : Finset Γ).powersetCard 2, (badPair s).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ (Finset.univ : Finset Γ).powersetCard 2, q ^ (Fintype.card ι - 1) :=
            Finset.sum_le_sum hbad_card
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    have h2 : ((Finset.univ : Finset Γ).powersetCard 2).card =
        Fintype.card Γ * (Fintype.card Γ - 1) / 2 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Nat.choose_two_right]
    have h3 : (Finset.univ : Finset (ι → ZMod q)).card = q ^ (Fintype.card ι) := by
      rw [Finset.card_univ, Fintype.card_fun, ZMod.card]
    have hqpow : 0 < q ^ (Fintype.card ι - 1) :=
      Nat.pow_pos (Fact.out : q.Prime).pos
    calc badAll.card
        ≤ (Fintype.card Γ * (Fintype.card Γ - 1) / 2) * q ^ (Fintype.card ι - 1) := h2 ▸ h1
      _ < q * q ^ (Fintype.card ι - 1) := Nat.mul_lt_mul_of_pos_right hq hqpow
      _ = q ^ (Fintype.card ι) := by
          rw [← pow_succ', Nat.sub_add_cancel hι]
      _ = (Finset.univ : Finset (ι → ZMod q)).card := h3.symm
  have hne : (Finset.univ \ badAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.univ ⊆ badAll := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨c, hc⟩ := hne
  rw [Finset.mem_sdiff] at hc
  let u : ι → K := fun i => ∑ k : ι, algebraMap (ZMod q) K (c k) * A k i
  refine ⟨u, ?_, ?_⟩
  · intro i
    have : CharP K q := charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod q) K)) q
    change (∑ k : ι, algebraMap (ZMod q) K (c k) * A k i) ^ q = _
    rw [p3_sum_pow_char q]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← map_pow, ZMod.pow_card, hAfrob k i]
  · intro μ1 μ2 heq
    by_contra hne
    apply hc.2
    rw [Finset.mem_biUnion]
    refine ⟨{μ1, μ2}, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hne⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, μ1, Finset.mem_insert_self _ _, μ2,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hne, ?_⟩
      have hre : ∑ k : ι, algqL (c k) * (AL.mulVec (fun i => r μ1 i - r μ2 i) k) =
          (∑ i : ι, algKL (u i) * r μ1 i) - (∑ i : ι, algKL (u i) * r μ2 i) := by
        simp only [u, AL, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
          Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun k _ => ?_
        change algKL (algebraMap (ZMod q) K (c k)) * (algKL (A k i) * (r μ1 i - r μ2 i)) = _
        ring
      dsimp only at heq
      rw [hre, heq, sub_self]

end SeparatingVector

section BiSymmetricVieta

private lemma p3_isHomogeneous_esymm {R : Type*} [CommSemiring R] (m k : ℕ) :
    (MvPolynomial.esymm (Fin m) R k).IsHomogeneous k := by
  rw [MvPolynomial.esymm]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
  rw [Finset.mem_powersetCard] at hs
  have hprod : (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin m) R)).IsHomogeneous
      (∑ _i ∈ s, 1) :=
    MvPolynomial.IsHomogeneous.prod s _ (fun _ => 1) (fun i _ => MvPolynomial.isHomogeneous_X R i)
  simpa [hs.2] using hprod

private lemma p3_isHomogeneous_esymmAlgHomMonomial {R : Type*} [CommSemiring R] (m : ℕ)
    (t : Fin m →₀ ℕ) (r : R) :
    (MvPolynomial.esymmAlgHomMonomial (Fin m) t r).IsHomogeneous
      (∑ i : Fin m, (i.1 + 1) * t i) := by
  rw [MvPolynomial.esymmAlgHomMonomial, MvPolynomial.esymmAlgHom_apply,
    MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  apply MvPolynomial.IsHomogeneous.C_mul
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  exact MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun i => (i.1 + 1) * t i) fun i _ =>
    (p3_isHomogeneous_esymm m (i.1 + 1)).pow (t i)

private lemma p3_esymm_weighted_deg_le {R : Type*} [CommRing R] (m D : ℕ)
    (q : MvPolynomial (Fin m) R)
    (hdeg : ((MvPolynomial.esymmAlgHom (Fin m) R m q).val).totalDegree ≤ D) :
    ∀ t ∈ q.support, ∑ i : Fin m, (i.1 + 1) * t i ≤ D := by
  classical
  let wt : (Fin m →₀ ℕ) → ℕ := fun t => ∑ i : Fin m, (i.1 + 1) * t i
  let p : MvPolynomial (Fin m) R := (MvPolynomial.esymmAlgHom (Fin m) R m q).val
  let Kset : Finset ℕ := q.support.image wt
  let qPart : ℕ → MvPolynomial (Fin m) R := fun k =>
    ∑ t ∈ q.support.filter (fun t => wt t = k), MvPolynomial.monomial t (q.coeff t)
  have hq_sum : q = ∑ k ∈ Kset, qPart k := by
    conv_lhs => rw [q.as_sum]
    rw [Finset.sum_fiberwise_of_maps_to (g := wt) (fun t ht => Finset.mem_image_of_mem wt ht)]
  let pPart : ℕ → MvPolynomial (Fin m) R := fun k =>
    (MvPolynomial.esymmAlgHom (Fin m) R m (qPart k)).val
  have hp_hom : ∀ k, (pPart k).IsHomogeneous k := by
    intro k
    simp only [pPart, qPart, map_sum, AddSubmonoidClass.coe_finsetSum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun t ht => ?_
    rw [Finset.mem_filter] at ht
    rw [← ht.2]
    exact p3_isHomogeneous_esymmAlgHomMonomial m t (q.coeff t)
  have hp_sum : p = ∑ k ∈ Kset, pPart k := by
    change (MvPolynomial.esymmAlgHom (Fin m) R m q).val = _
    conv_lhs => rw [hq_sum]
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
  intro t ht
  by_contra hgt
  push Not at hgt
  let k := wt t
  have hk_mem : k ∈ Kset := Finset.mem_image_of_mem wt ht
  have hpPart_zero : pPart k = 0 := by
    ext a
    rw [AddMonoidAlgebra.coeff_zero]
    by_cases ha : a.degree = k
    · have hp_a_zero : p.coeff a = 0 := by
        by_contra hne
        have hle : a.degree ≤ p.totalDegree := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
        have hpd : p.totalDegree ≤ D := hdeg
        have hkt : k = ∑ i : Fin m, (i.1 + 1) * t i := rfl
        omega
      rw [hp_sum, MvPolynomial.coeff_sum] at hp_a_zero
      rw [Finset.sum_eq_single k] at hp_a_zero
      · exact hp_a_zero
      · intro j _ hjk
        exact (hp_hom j).coeff_eq_zero (by omega)
      · intro h; exact absurd hk_mem h
    · exact (hp_hom k).coeff_eq_zero ha
  have hqPart_zero : qPart k = 0 := by
    apply MvPolynomial.esymmAlgHom_fin_injective R (le_refl m)
    apply Subtype.ext
    simpa [pPart] using hpPart_zero
  have hct := congr_arg (fun f : MvPolynomial (Fin m) R => f.coeff t) hqPart_zero
  simp only [qPart, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    AddMonoidAlgebra.coeff_zero] at hct
  rw [Finset.sum_eq_single t] at hct
  · simp only [↓reduceIte] at hct
    exact (MvPolynomial.mem_support_iff.mp ht) hct
  · intro t' _ ht'
    simp [ht']
  · intro hnot
    exact absurd (Finset.mem_filter.mpr (show t ∈ q.support ∧ wt t = k from ⟨ht, rfl⟩)) hnot

private lemma p3_map_esymmAlgHom {R S : Type*} [CommSemiring R] [CommSemiring S]
    (m : ℕ) (φ : R →+* S) (g : MvPolynomial (Fin m) R) :
    MvPolynomial.map φ (MvPolynomial.esymmAlgHom (Fin m) R m g).val =
      (MvPolynomial.esymmAlgHom (Fin m) S m (MvPolynomial.map φ g)).val := by
  simp only [MvPolynomial.esymmAlgHom_apply, MvPolynomial.aeval_def]
  rw [MvPolynomial.hom_eval₂, MvPolynomial.eval₂_map]
  congr 1
  · ext r; simp
  · funext i; exact MvPolynomial.map_esymm (Fin m) R (i.1 + 1) φ

private lemma p3_sumAlgEquiv_coeff {k : Type*} [CommRing k] {n m : ℕ}
    (f : MvPolynomial (Fin n ⊕ Fin m) k) (a : Fin n →₀ ℕ) (b : Fin m →₀ ℕ) :
    ((MvPolynomial.sumAlgEquiv k (Fin n) (Fin m) f).coeff a).coeff b =
      f.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial d r =>
    let p := Finsupp.sumFinsuppEquivProdFinsupp d
    have hd : d = Finsupp.sumFinsuppEquivProdFinsupp.symm (p.1, p.2) :=
      (Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply d).symm
    have hmon : MvPolynomial.sumAlgEquiv k (Fin n) (Fin m) (MvPolynomial.monomial d r) =
        MvPolynomial.monomial p.1 (MvPolynomial.monomial p.2 r) := by
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.sumAlgEquiv_C_inl,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type, map_mul,
        map_prod, map_prod]
      simp only [map_pow, MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.sumAlgEquiv_X_inr]
      rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
      simp only [map_pow]
      have h1 : ∀ x : Fin n, d (Sum.inl x) = p.1 x := fun _ => rfl
      have h2 : ∀ y : Fin m, d (Sum.inr y) = p.2 y := fun _ => rfl
      simp_rw [h1, h2]
      ring
    rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h1 : p.1 = a
    · subst h1
      simp only [↓reduceIte, MvPolynomial.coeff_monomial]
      by_cases h2 : p.2 = b
      · subst h2
        rw [← hd]
        simp
      · have hdne : d ≠ Finsupp.sumFinsuppEquivProdFinsupp.symm (p.1, b) := by
          intro heq
          apply h2
          have := congr_arg (fun x => (Finsupp.sumFinsuppEquivProdFinsupp x).2) heq
          simpa [p] using this
        simp only [h2, hdne, ↓reduceIte]
    · have hdne : d ≠ Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b) := by
        intro heq
        apply h1
        have := congr_arg (fun x => (Finsupp.sumFinsuppEquivProdFinsupp x).1) heq
        simpa [p] using this
      simp only [h1, hdne, ↓reduceIte]
      simp
  | add f1 f2 ih1 ih2 =>
    simp [map_add, ih1, ih2]

private lemma p3_sumAlgEquiv_rename_left {k : Type*} [CommRing k] {n m : ℕ}
    (σ : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n ⊕ Fin m) k) :
    MvPolynomial.sumAlgEquiv k (Fin n) (Fin m)
        (MvPolynomial.rename (Equiv.sumCongr σ (Equiv.refl (Fin m))) f) =
      MvPolynomial.rename σ (MvPolynomial.sumAlgEquiv k (Fin n) (Fin m) f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f1 f2 ih1 ih2 => simp [map_add, ih1, ih2]
  | mul_X p x ih =>
    cases x with
    | inl i => simp [map_mul, ih]
    | inr j => simp [map_mul, ih]

private lemma p3_sumAlgEquiv_rename_right {k : Type*} [CommRing k] {n m : ℕ}
    (τ : Equiv.Perm (Fin m)) (f : MvPolynomial (Fin n ⊕ Fin m) k) :
    MvPolynomial.sumAlgEquiv k (Fin n) (Fin m)
        (MvPolynomial.rename (Equiv.sumCongr (Equiv.refl (Fin n)) τ) f) =
      MvPolynomial.map (MvPolynomial.rename τ).toRingHom
        (MvPolynomial.sumAlgEquiv k (Fin n) (Fin m) f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f1 f2 ih1 ih2 => simp [map_add, ih1, ih2]
  | mul_X p x ih =>
    cases x with
    | inl i => simp [map_mul, ih]
    | inr j => simp [map_mul, ih]

private lemma p3_bisym_vieta_poly {k : Type*} [CommRing k] {n m D : ℕ}
    (f : MvPolynomial (Fin n ⊕ Fin m) k)
    (hf_symL : ∀ σ : Equiv.Perm (Fin n),
      MvPolynomial.rename (Equiv.sumCongr σ (Equiv.refl (Fin m))) f = f)
    (hf_symR : ∀ τ : Equiv.Perm (Fin m),
      MvPolynomial.rename (Equiv.sumCongr (Equiv.refl (Fin n)) τ) f = f)
    (hf_deg : f.totalDegree ≤ D)
    (pG : Fin n → Polynomial k) (hpG : ∀ i, (pG i).natDegree ≤ 1)
    (pH : Fin m → Polynomial k) (hpH : ∀ j, (pH j).natDegree ≤ 1) :
    ∃ Q : Polynomial k,
      Q.natDegree ≤ D ∧
      ∀ {S : Type} [CommRing S] (φ : k →+* S) (t : S)
        (ρG : Fin n → S) (ρH : Fin m → S),
        (∀ i : Fin n,
          MvPolynomial.eval₂ φ ρG (MvPolynomial.esymm (Fin n) k (i.1 + 1)) =
            Polynomial.eval₂ φ t (pG i)) →
        (∀ j : Fin m,
          MvPolynomial.eval₂ φ ρH (MvPolynomial.esymm (Fin m) k (j.1 + 1)) =
            Polynomial.eval₂ φ t (pH j)) →
        Polynomial.eval₂ φ t Q = MvPolynomial.eval₂ φ (Sum.elim ρG ρH) f := by
  classical
  let R2 := MvPolynomial (Fin m) k
  let f1 : MvPolynomial (Fin n) R2 := MvPolynomial.sumAlgEquiv k (Fin n) (Fin m) f
  have hf1_sym : f1.IsSymmetric := by
    intro σ
    rw [← p3_sumAlgEquiv_rename_left, hf_symL σ]
  let g1 : MvPolynomial (Fin n) R2 :=
    (MvPolynomial.esymmAlgEquiv (Fin n) R2 (Fintype.card_fin n)).symm ⟨f1, hf1_sym⟩
  have hg1_spec : (MvPolynomial.esymmAlgHom (Fin n) R2 n g1).val = f1 := by
    have h := (MvPolynomial.esymmAlgEquiv (Fin n) R2 (Fintype.card_fin n)).apply_symm_apply ⟨f1, hf1_sym⟩
    exact congr_arg Subtype.val h
  have hg1_coeff_sym : ∀ t : Fin n →₀ ℕ, (g1.coeff t).IsSymmetric := by
    intro t τ
    let ρ : R2 →+* R2 := (MvPolynomial.rename τ).toRingHom
    have hmap : MvPolynomial.map ρ g1 = g1 := by
      apply MvPolynomial.esymmAlgHom_fin_injective R2 (le_refl n)
      apply Subtype.ext
      rw [← p3_map_esymmAlgHom n ρ g1, hg1_spec]
      change MvPolynomial.map (MvPolynomial.rename τ).toRingHom f1 = f1
      rw [← p3_sumAlgEquiv_rename_right, hf_symR τ]
    have hc := congr_arg (fun p : MvPolynomial (Fin n) R2 => p.coeff t) hmap
    simpa [ρ, MvPolynomial.coeff_map] using hc
  let proj : (Fin m →₀ ℕ) → MvPolynomial (Fin n) R2 → MvPolynomial (Fin n) k := fun b p =>
    ∑ a ∈ p.support, MvPolynomial.monomial a ((p.coeff a).coeff b)
  have hproj_coeff : ∀ b p a, (proj b p).coeff a = (p.coeff a).coeff b := by
    intro b p a
    simp only [proj, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases ha : a ∈ p.support
    · rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ hne; simp [hne]
      · intro h; exact absurd ha h
    · rw [Finset.sum_eq_zero]
      · rw [MvPolynomial.notMem_support_iff.mp ha]
        simp
      · intro a' ha'
        have hne : a' ≠ a := fun h => ha (h ▸ ha')
        simp [hne]
  have hproj_sum : ∀ (b : Fin m →₀ ℕ) (s : Finset (Fin n →₀ ℕ))
      (h : (Fin n →₀ ℕ) → MvPolynomial (Fin n) R2), proj b (∑ x ∈ s, h x) = ∑ x ∈ s, proj b (h x) := by
    intro b s h
    ext a
    simp only [hproj_coeff, MvPolynomial.coeff_sum]
    change (∑ x ∈ s, (h x).coeff a).coeff b = _
    rw [MvPolynomial.coeff_sum]
  have hproj_esymm : ∀ b : Fin m →₀ ℕ,
      proj b ((MvPolynomial.esymmAlgHom (Fin n) R2 n g1).val) =
        (MvPolynomial.esymmAlgHom (Fin n) k n (proj b g1)).val := by
    intro b
    conv_lhs => rw [g1.as_sum]
    conv_rhs => rw [(proj b g1).as_sum]
    simp only [map_sum, AddSubmonoidClass.coe_finsetSum]
    rw [hproj_sum]
    have hterm : ∀ (t : Fin n →₀ ℕ) (r : R2),
        proj b (MvPolynomial.esymmAlgHomMonomial (Fin n) t r) =
          MvPolynomial.esymmAlgHomMonomial (Fin n) t (r.coeff b) := by
      intro t r
      have h1 : MvPolynomial.esymmAlgHomMonomial (Fin n) t r =
          MvPolynomial.C r *
            MvPolynomial.map (MvPolynomial.C : k →+* R2)
              (MvPolynomial.esymmAlgHomMonomial (Fin n) t (1 : k)) := by
        rw [MvPolynomial.esymmAlgHomMonomial, MvPolynomial.esymmAlgHomMonomial,
          p3_map_esymmAlgHom n (MvPolynomial.C : k →+* R2),
          MvPolynomial.map_monomial, map_one, MvPolynomial.esymmAlgHom_apply,
          MvPolynomial.esymmAlgHom_apply, MvPolynomial.aeval_monomial,
          MvPolynomial.aeval_monomial, map_one, one_mul, MvPolynomial.algebraMap_eq]
      have h2 : MvPolynomial.esymmAlgHomMonomial (Fin n) t (r.coeff b) =
          MvPolynomial.C (r.coeff b) * MvPolynomial.esymmAlgHomMonomial (Fin n) t (1 : k) := by
        rw [MvPolynomial.esymmAlgHomMonomial, MvPolynomial.esymmAlgHomMonomial,
          MvPolynomial.esymmAlgHom_apply, MvPolynomial.esymmAlgHom_apply,
          MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, map_one, one_mul,
          MvPolynomial.algebraMap_eq]
      rw [h1, h2]
      ext a
      rw [hproj_coeff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_map, mul_comm r, MvPolynomial.coeff_C_mul, mul_comm]
    have hL : ∑ t ∈ g1.support, proj b (MvPolynomial.esymmAlgHom (Fin n) R2 n
        (MvPolynomial.monomial t (g1.coeff t))).val =
        ∑ t ∈ g1.support, MvPolynomial.esymmAlgHomMonomial (Fin n) t ((g1.coeff t).coeff b) :=
      Finset.sum_congr rfl fun t _ => hterm t (g1.coeff t)
    rw [hL]
    have hsub : (proj b g1).support ⊆ g1.support := by
      intro t ht
      rw [MvPolynomial.mem_support_iff, hproj_coeff] at ht
      rw [MvPolynomial.mem_support_iff]
      intro h0
      rw [h0, AddMonoidAlgebra.coeff_zero] at ht
      exact ht rfl
    symm
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [hproj_coeff]; rfl
    · intro t _ hnot
      rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero, map_zero]
      rfl
  have hsum_deg_eq : ∀ (a : Fin n →₀ ℕ) (b : Fin m →₀ ℕ),
      (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)).degree = a.degree + b.degree := by
    intro a b
    change (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)).sum (fun _ e => e) =
      a.sum (fun _ e => e) + b.sum (fun _ e => e)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
      Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
    rfl
  have hwt_deg : ∀ (t : Fin n →₀ ℕ) (b : Fin m →₀ ℕ),
      (g1.coeff t).coeff b ≠ 0 →
      (∑ i : Fin n, (i.1 + 1) * t i) + b.degree ≤ D := by
    intro t b hne
    have hpb_eq : (MvPolynomial.esymmAlgHom (Fin n) k n (proj b g1)).val = proj b f1 := by
      rw [← hproj_esymm b, hg1_spec]
    have hb_le : b.degree ≤ D := by
      by_contra hgt
      push Not at hgt
      have hpf0 : proj b f1 = 0 := by
        ext a
        rw [hproj_coeff, AddMonoidAlgebra.coeff_zero, p3_sumAlgEquiv_coeff]
        by_contra hfne
        have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hfne)
        have hdeg_eq := hsum_deg_eq a b
        have : (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)).degree ≤ f.totalDegree := hle
        omega
      have hpg0 : proj b g1 = 0 := by
        apply MvPolynomial.esymmAlgHom_fin_injective k (le_refl n)
        apply Subtype.ext
        simpa [hpb_eq] using hpf0
      have := congr_arg (fun p : MvPolynomial (Fin n) k => p.coeff t) hpg0
      rw [hproj_coeff, AddMonoidAlgebra.coeff_zero] at this
      exact hne this
    have hpf_deg : (proj b f1).totalDegree ≤ D - b.degree := by
      rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
      intro a ha
      rw [MvPolynomial.mem_support_iff, hproj_coeff, p3_sumAlgEquiv_coeff] at ha
      have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr ha)
      have hdeg_eq := hsum_deg_eq a b
      have : (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)).degree ≤ f.totalDegree := hle
      have ha_sum : a.sum (fun _ e => e) = a.degree := rfl
      rw [ha_sum]
      omega
    have ht_mem : t ∈ (proj b g1).support := by
      rw [MvPolynomial.mem_support_iff, hproj_coeff]
      exact hne
    have hwt := p3_esymm_weighted_deg_le n (D - b.degree) (proj b g1) (by rw [hpb_eq]; exact hpf_deg) t ht_mem
    omega
  let hCoeff : (Fin n →₀ ℕ) → MvPolynomial (Fin m) k := fun t =>
    (MvPolynomial.esymmAlgEquiv (Fin m) k (Fintype.card_fin m)).symm ⟨g1.coeff t, hg1_coeff_sym t⟩
  have hhCoeff_spec : ∀ t, (MvPolynomial.esymmAlgHom (Fin m) k m (hCoeff t)).val = g1.coeff t := by
    intro t
    have h := (MvPolynomial.esymmAlgEquiv (Fin m) k (Fintype.card_fin m)).apply_symm_apply
      ⟨g1.coeff t, hg1_coeff_sym t⟩
    exact congr_arg Subtype.val h
  let Q : Polynomial k :=
    ∑ t ∈ g1.support,
      (MvPolynomial.eval₂ Polynomial.C pH (hCoeff t)) * ∏ i : Fin n, (pG i) ^ (t i)
  refine ⟨Q, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t ht => ?_
    refine le_trans (Polynomial.natDegree_mul_le) ?_
    have hprodG : (∏ i : Fin n, (pG i) ^ (t i)).natDegree ≤ ∑ i : Fin n, (i.1 + 1) * t i := by
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      refine Finset.sum_le_sum fun i _ => ?_
      refine le_trans (Polynomial.natDegree_pow_le) ?_
      calc t i * (pG i).natDegree ≤ t i * 1 := Nat.mul_le_mul_left _ (hpG i)
        _ = t i := mul_one _
        _ ≤ (i.1 + 1) * t i := Nat.le_mul_of_pos_left _ (Nat.succ_pos i.1)
    have hdeg_ct : (g1.coeff t).totalDegree ≤ D - ∑ i : Fin n, (i.1 + 1) * t i := by
      rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
      intro b hb
      have hle := hwt_deg t b (MvPolynomial.mem_support_iff.mp hb)
      have hb_sum : b.sum (fun _ e => e) = b.degree := rfl
      rw [hb_sum]
      omega
    have hdeg_ht : (MvPolynomial.eval₂ Polynomial.C pH (hCoeff t)).natDegree ≤
        D - ∑ i : Fin n, (i.1 + 1) * t i := by
      rw [MvPolynomial.eval₂_eq']
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      have hws : ∑ j : Fin m, (j.1 + 1) * s j ≤ (g1.coeff t).totalDegree :=
        p3_esymm_weighted_deg_le m (g1.coeff t).totalDegree (hCoeff t)
          (by rw [hhCoeff_spec t]) s hs
      have hsum_le : ∑ j : Fin m, ((pH j) ^ (s j)).natDegree ≤ ∑ j : Fin m, (j.1 + 1) * s j := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine le_trans (Polynomial.natDegree_pow_le) ?_
        calc s j * (pH j).natDegree ≤ s j * 1 := Nat.mul_le_mul_left _ (hpH j)
          _ = s j := mul_one _
          _ ≤ (j.1 + 1) * s j := Nat.le_mul_of_pos_left _ (Nat.succ_pos j.1)
      omega
    have hwt_le_D : ∑ i : Fin n, (i.1 + 1) * t i ≤ D := by
      have hne_ct : g1.coeff t ≠ 0 := MvPolynomial.mem_support_iff.mp ht
      obtain ⟨b, hb⟩ := MvPolynomial.support_nonempty.mpr hne_ct
      have := hwt_deg t b (MvPolynomial.mem_support_iff.mp hb)
      omega
    omega
  · intro S _ φ t ρG ρH hρG hρH
    let evT : Polynomial k →+* S := Polynomial.eval₂RingHom φ t
    have hev_Q : Polynomial.eval₂ φ t Q = evT Q := rfl
    rw [hev_Q]
    simp only [Q, map_sum, map_mul, map_prod, map_pow]
    have h1 : ∀ u ∈ g1.support,
        evT (MvPolynomial.eval₂ Polynomial.C pH (hCoeff u)) =
          MvPolynomial.eval₂ φ ρH (g1.coeff u) := by
      intro u _
      rw [← hhCoeff_spec u, MvPolynomial.esymmAlgHom_apply, MvPolynomial.aeval_def]
      rw [MvPolynomial.hom_eval₂]
      have hcomp : evT.comp Polynomial.C = φ := by
        ext r; simp [evT]
      rw [hcomp]
      change _ = MvPolynomial.eval₂Hom φ ρH _
      rw [MvPolynomial.hom_eval₂]
      congr 1
      · ext r; simp
      · funext j
        exact (hρH j).symm
    have h2 : ∑ u ∈ g1.support,
        evT (MvPolynomial.eval₂ Polynomial.C pH (hCoeff u)) * ∏ i : Fin n, (evT (pG i)) ^ (u i) =
        ∑ u ∈ g1.support,
          MvPolynomial.eval₂ φ ρH (g1.coeff u) *
            ∏ i : Fin n, (MvPolynomial.eval₂ φ ρG (MvPolynomial.esymm (Fin n) k (i.1 + 1))) ^ (u i) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [h1 u hu]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      change Polynomial.eval₂ φ t (pG i) ^ (u i) = _
      rw [← hρG i]
    rw [h2]
    let evR2 : R2 →+* S := MvPolynomial.eval₂Hom φ ρH
    have h3 : ∑ u ∈ g1.support,
        evR2 (g1.coeff u) *
          ∏ i : Fin n, (MvPolynomial.eval₂ φ ρG (MvPolynomial.esymm (Fin n) k (i.1 + 1))) ^ (u i) =
        MvPolynomial.eval₂ evR2 (fun i : Fin n => MvPolynomial.eval₂ φ ρG (MvPolynomial.esymm (Fin n) k (i.1 + 1))) g1 := by
      rw [MvPolynomial.eval₂_eq']
    change ∑ u ∈ g1.support,
        evR2 (g1.coeff u) *
          ∏ i : Fin n, (MvPolynomial.eval₂ φ ρG (MvPolynomial.esymm (Fin n) k (i.1 + 1))) ^ (u i) = _
    rw [h3]
    have h4 : MvPolynomial.eval₂ evR2
        (fun i : Fin n => MvPolynomial.eval₂ φ ρG (MvPolynomial.esymm (Fin n) k (i.1 + 1))) g1 =
        MvPolynomial.eval₂ evR2 ρG f1 := by
      rw [← hg1_spec, MvPolynomial.esymmAlgHom_apply, MvPolynomial.aeval_def]
      change _ = MvPolynomial.eval₂Hom evR2 ρG _
      rw [MvPolynomial.hom_eval₂]
      congr 1
      · apply RingHom.ext; intro r; simp
      · funext i
        have hes : MvPolynomial.esymm (Fin n) R2 (i.1 + 1) =
            MvPolynomial.map MvPolynomial.C (MvPolynomial.esymm (Fin n) k (i.1 + 1)) :=
          (MvPolynomial.map_esymm (Fin n) k (i.1 + 1) MvPolynomial.C).symm
        change MvPolynomial.eval₂ φ ρG (MvPolynomial.esymm (Fin n) k (i.1 + 1)) =
          MvPolynomial.eval₂ evR2 ρG (MvPolynomial.esymm (Fin n) R2 (i.1 + 1))
        rw [hes, MvPolynomial.eval₂_map]
        congr 1
        apply RingHom.ext; intro r
        change φ r = MvPolynomial.eval₂ φ ρH (MvPolynomial.C r)
        exact (MvPolynomial.eval₂_C φ ρH r).symm
    rw [h4]
    have h5_all : ∀ p : MvPolynomial (Fin n ⊕ Fin m) k,
        MvPolynomial.eval₂ evR2 ρG (MvPolynomial.sumAlgEquiv k (Fin n) (Fin m) p) =
          MvPolynomial.eval₂ φ (Sum.elim ρG ρH) p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C r =>
        simp only [MvPolynomial.sumAlgEquiv_C_inl, MvPolynomial.eval₂_C]
        exact MvPolynomial.eval₂_C φ ρH r
      | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
      | mul_X p x ih =>
        cases x with
        | inl i => simp [map_mul, ih]
        | inr j =>
          simp only [map_mul, MvPolynomial.sumAlgEquiv_X_inr, MvPolynomial.eval₂_mul,
            MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Sum.elim_inr, ih]
          congr 1
          exact MvPolynomial.eval₂_X φ ρH j
    exact h5_all f

private lemma p3_vieta_esymm_eq {k S : Type*} [CommRing k] [CommRing S]
    (φ : k →+* S) (m : ℕ) (P : Polynomial k) (sign : k) (t : S) (ρ : Fin m → S)
    (hsplit : P.map φ + Polynomial.C (φ sign * t) =
      ∏ i : Fin m, (Polynomial.X - Polynomial.C (ρ i))) :
    ∀ i : Fin m,
      MvPolynomial.eval₂ φ ρ (MvPolynomial.esymm (Fin m) k (i.1 + 1)) =
        Polynomial.eval₂ φ t
          ((-1) ^ (i.1 + 1) *
            (P.map Polynomial.C + Polynomial.C (Polynomial.C sign * Polynomial.X)).coeff
              (m - (i.1 + 1))) := by
  intro i
  have hcard : Multiset.card (Finset.univ.val.map ρ) = m := by
    rw [Multiset.card_map]
    exact Fintype.card_fin m
  have hk_le : m - (i.1 + 1) ≤ Multiset.card (Finset.univ.val.map ρ) := by
    rw [hcard]; exact Nat.sub_le m _
  have hprod_eq : ((Finset.univ.val.map ρ).map fun x => Polynomial.X - Polynomial.C x).prod =
      P.map φ + Polynomial.C (φ sign * t) := by
    rw [Multiset.map_map, ← Finset.prod_eq_multiset_prod]
    exact hsplit.symm
  have hvieta := Multiset.prod_X_sub_C_coeff (Finset.univ.val.map ρ) hk_le
  rw [hprod_eq, hcard, Nat.sub_sub_self (Nat.succ_le_of_lt i.2)] at hvieta
  have hes_eq : MvPolynomial.eval₂ φ ρ (MvPolynomial.esymm (Fin m) k (i.1 + 1)) =
      (Finset.univ.val.map ρ).esymm (i.1 + 1) := by
    rw [MvPolynomial.esymm, MvPolynomial.eval₂_sum, Finset.esymm_map_val]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [MvPolynomial.eval₂_prod]
  rw [hes_eq]
  have hmul := congr_arg (fun x : S => (-1 : S) ^ (i.1 + 1) * x) hvieta
  simp only [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at hmul
  rw [← hmul]
  have hev_coeff : Polynomial.eval₂ φ t
      ((P.map Polynomial.C + Polynomial.C (Polynomial.C sign * Polynomial.X)).coeff (m - (i.1 + 1))) =
      (P.map φ + Polynomial.C (φ sign * t)).coeff (m - (i.1 + 1)) := by
    simp only [Polynomial.coeff_add, Polynomial.coeff_map, Polynomial.coeff_C,
      Polynomial.eval₂_add]
    congr 1
    · simp
    · split_ifs
      · simp
      · simp
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_one,
    hev_coeff]

private lemma p3_pencil_coeff_natDegree_le {k : Type*} [CommRing k]
    (P : Polynomial k) (sign : k) (j r : ℕ) :
    (((-1 : Polynomial k) ^ r) *
      (P.map Polynomial.C + Polynomial.C (Polynomial.C sign * Polynomial.X)).coeff j).natDegree ≤ 1 := by
  refine le_trans (Polynomial.natDegree_mul_le) ?_
  have h1 : ((-1 : Polynomial k) ^ r).natDegree = 0 := by
    rw [← Polynomial.C_1, ← map_neg, ← map_pow, Polynomial.natDegree_C]
  rw [h1, zero_add]
  simp only [Polynomial.coeff_add, Polynomial.coeff_map, Polynomial.coeff_C]
  split_ifs
  · refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    simp only [Polynomial.natDegree_C, zero_le, sup_of_le_right]
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    simp [Polynomial.natDegree_X_le]
  · simp

end BiSymmetricVieta

section PolynomialConstruction

private lemma p3_totalDegree_finset_sum {ι α R : Type*} [CommSemiring R] [DecidableEq α]
    (s : Finset α) (f : α → MvPolynomial ι R) :
    (∑ a ∈ s, f a).totalDegree ≤ s.sup (fun a => (f a).totalDegree) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le_max le_rfl ih)

private lemma p3_totalDegree_finset_prod {ι α R : Type*} [CommSemiring R] [DecidableEq α]
    (s : Finset α) (f : α → MvPolynomial ι R) :
    (∏ a ∈ s, f a).totalDegree ≤ ∑ a ∈ s, (f a).totalDegree := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

private lemma p3_frob_fixed_mvpoly_pullback {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) [Fact q.Prime]
    (f : MvPolynomial ι (AlgebraicClosure (ZMod q)))
    (hf : MvPolynomial.map (frobenius (AlgebraicClosure (ZMod q)) q) f = f) :
    ∃ f0 : MvPolynomial ι (ZMod q),
      MvPolynomial.map (algebraMap (ZMod q) (AlgebraicClosure (ZMod q))) f0 = f ∧
      f0.totalDegree = f.totalDegree := by
  classical
  let K := AlgebraicClosure (ZMod q)
  have : CharP K q := charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod q) K)) q
  have hcoeff : ∀ m : ι →₀ ℕ, ∃ a : ZMod q, algebraMap (ZMod q) K a = f.coeff m := by
    intro m
    rw [← p3_mem_range_algebraMap_iff_pow_eq]
    have hc := congr_arg (fun p : MvPolynomial ι K => p.coeff m) hf
    simpa [MvPolynomial.coeff_map, frobenius_def] using hc
  let f0 : MvPolynomial ι (ZMod q) :=
    ∑ m ∈ f.support, MvPolynomial.monomial m (Classical.choose (hcoeff m))
  have hf0_map : MvPolynomial.map (algebraMap (ZMod q) K) f0 = f := by
    simp only [f0, map_sum, MvPolynomial.map_monomial]
    conv_rhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Classical.choose_spec (hcoeff m)]
  have hdeg : f0.totalDegree = f.totalDegree := by
    have hsupp : f0.support = f.support := by
      ext m
      rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, ← hf0_map,
        MvPolynomial.coeff_map]
      exact ⟨fun h h0 => h (RingHom.injective (algebraMap (ZMod q) K) (by simpa using h0)),
        fun h h0 => h (by rw [h0, map_zero])⟩
    rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree, hsupp]
  exact ⟨f0, hf0_map, hdeg⟩

private lemma p3_prod_X_sub_C_props {ι α R : Type*} [CommRing R] [Nontrivial R] [DecidableEq α]
    (s : Finset α) (L : α → MvPolynomial ι R) (hL : ∀ a ∈ s, (L a).totalDegree ≤ 1) :
    let Ψ : Polynomial (MvPolynomial ι R) := ∏ a ∈ s, (Polynomial.X - Polynomial.C (L a))
    Ψ.Monic ∧ Ψ.natDegree = s.card ∧
    ∀ j, (Ψ.coeff j).totalDegree ≤ s.card - j := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨by simp [Polynomial.monic_one], by simp, fun j => ?_⟩
    simp only [Finset.prod_empty, Finset.card_empty, Nat.zero_sub]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [Polynomial.coeff_one, hj]
  | insert a s ha ih =>
    have hLs : ∀ b ∈ s, (L b).totalDegree ≤ 1 := fun b hb => hL b (Finset.mem_insert_of_mem hb)
    obtain ⟨hmon, hdeg, hcd⟩ := ih hLs
    have hLa : (L a).totalDegree ≤ 1 := hL a (Finset.mem_insert_self a s)
    let Ψ : Polynomial (MvPolynomial ι R) := ∏ b ∈ s, (Polynomial.X - Polynomial.C (L b))
    have hprod : ∏ b ∈ insert a s, (Polynomial.X - Polynomial.C (L b)) =
        (Polynomial.X - Polynomial.C (L a)) * Ψ := Finset.prod_insert ha
    have hlin_mon : (Polynomial.X - Polynomial.C (L a) : Polynomial (MvPolynomial ι R)).Monic :=
      Polynomial.monic_X_sub_C _
    have hlin_deg : (Polynomial.X - Polynomial.C (L a) : Polynomial (MvPolynomial ι R)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C _
    refine ⟨?_, ?_, ?_⟩
    · rw [hprod]; exact hlin_mon.mul hmon
    · rw [hprod, hlin_mon.natDegree_mul hmon, hlin_deg, hdeg, Finset.card_insert_of_notMem ha, add_comm]
    · intro j
      rw [hprod, sub_mul, Polynomial.X_mul, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Finset.card_insert_of_notMem ha]
      have hdeg' : Ψ.natDegree = s.card := hdeg
      have hcd' : ∀ k, (Ψ.coeff k).totalDegree ≤ s.card - k := hcd
      cases j with
      | zero =>
        rw [Polynomial.coeff_mul_X_zero, zero_sub, Nat.sub_zero, MvPolynomial.totalDegree_neg]
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        have := hcd' 0
        omega
      | succ j =>
        rw [Polynomial.coeff_mul_X]
        refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
        refine max_le ?_ ?_
        · have := hcd' j
          omega
        · by_cases hjs : j + 1 ≤ s.card
          · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
            have := hcd' (j + 1)
            omega
          · have hzero : Ψ.coeff (j + 1) = 0 := by
              apply Polynomial.coeff_eq_zero_of_natDegree_lt
              omega
            rw [hzero, mul_zero, MvPolynomial.totalDegree_zero]
            exact Nat.zero_le _

private lemma p3_monic_irreducible_of_ratFunc {K : Type*} [Field K]
    (F : Polynomial (Polynomial K)) (hMonic : F.Monic)
    (hIrred : Irreducible (F.map (algebraMap (Polynomial K) (RatFunc K)))) :
    Irreducible F := by
  let φ : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  have hφ_inj : Function.Injective φ := IsFractionRing.injective (Polynomial K) (RatFunc K)
  refine ⟨?_, ?_⟩
  · intro hu
    exact hIrred.not_isUnit (hu.map (Polynomial.mapRingHom φ))
  · intro A B hAB
    have hmap : F.map φ = A.map φ * B.map φ := by rw [hAB, Polynomial.map_mul]
    rcases hIrred.isUnit_or_isUnit hmap with hA | hB
    · left
      have hdegA : (A.map φ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hA
      rw [Polynomial.natDegree_map_eq_of_injective hφ_inj] at hdegA
      have hA_eq : A = Polynomial.C (A.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdegA
      have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hAB, hMonic.leadingCoeff]
      have hA_lc : A.leadingCoeff = A.coeff 0 := by
        rw [Polynomial.leadingCoeff, hdegA]
      rw [hA_lc] at hlc
      have hu0 : IsUnit (A.coeff 0) :=
        ⟨⟨A.coeff 0, B.leadingCoeff, hlc, mul_comm (A.coeff 0) B.leadingCoeff ▸ hlc⟩, rfl⟩
      rw [hA_eq]
      exact hu0.map Polynomial.C
    · right
      have hdegB : (B.map φ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hB
      rw [Polynomial.natDegree_map_eq_of_injective hφ_inj] at hdegB
      have hB_eq : B = Polynomial.C (B.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdegB
      have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hAB, hMonic.leadingCoeff]
      have hB_lc : B.leadingCoeff = B.coeff 0 := by
        rw [Polynomial.leadingCoeff, hdegB]
      rw [hB_lc, mul_comm] at hlc
      have hu0 : IsUnit (B.coeff 0) :=
        ⟨⟨B.coeff 0, A.leadingCoeff, hlc, mul_comm (B.coeff 0) A.leadingCoeff ▸ hlc⟩, rfl⟩
      rw [hB_eq]
      exact hu0.map Polynomial.C

private lemma p3_irreducible_of_transitive_roots {E L : Type*} [Field E] [Field L]
    [Algebra E L] {Γ : Type*} [Fintype Γ] [Nonempty Γ]
    (F : Polynomial E) (hMonic : F.Monic) (hDeg : F.natDegree = Fintype.card Γ)
    (α : Γ → L) (hα_inj : Function.Injective α)
    (hSplit : F.map (algebraMap E L) = ∏ μ : Γ, (Polynomial.X - Polynomial.C (α μ)))
    (hTrans : ∀ μ ν : Γ, ∃ ψ : L ≃ₐ[E] L, ψ (α μ) = α ν) :
    Irreducible F := by
  classical
  have hcard_pos : 0 < Fintype.card Γ := Fintype.card_pos
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro A B hAB
    have hAne : A ≠ 0 := fun h => by rw [h, zero_mul] at hAB; exact hMonic.ne_zero hAB
    have hBne : B ≠ 0 := fun h => by rw [h, mul_zero] at hAB; exact hMonic.ne_zero hAB
    have hdeg_add : A.natDegree + B.natDegree = Fintype.card Γ := by
      rw [← Polynomial.natDegree_mul hAne hBne, ← hAB, hDeg]
    by_cases hA0 : A.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hA0]
      have ha0 : A.coeff 0 ≠ 0 := fun h => hAne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hA0, h, map_zero])
      exact (isUnit_iff_ne_zero.mpr ha0).map Polynomial.C
    · right
      have hAdeg_pos : 0 < A.natDegree := Nat.pos_of_ne_zero hA0
      have hAmap_ne : A.map (algebraMap E L) ≠ 0 := by
        rwa [Polynomial.map_ne_zero_iff (RingHom.injective _)]
      have hAmap_deg : (A.map (algebraMap E L)).natDegree = A.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (RingHom.injective _) _
      have hAmap_dvd : A.map (algebraMap E L) ∣ F.map (algebraMap E L) := by
        rw [hAB, Polynomial.map_mul]
        exact dvd_mul_right _ _
      have hA_split : (A.map (algebraMap E L)).Splits := by
        have hF_split : (F.map (algebraMap E L)).Splits := by
          rw [hSplit]
          exact Polynomial.Splits.prod (fun μ _ => Polynomial.Splits.X_sub_C _)
        exact hF_split.of_dvd (hMonic.map _).ne_zero hAmap_dvd
      have hA_roots_nonempty : (A.map (algebraMap E L)).roots ≠ 0 := by
        intro h0
        have := Polynomial.splits_iff_card_roots.mp hA_split
        rw [h0, Multiset.card_zero, hAmap_deg] at this
        omega
      obtain ⟨r0, hr0⟩ := Multiset.exists_mem_of_ne_zero hA_roots_nonempty
      have hr0_F : (∏ μ : Γ, (Polynomial.X - Polynomial.C (α μ))).eval r0 = 0 := by
        rw [← hSplit, hAB, Polynomial.map_mul, Polynomial.eval_mul]
        have hr0_A : (A.map (algebraMap E L)).eval r0 = 0 :=
          (Polynomial.mem_roots hAmap_ne).mp hr0
        rw [hr0_A, zero_mul]
      rw [Polynomial.eval_prod] at hr0_F
      obtain ⟨μ0, _, hμ0⟩ := Finset.prod_eq_zero_iff.mp hr0_F
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hμ0
      have hall_roots : ∀ ν : Γ, (A.map (algebraMap E L)).eval (α ν) = 0 := by
        intro ν
        obtain ⟨ψ, hψ⟩ := hTrans μ0 ν
        have hr0_A : Polynomial.aeval r0 A = 0 := by
          rw [Polynomial.aeval_def, ← Polynomial.eval_map]
          exact (Polynomial.mem_roots hAmap_ne).mp hr0
        have hν_A : Polynomial.aeval (α ν) A = 0 := by
          rw [← hψ, ← hμ0]
          have hcomp := Polynomial.aeval_algHom_apply ψ.toAlgHom r0 A
          change Polynomial.aeval (ψ.toAlgHom r0) A = 0
          rw [hcomp, hr0_A, map_zero]
        rw [Polynomial.aeval_def, ← Polynomial.eval_map] at hν_A
        exact hν_A
      have hsub : Finset.univ.image α ⊆ (A.map (algebraMap E L)).roots.toFinset := by
        intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨ν, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hAmap_ne, Polynomial.IsRoot.def]
        exact hall_roots ν
      have hcard_le : Fintype.card Γ ≤ A.natDegree := by
        calc Fintype.card Γ = (Finset.univ.image α).card := by
              rw [Finset.card_image_of_injective _ hα_inj, Finset.card_univ]
          _ ≤ (A.map (algebraMap E L)).roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ (A.map (algebraMap E L)).roots.card := Multiset.toFinset_card_le _
          _ ≤ (A.map (algebraMap E L)).natDegree := Polynomial.card_roots' _
          _ = A.natDegree := hAmap_deg
      have hB0 : B.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hB0]
      have hb0 : B.coeff 0 ≠ 0 := fun h => hBne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hB0, h, map_zero])
      exact (isUnit_iff_ne_zero.mpr hb0).map Polynomial.C

private lemma p3_exists_perm_of_prod_X_sub_C_eq {F : Type*} [Field F] {m : ℕ}
    (ρ1 ρ2 : Fin m → F) (_h1 : Function.Injective ρ1) (h2 : Function.Injective ρ2)
    (heq : ∏ i : Fin m, (Polynomial.X - Polynomial.C (ρ1 i)) =
      ∏ i : Fin m, (Polynomial.X - Polynomial.C (ρ2 i))) :
    ∃ σ : Equiv.Perm (Fin m), ρ2 = ρ1 ∘ σ := by
  classical
  have hroots : Finset.univ.val.map ρ1 = Finset.univ.val.map ρ2 := by
    have hr := congr_arg Polynomial.roots heq
    rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod] at hr
    have hrew : ∀ (ρ : Fin m → F),
        (Finset.univ.val.map fun i => Polynomial.X - Polynomial.C (ρ i)).prod.roots =
          Finset.univ.val.map ρ := by
      intro ρ
      change (Finset.univ.val.map ((fun x => Polynomial.X - Polynomial.C x) ∘ ρ)).prod.roots = _
      rw [← Multiset.map_map, Polynomial.roots_multiset_prod_X_sub_C]
    rw [hrew ρ1, hrew ρ2] at hr
    exact hr
  have hmem : ∀ j : Fin m, ∃ i : Fin m, ρ1 i = ρ2 j := by
    intro j
    have hj : ρ2 j ∈ Finset.univ.val.map ρ2 :=
      Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
    rw [← hroots, Multiset.mem_map] at hj
    rcases hj with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  let f : Fin m → Fin m := fun j => Classical.choose (hmem j)
  have hf_spec : ∀ j, ρ1 (f j) = ρ2 j := fun j => Classical.choose_spec (hmem j)
  have hf_inj : Function.Injective f := by
    intro j1 j2 h
    apply h2
    rw [← hf_spec j1, ← hf_spec j2, h]
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, ?_⟩
  funext j
  exact (hf_spec j).symm

end PolynomialConstruction

theorem exists_moore_twist_poly
    (n : ℕ) (hn : 3 ≤ n)
    (q : ℕ) [Fact q.Prime]
    (hq : Nat.factorial n * Nat.factorial (n - 1) * (Nat.factorial n * Nat.factorial (n - 1) - 1) / 2 < q)
    (G H : Polynomial (ZMod q))
    (hG_monic : G.Monic) (hG_deg : G.natDegree = n)
    (hH_monic : H.Monic) (hH_deg : H.natDegree = n - 1)
    (hTrans : TransitiveRootTuple n q G H)
    (γ : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1))) :
    let d := Nat.factorial n * Nat.factorial (n - 1)
    ∃ (P : Polynomial (Polynomial (ZMod q))) (BadP : Finset (ZMod q)),
      P.Monic ∧ P.natDegree = d ∧ totalDeg P ≤ d ∧
      Irreducible (liftBiv P) ∧
      BadP.card ≤ d * (d - 1) ∧
      ∀ t : ZMod q, t ∉ BadP →
        (G - Polynomial.C t).Separable → (H + Polynomial.C t).Separable →
        frobPatternCount n q G H t γ ≤
          ((Finset.univ : Finset (ZMod q)).filter (fun y => evalBiv P t y = 0)).card := by
  classical
  dsimp only
  let d := Nat.factorial n * Nat.factorial (n - 1)
  let K := AlgebraicClosure (ZMod q)
  let L := AlgebraicClosure (RatFunc K)
  let algKL : K →+* L := (algebraMap (RatFunc K) L).comp RatFunc.C
  let algqK : ZMod q →+* K := algebraMap (ZMod q) K
  let algqL : ZMod q →+* L := algKL.comp algqK
  have : CharP K q := charP_of_injective_algebraMap (RingHom.injective algqK) q
  let ι := Fin n ⊕ Fin (n - 1)
  let Γ := Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1))
  have hcardΓ : Fintype.card Γ = d := by
    simp [Γ, d, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  have hι_pos : 1 ≤ Fintype.card ι := by
    simp [ι, Fintype.card_sum, Fintype.card_fin]
    omega
  let toPerm : Γ → Equiv.Perm ι := fun μ => Equiv.sumCongr μ.1 μ.2
  let π : Equiv.Perm ι := toPerm γ
  rcases hTrans with ⟨rG, rH, hrG_inj, hrH_inj, hrG_split, hrH_split, hGal⟩
  let rBase : ι → L := Sum.elim rG rH
  let rTuple : Γ → ι → L := fun μ i => rBase (toPerm μ i)
  have hrTuple_inj : Function.Injective rTuple := by
    intro μ1 μ2 heq
    apply Prod.ext
    · ext i
      have h := congr_fun heq (Sum.inl i)
      simp only [rTuple, rBase, toPerm] at h
      exact congr_arg Fin.val (hrG_inj h)
    · ext j
      have h := congr_fun heq (Sum.inr j)
      simp only [rTuple, rBase, toPerm] at h
      exact congr_arg Fin.val (hrH_inj h)
  obtain ⟨u, hu_frob, hu_inj⟩ :=
    p3_exists_separating_frob_vec hι_pos q (by rwa [hcardΓ]) π rTuple hrTuple_inj
  -- Linear forms L_μ in MvPolynomial ι K
  let linForm : Γ → MvPolynomial ι K := fun μ =>
    ∑ i : ι, MvPolynomial.C (u i) * MvPolynomial.X (toPerm μ i)
  have hlin_deg : ∀ μ : Γ, (linForm μ).totalDegree ≤ 1 := by
    intro μ
    refine le_trans (p3_totalDegree_finset_sum _ _) ?_
    rw [Finset.sup_le_iff]
    intro i _
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  have hlin_frob : ∀ μ : Γ,
      MvPolynomial.map (frobenius K q) (linForm μ) = linForm (μ * γ⁻¹) := by
    intro μ
    simp only [linForm, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, frobenius_def]
    have hstep : ∑ i : ι, MvPolynomial.C ((u i) ^ q) * MvPolynomial.X (toPerm μ i) =
        ∑ i : ι, MvPolynomial.C (u (π i)) * MvPolynomial.X (toPerm (μ * γ⁻¹) (π i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hu_frob i]
      congr 2
      cases i with
      | inl a =>
        change Sum.inl (μ.1 a) = Sum.inl ((μ.1 * γ.1⁻¹) (γ.1 a))
        rw [Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply γ.1⁻¹, inv_mul_cancel, Equiv.Perm.one_apply]
      | inr b =>
        change Sum.inr (μ.2 b) = Sum.inr ((μ.2 * γ.2⁻¹) (γ.2 b))
        rw [Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply γ.2⁻¹, inv_mul_cancel, Equiv.Perm.one_apply]
    rw [hstep]
    exact Equiv.sum_comp π (fun j : ι => MvPolynomial.C (u j) * MvPolynomial.X (toPerm (μ * γ⁻¹) j))
  have hlin_rename : ∀ (α μ : Γ),
      MvPolynomial.rename (toPerm α) (linForm μ) = linForm (α * μ) := by
    intro α μ
    simp only [linForm, map_sum, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    cases i with
    | inl a => rfl
    | inr b => rfl
  -- Universal polynomial Φ(Y) in (MvPolynomial ι K)[Y]
  let Φ : Polynomial (MvPolynomial ι K) :=
    ∏ μ : Γ, (Polynomial.X - Polynomial.C (linForm μ))
  have hΦ_props := p3_prod_X_sub_C_props (Finset.univ : Finset Γ) linForm (fun μ _ => hlin_deg μ)
  have hΦ_monic : Φ.Monic := hΦ_props.1
  have hΦ_deg : Φ.natDegree = d := by rw [hΦ_props.2.1, Finset.card_univ, hcardΓ]
  have hΦ_coeff_deg : ∀ j, (Φ.coeff j).totalDegree ≤ d - j := by
    intro j
    have := hΦ_props.2.2 j
    rwa [Finset.card_univ, hcardΓ] at this
  have hΦ_frob : ∀ j, MvPolynomial.map (frobenius K q) (Φ.coeff j) = Φ.coeff j := by
    have hmap : Φ.map (MvPolynomial.map (frobenius K q)) = Φ := by
      simp only [Φ, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      have hre : ∏ μ : Γ, (Polynomial.X - Polynomial.C (MvPolynomial.map (frobenius K q) (linForm μ))) =
          ∏ μ : Γ, (Polynomial.X - Polynomial.C (linForm (μ * γ⁻¹))) :=
        Finset.prod_congr rfl fun μ _ => by rw [hlin_frob μ]
      rw [hre]
      exact Equiv.prod_comp (Equiv.mulRight γ⁻¹) (fun μ => Polynomial.X - Polynomial.C (linForm μ))
    intro j
    have hc := congr_arg (fun p : Polynomial (MvPolynomial ι K) => p.coeff j) hmap
    simpa [Polynomial.coeff_map] using hc
  have hΦ_rename : ∀ (α : Γ) (j : ℕ), MvPolynomial.rename (toPerm α) (Φ.coeff j) = Φ.coeff j := by
    intro α
    have hmap : Φ.map (MvPolynomial.rename (toPerm α)).toRingHom = Φ := by
      simp only [Φ, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      change ∏ μ : Γ, (Polynomial.X - Polynomial.C (MvPolynomial.rename (toPerm α) (linForm μ))) = _
      have hre : ∏ μ : Γ, (Polynomial.X - Polynomial.C (MvPolynomial.rename (toPerm α) (linForm μ))) =
          ∏ μ : Γ, (Polynomial.X - Polynomial.C (linForm (α * μ))) :=
        Finset.prod_congr rfl fun μ _ => by rw [hlin_rename α μ]
      rw [hre]
      exact Equiv.prod_comp (Equiv.mulLeft α) (fun μ => Polynomial.X - Polynomial.C (linForm μ))
    intro j
    have hc := congr_arg (fun p : Polynomial (MvPolynomial ι K) => p.coeff j) hmap
    simpa [Polynomial.coeff_map] using hc
  -- Pull back each coefficient Φ.coeff j to MvPolynomial ι (ZMod q)
  let Φ0_coeff : ℕ → MvPolynomial ι (ZMod q) := fun j =>
    Classical.choose (p3_frob_fixed_mvpoly_pullback q (Φ.coeff j) (hΦ_frob j))
  have hΦ0_map : ∀ j, MvPolynomial.map algqK (Φ0_coeff j) = Φ.coeff j := fun j =>
    (Classical.choose_spec (p3_frob_fixed_mvpoly_pullback q (Φ.coeff j) (hΦ_frob j))).1
  have hΦ0_deg : ∀ j, (Φ0_coeff j).totalDegree ≤ d - j := fun j => by
    rw [(Classical.choose_spec (p3_frob_fixed_mvpoly_pullback q (Φ.coeff j) (hΦ_frob j))).2]
    exact hΦ_coeff_deg j
  have hΦ0_symL : ∀ j (σ : Equiv.Perm (Fin n)),
      MvPolynomial.rename (Equiv.sumCongr σ (Equiv.refl (Fin (n - 1)))) (Φ0_coeff j) = Φ0_coeff j := by
    intro j σ
    apply MvPolynomial.map_injective algqK (RingHom.injective algqK)
    rw [MvPolynomial.map_rename, hΦ0_map j]
    exact hΦ_rename (σ, 1) j
  have hΦ0_symR : ∀ j (τ : Equiv.Perm (Fin (n - 1))),
      MvPolynomial.rename (Equiv.sumCongr (Equiv.refl (Fin n)) τ) (Φ0_coeff j) = Φ0_coeff j := by
    intro j τ
    apply MvPolynomial.map_injective algqK (RingHom.injective algqK)
    rw [MvPolynomial.map_rename, hΦ0_map j]
    exact hΦ_rename (1, τ) j
  -- Pencil Vieta coefficients pG and pH
  let pG : Fin n → Polynomial (ZMod q) := fun i =>
    (-1) ^ (i.1 + 1) * (G.map Polynomial.C + Polynomial.C (Polynomial.C (-1) * Polynomial.X)).coeff (n - (i.1 + 1))
  let pH : Fin (n - 1) → Polynomial (ZMod q) := fun j =>
    (-1) ^ (j.1 + 1) * (H.map Polynomial.C + Polynomial.C (Polynomial.C 1 * Polynomial.X)).coeff ((n - 1) - (j.1 + 1))
  have hpG_deg : ∀ i, (pG i).natDegree ≤ 1 := fun i => p3_pencil_coeff_natDegree_le G (-1) _ _
  have hpH_deg : ∀ j, (pH j).natDegree ≤ 1 := fun j => p3_pencil_coeff_natDegree_le H 1 _ _
  -- Apply bi-symmetric Vieta to each coefficient j < d
  let Qcoeff : ℕ → Polynomial (ZMod q) := fun j =>
    Classical.choose (p3_bisym_vieta_poly (Φ0_coeff j) (hΦ0_symL j) (hΦ0_symR j) (hΦ0_deg j)
      pG hpG_deg pH hpH_deg)
  have hQcoeff_deg : ∀ j, (Qcoeff j).natDegree ≤ d - j := fun j =>
    (Classical.choose_spec (p3_bisym_vieta_poly (Φ0_coeff j) (hΦ0_symL j) (hΦ0_symR j) (hΦ0_deg j)
      pG hpG_deg pH hpH_deg)).1
  have hQcoeff_eval : ∀ j {S : Type} [CommRing S] (φ : ZMod q →+* S) (t : S)
      (ρG : Fin n → S) (ρH : Fin (n - 1) → S),
      (∀ i, MvPolynomial.eval₂ φ ρG (MvPolynomial.esymm (Fin n) (ZMod q) (i.1 + 1)) = Polynomial.eval₂ φ t (pG i)) →
      (∀ j', MvPolynomial.eval₂ φ ρH (MvPolynomial.esymm (Fin (n - 1)) (ZMod q) (j'.1 + 1)) = Polynomial.eval₂ φ t (pH j')) →
      Polynomial.eval₂ φ t (Qcoeff j) = MvPolynomial.eval₂ φ (Sum.elim ρG ρH) (Φ0_coeff j) :=
    fun j => (Classical.choose_spec (p3_bisym_vieta_poly (Φ0_coeff j) (hΦ0_symL j) (hΦ0_symR j)
      (hΦ0_deg j) pG hpG_deg pH hpH_deg)).2
  -- Assemble P(T, Y)
  let P : Polynomial (Polynomial (ZMod q)) :=
    Polynomial.X ^ d + ∑ j ∈ Finset.range d, Polynomial.C (Qcoeff j) * Polynomial.X ^ j
  have hP_coeff : ∀ j, P.coeff j = if j < d then Qcoeff j else if j = d then 1 else 0 := by
    intro j
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    by_cases hlt : j < d
    · have hne : j ≠ d := Nat.ne_of_lt hlt
      simp only [hlt, ↓reduceIte, hne, zero_add]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
    · simp only [hlt, ↓reduceIte]
      have hsum0 : ∑ k ∈ Finset.range d, (if j = k then Qcoeff k else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hjk : j ≠ k := by have := Finset.mem_range.mp hk; omega
        simp [hjk]
      rw [hsum0, add_zero]
  have hP_deg : P.natDegree = d := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [hP_coeff j]
      have h1 : ¬ j < d := by omega
      have h2 : j ≠ d := by omega
      simp [h1, h2]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hP_coeff d]
      simp
  have hP_monic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg, hP_coeff d]
    simp
  have hP_tot : totalDeg P ≤ d := by
    rw [totalDeg, Finset.sup_le_iff]
    intro j hj
    have hj_le : j ≤ d := by
      rw [← hP_deg]
      exact Polynomial.le_natDegree_of_mem_supp j hj
    rw [hP_coeff j]
    by_cases hlt : j < d
    · simp only [hlt, ↓reduceIte]
      have := hQcoeff_deg j
      omega
    · have heq : j = d := by omega
      subst heq
      simp
  -- Specialization compatibility of P over any K-ring S
  have hP_spec : ∀ {S : Type} [CommRing S] (ψ : K →+* S) (t : S)
      (ρG : Fin n → S) (ρH : Fin (n - 1) → S),
      G.map (ψ.comp algqK) - Polynomial.C t = ∏ i : Fin n, (Polynomial.X - Polynomial.C (ρG i)) →
      H.map (ψ.comp algqK) + Polynomial.C t = ∏ j : Fin (n - 1), (Polynomial.X - Polynomial.C (ρH j)) →
      P.map (Polynomial.eval₂RingHom (ψ.comp algqK) t) =
        ∏ μ : Γ, (Polynomial.X - Polynomial.C (∑ i : ι, ψ (u i) * (Sum.elim ρG ρH) (toPerm μ i))) := by
    intro S _ ψ t ρG ρH hGs hHs
    let φ : ZMod q →+* S := ψ.comp algqK
    have hGs' : G.map φ + Polynomial.C (φ (-1) * t) =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (ρG i)) := by
      rw [map_neg, map_one, neg_one_mul, map_neg, ← sub_eq_add_neg]
      exact hGs
    have hHs' : H.map φ + Polynomial.C (φ 1 * t) =
        ∏ j : Fin (n - 1), (Polynomial.X - Polynomial.C (ρH j)) := by
      rw [map_one, one_mul]
      exact hHs
    have hρG := p3_vieta_esymm_eq φ n G (-1) t ρG hGs'
    have hρH := p3_vieta_esymm_eq φ (n - 1) H 1 t ρH hHs'
    let evS : MvPolynomial ι K →+* S := MvPolynomial.eval₂Hom ψ (Sum.elim ρG ρH)
    have hRHS_eq : ∏ μ : Γ, (Polynomial.X - Polynomial.C (∑ i : ι, ψ (u i) * (Sum.elim ρG ρH) (toPerm μ i))) =
        Φ.map evS := by
      simp only [Φ, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      refine Finset.prod_congr rfl fun μ _ => ?_
      congr 2
      simp [evS, linForm, map_sum, map_mul]
    rw [hRHS_eq]
    ext j
    rw [Polynomial.coeff_map, Polynomial.coeff_map, hP_coeff j]
    by_cases hlt : j < d
    · simp only [hlt, ↓reduceIte]
      change Polynomial.eval₂ φ t (Qcoeff j) = evS (Φ.coeff j)
      rw [hQcoeff_eval j φ t ρG ρH hρG hρH, ← hΦ0_map j]
      simp [evS, φ]
    · by_cases heq : j = d
      · subst heq
        simp only [lt_irrefl, ↓reduceIte, map_one]
        have hlc : Φ.coeff d = 1 := by
          rw [← hΦ_deg]; exact hΦ_monic.leadingCoeff
        rw [hlc, map_one]
      · simp only [hlt, heq, ↓reduceIte, map_zero]
        have h0 : Φ.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h0, map_zero]
  -- Irreducibility of liftBiv P
  have hP_irred : Irreducible (liftBiv P) := by
    apply p3_monic_irreducible_of_ratFunc (liftBiv P)
    · exact hP_monic.map _
    · let F_rat : Polynomial (RatFunc K) :=
        (liftBiv P).map (algebraMap (Polynomial K) (RatFunc K))
      have hFrat_monic : F_rat.Monic := (hP_monic.map _).map _
      have hFrat_deg : F_rat.natDegree = Fintype.card Γ := by
        rw [hcardΓ, ← hP_deg]
        have h1 : (liftBiv P).natDegree = P.natDegree :=
          Polynomial.natDegree_map_eq_of_injective
            (Polynomial.map_injective algqK (RingHom.injective algqK)) P
        rw [← h1]
        exact Polynomial.natDegree_map_eq_of_injective
          (IsFractionRing.injective (Polynomial K) (RatFunc K)) _
      have hFrat_split : F_rat.map (algebraMap (RatFunc K) L) =
          ∏ μ : Γ, (Polynomial.X - Polynomial.C (∑ i : ι, algKL (u i) * rTuple μ i)) := by
        have hcomp : F_rat.map (algebraMap (RatFunc K) L) =
            P.map (Polynomial.eval₂RingHom algqL (algebraMap (RatFunc K) L RatFunc.X)) := by
          simp only [F_rat, liftBiv, Polynomial.map_map]
          congr 1
          ext a
          · simp [algqL, algKL, RatFunc.algebraMap_C, algqK]; rfl
          · simp [RatFunc.algebraMap_X]
        rw [hcomp]
        apply hP_spec algKL (algebraMap (RatFunc K) L RatFunc.X) rG rH
        · convert hrG_split using 1
          simp only [pencilSubT, Polynomial.map_sub, Polynomial.map_map, Polynomial.map_C]
          rfl
        · convert hrH_split using 1
          simp only [pencilAddT, Polynomial.map_add, Polynomial.map_map, Polynomial.map_C]
          rfl
      have : Nonempty Γ := ⟨1⟩
      apply p3_irreducible_of_transitive_roots F_rat hFrat_monic hFrat_deg
        (fun μ : Γ => ∑ i : ι, algKL (u i) * rTuple μ i) hu_inj hFrat_split
      intro μ ν
      obtain ⟨φ1, hφ1G, hφ1H⟩ := hGal μ.1 μ.2
      obtain ⟨φ2, hφ2G, hφ2H⟩ := hGal ν.1 ν.2
      refine ⟨φ1.symm.trans φ2, ?_⟩
      simp only [AlgEquiv.trans_apply, map_sum, map_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfix : ∀ a : K, φ2 (φ1.symm (algKL a)) = algKL a := fun a => by
        change φ2 (φ1.symm (algebraMap (RatFunc K) L (RatFunc.C a))) = _
        rw [AlgEquiv.commutes, AlgEquiv.commutes]
        rfl
      rw [hfix (u i)]
      congr 1
      cases i with
      | inl a =>
        change φ2 (φ1.symm (rG (μ.1 a))) = rG (ν.1 a)
        have h1 : φ1.symm (rG (μ.1 a)) = rG a := by
          rw [← hφ1G a, AlgEquiv.symm_apply_apply]
        rw [h1, hφ2G a]
      | inr b =>
        change φ2 (φ1.symm (rH (μ.2 b))) = rH (ν.2 b)
        have h1 : φ1.symm (rH (μ.2 b)) = rH b := by
          rw [← hφ1H b, AlgEquiv.symm_apply_apply]
        rw [h1, hφ2H b]
  -- Discriminant polynomial Δ in MvPolynomial ι K for BadP
  let Δ : MvPolynomial ι K :=
    ∏ p ∈ (Finset.univ : Finset Γ).offDiag, (linForm p.1 - linForm p.2)
  have hΔ_deg : Δ.totalDegree ≤ d * (d - 1) := by
    refine le_trans (p3_totalDegree_finset_prod _ _) ?_
    calc ∑ p ∈ (Finset.univ : Finset Γ).offDiag, (linForm p.1 - linForm p.2).totalDegree
        ≤ ∑ _p ∈ (Finset.univ : Finset Γ).offDiag, 1 := by
          refine Finset.sum_le_sum fun p _ => ?_
          refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
          exact max_le (hlin_deg p.1) (hlin_deg p.2)
      _ = (Finset.univ : Finset Γ).offDiag.card := by simp
      _ = d * (d - 1) := by
          rw [Finset.offDiag_card, Finset.card_univ, hcardΓ, Nat.mul_sub_left_distrib, mul_one]
  have hΔ_frob : MvPolynomial.map (frobenius K q) Δ = Δ := by
    simp only [Δ, map_prod, map_sub]
    have hre : ∏ p ∈ (Finset.univ : Finset Γ).offDiag,
        (MvPolynomial.map (frobenius K q) (linForm p.1) - MvPolynomial.map (frobenius K q) (linForm p.2)) =
        ∏ p ∈ (Finset.univ : Finset Γ).offDiag, (linForm (p.1 * γ⁻¹) - linForm (p.2 * γ⁻¹)) :=
      Finset.prod_congr rfl fun p _ => by rw [hlin_frob p.1, hlin_frob p.2]
    rw [hre]
    refine Finset.prod_bij (fun p _ => (p.1 * γ⁻¹, p.2 * γ⁻¹)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_offDiag] at hp ⊢
      exact ⟨Finset.mem_univ _, Finset.mem_univ _, fun h => hp.2.2 (mul_right_cancel h)⟩
    · intro p1 _ p2 _ h
      have h1 : p1.1 = p2.1 := mul_right_cancel (congr_arg Prod.fst h)
      have h2 : p1.2 = p2.2 := mul_right_cancel (congr_arg Prod.snd h)
      exact Prod.ext h1 h2
    · intro p hp
      rw [Finset.mem_offDiag] at hp
      refine ⟨(p.1 * γ, p.2 * γ), ?_, by simp⟩
      rw [Finset.mem_offDiag]
      exact ⟨Finset.mem_univ _, Finset.mem_univ _, fun h => hp.2.2 (mul_right_cancel h)⟩
    · intro _ _; rfl
  have hΔ_rename : ∀ α : Γ, MvPolynomial.rename (toPerm α) Δ = Δ := by
    intro α
    simp only [Δ, map_prod, map_sub]
    have hre : ∏ p ∈ (Finset.univ : Finset Γ).offDiag,
        (MvPolynomial.rename (toPerm α) (linForm p.1) - MvPolynomial.rename (toPerm α) (linForm p.2)) =
        ∏ p ∈ (Finset.univ : Finset Γ).offDiag, (linForm (α * p.1) - linForm (α * p.2)) :=
      Finset.prod_congr rfl fun p _ => by rw [hlin_rename α p.1, hlin_rename α p.2]
    rw [hre]
    refine Finset.prod_bij (fun p _ => (α * p.1, α * p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_offDiag] at hp ⊢
      exact ⟨Finset.mem_univ _, Finset.mem_univ _, fun h => hp.2.2 (mul_left_cancel h)⟩
    · intro p1 _ p2 _ h
      exact Prod.ext (mul_left_cancel (congr_arg Prod.fst h)) (mul_left_cancel (congr_arg Prod.snd h))
    · intro p hp
      rw [Finset.mem_offDiag] at hp
      refine ⟨(α⁻¹ * p.1, α⁻¹ * p.2), ?_, by simp⟩
      rw [Finset.mem_offDiag]
      exact ⟨Finset.mem_univ _, Finset.mem_univ _, fun h => hp.2.2 (mul_left_cancel h)⟩
    · intro _ _; rfl
  obtain ⟨Δ0, hΔ0_map, hΔ0_deg_eq⟩ := p3_frob_fixed_mvpoly_pullback q Δ hΔ_frob
  have hΔ0_deg : Δ0.totalDegree ≤ d * (d - 1) := hΔ0_deg_eq ▸ hΔ_deg
  have hΔ0_symL : ∀ σ : Equiv.Perm (Fin n),
      MvPolynomial.rename (Equiv.sumCongr σ (Equiv.refl (Fin (n - 1)))) Δ0 = Δ0 := by
    intro σ
    apply MvPolynomial.map_injective algqK (RingHom.injective algqK)
    rw [MvPolynomial.map_rename, hΔ0_map]
    exact hΔ_rename (σ, 1)
  have hΔ0_symR : ∀ τ : Equiv.Perm (Fin (n - 1)),
      MvPolynomial.rename (Equiv.sumCongr (Equiv.refl (Fin n)) τ) Δ0 = Δ0 := by
    intro τ
    apply MvPolynomial.map_injective algqK (RingHom.injective algqK)
    rw [MvPolynomial.map_rename, hΔ0_map]
    exact hΔ_rename (1, τ)
  obtain ⟨R, hR_deg, hR_eval⟩ :=
    p3_bisym_vieta_poly Δ0 hΔ0_symL hΔ0_symR hΔ0_deg pG hpG_deg pH hpH_deg
  have hR_spec : ∀ {S : Type} [CommRing S] (ψ : K →+* S) (t : S)
      (ρG : Fin n → S) (ρH : Fin (n - 1) → S),
      G.map (ψ.comp algqK) - Polynomial.C t = ∏ i : Fin n, (Polynomial.X - Polynomial.C (ρG i)) →
      H.map (ψ.comp algqK) + Polynomial.C t = ∏ j : Fin (n - 1), (Polynomial.X - Polynomial.C (ρH j)) →
      Polynomial.eval₂ (ψ.comp algqK) t R =
        ∏ p ∈ (Finset.univ : Finset Γ).offDiag,
          ((∑ i : ι, ψ (u i) * (Sum.elim ρG ρH) (toPerm p.1 i)) -
           (∑ i : ι, ψ (u i) * (Sum.elim ρG ρH) (toPerm p.2 i))) := by
    intro S _ ψ t ρG ρH hGs hHs
    let φ : ZMod q →+* S := ψ.comp algqK
    have hGs' : G.map φ + Polynomial.C (φ (-1) * t) =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (ρG i)) := by
      rw [map_neg, map_one, neg_one_mul, map_neg, ← sub_eq_add_neg]; exact hGs
    have hHs' : H.map φ + Polynomial.C (φ 1 * t) =
        ∏ j : Fin (n - 1), (Polynomial.X - Polynomial.C (ρH j)) := by
      rw [map_one, one_mul]; exact hHs
    rw [hR_eval φ t ρG ρH (p3_vieta_esymm_eq φ n G (-1) t ρG hGs')
      (p3_vieta_esymm_eq φ (n - 1) H 1 t ρH hHs')]
    have hev : MvPolynomial.eval₂ φ (Sum.elim ρG ρH) Δ0 =
        MvPolynomial.eval₂ ψ (Sum.elim ρG ρH) (MvPolynomial.map algqK Δ0) := by
      rw [MvPolynomial.eval₂_map]
    rw [hev, hΔ0_map]
    simp [Δ, linForm, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum,
      MvPolynomial.eval₂_mul]
  have hR_ne : R ≠ 0 := by
    intro hR0
    have hevL := hR_spec algKL (algebraMap (RatFunc K) L RatFunc.X) rG rH
      (by convert hrG_split using 1; simp only [pencilSubT, Polynomial.map_sub, Polynomial.map_map, Polynomial.map_C]; rfl)
      (by convert hrH_split using 1; simp only [pencilAddT, Polynomial.map_add, Polynomial.map_map, Polynomial.map_C]; rfl)
    rw [hR0, Polynomial.eval₂_zero] at hevL
    obtain ⟨p, hp, hzero⟩ := Finset.prod_eq_zero_iff.mp hevL.symm
    rw [Finset.mem_offDiag] at hp
    exact hp.2.2 (hu_inj (sub_eq_zero.mp hzero))
  let BadP : Finset (ZMod q) := R.roots.toFinset
  have hBadP_card : BadP.card ≤ d * (d - 1) := by
    calc BadP.card ≤ R.roots.card := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := Polynomial.card_roots' R
      _ ≤ d * (d - 1) := hR_deg
  refine ⟨P, BadP, hP_monic, hP_deg, hP_tot, hP_irred, hBadP_card, ?_⟩
  intro t ht_not_bad _ _
  have hRt_ne : R.eval t ≠ 0 := by
    intro h0
    apply ht_not_bad
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot.def]
    exact h0
  -- Build injection from IsFrobPattern realizations into {y : ZMod q // evalBiv P t y = 0}
  let Pat := {p : (Fin n → K) × (Fin (n - 1) → K) // IsFrobPattern G H t γ p.1 p.2}
  let Yset := {y : ZMod q // evalBiv P t y = 0}
  have hz_fixed : ∀ p : Pat,
      ∃ y : ZMod q, algqK y = ∑ i : ι, u i * (Sum.elim p.1.1 p.1.2) i := by
    intro p
    rw [← p3_mem_range_algebraMap_iff_pow_eq]
    rw [p3_sum_pow_char q]
    have hfrob_v : ∀ i : ι, (Sum.elim p.1.1 p.1.2 i) ^ q = Sum.elim p.1.1 p.1.2 (π i) := by
      intro i
      cases i with
      | inl a => exact p.2.2.2.2.2.1 a
      | inr b => exact p.2.2.2.2.2.2 b
    calc ∑ i : ι, (u i * Sum.elim p.1.1 p.1.2 i) ^ q
        = ∑ i : ι, u (π i) * Sum.elim p.1.1 p.1.2 (π i) := by
          refine Finset.sum_congr rfl fun i _ => by rw [mul_pow, hu_frob i, hfrob_v i]
      _ = ∑ i : ι, u i * Sum.elim p.1.1 p.1.2 i :=
          Equiv.sum_comp π (fun i => u i * Sum.elim p.1.1 p.1.2 i)
  let toY : Pat → Yset := fun p =>
    ⟨Classical.choose (hz_fixed p), by
      have hy_eq : algqK (Classical.choose (hz_fixed p)) =
          ∑ i : ι, u i * (Sum.elim p.1.1 p.1.2) i := Classical.choose_spec (hz_fixed p)
      apply RingHom.injective algqK
      rw [map_zero]
      have hP_eval_K : algqK (evalBiv P t (Classical.choose (hz_fixed p))) =
          (P.map (Polynomial.eval₂RingHom algqK (algqK t))).eval
            (algqK (Classical.choose (hz_fixed p))) := by
        rw [evalBiv, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, Polynomial.map_map]
        have hring : algqK.comp (Polynomial.evalRingHom t) =
            Polynomial.eval₂RingHom algqK (algqK t) := by
          ext a
          · simp
          · simp
        rw [hring]
      rw [hP_eval_K]
      have hPs := hP_spec (RingHom.id K) (algqK t) p.1.1 p.1.2
        (by simpa [Polynomial.map_sub, Polynomial.map_C] using p.2.2.2.1)
        (by simpa [Polynomial.map_add, Polynomial.map_C] using p.2.2.2.2.1)
      rw [RingHom.id_comp] at hPs
      rw [hPs, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ (1 : Γ)) ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hy_eq,
        RingHom.id_apply, sub_eq_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases i with
      | inl a => rfl
      | inr b => rfl⟩
  have htoY_inj : Function.Injective toY := by
    intro p1 p2 heq
    have hz_eq : ∑ i : ι, u i * (Sum.elim p1.1.1 p1.1.2) i =
        ∑ i : ι, u i * (Sum.elim p2.1.1 p2.1.2) i := by
      have hval : (toY p1).1 = (toY p2).1 := congr_arg Subtype.val heq
      rw [← Classical.choose_spec (hz_fixed p1), ← Classical.choose_spec (hz_fixed p2)]
      exact congr_arg algqK hval
    obtain ⟨σ, hσ⟩ := p3_exists_perm_of_prod_X_sub_C_eq p1.1.1 p2.1.1 p1.2.1 p2.2.1
      (p1.2.2.2.1.symm.trans p2.2.2.2.1)
    obtain ⟨τ, hτ⟩ := p3_exists_perm_of_prod_X_sub_C_eq p1.1.2 p2.1.2 p1.2.2.1 p2.2.2.1
      (p1.2.2.2.2.1.symm.trans p2.2.2.2.2.1)
    let μ : Γ := (σ, τ)
    have hperm_eq : Sum.elim p2.1.1 p2.1.2 = fun i => Sum.elim p1.1.1 p1.1.2 (toPerm μ i) := by
      funext i
      cases i with
      | inl a =>
        change p2.1.1 a = p1.1.1 (σ a)
        rw [hσ]; rfl
      | inr b =>
        change p2.1.2 b = p1.1.2 (τ b)
        rw [hτ]; rfl
    have hμ_one : μ = 1 := by
      by_contra hμ_ne
      have hRs := hR_spec (RingHom.id K) (algqK t) p1.1.1 p1.1.2
        (by simpa [Polynomial.map_sub, Polynomial.map_C] using p1.2.2.2.1)
        (by simpa [Polynomial.map_add, Polynomial.map_C] using p1.2.2.2.2.1)
      rw [RingHom.id_comp] at hRs
      have hRt_K : Polynomial.eval₂ algqK (algqK t) R ≠ 0 := by
        rw [Polynomial.eval₂_at_apply]
        exact fun h0 => hRt_ne (RingHom.injective algqK (by simpa using h0))
      rw [hRs] at hRt_K
      apply hRt_K
      refine Finset.prod_eq_zero (i := ((1 : Γ), μ))
        (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, Ne.symm hμ_ne⟩) ?_
      simp only [RingHom.id_apply, sub_eq_zero]
      have h1 : ∀ i : ι, Sum.elim p1.1.1 p1.1.2 (toPerm (1 : Γ) i) = Sum.elim p1.1.1 p1.1.2 i := by
        intro i
        cases i with
        | inl a => rfl
        | inr b => rfl
      simp_rw [h1]
      rw [hperm_eq] at hz_eq
      exact hz_eq
    apply Subtype.ext
    apply Prod.ext
    · rw [hσ]
      have : σ = 1 := congr_arg Prod.fst hμ_one
      rw [this]; rfl
    · rw [hτ]
      have : τ = 1 := congr_arg Prod.snd hμ_one
      rw [this]; rfl
  change Nat.card Pat ≤ ((Finset.univ : Finset (ZMod q)).filter (fun y => evalBiv P t y = 0)).card
  calc Nat.card Pat ≤ Nat.card Yset := Nat.card_le_card_of_injective toY htoY_inj
    _ = ((Finset.univ : Finset (ZMod q)).filter (fun y => evalBiv P t y = 0)).card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

end BenderTrack3
