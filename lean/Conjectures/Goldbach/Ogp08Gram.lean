import Mathlib

/-!
# Walsh–Dirichlet Gram identity

The statement and normalization are from OurGoldbachProofs/anon-manuscript,
revision aeb26a667, intermediate lemma 08, README line 17.

The proof only needs a permutation of the high digits of the logarithm,
with the low digits held fixed. Thus we can use two geometric sums
without computing the linear coefficient of the logarithm.
-/

open scoped ComplexConjugate
open Finset
noncomputable section
namespace OgpGram

/-!
## The logarithm of a principal unit at powers of two

The powers of five run through all residues congruent to one modulo four.
Reducing the argument and reducing the exponent commute. We will use this
on two different finite sets to reindex the Fourier sums.
-/

theorem five_step (k : ℕ) :
    ∃ d : ℕ, 5 ^ (2 ^ k) = 1 + 4 * 2 ^ k * (2 * d + 1) := by
  induction k with
  | zero => exact ⟨0, by norm_num⟩
  | succ k ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨d + 2 ^ k * (2 * d + 1) ^ 2, ?_⟩
    rw [pow_succ, pow_mul, hd]
    ring

theorem five_period (k : ℕ) : 5 ^ (2 ^ k) ≡ 1 [MOD 4 * 2 ^ k] := by
  obtain ⟨d, hd⟩ := five_step k
  rw [hd, Nat.add_modEq_left_iff]
  exact dvd_mul_right _ _

theorem five_order (k : ℕ) : orderOf (5 : ZMod (4 * 2 ^ k)) = 2 ^ k := by
  have per : (5 : ZMod (4 * 2 ^ k)) ^ (2 ^ k) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (five_period k)
  cases k with
  | zero =>
    rw [pow_zero, pow_one] at per
    rw [per, orderOf_one, pow_zero]
  | succ k =>
    refine orderOf_eq_prime_pow ?_ per
    intro he
    have hc : 5 ^ (2 ^ k) ≡ 1 [MOD 4 * 2 ^ (k + 1)] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa using he
    obtain ⟨d, hd⟩ := five_step k
    rw [hd, Nat.add_modEq_left_iff, pow_succ, ← mul_assoc] at hc
    have h := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 4 * 2 ^ k)).mp hc
    omega

theorem five_iff (k a b : ℕ) :
    5 ^ a ≡ 5 ^ b [MOD 4 * 2 ^ k] ↔ a ≡ b [MOD 2 ^ k] := by
  have hf : IsOfFinOrder (5 : ZMod (4 * 2 ^ k)) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2 ^ k, by positivity, ?_⟩
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (five_period k)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    hf.pow_eq_pow_iff_modEq, five_order]

theorem code_exists (k x : ℕ) :
    ∃ i : ℕ, 5 ^ i ≡ 1 + 4 * x [MOD 4 * 2 ^ k] := by
  let toFin := fun x : ℕ => (⟨Nat.mod x (2 ^ k), Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ k))
  let f := fun i : Fin (2 ^ k) => toFin ((5 ^ i.val - 1) / 4)
  have hh : ∀ i : Fin (2 ^ k), 5 ^ i.val ≡ 1 + 4 * (f i).val [MOD 4 * 2 ^ k] := by
    intro i
    have h : 5 ^ i.val ≡ 1 [MOD 4] := by
      simpa using (show 5 ≡ 1 [MOD 4] by decide).pow i.val
    have hd := h.symm.dvd'
    have e : 5 ^ i.val = 1 + 4 * ((5 ^ i.val - 1) / 4) := by
      rw [Nat.mul_div_cancel' hd]
      have : 0 < 5 ^ i.val := by positivity
      omega
    exact (show 5 ^ i.val ≡ 1 + 4 * ((5 ^ i.val - 1) / 4) [MOD 4 * 2 ^ k] from
      congrArg (fun n => Nat.mod n (4 * 2 ^ k)) e).trans (((Nat.mod_modEq _ _).symm.mul_left' 4).add_left 1)
  have hin : Function.Injective f := by
    intro i j hij
    have h := hh i
    rw [hij] at h
    exact Fin.ext (((five_iff k i j).mp (h.trans (hh j).symm)).eq_of_lt_of_lt i.isLt j.isLt)
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hin (toFin x)
  refine ⟨i, (hh i).trans ?_⟩
  rw [hi]
  exact ((Nat.mod_modEq x _).mul_left' 4).add_left 1

noncomputable def logFive (r x : ℕ) : ℕ :=
  sInf {i : ℕ | 5 ^ i ≡ 1 + 4 * x [MOD 4 * 2 ^ r]}

theorem log_spec (r x : ℕ) : 5 ^ logFive r x ≡ 1 + 4 * x [MOD 4 * 2 ^ r] :=
  Nat.sInf_mem (show {i : ℕ | 5 ^ i ≡ 1 + 4 * x [MOD 4 * 2 ^ r]}.Nonempty from code_exists r x)

theorem log_mod {r k : ℕ} (hk : k ≤ r) (x y : ℕ) :
    logFive r x ≡ logFive r y [MOD 2 ^ k] ↔ x ≡ y [MOD 2 ^ k] := by
  have red (t : ℕ) : 5 ^ logFive r t ≡ 1 + 4 * t [MOD 4 * 2 ^ k] :=
    (log_spec r t).of_dvd (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ hk))
  rw [← five_iff]
  constructor
  · intro h
    exact Nat.ModEq.mul_left_cancel' (by decide : 4 ≠ 0)
      (Nat.ModEq.add_left_cancel' 1 ((red x).symm.trans (h.trans (red y))))
  · intro h
    exact (red x).trans (((h.mul_left' 4).add_left 1).trans (red y).symm)

/-- Once the low digits are fixed, the next digits vary bijectively.
There is no need to compute the slope of the logarithm in the fiber. -/
theorem log_fiber {r p q : ℕ} (hr : q + p ≤ r) (a : ℕ) :
    ∃ (b : ℕ) (σ : Equiv.Perm (Fin (2 ^ p))), ∀ y : Fin (2 ^ p),
      logFive r (a + 2 ^ q * y.val) ≡ b + 2 ^ q * (σ y).val [MOD 2 ^ q * 2 ^ p] := by
  let H := 2 ^ q
  let L := 2 ^ p
  let b := Nat.mod (logFive r a) H
  let u := fun y : Fin L => logFive r (a + H * y.val)
  let f : Fin L → Fin L := fun y =>
    ⟨Nat.mod (u y / H) L, Nat.mod_lt _ (by dsimp [L]; positivity)⟩
  have low (y : Fin L) : Nat.mod (u y) H = b := by
    apply (log_mod (k := q) (by omega : q ≤ r) _ _).mpr
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  have rep (y : Fin L) : u y ≡ b + H * (f y).val [MOD H * L] := by
    have he : b + H * (u y / H) = u y := by rw [← low y]; exact Nat.mod_add_div _ _
    exact (show u y ≡ b + H * (u y / H) [MOD H * L] from
      congrArg (fun n => Nat.mod n (H * L)) he.symm).trans
        (((Nat.mod_modEq _ _).symm.mul_left' H).add_left b)
  have hi : Function.Injective f := by
    intro y z hyz
    have eq := rep y
    rw [hyz] at eq
    have h := eq.trans (rep z).symm
    change u y ≡ u z [MOD 2 ^ q * 2 ^ p] at h
    rw [← pow_add] at h
    have ht := (log_mod hr (a + H * y.val) (a + H * z.val)).mp h
    rw [pow_add] at ht
    have hy : y.val ≡ z.val [MOD 2 ^ p] :=
      Nat.ModEq.mul_left_cancel' (by positivity : 2 ^ q ≠ 0) (Nat.ModEq.add_left_cancel' a ht)
    exact Fin.ext (hy.eq_of_lt_of_lt y.isLt z.isLt)
  exact ⟨b, Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩, rep⟩

/-!
## Discrete Walsh orthogonality and contraction of finite sums
-/

/-- Expand both sums and use the cross inner products of the columns. -/
theorem contract {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (f g : J → ℂ) (A B : J → I → ℂ) (d : ℂ)
    (h : ∀ j k : J, (∑ i, conj (A j i) * B k i) = if j = k then d else 0) :
    (∑ i, conj (∑ j, f j * A j i) * (∑ k, g k * B k i)) =
      d * ∑ j, conj (f j) * g j := by
  simp only [map_sum, map_mul, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ k, (conj (f j) * g k) * (∑ i, conj (A j i) * B k i) := by
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by simp [h, mul_ite]; ring

def w (k : ℕ) (x y : Fin (2 ^ k)) : ℂ :=
  ∏ i : Fin k, (-1 : ℂ) ^ ((finFunctionFinEquiv.symm x i).val *
    (finFunctionFinEquiv.symm y i).val)

theorem w_symm {k : ℕ} (x y : Fin (2 ^ k)) : w k x y = w k y x := by
  unfold w
  exact prod_congr rfl fun i _ => by rw [Nat.mul_comm]

theorem bit_orth (a b : Fin 2) :
    (∑ x : Fin 2, conj ((-1 : ℂ) ^ (x.val * a.val)) * (-1 : ℂ) ^ (x.val * b.val)) =
    if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_two]

theorem w_orth {k : ℕ} (a b : Fin (2 ^ k)) :
    (∑ x : Fin (2 ^ k), conj (w k x a) * w k x b) =
    if a = b then (2 : ℂ) ^ k else 0 := by
  let z := fun (i : Fin k) (t : Fin 2) =>
    conj ((-1 : ℂ) ^ (t.val * (finFunctionFinEquiv.symm a i).val)) *
      (-1 : ℂ) ^ (t.val * (finFunctionFinEquiv.symm b i).val)
  calc
    _ = ∑ v : Fin k → Fin 2, ∏ i, z i (v i) := by
      apply Fintype.sum_equiv finFunctionFinEquiv.symm
      intro x
      rw [w, w, map_prod, ← prod_mul_distrib]
    _ = ∏ i, ∑ t : Fin 2, z i t := (Fintype.prod_sum z).symm
    _ = _ := by
      have iffAB : (∀ i, finFunctionFinEquiv.symm a i = finFunctionFinEquiv.symm b i) ↔ a = b :=
        ⟨fun h => finFunctionFinEquiv.symm.injective (funext h), by rintro rfl; exact fun _ => rfl⟩
      simp only [z, bit_orth, Fintype.prod_ite_zero, iffAB]
      simp

theorem w_dot {k : ℕ} (a b : Fin (2 ^ k)) :
    (∑ x, conj (w k a x) * w k b x) = if a = b then (2 : ℂ) ^ k else 0 := by
  rw [← w_orth]
  exact sum_congr rfl fun x _ => by rw [w_symm a, w_symm b]

abbrev Ind (p e : ℕ) := Fin (2 ^ e) × Fin (2 ^ p)

def twoWalsh {p e : ℕ} (j r : Ind p e) : ℂ :=
  w e r.1 j.1 * w p r.2 j.2

theorem two_orth {p e : ℕ} (j k : Ind p e) :
    (∑ r, conj (twoWalsh j r) * twoWalsh k r) =
      if j = k then (2 : ℂ) ^ (p + e) else 0 := by
  rcases j with ⟨a, b⟩
  rcases k with ⟨c, d⟩
  rw [Fintype.sum_prod_type]
  calc
    _ = (∑ i, conj (w e i a) * w e i c) * ∑ l, conj (w p l b) * w p l d := by
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      simp only [twoWalsh, map_mul]
      ring
    _ = _ := by
      rw [w_orth, w_orth, pow_add]
      by_cases h : a = c <;> by_cases h' : b = d <;> simp [h, h', mul_comm]

/-!
## Finite Fourier sums on fibers of the logarithm

The high frequencies separate different residues of the argument.
For equal residues the change of variables in the fiber gives the
second orthogonality relation.
-/

def cross (z : ℂ) (a b : ℕ) : ℂ := conj (z ^ a) * z ^ b

theorem cross_pow (z : ℂ) (a b k : ℕ) :
    (cross z a b) ^ k = cross (z ^ k) a b := by
  simp only [cross, mul_pow, ← map_pow, ← pow_mul]
  rw [Nat.mul_comm a, Nat.mul_comm b]

theorem cross_one {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : IsPrimitiveRoot z n) (a b : ℕ) :
    cross z a b = 1 ↔ a ≡ b [MOD n] := by
  have hf := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hz.pow_eq_one⟩
  have hm : z ^ a = z ^ b ↔ a ≡ b [MOD n] := by
    rw [hf.pow_eq_pow_iff_modEq, ← hz.eq_orderOf]
  have hza : ‖z ^ a‖ = 1 := by rw [norm_pow, hz.norm'_eq_one hn.ne', one_pow]
  rw [cross, ← Complex.inv_eq_conj hza, inv_mul_eq_one₀ (pow_ne_zero a (hz.ne_zero hn.ne'))]
  exact hm

theorem cross_period {z : ℂ} {n : ℕ} (hz : IsPrimitiveRoot z n) (a b : ℕ) :
    (cross z a b) ^ n = 1 := by
  rw [cross_pow, hz.pow_eq_one]
  simp [cross]

theorem geometric {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    (a b : ℕ) :
    (∑ i : Fin n, (cross z a b) ^ i.val) = if a ≡ b [MOD n] then (n : ℂ) else 0 := by
  split
  · rename_i h
    simp [(cross_one hn hz a b).mpr h]
  · rename_i h
    have hne : cross z a b ≠ 1 := mt (cross_one hn hz a b).mp h
    rw [Fin.sum_univ_eq_sum_range (fun i => (cross z a b) ^ i)]
    exact (mul_eq_zero.mp ((geom_sum_mul _ n).trans
      (sub_eq_zero.mpr (cross_period hz a b)))).resolve_right (sub_ne_zero.mpr hne)

theorem fiber_sum {p q r : ℕ} (hr : q + p ≤ r) {z : ℂ}
    (hz : IsPrimitiveRoot z (2 ^ q * 2 ^ p)) (a : ℕ) (m n : Fin (2 ^ p)) :
    (∑ y : Fin (2 ^ p), (cross z m.val n.val) ^ logFive r (a + 2 ^ q * y.val)) =
      if m = n then (2 : ℂ) ^ p else 0 := by
  obtain ⟨b, σ, hσ⟩ := log_fiber hr a
  have hζ : IsPrimitiveRoot (z ^ (2 ^ q)) (2 ^ p) :=
    hz.pow (by positivity) rfl
  have hiff : m.val ≡ n.val [MOD 2 ^ p] ↔ m = n :=
    ⟨fun h => Fin.ext (h.eq_of_lt_of_lt m.isLt n.isLt), by rintro rfl; exact Nat.ModEq.refl _⟩
  calc
    _ = ∑ t : Fin (2 ^ p), (cross z m.val n.val) ^ (b + 2 ^ q * t.val) := by
      apply Fintype.sum_equiv σ
      exact fun y => pow_eq_pow_of_modEq (hσ y) (cross_period hz _ _)
    _ = (cross z m.val n.val) ^ b * ∑ t : Fin (2 ^ p),
        (cross (z ^ (2 ^ q)) m.val n.val) ^ t.val := by
      rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [pow_add, pow_mul, cross_pow z _ _ (2 ^ q)]
    _ = _ := by
      rw [geometric (by positivity) hζ, if_congr hiff rfl rfl]
      by_cases h : m = n
      · subst n
        rw [(cross_one (by positivity) hz m.val m.val).mpr (Nat.ModEq.refl _)]
        simp
      · simp [h]

/-!
## The two orthogonality relations for the phase

The extra factor of two in the order of the root is needed for the odd
frequencies. It disappears in the product with the conjugate once the
arguments agree.
-/

def phase (p : ℕ) (z : ℂ) (u m h : ℕ) : ℂ :=
  z ^ ((2 * (m + 2 ^ p * h) + 1) * u)

theorem phase_split (p : ℕ) (z : ℂ) (u m h : ℕ) :
    phase p z u m h = phase p z u m 0 * ((z ^ (2 * 2 ^ p)) ^ u) ^ h := by
  unfold phase
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  ring

theorem phase_diag {p q : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z (2 ^ (q + (p + 1))))
    (u m n : ℕ) :
    conj (phase p z u m 0) * phase p z u n 0 =
    (cross (z ^ 2) m n) ^ u := by
  have h : conj z * z = 1 := by
    rw [Complex.conj_mul', hz.norm'_eq_one (by positivity)]
    norm_num
  have f (k : ℕ) : phase p z u k 0 = ((z ^ 2) ^ k * z) ^ u := by
    rw [phase, pow_mul, mul_zero, add_zero, pow_succ, pow_mul]
  rw [f, f, map_pow, ← mul_pow]
  congr 1
  rw [map_mul, cross]
  calc
    _ = (conj ((z ^ 2) ^ m) * (z ^ 2) ^ n) * (conj z * z) := by ring
    _ = _ := by rw [h, mul_one]

theorem high_sum {p q : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z (2 ^ (q + (p + 1))))
    (u v m n : ℕ) :
    (∑ h : Fin (2 ^ q), conj (phase p z u m h.val) * phase p z v n h.val) =
    (conj (phase p z u m 0) * phase p z v n 0) *
      (if u ≡ v [MOD 2 ^ q] then (2 : ℂ) ^ q else 0) := by
  have hg : IsPrimitiveRoot (z ^ (2 * 2 ^ p)) (2 ^ q) := by
    apply hz.pow (by positivity)
    rw [pow_add, pow_succ]
    ring
  calc
    _ = (conj (phase p z u m 0) * phase p z v n 0) *
        ∑ h : Fin (2 ^ q), (cross (z ^ (2 * 2 ^ p)) u v) ^ h.val := by
      rw [mul_sum]
      refine sum_congr rfl fun h _ => ?_
      rw [phase_split p z u m h.val, phase_split p z v n h.val, map_mul, cross,
          mul_pow, map_pow]
      ring
    _ = _ := by rw [geometric (by positivity) hg]; simp

def wave {p q : ℕ} (z : ℂ) (a : ℕ) (m b : Fin (2 ^ p))
    (x : Fin (2 ^ p) × Fin (2 ^ q)) : ℂ :=
  phase p z (logFive (q + (p + 1)) (b.val + a + 2 ^ q * x.1.val)) m.val x.2.val

theorem wave_orth {p q : ℕ} (hpq : p ≤ q) {z : ℂ}
    (hz : IsPrimitiveRoot z (2 ^ (q + (p + 1))))
    (a : ℕ) (m n b c : Fin (2 ^ p)) :
    (∑ x : Fin (2 ^ p) × Fin (2 ^ q), conj (wave z a m b x) * wave z a n c x) =
    if b = c then (if m = n then (2 : ℂ) ^ q * 2 ^ p else 0) else 0 := by
  have hz2 : IsPrimitiveRoot (z ^ 2) (2 ^ q * 2 ^ p) := by
    apply hz.pow (by positivity)
    rw [pow_add, pow_succ]
    ring
  let arg := fun (t y : Fin (2 ^ p)) =>
    logFive (q + (p + 1)) (t.val + a + 2 ^ q * y.val)
  have iffBC (y : Fin (2 ^ p)) : arg b y ≡ arg c y [MOD 2 ^ q] ↔ b = c := by
    unfold arg
    rw [log_mod (by omega : q ≤ q + (p + 1))]
    constructor
    · intro h
      have ht := Nat.ModEq.add_right_cancel' a (Nat.ModEq.add_right_cancel' _ h)
      have hd : 2 ^ p ≤ (2 : ℕ) ^ q := Nat.pow_le_pow_right (by decide) hpq
      exact Fin.ext (ht.eq_of_lt_of_lt (b.isLt.trans_le hd) (c.isLt.trans_le hd))
    · rintro rfl
      exact Nat.ModEq.refl _
  rw [Fintype.sum_prod_type]
  change (∑ y, ∑ h : Fin (2 ^ q),
    conj (phase p z (arg b y) m.val h.val) * phase p z (arg c y) n.val h.val) = _
  simp only [high_sum hz, iffBC]
  by_cases he : b = c
  · subst c
    simp only [ite_true, phase_diag hz]
    rw [← sum_mul]
    unfold arg
    rw [fiber_sum (by omega : q + p ≤ q + (p + 1)) hz2 _ m n]
    by_cases hm : m = n <;> simp [hm, mul_comm]
  · simp [he]

/-!
## Combining the two finite transforms

First sum against the low Walsh index. The geometric series separate
these indices after contraction in the two remaining coordinates. The
other Walsh transform is a tensor product and contributes a factor of H.
-/

def column {p q : ℕ} (z : ℂ) (a : ℕ) (s m : Fin (2 ^ p))
    (x : Fin (2 ^ p) × Fin (2 ^ q)) : ℂ :=
  ∑ b, w p s b * wave z a m b x

theorem column_dot {p q : ℕ} (hpq : p ≤ q) {z : ℂ}
    (hz : IsPrimitiveRoot z (2 ^ (q + (p + 1)))) (a : ℕ)
    (s t m n : Fin (2 ^ p)) :
    (∑ x : Fin (2 ^ p) × Fin (2 ^ q), conj (column z a s m x) * column z a t n x) =
    (if m = n then (2 : ℂ) ^ q * 2 ^ p else 0) * (if s = t then (2 : ℂ) ^ p else 0) := by
  unfold column
  rw [contract (w p s) (w p t) _ _ _ (wave_orth hpq hz a m n), w_dot]

def raw {p e : ℕ} (z : ℂ) (s m : Fin (2 ^ p)) (r : Ind p e)
    (h : Fin (2 ^ (p + e))) : ℂ :=
  ∑ i : Ind p e, column z (2 ^ p * i.1.val) s m (i.2, h) * twoWalsh i r

theorem expand {p e : ℕ} (z : ℂ) (s m : Fin (2 ^ p)) (r : Ind p e)
    (h : Fin (2 ^ (p + e))) :
    raw z s m r h =
    ∑ j : Ind p e, ∑ y : Fin (2 ^ p),
      w p s j.2 * w e r.1 j.1 * w p r.2 y *
        z ^ ((2 * (m.val + 2 ^ p * h.val) + 1) *
          logFive (p + e + (p + 1)) (j.2.val + 2 ^ p * j.1.val + 2 ^ (p + e) * y.val)) := by
  rw [raw, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  simp only [column, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun y _ => ?_
  dsimp only [twoWalsh, wave, phase]
  ring

theorem raw_dot {p e : ℕ} {z : ℂ}
    (hz : IsPrimitiveRoot z (2 ^ (p + e + (p + 1)))) (s t m n : Fin (2 ^ p)) :
    (∑ x : Ind p e × Fin (2 ^ (p + e)),
      conj (raw z s m x.1 x.2) * raw z t n x.1 x.2) =
    (2 : ℂ) ^ (p + e) * (2 ^ e *
      ((if m = n then (2 : ℂ) ^ (p + e) * 2 ^ p else 0) *
        (if s = t then (2 : ℂ) ^ p else 0))) := by
  let f (v l : Fin (2 ^ p)) (i : Ind p e) (h : Fin (2 ^ (p + e))) :=
    column z (2 ^ p * i.1.val) v l (i.2, h)
  have oneH (h : Fin (2 ^ (p + e))) :
      (∑ r : Ind p e, conj (raw z s m r h) * raw z t n r h) =
      (2 : ℂ) ^ (p + e) * ∑ i : Ind p e, conj (f s m i h) * f t n i h :=
    contract (fun i => f s m i h) (fun i => f t n i h) twoWalsh twoWalsh _ two_orth
  rw [Fintype.sum_prod_type_right]
  simp only [oneH]
  rw [← mul_sum, sum_comm, Fintype.sum_prod_type]
  have oneA (a : Fin (2 ^ e)) :
      (∑ y : Fin (2 ^ p), ∑ h, conj (f s m (a, y) h) * f t n (a, y) h) =
      (if m = n then (2 : ℂ) ^ (p + e) * 2 ^ p else 0) * (if s = t then (2 : ℂ) ^ p else 0) := by
    have u := column_dot (Nat.le_add_right p e) hz (2 ^ p * a.val) s t m n
    rw [Fintype.sum_prod_type] at u
    exact u
  simp only [oneA, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-! ## Normalization -/

theorem normalized {p e : ℕ} {z : ℂ}
    (hz : IsPrimitiveRoot z (2 ^ (p + e + (p + 1)))) (s t m n : Fin (2 ^ p)) :
    (∑ x : Ind p e × Fin (2 ^ (p + e)),
      conj (raw z s m x.1 x.2 / ((↑(2 ^ p : ℕ) : ℂ) * ↑(2 ^ (p + e) : ℕ))) *
      (raw z t n x.1 x.2 / ((↑(2 ^ p : ℕ) : ℂ) * ↑(2 ^ (p + e) : ℕ)))) =
      (2 : ℂ) ^ e * (if (s, m) = (t, n) then 1 else 0) := by
  simp only [map_div₀, map_mul, map_natCast, div_mul_div_comm]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [raw_dot hz]
  by_cases hs : s = t
  · by_cases hm : m = n
    · subst t n
      simp only [ite_true, Nat.cast_pow, Nat.cast_ofNat, mul_one]
      field_simp
    · simp [hm]
  · simp [hs]

theorem standard_root (r : ℕ) :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ) ^ r))⁻¹ (2 ^ r) := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (Complex.isPrimitiveRoot_exp (2 ^ r) (by positivity)).inv

end OgpGram
end

theorem Conjectures.Goldbach.Ogp08Gram : (by
  classical
  exact
    ∀ p e : ℕ, 2 ≤ p → e ≤ 1 →
    let q := p+e
    let L := 2^p
    let H := 2^q
    let J := Fin (2^e) × Fin L
    let w := fun (k : ℕ) (x y : Fin (2^k)) => ∏ i : Fin k, (-1 : ℂ)^((finFunctionFinEquiv.symm x i).val * (finFunctionFinEquiv.symm y i).val)
    let u := fun x : ℕ => sInf {i : ℕ | 5^i ≡ 1+4*x [MOD 4*(2^(q+(p+1)))]}
    let root := (Complex.exp (2*Real.pi*Complex.I/(2 : ℂ)^(q+(p+1))))⁻¹
    let T := fun (r : J) (s : Fin L) (h : Fin H) (m : Fin L) =>
      (∑ j : J, ∑ y : Fin L, w p s j.2 * w e r.1 j.1 * w p r.2 y *
       root^((2*(m.val+L*h.val)+1)*u (j.2.val+L*j.1.val+H*y.val)))/((L : ℂ)*H)
    let V : Matrix (J × Fin H) (Fin L × Fin L) ℂ := Matrix.of (fun x y => T x.1 y.1 x.2 y.2)
    V.conjTranspose * V = ((2 : ℂ)^e) • (1 : Matrix (Fin L × Fin L) (Fin L × Fin L) ℂ)) := by
  intro p e _ _ q L H J w u root T V
  apply Matrix.ext
  rintro ⟨s, m⟩ ⟨t, n⟩
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have h := OgpGram.normalized (p := p) (e := e) (OgpGram.standard_root _) s t m n
  simp only [OgpGram.expand] at h
  exact h
