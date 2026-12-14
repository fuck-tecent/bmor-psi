import Mathlib

-- The two congruence classes are due to Qiushuii, discussion 9971.
-- We work entirely in characteristic two. A single Frobenius cycle has
-- Berlekamp discriminant one. The second symmetric sum of the scaled
-- logarithmic derivatives of the cofactor polynomials computes the same
-- invariant up to a binomial coefficient, and yields zero here.

noncomputable section
namespace Parity
open Polynomial
variable {K : Type} [Field K]

def poly (K : Type) [Field K] (m : ℕ) : K[X] :=
  X ^ (2*m) + X ^ (m+1) + X^3 + X + 1

def ber (s : Finset K) : K :=
  ∑ t ∈ s.powersetCard 2, (∏ x ∈ t, x) / (∑ x ∈ t, x)^2

def z [DecidableEq K] (s : Finset K) (i : K) : K :=
  ∑ j ∈ s.erase i, i / (i+j)

def e2 (s : Finset K) (u : K → K) : K :=
  (∏ r ∈ s, (1 + C (u r) * X) : K[X]).coeff 2

end Parity
end

namespace Parity
open Polynomial Finset
variable {K : Type} [Field K]

private theorem ber_step [DecidableEq K] (s : Finset K) (x : K) (hx : x ∉ s) :
    ber (insert x s) = ber s + ∑ y ∈ s, y*x / (y+x)^2 := by
  have hd : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert x)) := by
    rw [Finset.disjoint_left]
    intro t ht hu
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hu
    exact hx ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self _ _))
  have hi : Set.InjOn (insert x) (s.powersetCard 1 : Set (Finset K)) := by
    intro t ht u hu he
    have ht' : x ∉ t := fun h => hx ((Finset.mem_powersetCard.mp ht).1 h)
    have hu' : x ∉ u := fun h => hx ((Finset.mem_powersetCard.mp hu).1 h)
    simpa [Finset.erase_insert ht', Finset.erase_insert hu'] using
      congrArg (fun v : Finset K => v.erase x) he
  unfold ber
  rw [Finset.powersetCard_succ_insert hx 1, Finset.sum_union hd, Finset.sum_image hi,
    Finset.powersetCard_one, Finset.sum_map]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro y hy
  have hxy : x ≠ y := fun h => hx (h ▸ hy)
  simp [hxy, mul_comm, add_comm]

private def ori (r : ℕ → K) (n : ℕ) : K :=
  ∑ j ∈ range n, ∑ i ∈ range j, r i / (r i + r j)

variable [CharP K 2]

private theorem ber_ori [DecidableEq K] (r : ℕ → K) (n : ℕ)
    (hi : Set.InjOn r (range n : Set ℕ)) :
    ber ((range n).image r) = ori r n ^ 2 + ori r n := by
  induction n with
  | zero => simp [ber, ori, show (∅ : Finset K).powersetCard 2 = ∅ by simp]
  | succ n ih =>
    have hin : Set.InjOn r (range n : Set ℕ) :=
      hi.mono (show (range n : Set ℕ) ⊆ range (n+1) from Finset.range_mono (by omega))
    have hr (i : ℕ) (hm : i ∈ range n) : r i ≠ r n := by
      intro e
      have he := hi (Finset.mem_range.mpr ((Finset.mem_range.mp hm).trans (by omega)))
        (Finset.mem_range.mpr (by omega : n < n+1)) e
      exact (Finset.mem_range.mp hm).ne he
    have hh : r n ∉ (range n).image r := by
      intro h
      obtain ⟨i, hmi, he⟩ := Finset.mem_image.mp h
      exact hr i hmi he
    have ho : ori r (n+1) = ori r n + ∑ i ∈ range n, r i / (r i + r n) := by
      unfold ori
      rw [Finset.sum_range_succ]
    rw [Finset.range_add_one, Finset.image_insert, ber_step _ _ hh, ih hin,
      Finset.sum_image hin, ho, CharTwo.add_sq, add_add_add_comm (ori r n ^ 2),
      sum_pow_char, ← Finset.sum_add_distrib]
    apply congrArg ((ori r n ^ 2 + ori r n) + ·)
    apply Finset.sum_congr rfl
    intro i hmi
    have hn : r i + r n ≠ 0 := mt CharTwo.add_eq_zero.mp (hr i hmi)
    field_simp
    ring_nf
    simp [show (2 : K) = 0 by simpa using (CharP.cast_eq_zero K 2)]

omit [CharP K 2] in
private theorem ori_shift (r : ℕ → K) (n : ℕ) :
    ori r (n+1) = ori (fun i => r (i+1)) n +
      ∑ i ∈ range n, r 0 / (r 0 + r (i+1)) := by
  unfold ori
  rw [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, add_zero,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_range_succ']

private theorem ori_frob (r : ℕ → K) (n : ℕ) (hs : ∀ i, r (i+1) = r i ^ 2) :
    ori r n ^ 2 = ori (fun i => r (i+1)) n := by
  change frobenius K 2 (ori r n) = _
  simp [ori, map_sum, map_div₀, map_add, frobenius_def, hs]

private theorem ber_cycle [DecidableEq K] (r : ℕ → K) (n : ℕ)
    (hi : Set.InjOn r (range (n+1) : Set ℕ))
    (hs : ∀ i, r (i+1) = r i ^ 2) (he : r (n+1) = r 0) :
    ber ((range (n+1)).image r) = (n : K) := by
  have hh : ori (fun i => r (i+1)) (n+1) = ori (fun i => r (i+1)) n +
      ∑ i ∈ range n, r (i+1) / (r (i+1) + r 0) := by
    unfold ori
    simp only [Finset.sum_range_succ _ n, he]
  rw [ber_ori _ _ hi, ori_frob _ _ hs, hh, ori_shift r n, add_add_add_comm,
    CharTwo.add_self_eq_zero, zero_add, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i ∈ range n, (1 : K) := by
      apply Finset.sum_congr rfl
      intro i hmi
      have h : r (i+1) ≠ r 0 := by
        have hlt := Finset.mem_range.mp hmi
        exact fun e => Nat.succ_ne_zero i (hi (Finset.mem_range.mpr (by omega : i+1 < n+1))
          (Finset.mem_range.mpr (by omega : 0 < n+1)) e)
      rw [add_comm (r 0), ← add_div, div_self (mt CharTwo.add_eq_zero.mp h)]
    _ = (n : K) := by simp


private theorem poly_monic_deg (L : Type) [Field L] (m : ℕ) (hm : 5 ≤ m) :
    (poly L m).Monic ∧ (poly L m).natDegree = 2*m := by
  have h : (X ^ (m+1) + (X^3 + (X + 1)) : L[X]).natDegree < 2*m := by
    apply lt_of_le_of_lt (Polynomial.natDegree_add_le ..)
    refine max_lt (by rw [natDegree_X_pow]; omega) ?_
    apply lt_of_le_of_lt (Polynomial.natDegree_add_le ..)
    refine max_lt (by rw [natDegree_X_pow]; omega) ?_
    apply lt_of_le_of_lt (Polynomial.natDegree_add_le ..)
    simp only [natDegree_X, natDegree_one]
    omega
  unfold poly
  simp only [add_assoc]
  exact ⟨monic_X_pow_add (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr h)),
    (natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact h)).trans
      (natDegree_X_pow _)⟩

omit [CharP K 2] in
private theorem period_iff {f : (ZMod 2)[X]} (hf : f.Monic) (hi : Irreducible f)
    [Algebra (ZMod 2) K] {x : K} (hx : aeval x f = 0) (k : ℕ) :
    x ^ 2 ^ k = x ↔ f.natDegree ∣ k := by
  rw [hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X,
    Nat.card_eq_fintype_card, ZMod.card]
  constructor
  · intro he
    rw [minpoly.eq_of_irreducible_of_monic hi hx hf]
    apply minpoly.dvd
    simp [he]
  · intro hd
    simpa [sub_eq_zero] using aeval_eq_zero_of_dvd_aeval_eq_zero hd hx

private theorem orbit_inj (n : ℕ) (x : K) (h : ∀ k : ℕ, x ^ 2 ^ k = x ↔ n ∣ k) :
    Set.InjOn (fun i : ℕ => x ^ 2 ^ i) (range n : Set ℕ) := by
  have hlt (i j : ℕ) (hij : i < j) (hj : j < n) (he : x ^ 2 ^ i = x ^ 2 ^ j) : False := by
    have hx : x ^ 2 ^ (j-i) = x := by
      apply (iterateFrobenius K 2 i).injective
      rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add,
        Nat.sub_add_cancel hij.le, he]
    have hn := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) ((h _).mp hx)
    omega
  intro i hi j hj he
  rcases lt_trichotomy i j with hij|hij|hij
  · exact (hlt i j hij (Finset.mem_range.mp hj) he).elim
  · exact hij
  · exact (hlt j i hij (Finset.mem_range.mp hi) he.symm).elim

theorem exists_ber (m : ℕ) (hm : 5 ≤ m) (hi : Irreducible (poly (ZMod 2) m)) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (_ : IsAlgClosed K) (s : Finset K),
      s.card = 2*m ∧ (∏ r ∈ s, (X - C r)) = poly K m ∧ ber s = 1 := by
  classical
  let L := AlgebraicClosure (ZMod 2)
  obtain ⟨hf, hd⟩ := poly_monic_deg (ZMod 2) m hm
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero L (poly (ZMod 2) m)
    (by rw [degree_eq_natDegree hf.ne_zero, hd]; exact_mod_cast (show 2*m ≠ 0 by omega))
  have hp (k : ℕ) : x ^ 2 ^ k = x ↔ 2*m ∣ k := by rw [period_iff hf hi hx, hd]
  let r : ℕ → L := fun i => x ^ 2 ^ i
  have hr : Set.InjOn r (range (2*m) : Set ℕ) := orbit_inj _ _ hp
  let s := (range (2*m)).image r
  have hcard : s.card = 2*m := (Finset.card_image_of_injOn hr).trans (Finset.card_range _)
  refine ⟨L, inferInstance, inferInstance, inferInstance, s, hcard, ?_, ?_⟩
  · obtain ⟨hl, hd'⟩ := poly_monic_deg L m hm
    have he : ∀ y ∈ s, eval y (poly L m) = 0 := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      simp only [poly, map_add, map_pow, aeval_X, map_one] at hx
      simpa only [poly, eval_add, eval_pow, eval_X, eval_one, r, map_add, map_pow,
        map_one, map_zero, iterateFrobenius_def] using congrArg (iterateFrobenius L 2 i) hx
    have herr := roots_eq_of_natDegree_le_card_of_ne_zero he
      (hd'.trans hcard.symm).le hl.ne_zero
    have hh := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hl
      (by rw [herr, Finset.card_val, hd', hcard])
    rw [herr] at hh
    exact hh
  · have hshift (i : ℕ) : r (i+1) = r i ^ 2 := by simp [r, pow_succ, pow_mul]
    have hc : r (2*m) = r 0 := by simp [r, (hp (2*m)).mpr (dvd_refl _)]
    have he : 2*m = 2*(m-1)+1+1 := by omega
    unfold s
    rw [he] at hr hc ⊢
    rw [ber_cycle r _ hr hshift hc]
    simp [show (2 : L) = 0 by simpa using (CharP.cast_eq_zero L 2)]

end Parity

noncomputable section
namespace Parity
open Polynomial Finset
variable {K : Type} [Field K] [CharP K 2] [DecidableEq K]

omit [CharP K 2] in
lemma coeff_one (s : Finset K) (u : K → K) :
    (∏ r ∈ s, (1 + C (u r) * X) : K[X]).coeff 1 = ∑ i ∈ s, u i := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, Polynomial.coeff_one, sum_empty]; simp
  | @insert x s hx ih =>
    rw [prod_insert hx, add_mul, one_mul, mul_assoc, coeff_add, ih, coeff_C_mul,
      coeff_X_mul _ 0, ← constantCoeff_apply, map_prod, sum_insert hx]
    simp [add_comm]

omit [CharP K 2] in
lemma e2_insert {s : Finset K} {x : K} (hx : x ∉ s) (u : K → K) :
    e2 (insert x s) u = e2 s u + u x * ∑ i ∈ s, u i := by
  unfold e2
  rw [prod_insert hx, add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul _ 1,
    coeff_one]

omit [CharP K 2] [DecidableEq K] in
lemma e2_congr {s : Finset K} {u v : K → K} (h : ∀ i ∈ s, u i = v i) :
    e2 s u = e2 s v := by
  unfold e2
  rw [prod_congr (s₂ := s) (f := fun i => 1 + C (u i) * X)
    (g := fun i => 1 + C (v i) * X) rfl (fun i hi => by rw [h i hi])]

omit [DecidableEq K] [CharP K 2] in
lemma e2_empty (u : K → K) : e2 ∅ u = 0 := by
  unfold e2
  rw [prod_empty, Polynomial.coeff_one]
  simp

lemma e2_add (s : Finset K) (u v : K → K) :
    e2 s (fun i => u i + v i) = e2 s u + e2 s v +
      (∑ i ∈ s, u i) * (∑ i ∈ s, v i) + ∑ i ∈ s, u i * v i := by
  induction s using Finset.induction_on with
  | empty => unfold e2; simp only [prod_empty, Polynomial.coeff_one]; simp
  | @insert x s hx ih =>
    rw [e2_insert hx, e2_insert hx, e2_insert hx, ih, sum_add_distrib, sum_insert hx,
      sum_insert hx, sum_insert hx]
    grind

omit [CharP K 2] in
lemma z_insert {s : Finset K} {x i : K} (hx : x ∉ s) (hi : i ∈ s) :
    z (insert x s) i = z s i + i/(i+x) := by
  have h : i ≠ x := ne_of_mem_of_not_mem hi hx
  unfold z
  rw [erase_insert_of_ne h.symm, sum_insert (notMem_mono (erase_subset _ _) hx), add_comm]

private def weight (x i : K) : K := i / (i+x)

lemma z_new {s : Finset K} {x : K} (hx : x ∉ s) :
    z (insert x s) x = (s.card : K) + ∑ i ∈ s, i/(i+x) := by
  unfold z
  rw [erase_insert hx, ← show (∑ _i ∈ s, (1:K)) = (s.card:K) by simp, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hn : x+i ≠ 0 := mt CharTwo.add_eq_zero.mp (ne_of_mem_of_not_mem hi hx).symm
  rw [add_comm i x, CharTwo.eq_add_iff_add_eq, ← add_div, div_self hn]

lemma sum_z (s : Finset K) : (∑ i ∈ s, z s i) = (s.card.choose 2 : K) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [sum_insert hx, z_new hx, sum_congr rfl (fun i hi => z_insert hx hi),
      sum_add_distrib, ih, card_insert_of_notMem hx, Nat.choose_succ_succ, Nat.choose_one_right,
      Nat.cast_add]
    grind

omit [DecidableEq K] in
private lemma pair_weight {x i j : K} (h₁ : i ≠ x) (h₂ : j ≠ x) (h₃ : i ≠ j) :
    i/(i+j)*weight x i + j/(j+i)*weight x j =
      weight x i + weight x j + weight x i * weight x j := by
  have hix : i+x ≠ 0 := mt CharTwo.add_eq_zero.mp h₁
  have hjx : j+x ≠ 0 := mt CharTwo.add_eq_zero.mp h₂
  have hij : i+j ≠ 0 := mt CharTwo.add_eq_zero.mp h₃
  rw [add_comm j i]
  unfold weight
  field_simp
  grind

private lemma weighted_sum {s : Finset K} {x : K} (hx : x ∉ s) :
    (∑ i ∈ s, z s i * weight x i) =
      ((s.card:K)+1)*(∑ i ∈ s, weight x i) + e2 s (weight x) := by
  induction s using Finset.induction_on with
  | empty =>
    unfold e2
    rw [prod_empty, Polynomial.coeff_one]
    simp
  | @insert y s hy ih =>
    obtain ⟨hxy,hx⟩ : x ≠ y ∧ x ∉ s := by simpa using hx
    have hstep :
        (∑ i ∈ s, i/(i+y)*weight x i) + z (insert y s) y * weight x y =
          (∑ i ∈ s, weight x i) + (s.card:K)*weight x y +
            (∑ i ∈ s, weight x i)*weight x y := by
      unfold z
      rw [erase_insert hy, sum_mul, ← sum_add_distrib, sum_mul, ← nsmul_eq_mul, ← sum_const,
        ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i hi =>
        pair_weight (ne_of_mem_of_not_mem hi hx) hxy.symm (ne_of_mem_of_not_mem hi hy)
    have hrec : ∀ i ∈ s, z (insert y s) i * weight x i =
        z s i * weight x i + i/(i+y)*weight x i := fun i hi => by rw [z_insert hy hi, add_mul]
    rw [sum_insert hy, sum_congr rfl hrec, sum_add_distrib, ih hx, card_insert_of_notMem hy,
      Nat.cast_add, Nat.cast_one, sum_insert hy, e2_insert hy]
    grind

private lemma ber_insert {s : Finset K} {x : K} (hx : x ∉ s) :
    ber (insert x s) = ber s + (∑ i ∈ s, weight x i) +
      (∑ i ∈ s, weight x i)*(∑ i ∈ s, weight x i) := by
  have hdis : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert x)) := by
    rw [Finset.disjoint_left]
    intro t ht hm
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
    exact hx ((mem_powersetCard.mp ht).1 (mem_insert_self _ _))
  have hinj : Set.InjOn (insert x) (↑(s.powersetCard 1) : Set (Finset K)) := by
    intro t ht u hu e
    have h₁ : x ∉ t := fun h => hx ((mem_powersetCard.mp ht).1 h)
    have h₂ : x ∉ u := fun h => hx ((mem_powersetCard.mp hu).1 h)
    simpa only [erase_insert h₁, erase_insert h₂] using congrArg (fun a : Finset K => a.erase x) e
  unfold ber
  rw [powersetCard_succ_insert hx 1, sum_union hdis, sum_image hinj, powersetCard_one, sum_map, add_assoc, CharTwo.sum_mul_self, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hne := (ne_of_mem_of_not_mem hi hx).symm
  change (∏ z ∈ insert x ({i} : Finset K), z) / (∑ z ∈ insert x ({i} : Finset K), z)^2 = _
  have hx' : x ∉ ({i} : Finset K) := by simpa using hne
  have hp : i+x ≠ 0 := mt CharTwo.add_eq_zero.mp hne.symm
  rw [prod_insert hx', prod_singleton, sum_insert hx', sum_singleton, add_comm x i]
  unfold weight
  field_simp
  grind

omit [DecidableEq K] in
private lemma choose_form (n : ℕ) : (n:K) * (n.choose 2 : K) = (n.choose 3 : K) := by
  have h := congrArg (Nat.cast : ℕ → K) (Nat.add_one_mul_choose_eq n 2)
  rw [Nat.choose_succ_succ] at h
  push_cast at h
  grind

theorem combine (s : Finset K) : e2 s (z s) = ber s + (s.card.choose 4 : K) := by
  induction s using Finset.induction_on with
  | empty =>
    have he : (∅ : Finset K).powersetCard 2 = ∅ := powersetCard_eq_empty.mpr (by simp)
    rw [e2_empty]
    simp [ber,he]
  | @insert x s hx ih =>
    have he : ∀ i ∈ s, z (insert x s) i = z s i + weight x i :=
      fun i hi => z_insert hx hi
    have hnew : z (insert x s) x = (s.card:K) + ∑ i ∈ s, weight x i := z_new hx
    rw [e2_insert hx, hnew, e2_congr he, sum_congr rfl he, sum_add_distrib, e2_add,
      sum_z, weighted_sum hx, ih, ber_insert hx, card_insert_of_notMem hx, Nat.choose_succ_succ,
      Nat.cast_add, ← choose_form]
    grind

omit [CharP K 2] in
lemma e2_mul (s : Finset K) (a : K) (u : K → K) :
    e2 s (fun r => a * u r) = a^2 * e2 s u := by
  induction s using Finset.induction_on with
  | empty => simp [e2_empty]
  | @insert x s hx ih =>
    rw [e2_insert hx, e2_insert hx, ih, ← mul_sum]
    ring

lemma e2_sq (s : Finset K) (u : K → K) :
    e2 s (fun r => u r ^ 2) = e2 s u ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [e2_empty]
  | @insert x s hx ih =>
    rw [e2_insert hx, e2_insert hx, ih, CharTwo.add_sq, mul_pow]
    simp only [sq, CharTwo.sum_mul_self]

omit [CharP K 2] [DecidableEq K] in
private lemma weighted_zero (s : Finset K) (t : Multiset K) (u : K → K → K) (a : K)
    (h : ∀ b ∈ t, (∑ r ∈ s, u a r * u b r) = 0) :
    (∑ r ∈ s, u a r * (t.map fun b => u b r).sum) = 0 := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons b s' ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, sum_add_distrib]
    rw [h b (by simp), zero_add]
    exact ih (fun y hy => h y (by simp [hy]))

lemma e2_multiset (s : Finset K) (t : Multiset K) (u : K → K → K)
    (h : ∀ a ∈ t, (∑ r ∈ s, u a r) = 0)
    (h' : ∀ a ∈ t, ∀ b ∈ t, (∑ r ∈ s, u a r * u b r) = 0) :
    e2 s (fun r => (t.map fun a => u a r).sum) = (t.map fun a => e2 s (u a)).sum := by
  induction t using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.sum_zero]
    have hz := e2_mul s 0 (fun _ => (0 : K))
    simpa using hz
  | @cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [e2_add, h a (by simp), zero_mul, add_zero,
      weighted_zero s t u a (fun b hb => h' a (by simp) b (by simp [hb])), add_zero,
      ih (fun b hb => h b (by simp [hb])) (fun b hb c hc => h' b (by simp [hb]) c (by simp [hc]))]

end Parity
end

noncomputable section
namespace Parity
open Polynomial
variable {K : Type} [Field K] [CharP K 2] [DecidableEq K]

omit [CharP K 2] [DecidableEq K] in
private lemma hasse_at_root (r : K) (g : K[X]) :
    eval r (hasseDeriv 2 ((X - C r) * g)) = eval r (derivative g) := by
  rw [hasseDeriv_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
  simp [hasseDeriv_X 2 (by decide), hasseDeriv_C 2 _ (by decide)]

private lemma ratio_at_root (s : Finset K) (r : K) (hr : r ∈ s) (p : K[X])
    (hp : (∏ j ∈ s, (X - C j)) = p) :
    eval r p = 0 ∧ eval r (derivative p) ≠ 0 ∧
      z s r * eval r (derivative p) = r * eval r (hasseDeriv 2 p) := by
  let g : K[X] := ∏ j ∈ s.erase r, (X - C j)
  have he : p = (X - C r)*g := hp.symm.trans (Finset.mul_prod_erase s _ hr).symm
  have hd : eval r (derivative p) = eval r g := by simp [he, derivative_mul]
  rw [hd, he, hasse_at_root]
  refine ⟨by simp, ?_, ?_⟩
  · simp only [g, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (Finset.mem_erase.mp hj).1.symm
  · unfold z g
    rw [Finset.sum_mul, derivative_prod_finset, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [← Finset.mul_prod_erase (s.erase r) (fun x => X - C x) hj]
    have hn := sub_ne_zero.mpr (Finset.mem_erase.mp hj).1.symm
    simp only [derivative_X_sub_C, mul_one, eval_mul, eval_sub, eval_X, eval_C, ← mul_assoc,
      ← CharTwo.sub_eq_add r j, div_mul_cancel₀ _ hn]

private lemma lucas_cast (K : Type) [Field K] [CharP K 2] (n k : ℕ) :
    ((n.choose k : ℕ) : K) = (((n % 2).choose (k % 2) * (n/2).choose (k/2) : ℕ) : K) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := 2)
  rw [CharP.cast_eq_mod K 2, h, ← CharP.cast_eq_mod K 2]

private lemma lucas_two (K : Type) [Field K] [CharP K 2] (n : ℕ) :
    ((n.choose 2 : ℕ) : K) = ((n/2 % 2 : ℕ) : K) := by
  rw [lucas_cast K, show 2 % 2 = 0 by rfl, show 2 / 2 = 1 by rfl,
    Nat.choose_zero_right, one_mul, Nat.choose_one_right, CharP.cast_eq_mod K 2]

private lemma lucas_four (K : Type) [Field K] [CharP K 2] (m : ℕ) :
    (((2*m).choose 4 : ℕ) : K) = ((m/2 % 2 : ℕ) : K) := by
  rw [lucas_cast K, show 4 % 2 = 0 by rfl, show 4 / 2 = 2 by rfl,
    Nat.choose_zero_right, one_mul, Nat.mul_div_cancel_left m (by decide : 0 < 2), lucas_two K]

omit [DecidableEq K] in
private lemma hasse_pow (n : ℕ) :
    hasseDeriv 2 (X ^ n : K[X]) = C ((n/2 % 2 : ℕ) : K) * X ^ (n-2) := by
  rw [← monomial_one_right_eq_X_pow, hasseDeriv_monomial, mul_one,
    ← C_mul_X_pow_eq_monomial, lucas_two]

omit [DecidableEq K] in
private lemma eval_derivs (m : ℕ) (hm : 5 ≤ m) (h : m % 4 = 1 ∨ m % 4 = 2) (r : K) :
    eval r (derivative (poly K m)) = (((m+1) % 2 : ℕ) : K) * r^m + r^2 + 1 ∧
    r * eval r (hasseDeriv 2 (poly K m)) =
      ((m % 2 : ℕ) : K) * r^(2*m-1) + r^m + r^2 := by
  constructor
  · have he : ((2*m : ℕ) : K) = 0 := by rw [CharP.cast_eq_mod K 2, show 2*m % 2=0 by omega, Nat.cast_zero]
    have h3 : ((3 : ℕ) : K) = 1 := by rw [CharP.cast_eq_mod K 2, show 3 % 2=1 by rfl, Nat.cast_one]
    simp only [poly, map_add, derivative_X_pow, derivative_X, derivative_one,
      eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one, he, h3, zero_mul,
      zero_add, one_mul, add_zero, Nat.add_sub_cancel, CharP.cast_eq_mod K 2 (m+1)]
  · have h1 : (m+1)/2 % 2 = 1 := by omega
    simp only [poly, map_add, hasse_pow, hasseDeriv_X 2 (by decide), hasseDeriv_apply_one 2 (by decide),
      eval_add, eval_mul, eval_C, eval_pow, eval_X, add_zero, h1, Nat.cast_one, one_mul,
      show 3/2 % 2 = 1 by rfl, show 2*m/2=m by omega]
    rw [mul_add, mul_add, ← mul_assoc, mul_comm r, mul_assoc, ← pow_succ', ← pow_succ', ← pow_succ',
      show 2*m-2+1=2*m-1 by omega, show m+1-2+1=m by omega]

private lemma z_values (m : ℕ) (hm : 5 ≤ m) (h : m % 4 = 1 ∨ m % 4 = 2)
    (s : Finset K) (hp : (∏ r ∈ s, (X - C r)) = poly K m) (r : K) (hr : r ∈ s) :
    z s r = if m % 4 = 1 then 1/(r*(r+1)) else 1+1/(r^m+r^2+1) := by
  have ⟨hv,hd,hz⟩ := ratio_at_root s r hr _ hp
  have ⟨h1,h2⟩ := eval_derivs m hm h r
  rw [h1] at hd
  rw [h1,h2] at hz
  simp only [poly, eval_add, eval_pow, eval_X, eval_one, CharTwo.add_eq_zero] at hv
  split
  · next hodd =>
    simp only [show (m+1) % 2=0 by omega, show m % 2=1 by omega,
      Nat.cast_zero, Nat.cast_one, zero_mul, zero_add, one_mul] at hd hz
    have hs : r^2+1 = (r+1)*(r+1) := by
      rw [mul_add, add_mul, one_mul, mul_one, ← add_assoc, add_assoc (r*r), CharTwo.add_self_eq_zero, add_zero, sq]
    rw [hs] at hd hz
    have hn : r+1 ≠ 0 := left_ne_zero_of_mul hd
    have hc : z s r * (r*(r+1)) * (r+1) = 1 * (r+1) := by
      rw [one_mul, mul_assoc, mul_assoc, mul_left_comm, hz, mul_add, mul_add, ← pow_succ',
        show 2*m-1+1 = 2*m by omega, ← pow_succ', ← pow_succ']
      rw [add_comm r 1, ← CharTwo.sub_eq_add 1 r, eq_sub_iff_add_eq]
      exact hv
    have hm1 := mul_right_cancel₀ hn hc
    exact (eq_div_iff (right_ne_zero_of_mul (hm1.symm ▸ one_ne_zero : z s r * (r*(r+1)) ≠ 0))).mpr hm1
  · next heven =>
    simp only [show (m+1) % 2=1 by omega, show m % 2=0 by omega,
      Nat.cast_zero, Nat.cast_one, zero_mul, zero_add, one_mul] at hd hz
    apply mul_right_cancel₀ hd
    rw [hz, add_mul, one_mul, div_mul_cancel₀ _ hd, add_assoc, CharTwo.add_self_eq_zero, add_zero]
end Parity
end

noncomputable section
namespace Parity
open Polynomial

private lemma third_power {K : Type} [Field K] [CharP K 2]
    (t : Multiset K) (ht : (0 : K) ∉ t) :
    let f := (t.map fun a => (X - C a : K[X])).prod
    (f.coeff 0)^2 * f.coeff 3 + f.coeff 0 * f.coeff 1 * f.coeff 2 + (f.coeff 1)^3 =
      (f.coeff 0)^3 * (t.map (fun a => (a⁻¹)^3)).sum := by
  induction t using Multiset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @cons a t ih =>
    simp only [Multiset.mem_cons, not_or] at ht
    specialize ih ht.2
    let f := (t.map fun a => (X - C a : K[X])).prod
    let S := (t.map (fun a => (a⁻¹)^3)).sum
    change (f.coeff 0)^2 * f.coeff 3 + f.coeff 0 * f.coeff 1 * f.coeff 2 + (f.coeff 1)^3 =
      (f.coeff 0)^3 * S at ih
    have ha : a ≠ 0 := Ne.symm ht.1
    have eq : ∀ n : ℕ, ((X - C a) * f).coeff (n+1) =
        f.coeff n + a * f.coeff (n+1) := by
      intro n
      rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, CharTwo.sub_eq_add]
    have he : ((X - C a) * f).coeff 0 = a * f.coeff 0 := by
      rw [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, CharTwo.sub_eq_add, zero_add]
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    change let g := (X - C a) * f
           (g.coeff 0)^2 * g.coeff 3 + g.coeff 0 * g.coeff 1 * g.coeff 2 + (g.coeff 1)^3 =
             (g.coeff 0)^3 * ((a⁻¹)^3 + S)
    dsimp only
    rw [he, eq 2, eq 1, eq 0, mul_add ((a * f.coeff 0)^3), ← mul_pow,
      mul_comm a, mul_inv_cancel_right₀ ha]
    grind

lemma invcube {K : Type} [Field K] [CharP K 2] [IsAlgClosed K] (k : ℕ) (hk : 5 ≤ k) :
    ((((X : K[X])^k + X + 1).roots.map (fun a => (a⁻¹)^3)).sum) = 1 := by
  let f := (X : K[X])^k + X + 1
  have hm : f.Monic := by
    rw [show f = X^k + (X + 1) by unfold f; rw [add_assoc]]
    exact monic_X_pow_add (by apply lt_of_le_of_lt (degree_add_le _ _); rw [degree_X, degree_one, max_eq_left (by decide)]; exact_mod_cast (show 1 < k by omega))
  have h0 : (0 : K) ∉ f.roots := by
    rw [mem_roots hm.ne_zero]
    simp [IsRoot, f, zero_pow (show k ≠ 0 by omega)]
  have h := third_power f.roots h0
  dsimp only at h
  rw [← (IsAlgClosed.splits f).eq_prod_roots_of_monic hm] at h
  have e (i : ℕ) (hi : i ≤ 3) : f.coeff i = (X + 1 : K[X]).coeff i := by
    simp only [f, coeff_add, coeff_X_pow, ite_eq_right (show ¬ i = k by omega), zero_add]
  rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide)] at h
  simpa [coeff_X, Polynomial.coeff_one] using h.symm

end Parity
end

noncomputable section
namespace Parity
open Polynomial
variable {K : Type} [Field K] [CharP K 2]

private lemma cast_pair (n : ℕ) : (n.choose 2 : K) = ((n / 2 % 2 : ℕ) : K) := by
  have h : n.choose 2 % 2 = (n / 2) % 2 := by
    have h' := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := n) (k := 2)
    simpa [Nat.ModEq] using h'
  rw [CharTwo.natCast_eq_mod (n.choose 2), h]

private lemma eval_sum {s : Finset K} {m : ℕ}
    (hp : (∏ r ∈ s, (X - C r)) = poly K m) (a : K) :
    (poly K m).eval a = ∏ r ∈ s, (r+a) := by
  rw [← hp, eval_prod]
  simp only [eval_add, eval_X, eval_C, CharTwo.sub_eq_add, add_comm]

private lemma eval_nn {s : Finset K} {m : ℕ}
    (hp : (∏ r ∈ s, (X - C r)) = poly K m) {a : K} (ha : (poly K m).eval a ≠ 0)
    (r : K) (hr : r ∈ s) : r+a ≠ 0 :=
  (Finset.prod_ne_zero_iff.mp ((eval_sum hp a) ▸ ha)) r hr

private lemma eval_shift {s : Finset K} {m : ℕ}
    (hp : (∏ r ∈ s, (X - C r)) = poly K m) {a : K} (ha : (poly K m).eval a ≠ 0) :
    (poly K m).comp (X + C a) = C ((poly K m).eval a) *
      (∏ r ∈ s, (1 + C (1/(r+a)) * X)) := by
  rw [eval_sum hp, map_prod, ← Finset.prod_mul_distrib, ← hp, ← coe_compRingHom_apply,
    map_prod]
  apply Finset.prod_congr rfl
  intro r hr
  rw [coe_compRingHom_apply, sub_comp, X_comp, C_comp, CharTwo.sub_eq_add,
    mul_add, mul_one, ← mul_assoc, ← map_mul, mul_one_div, div_self (eval_nn hp ha r hr),
    C_1, one_mul, map_add]
  ac_rfl

private lemma eval_12 {s : Finset K} {m : ℕ}
    (hp : (∏ r ∈ s, (X - C r)) = poly K m) {a : K} (ha : (poly K m).eval a ≠ 0) :
    (∑ r ∈ s, 1/(r+a)) =
      (a^(2*m-1) * (2*m : ℕ) + a^(m+1-1) * (m+1 : ℕ) + a^2 + 1) / (poly K m).eval a ∧
    e2 s (fun r => 1/(r+a)) =
      (a^(2*m-2) * ((2*m).choose 2 : K) + a^(m+1-2) * ((m+1).choose 2 : K) + a) /
        (poly K m).eval a := by
  classical
  have h := eval_shift hp ha
  unfold poly at h
  rw [add_comp, add_comp, add_comp, add_comp, pow_comp, pow_comp, pow_comp, X_comp,
    one_comp] at h
  constructor
  · rw [eq_div_iff ha, mul_comm, ← coeff_one, ← coeff_C_mul, poly, ← h]
    simp only [coeff_add, coeff_X_add_C_pow, Nat.choose_one_right, coeff_X_one, coeff_C_succ,
      Polynomial.coeff_one, add_zero]
    norm_num
    rw [show (3 : K) = 1 by rw [show (3:K)=2+1 by norm_num, CharTwo.two_eq_zero, zero_add], mul_one]
  · rw [eq_div_iff ha, mul_comm, e2, ← coeff_C_mul, poly, ← h]
    simp only [coeff_add, coeff_X_add_C_pow, coeff_C_succ, Polynomial.coeff_one, add_zero]
    norm_num [coeff_X]
    rw [show (3 : K) = 1 by rw [show (3:K)=2+1 by norm_num, CharTwo.two_eq_zero, zero_add], mul_one]

theorem eval_odd [IsAlgClosed K] (m : ℕ) (hm : 5 ≤ m) (hmod : m % 4 = 1)
    (s : Finset K) (_hc : s.card = 2*m) (hp : (∏ r ∈ s, (X - C r)) = poly K m) :
    e2 s (fun r => 1/(r*(r+1))) = 0 := by
  classical
  have h0 : (poly K m).eval 0 = 1 := by simp [poly, zero_pow (show 2*m ≠ 0 by omega)]
  have h1 : (poly K m).eval 1 = 1 := by simp [poly, CharTwo.add_self_eq_zero]
  have q0 := eval_12 hp (h0.trans_ne one_ne_zero)
  have q1 := eval_12 hp (h1.trans_ne one_ne_zero)
  simp only [h0, add_zero, zero_pow (show 2*m-1 ≠ 0 by omega),
    zero_pow (show 2*m-2 ≠ 0 by omega), zero_pow (show m+1-1 ≠ 0 by omega),
    zero_pow (show m+1-2 ≠ 0 by omega), zero_pow (show 2 ≠ 0 by decide),
    zero_mul, zero_add, div_one] at q0
  have hc1 : ((m+1 : ℕ) : K) = 0 := by
    rw [CharTwo.natCast_eq_mod, show (m+1) % 2=0 by omega, Nat.cast_zero]
  simp only [h1, cast_pair, show 2*m/2 % 2=1 by omega, show (m+1)/2 % 2=1 by omega,
    one_pow, one_mul, hc1, Nat.cast_one, CharTwo.add_self_eq_zero, zero_add, div_one,
    show ((2*m : ℕ) : K) = 0 by rw [Nat.cast_mul, Nat.cast_two, CharTwo.two_eq_zero, zero_mul]]
    at q1
  have hh (r : K) (hr : r ∈ s) : 1/(r*(r+1)) = 1/r + 1/(r+1) := by
    have hn : r ≠ 0 := by simpa using eval_nn hp (h0.trans_ne one_ne_zero) r hr
    have hn' := eval_nn hp (h1.trans_ne one_ne_zero) r hr
    field_simp
    linear_combination -r * CharTwo.two_eq_zero (R := K)
  rw [e2_congr hh, e2_add, q0.1, q0.2, q1.1, q1.2]
  have hs : (∑ r ∈ s, 1/r * (1/(r+1))) = 1 := by
    simp_rw [one_div_mul_one_div]
    rw [Finset.sum_congr rfl hh, Finset.sum_add_distrib, q0.1, q1.1, add_zero]
  rw [hs]
  simp [CharTwo.add_self_eq_zero]

-- For m = 2k, the odd derivative is the square of X^k + X + 1.
private lemma aux_root {m k : ℕ} (hk : 5 ≤ k) (hm : m = 2*k)
    {a : K} (ha : a ∈ ((X : K[X])^k + X + 1).roots) :
    a ≠ 0 ∧ a^m = a^2 + 1 ∧ (poly K m).eval a = a^4 := by
  have hv := (mem_roots'.mp ha).2
  simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_one, add_assoc,
    CharTwo.add_eq_zero] at hv
  have hv' : a^m = a^2 + 1 := by
    rw [hm, mul_comm 2 k, pow_mul, hv, CharTwo.add_sq, one_pow]
  refine ⟨?_, hv', ?_⟩
  · intro h
    rw [h, zero_pow (by omega), zero_add] at hv
    exact zero_ne_one hv
  · simp only [poly, eval_add, eval_pow, eval_X, eval_one]
    rw [mul_comm 2 m, pow_mul, pow_succ a m, hv', CharTwo.add_sq, one_pow, ← pow_mul]
    rw [show 2*2=4 by rfl, add_mul, one_mul, ← pow_succ]
    grind

private lemma aux_sums {s : Finset K} {m k : ℕ} (hk : 5 ≤ k) (hm : m = 2*k)
    (hmod : m % 4 = 2) (hp : (∏ r ∈ s, (X - C r)) = poly K m)
    {a : K} (ha : a ∈ ((X : K[X])^k + X + 1).roots) :
    (∑ r ∈ s, 1/(r+a)) = 0 ∧
    e2 s (fun r => a * (1/(r+a))) = (a⁻¹)^3 := by
  classical
  obtain ⟨ha0, ha1, ha4⟩ := aux_root hk hm ha
  have h := eval_12 hp (ha4.trans_ne (pow_ne_zero 4 ha0))
  have hc1 : ((m+1 : ℕ) : K) = 1 := by
    rw [CharTwo.natCast_eq_mod, show (m+1) % 2=1 by omega, Nat.cast_one]
  have hc0 : ((2*m : ℕ) : K) = 0 := by
    rw [CharTwo.natCast_eq_mod, show (2*m) % 2=0 by omega, Nat.cast_zero]
  simp only [ha4, cast_pair, show 2*m/2 % 2=0 by omega, show (m+1)/2 % 2=1 by omega,
    Nat.cast_zero, Nat.cast_one, hc0, hc1, mul_zero, zero_add, mul_one, Nat.add_sub_cancel,
    ha1] at h
  constructor
  · rw [h.1]
    simp [CharTwo.add_self_eq_zero, CharTwo.add_cancel_right, add_right_comm]
  · rw [e2_mul _ _ (fun r => 1/(r+a)), h.2]
    have hv : a^(m+1-2) + a = 1/a := by
      rw [eq_div_iff ha0, add_mul, ← pow_succ, show m+1-2+1=m by omega, ha1,
        ← sq, add_right_comm, CharTwo.add_self_eq_zero, zero_add]
    rw [hv]
    field_simp

private lemma aux_orth {s : Finset K} {m k : ℕ} (hk : 5 ≤ k) (hm : m = 2*k)
    (hmod : m % 4 = 2) (hp : (∏ r ∈ s, (X - C r)) = poly K m)
    {a b : K} (ha : a ∈ ((X : K[X])^k + X + 1).roots)
    (hb : b ∈ ((X : K[X])^k + X + 1).roots) :
    (∑ r ∈ s, a * (1/(r+a)) * (b * (1/(r+b)))) = 0 := by
  have hsa := (aux_sums hk hm hmod hp ha).1
  have hsb := (aux_sums hk hm hmod hp hb).1
  by_cases hab : a = b
  · subst b
    simp only [← CharTwo.sum_mul_self, ← Finset.mul_sum, hsa, mul_zero]
  have hn : a + b ≠ 0 := mt CharTwo.add_eq_zero.mp hab
  obtain ⟨ha0, _, ha4⟩ := aux_root hk hm ha
  obtain ⟨hb0, _, hb4⟩ := aux_root hk hm hb
  have hi (r : K) (hr : r ∈ s) :
      a * (1/(r+a)) * (b * (1/(r+b))) = a*b/(a+b) * (1/(r+a) + 1/(r+b)) := by
    have h1 := eval_nn hp (ha4.trans_ne (pow_ne_zero 4 ha0)) r hr
    have h2 := eval_nn hp (hb4.trans_ne (pow_ne_zero 4 hb0)) r hr
    field_simp
    grind
  rw [Finset.sum_congr rfl hi, ← Finset.mul_sum, Finset.sum_add_distrib, hsa, hsb,
    zero_add, mul_zero]

private lemma frac_expand [IsAlgClosed K] {k : ℕ} (hk : 5 ≤ k) (hmod : k % 2=1)
    {r : K} (hr : r^k+r+1 ≠ 0) :
    ((((X : K[X])^k + X + 1).roots.map (fun a => a * (1/(r+a)))).sum) =
      1/(r^k+r+1) := by
  let p : K[X] := X^k + X + 1
  have hpk : p.natDegree = k := by
    dsimp [p]
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_X_pow]
    · rw [natDegree_X_pow]
      exact lt_of_le_of_lt (natDegree_add_le _ _) (by simp; omega)
  have heval : p.eval r = r^k+r+1 := by simp [p]
  have hs : p.Splits := IsAlgClosed.splits _
  have hn : p.eval r ≠ 0 := heval.trans_ne hr
  have hd := hs.eval_derivative_div_eval_of_ne_zero hn
  have hder : r * p.derivative.eval r = r^k+r := by
    have hc : (k : K) = 1 := by rw [CharTwo.natCast_eq_mod, hmod, Nat.cast_one]
    simp only [p, derivative_add, derivative_X_pow, derivative_X, derivative_one, add_zero,
      eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_C, hc, one_mul]
    rw [mul_add, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have hc : (p.roots.card : K) = 1 := by
    rw [hs.natDegree_eq_card_roots.symm, hpk, CharTwo.natCast_eq_mod, hmod, Nat.cast_one]
  have hlin : (p.roots.map (fun a => a * (1/(r+a)))).sum =
      (p.roots.card : K) + r * (p.roots.map fun a => 1/(r-a)).sum := by
    rw [← Multiset.sum_map_mul_left, ← show (p.roots.map (fun _ => (1:K))).sum = (p.roots.card:K) by simp, ← Multiset.sum_map_add]
    apply congrArg Multiset.sum
    refine Multiset.map_congr rfl ?_
    intro a ha
    have hna : r - a ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      apply hn
      rw [h]
      exact (mem_roots'.mp ha).2
    rw [← CharTwo.sub_eq_add, CharTwo.eq_add_iff_add_eq, ← add_mul, add_comm a, ← CharTwo.sub_eq_add, mul_one_div, div_self hna]
  change (p.roots.map (fun a => a * (1/(r+a)))).sum = _
  rw [hlin, hc, ← hd, ← mul_div_assoc, hder, heval, one_add_div hr]
  grind

private lemma aux_ns {s : Finset K} {m k : ℕ} (hk : 5 ≤ k) (hm : m = 2*k)
    (hp : (∏ r ∈ s, (X - C r)) = poly K m) {r : K} (hr : r ∈ s) :
    r^k+r+1 ≠ 0 := by
  intro h
  have hroot : r ∈ ((X : K[X])^k + X + 1).roots := by
    rw [mem_roots']
    refine ⟨?_, by simpa [IsRoot] using h⟩
    intro he
    have he' := congrArg (eval 0) he
    simp [zero_pow (show k ≠ 0 by omega)] at he'
  obtain ⟨ha, _, he⟩ := aux_root hk hm hroot
  exact eval_nn hp (he.trans_ne (pow_ne_zero 4 ha)) r hr (CharTwo.add_self_eq_zero r)

omit [CharP K 2] in
private lemma aux_mszero (s : Finset K) (t : Multiset K) (u : K → K → K)
    (h : ∀ a ∈ t, (∑ r ∈ s, u a r) = 0) :
    (∑ r ∈ s, (t.map fun a => u a r).sum) = 0 := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib]
    rw [h a (by simp), zero_add]
    exact ih fun b hb => h b (by simp [hb])

private lemma aux_eval [IsAlgClosed K] {s : Finset K} {m k : ℕ} (hk : 5 ≤ k) (hm : m = 2*k)
    (hmod : m % 4 = 2) (hp : (∏ r ∈ s, (X - C r)) = poly K m) :
    (∑ r ∈ s, 1/(r^k+r+1)) = 0 ∧ e2 s (fun r => 1/(r^k+r+1)) = 1 := by
  classical
  let t := ((X : K[X])^k + X + 1).roots
  let u : K → K → K := fun a r => a * (1/(r+a))
  have he (r : K) (hr : r ∈ s) : (t.map fun a => u a r).sum = 1/(r^k+r+1) :=
    frac_expand hk (by omega) (aux_ns hk hm hp hr)
  have hz (a : K) (ha : a ∈ t) : (∑ r ∈ s, u a r) = 0 := by
    dsimp [u]
    rw [← Finset.mul_sum, (aux_sums hk hm hmod hp ha).1, mul_zero]
  constructor
  · rw [← Finset.sum_congr rfl he]
    exact aux_mszero s t u hz
  · rw [← e2_congr he, e2_multiset s t u hz (fun _ ha _ hb => aux_orth hk hm hmod hp ha hb),
      ← invcube (K := K) k hk]
    apply congrArg Multiset.sum
    refine Multiset.map_congr rfl ?_
    exact fun _ ha => (aux_sums hk hm hmod hp ha).2

theorem eval_even [IsAlgClosed K] (m : ℕ) (hm : 10 ≤ m) (hmod : m % 4 = 2)
    (s : Finset K) (hc : s.card = 2*m) (hp : (∏ r ∈ s, (X - C r)) = poly K m) :
    e2 s (fun r => 1 + 1/(r^m+r^2+1)) = 1 := by
  classical
  let k := m/2
  have hk : 5 ≤ k := by unfold k; omega
  have hm' : m = 2*k := by unfold k; omega
  obtain ⟨hz, he⟩ := aux_eval hk hm' hmod hp
  have hsq (r : K) : 1/(r^m+r^2+1) = (1/(r^k+r+1))^2 := by
    rw [div_pow, one_pow, CharTwo.add_sq, one_pow, CharTwo.add_sq, ← pow_mul, hm', mul_comm k]
  have hone : e2 s (fun _ => 1) = 0 := by
    unfold e2
    simp only [C_1, one_mul, Finset.prod_const, hc, coeff_one_add_X_pow, cast_pair,
      show 2*m/2 % 2=0 by omega, Nat.cast_zero]
  simp_rw [hsq]
  rw [e2_add, hone, e2_sq s (fun r => 1/(r^k+r+1)), he]
  simp only [one_mul, ← sum_pow_char (p := 2), hz, zero_pow (by decide : 2 ≠ 0), one_pow,
    zero_add, mul_zero, add_zero]

end Parity
end

open Parity in
theorem Conjectures.Goldbach.F2tChar2TwinShiftedPowerParityObstruction : (by
  classical
  exact
    ∀ m : ℕ, (m % 4 = 1 ∧ 5 ≤ m) ∨ (m % 4 = 2 ∧ 10 ≤ m) →
      ¬ Irreducible (Polynomial.X ^ (2 * m) + Polynomial.X ^ (m + 1) + Polynomial.X ^ 3 +
        Polynomial.X + 1 : Polynomial (ZMod 2))) := by
  classical
  intro m h hi
  have hm : 5 ≤ m := by omega
  obtain ⟨K, _, _, _, s, hc, hp, hb⟩ := exists_ber m hm hi
  have he := combine s
  rw [hb, hc, lucas_four K] at he
  have hz := z_values m hm (by omega) s hp
  rcases h with ⟨ho, hlo⟩ | ⟨ho, hlo⟩
  · have hv : e2 s (z s) = e2 s (fun r => 1/(r*(r+1))) := by
      exact e2_congr fun r hr => (hz r hr).trans (ite_eq_left ho)
    rw [hv, eval_odd m hlo ho s hc hp, show m/2 % 2=0 by omega, Nat.cast_zero, add_zero] at he
    exact zero_ne_one he
  · have hv : e2 s (z s) = e2 s (fun r => 1+1/(r^m+r^2+1)) := by
      exact e2_congr fun r hr => (hz r hr).trans (ite_eq_right (by omega))
    rw [hv, eval_even m hlo ho s hc hp, show m/2 % 2=1 by omega, Nat.cast_one,
      CharTwo.add_self_eq_zero] at he
    exact one_ne_zero he
