import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Foundations

/-! The polynomial sieve is indexed by sets of distinct irreducible factors.
The cutoff is the total degree of these factors, and a forbidden modulus
is included so the same definitions also apply inside a progression. -/

noncomputable section
namespace PosSplit.Selberg
open Polynomial Finset
open scoped Classical

def deg (S : Finset R) : ℕ := ∑ p ∈ S, p.natDegree

def size (p : R) : ℝ := (2:ℝ)^p.natDegree

def b (p : R) : ℝ := (size p - 1)⁻¹

def a (p G : R) : ℝ := size p * (if p ∣ G then 1 else 0) - 1

private theorem finite_degrees (L : ℕ) :
    Set.Finite {p : R | p.natDegree ≤ L} := by
  let f := fun (p : R) (i : Fin (L+1)) => p.coeff i
  apply Set.Finite.of_finite_image (f:=f) (Set.toFinite _)
  intro p hp q hq he
  change p.natDegree ≤ L at hp
  change q.natDegree ≤ L at hq
  ext i
  by_cases hi : i < L+1
  · exact congrFun he ⟨i,hi⟩
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i),
      coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i)]

def sets (M : R) (L : ℕ) : Finset (Finset R) :=
  (finite_degrees L).toFinset.powerset.filter fun S =>
    (∀ p ∈ S, Irreducible p ∧ IsCoprime M p) ∧ deg S ≤ L

def B (M : R) (L : ℕ) : ℝ := ∑ S ∈ sets M L, ∏ p ∈ S, b p

def V (M : R) (L : ℕ) (G : R) : ℝ := ∑ S ∈ sets M L, ∏ p ∈ S, -(b p * a p G)

variable {M : R} {L : ℕ} {S T : Finset R}

theorem deg_mono (h : S ⊆ T) : deg S ≤ deg T :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.zero_le _

theorem deg_mem {p : R} (hp : p ∈ S) : p.natDegree ≤ deg S :=
  single_le_sum (f:=fun p : R => p.natDegree) (fun _ _ => Nat.zero_le _) hp

theorem mem_sets : S ∈ sets M L ↔ (∀ p ∈ S, Irreducible p ∧ IsCoprime M p) ∧ deg S ≤ L := by
  rw [sets, mem_filter, mem_powerset]
  refine and_iff_right_of_imp fun h p hp => ?_
  exact (Set.Finite.mem_toFinset _).mpr ((deg_mem hp).trans h.2)

theorem mem_sets_of_subset (h : T ⊆ S) (hS : S ∈ sets M L) : T ∈ sets M L :=
  mem_sets.mpr ⟨fun p hp => (mem_sets.mp hS).1 p (h hp),
    (deg_mono h).trans (mem_sets.mp hS).2⟩

theorem prod_ne_zero (hS : S ∈ sets M L) : (∏ p ∈ S, p) ≠ 0 :=
  prod_ne_zero_iff.mpr fun p hp => ((mem_sets.mp hS).1 p hp).1.ne_zero

theorem natDegree_prod_eq_deg (hS : S ∈ sets M L) : (∏ p ∈ S, p).natDegree = deg S :=
  natDegree_prod S (fun p => p) fun p hp => ((mem_sets.mp hS).1 p hp).1.ne_zero

theorem prod_coprime_of_mem_sets (hS : S ∈ sets M L) : IsCoprime M (∏ p ∈ S, p) :=
  IsCoprime.prod_right fun p hp => ((mem_sets.mp hS).1 p hp).2

theorem two_le_size {p : R} (hp : Irreducible p) : 2 ≤ size p :=
  le_self_pow₀ (by norm_num) hp.natDegree_pos.ne'

theorem b_pos {p : R} (hp : Irreducible p) : 0 < b p :=
  inv_pos.mpr (sub_pos.mpr ((by norm_num : (1:ℝ) < 2).trans_le (two_le_size hp)))

@[simp] theorem empty_mem_sets (M : R) (L : ℕ) : ∅ ∈ sets M L := by
  simp [mem_sets, deg]

theorem B_pos (M : R) (L : ℕ) : 0 < B M L := by
  apply sum_pos
  · exact fun S hS => prod_pos fun p hp => b_pos ((mem_sets.mp hS).1 p hp).1
  · exact ⟨∅, empty_mem_sets M L⟩

end PosSplit.Selberg

end

/-! Exact distribution of binary monic polynomials modulo one or two coprime factors. -/

namespace PosSplit
open Polynomial Finset
open scoped Classical

theorem card_monics (n : ℕ) : (monics n).card = 2 ^ n := by
  let f := fun v : Fin n → F => X ^ n + ∑ i : Fin n, monomial (i : ℕ) (v i)
  have hi : Function.Injective f := by
    intro x y h
    have hv := add_left_cancel (show X ^ n + ∑ i : Fin n, monomial (i : ℕ) (x i) =
      X ^ n + ∑ i : Fin n, monomial (i : ℕ) (y i) from h)
    funext i
    have hc := congrArg (fun G : R => G.coeff (i : ℕ)) hv
    simpa [finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Fin.val_inj] using hc
  change (univ.image f).card = _
  rw [card_image_of_injective _ hi, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]

private lemma monic_binary {G : R} (h : G ≠ 0) : G.Monic := by
  have hh : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact hh G.leadingCoeff (leadingCoeff_ne_zero.mpr h)

private theorem mem_monics_degree {G : R} {n : ℕ} :
    G ∈ monics n ↔ G.degree = n := by
  rw [mem_monics]
  constructor
  · rintro ⟨hm, hn⟩
    exact (degree_eq_iff_natDegree_eq hm.ne_zero).mpr hn
  · intro h
    have hg : G ≠ 0 := by intro hz; rw [hz, degree_zero] at h; simp at h
    exact ⟨monic_binary hg, natDegree_eq_of_degree_eq_some h⟩

theorem card_monics_mod {n : ℕ} {M b : R} (hM : M ≠ 0) (hn : M.natDegree ≤ n) :
    ((monics n).filter (fun G => M ∣ G - b)).card = 2 ^ (n-M.natDegree) := by
  rw [← card_monics]
  let r := b % M
  have hd : r.degree < (n : WithBot ℕ) := by
    apply (degree_mod_lt b hM).trans_le
    rw [degree_eq_natDegree hM]
    exact_mod_cast hn
  have hb : M ∣ b - r := by
    refine ⟨b / M, ?_⟩
    dsimp [r]
    rw [EuclideanDomain.mod_eq_sub_mul_div, sub_sub_cancel]
  symm
  apply card_bij (fun H _ => M * H + r)
  · intro H hH
    refine mem_filter.mpr ⟨mem_monics_degree.mpr ?_, ?_⟩
    · have hh : (M * H).degree = n := by
        rw [degree_mul, mem_monics_degree.mp hH, degree_eq_natDegree hM]
        exact_mod_cast Nat.add_sub_of_le hn
      exact (degree_add_eq_left_of_degree_lt (hd.trans_eq hh.symm)).trans hh
    · rw [show M * H + r - b = M * H - (b - r) by ring]
      exact dvd_sub (dvd_mul_right M H) hb
  · intro H _ K _ h
    exact mul_left_cancel₀ hM (add_right_cancel h)
  · intro G hG
    obtain ⟨hG,hbG⟩ := mem_filter.mp hG
    have hgr : M ∣ G - r := by
      rw [show G - r = G - b + (b - r) by ring]
      exact dvd_add hbG hb
    obtain ⟨H,he⟩ := hgr
    refine ⟨H, mem_monics_degree.mpr ?_, (eq_add_of_sub_eq he).symm⟩
    have hGd := mem_monics_degree.mp hG
    have hh : (M * H).degree = n := by
      rw [← he, degree_sub_eq_left_of_degree_lt (hd.trans_eq hGd.symm), hGd]
    have hH : H ≠ 0 := by
      intro hz
      rw [hz, mul_zero, degree_zero] at hh
      simp at hh
    rw [degree_eq_natDegree hH]
    have hnat := natDegree_eq_of_degree_eq_some hh
    rw [natDegree_mul hM hH] at hnat
    congr 1
    omega

theorem card_monics_mod_dvd {n : ℕ} {M S b : R} (hM : M ≠ 0) (hS : S ≠ 0)
    (hc : IsCoprime M S) (hn : M.natDegree + S.natDegree ≤ n) :
    (((monics n).filter (fun G => M ∣ G - b)).filter (fun G => S ∣ G)).card =
      2 ^ (n-M.natDegree-S.natDegree) := by
  obtain ⟨x,y,hxy⟩ := hc
  let r := y * S * b
  have hMr : M ∣ b - r := by
    refine ⟨x*b, ?_⟩
    dsimp [r]
    linear_combination -b * hxy
  have hSr : S ∣ r := dvd_mul_of_dvd_left (dvd_mul_left S y) b
  have he : ((monics n).filter (fun G => M ∣ G - b)).filter (fun G => S ∣ G) =
      (monics n).filter (fun G => M * S ∣ G - r) := by
    ext G
    simp only [mem_filter, and_assoc]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨h1,h2⟩
      apply IsCoprime.mul_dvd (show IsCoprime M S from ⟨x,y,hxy⟩) _ (dvd_sub h2 hSr)
      rw [show G - r = G - b + (b - r) by ring]
      exact dvd_add h1 hMr
    · intro h
      refine ⟨?_, ?_⟩
      · rw [show G - b = (G - r) - (b - r) by ring]
        exact dvd_sub ((dvd_mul_right _ _).trans h) hMr
      · have h' := dvd_add ((dvd_mul_left _ _).trans h) hSr
        rwa [sub_add_cancel] at h'
  rw [he, card_monics_mod (mul_ne_zero hM hS) (by rwa [natDegree_mul hM hS]),
    natDegree_mul hM hS, Nat.sub_sub]

end PosSplit

/-! Exact prime values of the sieve weight, and its local algebra. -/

noncomputable section
namespace PosSplit.Selberg
open Polynomial Finset
open scoped Classical

theorem V_prime (M : R) {L n : ℕ} {G : R} (hG : G ∈ primes n) (hL : L < n) :
    V M L G = B M L := by
  obtain ⟨hG₁,hG₂⟩ := mem_primes.mp hG
  apply sum_congr rfl
  intro S hS
  apply prod_congr rfl
  intro p hp
  obtain ⟨hi,hd⟩ := mem_sets.mp hS
  have hir := (hi p hp).1
  have h : ¬ p ∣ G := by
    intro hdiv
    have ha := (hir.dvd_irreducible_iff_associated hG₂).mp hdiv
    have hge := natDegree_le_of_dvd ha.symm.dvd hir.ne_zero
    rw [(mem_monics.mp hG₁).2] at hge
    exact hL.not_ge (hge.trans ((deg_mem hp).trans hd))
  simp [a,h]

theorem local_square (p G : R) :
    a p G ^ 2 = (size p - 1) + (size p - 2) * a p G := by
  unfold a
  split <;> ring

theorem b_mul_size_sub_one {p : R} (hp : Irreducible p) : b p * (size p - 1) = 1 :=
  inv_mul_cancel₀ (by linarith [two_le_size hp])

theorem b_mul_size_sub_two_le {p : R} (hp : Irreducible p) :
    b p * (size p - 2) ≤ 1 := by
  calc
    _ ≤ b p * (size p - 1) := mul_le_mul_of_nonneg_left (by linarith) (b_pos hp).le
    _ = 1 := b_mul_size_sub_one hp

end PosSplit.Selberg

end

/-! A finite proof of the lower bound for the normalizing constant.
Removing a factor preserves a degree cutoff. After grouping by support,
the same observation controls repetitions without an infinite Euler product. -/

noncomputable section
namespace PosSplit.Selberg

open Polynomial Finset
open scoped Classical

def mass (A : Finset R) : ℝ := ∑ G ∈ A, 1 / size G

def below (k : ℕ) : Finset R := (range k).biUnion monics

def avoid (S A : Finset R) : Finset R :=
  A.filter fun G => ∀ p ∈ S, ¬ p ∣ G

def factorsBelow (k : ℕ) (G : R) : Finset R :=
  (below k).filter (fun p => Irreducible p ∧ p ∣ G)

def Down (A : Finset R) : Prop :=
  ∀ G ∈ A, G ≠ 0 ∧ ∀ H : R, H ∣ G → H ∈ A

lemma size_pos' (G : R) : 0 < size G := by unfold size; positivity

lemma monicF {G : R} (hg : G ≠ 0) : G.Monic := by
  have h : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact h G.leadingCoeff (leadingCoeff_ne_zero.mpr hg)

lemma mem_below {G : R} {k : ℕ} : G ∈ below k ↔ G ≠ 0 ∧ G.natDegree < k := by
  constructor
  · intro h
    obtain ⟨n,hn,hG⟩ := mem_biUnion.mp h
    obtain ⟨hm,he⟩ := mem_monics.mp hG
    exact ⟨hm.ne_zero, he ▸ mem_range.mp hn⟩
  · exact fun h => mem_biUnion.mpr
      ⟨G.natDegree, mem_range.mpr h.2, mem_monics.mpr ⟨monicF h.1, rfl⟩⟩

lemma down_below (k : ℕ) : Down (below k) := by
  intro G hg
  obtain ⟨h0,hk⟩ := mem_below.mp hg
  exact ⟨h0, fun H hd => mem_below.mpr
    ⟨ne_zero_of_dvd_ne_zero h0 hd, (natDegree_le_of_dvd hd h0).trans_lt hk⟩⟩

lemma mass_below (k : ℕ) : mass (below k) = k := by
  have hd : Set.PairwiseDisjoint (↑(range k) : Set ℕ) monics := by
    intro m _ n _ hmn
    apply disjoint_left.mpr
    exact fun _ hm hn => hmn ((mem_monics.mp hm).2.symm.trans (mem_monics.mp hn).2)
  unfold mass below
  rw [sum_biUnion hd]
  have h (n : ℕ) : ∑ G ∈ monics n, 1 / size G = (1:ℝ) := by
    have hs : ∀ G ∈ monics n, 1 / size G = (1:ℝ) / 2 ^ n := by
      intro G hg
      rw [size, (mem_monics.mp hg).2]
    rw [sum_congr rfl hs, sum_const, nsmul_eq_mul, card_monics]
    push_cast
    field_simp
  simp_rw [h]
  simp

lemma mass_mono {A B : Finset R} (h : A ⊆ B) : mass A ≤ mass B :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => div_nonneg zero_le_one (size_pos' _).le

lemma mass_multiples_le {A B : Finset R} {P : R} (hp : P ≠ 0)
    (h : ∀ G ∈ A, P ∣ G ∧ G / P ∈ B) (h0 : ∀ G ∈ A, G ≠ 0) :
    mass A ≤ (1 / size P) * mass B := by
  unfold mass
  rw [mul_sum]
  have he (G : R) (hg : G ∈ A) : P * (G / P) = G :=
    EuclideanDomain.mul_div_cancel' hp (h G hg).1
  apply sum_le_sum_of_injOn (fun G => G / P)
  · intro G hg H hh eq
    exact (he G hg).symm.trans ((congrArg (P * ·) eq).trans (he H hh))
  · exact image_subset_iff.mpr (fun G hg => (h G hg).2)
  · intro G hg
    have hq : G / P ≠ 0 := fun hz => h0 G hg (by rw [← he G hg, hz, mul_zero])
    have hsize : size G = size P * size (G / P) := by
      calc size G = size (P * (G / P)) := congrArg size (he G hg).symm
        _ = _ := by rw [size, natDegree_mul hp hq, pow_add]; rfl
    rw [hsize, one_div, mul_inv, one_div, one_div]
  · exact fun _ _ _ => mul_nonneg (div_nonneg zero_le_one (size_pos' _).le)
      (div_nonneg zero_le_one (size_pos' _).le)

lemma down_avoid {A : Finset R} (ha : Down A) (S : Finset R) : Down (avoid S A) := by
  intro G hg
  obtain ⟨hG,hS⟩ := mem_filter.mp hg
  exact ⟨(ha G hG).1, fun H hd => mem_filter.mpr
    ⟨(ha G hG).2 H hd, fun p hp h => hS p hp (h.trans hd)⟩⟩

lemma avoid_insert (p : R) (S A : Finset R) :
    avoid (insert p S) A = (avoid S A).filter (fun G => ¬ p ∣ G) := by
  ext G
  simp [avoid, and_left_comm, and_comm]

lemma mass_avoid_ge {A S : Finset R} (ha : Down A) (hS : ∀ p ∈ S, Irreducible p) :
    mass A * (∏ p ∈ S, (1 - 1 / size p)) ≤ mass (avoid S A) := by
  induction S using Finset.induction_on with
  | empty => simp [avoid]
  | @insert p S hp ih =>
    have irr := hS p (mem_insert_self _ _)
    have hdown := down_avoid ha S
    have hle : mass ((avoid S A).filter (fun G => p ∣ G)) ≤ 1 / size p * mass (avoid S A) := by
      apply mass_multiples_le irr.ne_zero
      · intro G hg
        obtain ⟨hG,hd⟩ := mem_filter.mp hg
        exact ⟨hd, (hdown G hG).2 _ ⟨p, by rw [mul_comm, EuclideanDomain.mul_div_cancel' irr.ne_zero hd]⟩⟩
      · exact fun G hg => (hdown G (mem_filter.mp hg).1).1
    have hsum := sum_filter_add_sum_filter_not (avoid S A) (fun G => p ∣ G)
      (fun G => 1 / size G)
    have hp1 : 0 ≤ 1 - 1 / size p := by
      have h2 := two_le_size irr
      exact sub_nonneg.mpr ((div_le_iff₀ (size_pos' p)).mpr (by linarith))
    rw [prod_insert hp, mul_left_comm, avoid_insert]
    apply (mul_le_mul_of_nonneg_left (ih (fun q hq => hS q (mem_insert_of_mem hq))) hp1).trans
    unfold mass at *
    linarith only [hsum, hle]

lemma distinct_coprime {p q : R} (hp : Irreducible p) (hq : Irreducible q) (h : p ≠ q) :
    IsCoprime p q := by
  refine (hp.isCoprime_or_dvd q).resolve_right fun hh => h ?_
  exact eq_of_monic_of_associated (monicF hp.ne_zero) (monicF hq.ne_zero)
    (hp.associated_of_dvd hq hh)

lemma product_dvd_iff {S : Finset R} (hs : ∀ p ∈ S, Irreducible p) (G : R) :
    (∏ p ∈ S, p) ∣ G ↔ ∀ p ∈ S, p ∣ G := by
  refine ⟨fun h p hp => (dvd_prod_of_mem (fun q => q) hp).trans h, ?_⟩
  exact Finset.prod_dvd_of_coprime (fun p hp q hq hne => distinct_coprime (hs p hp) (hs q hq) hne)

lemma mem_factorsBelow {k : ℕ} {G p : R} (hg : G ∈ below k) :
    p ∈ factorsBelow k G ↔ Irreducible p ∧ p ∣ G := by
  rw [factorsBelow, mem_filter]
  exact and_iff_right_of_imp fun h => (down_below k G hg).2 p h.2

lemma factors_mono {k : ℕ} {G H : R} (h : H ∣ G) :
    factorsBelow k H ⊆ factorsBelow k G := by
  intro p hp
  obtain ⟨hpk,hpr,hpd⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hpk,hpr,hpd.trans h⟩

/-- The sum of all reciprocal norms whose support is exactly S. -/
lemma mass_fiber_le (k : ℕ) {S : Finset R} (hS : ∀ p ∈ S, Irreducible p) :
    mass ((below k).filter (fun G => factorsBelow k G = S)) ≤ ∏ p ∈ S, b p := by
  let U := (below k).filter (fun G => factorsBelow k G ⊆ S)
  let P := ∏ p ∈ S, p
  have hp : P ≠ 0 := prod_ne_zero_iff.mpr fun p h => (hS p h).ne_zero
  have hu : Down U := by
    intro G hg
    obtain ⟨hG,hs⟩ := mem_filter.mp hg
    exact ⟨(mem_below.mp hG).1, fun H hd =>
      mem_filter.mpr ⟨(down_below k G hG).2 H hd, (factors_mono hd).trans hs⟩⟩
  have hA : avoid S U ⊆ {1} := by
    intro G hg
    obtain ⟨hU,hno⟩ := mem_filter.mp hg
    have h0 := (hu G hU).1
    refine mem_singleton.mpr ((monicF h0).eq_one_of_isUnit ?_)
    by_contra h
    obtain ⟨p,hp',hd⟩ := WfDvdMonoid.exists_irreducible_factor h h0
    obtain ⟨hG,hs⟩ := mem_filter.mp hU
    exact hno p (hs ((mem_factorsBelow hG).mpr ⟨hp',hd⟩)) hd
  have hw : mass U * (∏ p ∈ S, (1 - 1 / size p)) ≤ 1 := by
    refine ((mass_avoid_ge hu hS).trans (mass_mono hA)).trans_eq ?_
    simp [mass, size]
  have hprod : 1 / size P = (∏ p ∈ S, (1 - 1 / size p)) * ∏ p ∈ S, b p := by
    have hs : size P = ∏ p ∈ S, size p := by
      rw [size, show P = ∏ p ∈ S, p from rfl,
        natDegree_prod S (fun p => p) (fun p h => (hS p h).ne_zero), ← prod_pow_eq_pow_sum]
      rfl
    rw [hs, one_div, ← prod_inv_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun p hm => ?_
    have h1 := size_pos' p
    have h2 : 0 < size p - 1 := by linarith only [two_le_size (hS p hm)]
    rw [b]
    field_simp
  calc mass ((below k).filter (fun G => factorsBelow k G = S))
      ≤ (1 / size P) * mass U := by
        apply mass_multiples_le hp
        · intro G hg
          obtain ⟨hG,he⟩ := mem_filter.mp hg
          have hd : P ∣ G := (product_dvd_iff hS G).mpr fun p hm =>
            ((mem_factorsBelow hG).mp (he.symm ▸ hm)).2
          have hU : G ∈ U := mem_filter.mpr ⟨hG,he.subset⟩
          exact ⟨hd,(hu G hU).2 _ ⟨P, by rw [mul_comm, EuclideanDomain.mul_div_cancel' hp hd]⟩⟩
        · exact fun _ hg => (mem_below.mp (mem_filter.mp hg).1).1
    _ = (mass U * (∏ p ∈ S, (1 - 1 / size p))) * ∏ p ∈ S, b p := by rw [hprod]; ring
    _ ≤ _ := mul_le_of_le_one_left (prod_nonneg (fun p h => (b_pos (hS p h)).le)) hw

theorem mass_avoid_le_B {M : R} (L : ℕ) {S : Finset R}
    (hdiv : ∀ p : R, Irreducible p → p ∣ M → p ∈ S) :
    mass (avoid S (below (L+1))) ≤ B M L := by
  have hmap : ∀ G ∈ avoid S (below (L+1)), factorsBelow (L+1) G ∈ sets M L := by
    intro G hg
    obtain ⟨hG,hno⟩ := mem_filter.mp hg
    have hir (p : R) (hp : p ∈ factorsBelow (L+1) G) := (mem_factorsBelow hG).mp hp
    refine mem_sets.mpr ⟨fun p h => ⟨(hir p h).1, ?_⟩, ?_⟩
    · exact ((hir p h).1.isCoprime_or_dvd M).resolve_right (fun hd =>
        hno p (hdiv p (hir p h).1 hd) (hir p h).2) |>.symm
    · have hd := (product_dvd_iff (fun p hp => (hir p hp).1) G).mpr (fun p hp => (hir p hp).2)
      have hle := (natDegree_le_of_dvd hd (mem_below.mp hG).1).trans
        (Nat.le_of_lt_succ (mem_below.mp hG).2)
      rwa [natDegree_prod _ _ (fun p hp => (hir p hp).1.ne_zero)] at hle
  unfold mass B
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_le_sum fun T ht => ?_
  refine le_trans (mass_mono (A := (avoid S (below (L+1))).filter
    (fun G => factorsBelow (L+1) G = T)) ?_) (mass_fiber_le (L+1)
    (S:=T) (fun p hp => ((mem_sets.mp ht).1 p hp).1))
  exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩

theorem B_lower {M : R} (L : ℕ) {S : Finset R} (hS : ∀ p ∈ S, Irreducible p)
    (hdiv : ∀ p : R, Irreducible p → p ∣ M → p ∈ S) :
    ((L:ℝ)+1) * (∏ p ∈ S, (1-1/(2:ℝ)^p.natDegree)) ≤ B M L := by
  have h := (mass_avoid_ge (down_below (L+1)) hS).trans (mass_avoid_le_B L hdiv)
  rw [mass_below, Nat.cast_add, Nat.cast_one] at h
  exact h

end PosSplit.Selberg

end

/-!
A finite Selberg expansion over the binary polynomial ring.
We induct on a common set of eligible irreducibles. The two truncated weights
carry independent degree offsets m,n. This keeps the constant coefficient
exact even when a factor occurs in just one of the two weights.
-/

noncomputable section
namespace PosSplit.Selberg
open Polynomial Finset
open scoped Classical

private def wt (s : Finset R) (L m : ℕ) (G : R) : ℝ :=
  ∑ S ∈ s.powerset, if m + deg S ≤ L then ∏ p ∈ S, -(b p * a p G) else 0

private def den (s : Finset R) (L m n : ℕ) : ℝ :=
  ∑ S ∈ s.powerset, if m + deg S ≤ L ∧ n + deg S ≤ L then ∏ p ∈ S, b p else 0

private def cost (S : Finset R) : ℝ := ∏ p ∈ S, 3 * b p

private def value (s : Finset R) (c : Finset R → ℝ) (G : R) : ℝ :=
  ∑ S ∈ s.powerset, c S * ∏ p ∈ S, a p G

private structure Expansion (s : Finset R) (L m n : ℕ) (c : Finset R → ℝ) : Prop where
  first : c ∅ = den s L m n
  bound : ∀ S ⊆ s, |c S| ≤ den s L m n * cost S
  support : ∀ S ⊆ s, 2*L < m + n + deg S → c S = 0
  eval : ∀ G : R, wt s L m G * wt s L n G = value s c G

variable {s S : Finset R} {p : R} {L m n : ℕ}

private theorem deg_ins (hp : p ∉ S) : deg (insert p S) = p.natDegree + deg S :=
  sum_insert hp

private theorem wt_ins (hp : p ∉ s) (L m : ℕ) (G : R) :
    wt (insert p s) L m G = wt s L m G + -(b p * a p G) * wt s L (m + p.natDegree) G := by
  unfold wt
  rw [sum_powerset_insert hp, mul_sum]
  congr 1
  apply sum_congr rfl
  intro S hS
  have he : p ∉ S := fun h => hp (mem_powerset.mp hS h)
  rw [deg_ins he, ← add_assoc, prod_insert he, mul_ite, mul_zero]

private theorem den_ins (hp : p ∉ s) (L m n : ℕ) :
    den (insert p s) L m n =
      den s L m n + b p * den s L (m + p.natDegree) (n + p.natDegree) := by
  unfold den
  rw [sum_powerset_insert hp, mul_sum]
  congr 1
  apply sum_congr rfl
  intro S hS
  have he : p ∉ S := fun h => hp (mem_powerset.mp hS h)
  rw [deg_ins he, ← add_assoc, ← add_assoc, prod_insert he, mul_ite, mul_zero]

private theorem cost_nonneg (hs : ∀ p ∈ s, Irreducible p) : 0 ≤ cost s :=
  prod_nonneg fun p hp => mul_nonneg (by norm_num) (b_pos (hs p hp)).le

private theorem den_nonneg (hs : ∀ p ∈ s, Irreducible p) (L m n : ℕ) : 0 ≤ den s L m n := by
  apply sum_nonneg
  intro S hS
  split
  · exact prod_nonneg fun p hp => (b_pos (hs p (mem_powerset.mp hS hp))).le
  · exact le_rfl

private theorem den_anti (hs : ∀ p ∈ s, Irreducible p) {i j : ℕ}
    (hm : m ≤ i) (hn : n ≤ j) : den s L i j ≤ den s L m n := by
  apply sum_le_sum
  intro S hS
  have h : 0 ≤ ∏ p ∈ S, b p :=
    prod_nonneg fun p hp => (b_pos (hs p (mem_powerset.mp hS hp))).le
  split_ifs <;> first | exact le_rfl | exact h | omega

private def combine (p : R) (x y z w : Finset R → ℝ) (S : Finset R) : ℝ :=
  if p ∈ S then
    b p * (b p * (size p - 2) * w (S.erase p) - y (S.erase p) - z (S.erase p))
  else x S + b p * w S

private theorem combine_in (x y z w : Finset R → ℝ) (hp : p ∉ S) :
    combine p x y z w (insert p S) = b p * (b p * (size p - 2) * w S - y S - z S) := by
  simp [combine, hp]

private theorem combine_out (x y z w : Finset R → ℝ) (hp : p ∉ S) :
    combine p x y z w S = x S + b p * w S := by simp [combine, hp]

private theorem combine_value (hp : p ∉ s) (x y z w : Finset R → ℝ) (G : R) :
    value (insert p s) (combine p x y z w) G =
      value s x G + b p * value s w G + a p G *
        (b p * (b p * (size p - 2) * value s w G - value s y G - value s z G)) := by
  unfold value
  rw [sum_powerset_insert hp]
  congr 1
  · rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S hS => ?_
    have he : p ∉ S := fun h => hp (mem_powerset.mp hS h)
    rw [combine_out _ _ _ _ he]
    ring
  · rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have he : p ∉ S := fun h => hp (mem_powerset.mp hS h)
    rw [combine_in _ _ _ _ he, prod_insert he]
    ring

private theorem local_identity (hir : Irreducible p) (G : R) (u v t r : ℝ) :
    (u + -(b p * a p G) * t) * (v + -(b p * a p G) * r) =
      u*v + b p * (t*r) + a p G * (b p * (b p * (size p - 2) * (t*r) - t*v - u*r)) := by
  linear_combination (b p)^2 * t * r * local_square p G +
    b p * t * r * b_mul_size_sub_one hir

private theorem local_bound (hir : Irreducible p) {u v t D : ℝ}
    (hu : |u| ≤ D) (hv : |v| ≤ D) (ht : |t| ≤ D) :
    |b p * (b p * (size p - 2) * t - u - v)| ≤ 3 * b p * D := by
  have bp := (b_pos hir).le
  have h2 := sub_nonneg.mpr (two_le_size hir)
  rw [abs_mul, abs_of_nonneg bp]
  calc
    _ ≤ b p * (|b p * (size p - 2) * t - u| + |v|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) bp
    _ ≤ b p * (|b p * (size p - 2) * t| + |u| + |v|) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (abs_sub _ _) _) bp
    _ ≤ b p * (D + D + D) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg bp h2)]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add ((mul_le_of_le_one_left (abs_nonneg _)
          (b_mul_size_sub_two_le hir)).trans ht) hu) hv) bp
    _ = _ := by ring

private theorem combine_expansion (hs : ∀ r ∈ s, Irreducible r)
    (hp : p ∉ s) (hir : Irreducible p) {x y z w : Finset R → ℝ}
    (hx : Expansion s L m n x)
    (hy : Expansion s L (m+p.natDegree) n y)
    (hz : Expansion s L m (n+p.natDegree) z)
    (hw : Expansion s L (m+p.natDegree) (n+p.natDegree) w) :
    Expansion (insert p s) L m n (combine p x y z w) := by
  have hp0 := (b_pos hir).le
  have den_le : den s L m n ≤ den (insert p s) L m n := by
    rw [den_ins hp]
    exact le_add_of_nonneg_right (mul_nonneg hp0 (den_nonneg hs _ _ _))
  constructor
  · rw [combine_out _ _ _ _ (notMem_empty p), hx.first, hw.first, den_ins hp]
  · intro S hS
    by_cases he : p ∈ S
    · let T := S.erase p
      have hT : T ⊆ s := by
        intro r hr
        have ⟨h1,h2⟩ := mem_erase.mp hr
        exact (mem_insert.mp (hS h2)).resolve_left h1
      have hpt : p ∉ T := notMem_erase p S
      have hc := cost_nonneg (s:=T) fun r hr => hs r (hT hr)
      have hbase {i j : ℕ} (hi : m ≤ i) (hj : n ≤ j) :
          den s L i j * cost T ≤ den (insert p s) L m n * cost T :=
        mul_le_mul_of_nonneg_right ((den_anti hs hi hj).trans den_le) hc
      have hbound := local_bound hir
        ((hy.bound T hT).trans (hbase (Nat.le_add_right _ _) le_rfl))
        ((hz.bound T hT).trans (hbase le_rfl (Nat.le_add_right _ _)))
        ((hw.bound T hT).trans (hbase (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      have heq : S = insert p T := (insert_erase he).symm
      rw [heq, combine_in _ _ _ _ hpt]
      refine hbound.trans_eq ?_
      rw [cost, cost, prod_insert hpt]
      ring
    · have hT : S ⊆ s := fun r hr => (mem_insert.mp (hS hr)).resolve_left
        (fun h => he (h ▸ hr))
      rw [combine_out _ _ _ _ he, den_ins hp, add_mul, mul_assoc]
      refine (abs_add_le _ _).trans (add_le_add (hx.bound S hT) ?_)
      rw [abs_mul, abs_of_nonneg hp0]
      exact mul_le_mul_of_nonneg_left (hw.bound S hT) hp0
  · intro S hS hdeg
    by_cases he : p ∈ S
    · let T := S.erase p
      have hT : T ⊆ s := by
        intro r hr
        have ⟨h1,h2⟩ := mem_erase.mp hr
        exact (mem_insert.mp (hS h2)).resolve_left h1
      have hpt : p ∉ T := notMem_erase p S
      have heq : S = insert p T := (insert_erase he).symm
      rw [heq, deg_ins hpt] at hdeg
      rw [heq, combine_in _ _ _ _ hpt, hy.support T hT (by omega),
        hz.support T hT (by omega), hw.support T hT (by omega)]
      ring
    · have hT : S ⊆ s := fun r hr => (mem_insert.mp (hS hr)).resolve_left
        (fun h => he (h ▸ hr))
      rw [combine_out _ _ _ _ he, hx.support S hT hdeg, hw.support S hT (by omega)]
      ring
  · intro G
    rw [combine_value hp, wt_ins hp, wt_ins hp, ← hx.eval, ← hy.eval, ← hz.eval, ← hw.eval]
    exact local_identity hir G _ _ _ _

private theorem expand_aux (s : Finset R) (hs : ∀ p ∈ s, Irreducible p) (L m n : ℕ) :
    ∃ c : Finset R → ℝ, Expansion s L m n c := by
  induction s using Finset.induction_on generalizing m n with
  | empty =>
    refine ⟨fun _ => den ∅ L m n, rfl, ?_, ?_, ?_⟩
    · intro S hS
      have he := subset_empty.mp hS
      subst S
      rw [abs_of_nonneg (den_nonneg hs _ _ _)]
      simp [cost]
    · intro S hS hdeg
      have he := subset_empty.mp hS
      subst S
      simp [deg] at hdeg
      simp [den, deg]
      omega
    · intro G
      simp [den, wt, value, deg]
      split_ifs <;> first | omega | norm_num
  | @insert p s hp ih =>
    have hs' : ∀ r ∈ s, Irreducible r := fun r hr => hs r (mem_insert_of_mem hr)
    obtain ⟨x,hx⟩ := ih hs' m n
    obtain ⟨y,hy⟩ := ih hs' (m+p.natDegree) n
    obtain ⟨z,hz⟩ := ih hs' m (n+p.natDegree)
    obtain ⟨w,hw⟩ := ih hs' (m+p.natDegree) (n+p.natDegree)
    exact ⟨_,combine_expansion hs' hp (hs p (mem_insert_self _ _)) hx hy hz hw⟩

/-- Expansion of the square of the sieve weight. Its constant term is exactly
the normalizing sum B, and each selected irreducible contributes a factor at
most 3/(size p − 1) to the bound for a nonconstant coefficient. -/
theorem V_sq (M : R) (L : ℕ) : ∃ c : Finset R → ℝ, c ∅ = B M L ∧
    (∀ S ∈ sets M (2*L), |c S| ≤ B M L * ∏ p ∈ S, 3 * b p) ∧
    ∀ G : R, V M L G ^ 2 = ∑ S ∈ sets M (2*L), c S * ∏ p ∈ S, a p G := by
  let s := (sets M (2*L)).biUnion id
  have hs : ∀ p ∈ s, Irreducible p ∧ IsCoprime M p := by
    intro p hp
    obtain ⟨S,hS,h⟩ := mem_biUnion.mp hp
    exact (mem_sets.mp hS).1 p h
  have sub (S : Finset R) (h : S ∈ sets M (2*L)) : S ⊆ s :=
    fun _ hr => mem_biUnion.mpr ⟨S,h,hr⟩
  have he : (s.powerset.filter fun S => deg S ≤ L) = sets M L := by
    ext S
    rw [mem_filter, mem_powerset, mem_sets]
    constructor
    · exact fun h => ⟨fun p hp => hs p (h.1 hp), h.2⟩
    · exact fun h => ⟨sub S (mem_sets.mpr ⟨h.1, h.2.trans (by omega)⟩), h.2⟩
  have hb : den s L 0 0 = B M L := by
    rw [B, ← he, sum_filter, den]
    simp
  have hv (G : R) : wt s L 0 G = V M L G := by
    rw [V, ← he, sum_filter, wt]
    simp
  obtain ⟨c,hc⟩ := expand_aux s (fun p hp => (hs p hp).1) L 0 0
  refine ⟨c,hc.first.trans hb,fun S hS => ?_,fun G => ?_⟩
  · rw [← hb]
    exact hc.bound S (sub S hS)
  rw [sq, ← hv, hc.eval]
  symm
  refine sum_subset (fun S hS => mem_powerset.mpr (sub S hS)) ?_
  intro S hS hn
  have hsub := mem_powerset.mp hS
  have hd : ¬deg S ≤ 2 * L := fun h => hn (mem_sets.mpr ⟨fun p hp => hs p (hsub hp), h⟩)
  rw [hc.support S hsub (by omega), zero_mul]

end PosSplit.Selberg

end

/-! Exact reciprocal-norm mass after excluding the two linear factors
and the unique irreducible quadratic over the binary field. -/

noncomputable section
namespace PosSplit.Selberg

open Polynomial Finset
open scoped Classical

lemma mass_avoid_insert_eq {p : R} (hp : p ≠ 0) {S : Finset R}
    (hc : ∀ q ∈ S, IsCoprime q p) (k : ℕ) :
    mass (avoid (insert p S) (below k)) =
      mass (avoid S (below k)) - 1 / size p * mass (avoid S (below (k - p.natDegree))) := by
  let A := avoid S (below k)
  have hmul :
      1 / size p * mass (avoid S (below (k - p.natDegree))) =
        mass (A.filter (fun G => p ∣ G)) := by
    unfold mass
    rw [mul_sum]
    apply sum_bij (fun H _ => p * H)
    · intro H hh
      obtain ⟨hb,hS⟩ := mem_filter.mp hh
      obtain ⟨hH,hk⟩ := mem_below.mp hb
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_below.mpr ⟨mul_ne_zero hp hH, ?_⟩, ?_⟩,
        dvd_mul_right _ _⟩
      · rw [natDegree_mul hp hH]
        omega
      · exact fun q hq hd => hS q hq ((hc q hq).dvd_of_dvd_mul_left hd)
    · exact fun H _ J _ he => mul_left_cancel₀ hp he
    · intro G hg
      obtain ⟨hG,H,rfl⟩ := mem_filter.mp hg
      obtain ⟨hb,hS⟩ := mem_filter.mp hG
      obtain ⟨hG0,hk⟩ := mem_below.mp hb
      have hH : H ≠ 0 := right_ne_zero_of_mul hG0
      rw [natDegree_mul hp hH] at hk
      refine ⟨H,mem_filter.mpr ⟨mem_below.mpr ⟨hH,by omega⟩, ?_⟩, rfl⟩
      exact fun q hq hd => hS q hq (hd.trans (dvd_mul_left H p))
    · intro H hh
      have hH := (mem_below.mp (mem_filter.mp hh).1).1
      rw [size, size, size, natDegree_mul hp hH, pow_add, one_div, one_div, one_div, mul_inv]
  have hsum := sum_filter_add_sum_filter_not A (fun G => p ∣ G) (fun G => 1 / size G)
  rw [avoid_insert, hmul]
  exact eq_sub_of_add_eq' hsum

private lemma mass_single (k : ℕ) (hk : 1 ≤ k) :
    mass (avoid {X + 1} (below k)) = ((k : ℝ) + 1) / 2 := by
  rw [show ({X + 1} : Finset R) = insert (X + 1) ∅ from rfl,
    mass_avoid_insert_eq Xp1_ne_zero (by simp), size, natDegree_Xp1]
  simp only [avoid, notMem_empty, IsEmpty.forall_iff, implies_true, filter_true]
  rw [mass_below, mass_below, Nat.cast_sub hk]
  push_cast
  ring

private lemma mass_linear (k : ℕ) (hk : 2 ≤ k) :
    mass (avoid {X, X + 1} (below k)) = ((k : ℝ) + 2) / 4 := by
  have hc : ∀ q ∈ ({X + 1} : Finset R), IsCoprime q X := by
    intro q hq
    rw [mem_singleton.mp hq]
    exact ⟨1, -1, by ring⟩
  rw [mass_avoid_insert_eq X_ne_zero hc, size, natDegree_X, mass_single k (by omega),
    mass_single (k-1) (by omega), Nat.cast_sub (by omega : 1 ≤ k)]
  push_cast
  ring

theorem mass_avoid_small {k : ℕ} (hk : 4 ≤ k) :
    mass (avoid {phi3, X, X+1} (below k)) = (3 * (k : ℝ) + 8) / 16 := by
  have hc : ∀ q ∈ ({X, X+1} : Finset R), IsCoprime q phi3 := by
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · rw [irreducible_X.coprime_iff_not_dvd, X_dvd_iff, coeff_zero_eq_eval_zero]
      simp [phi3]
    · exact phi3_coprime_X_add_one.symm
  rw [mass_avoid_insert_eq phi3_ne_zero hc, size, natDegree_phi3, mass_linear k (by omega),
    mass_linear (k-2) (by omega), Nat.cast_sub (by omega : 2 ≤ k)]
  push_cast
  ring

theorem B_small {L : ℕ} (hL : 3 ≤ L) :
    (3*(L:ℝ)+11)/16 ≤ B (X * smallMod) L := by
  have hdiv : ∀ p : R, Irreducible p → p ∣ X * smallMod → p ∈ ({phi3, X, X + 1} : Finset R) := by
    intro p hp hd
    have hlin : Irreducible (X + 1 : R) := by
      apply Polynomial.irreducible_of_degree_eq_one
      rw [degree_eq_natDegree Xp1_ne_zero, natDegree_Xp1]
      rfl
    have he {q : R} (hq : Irreducible q) (hdq : p ∣ q) : p = q :=
      eq_of_monic_of_associated (monicF hp.ne_zero) (monicF hq.ne_zero)
        (hp.associated_of_dvd hq hdq)
    simp only [mem_insert, mem_singleton]
    rw [smallMod, hp.prime.dvd_mul, hp.prime.dvd_mul] at hd
    rcases hd with hx | ha | h3
    · exact Or.inr (Or.inl (he irreducible_X hx))
    · exact Or.inr (Or.inr (he hlin (hp.prime.dvd_of_dvd_pow ha)))
    · exact Or.inl (he phi3_irreducible h3)
  refine le_trans (le_of_eq ?_) (mass_avoid_le_B L hdiv)
  rw [mass_avoid_small (by omega : 4 ≤ L + 1)]
  push_cast
  ring

end PosSplit.Selberg

end

/-! Exponential decay of sieve coefficients. Over the binary field all
irreducibles of degree d divide X^(2^d) - X. We use this both to exclude
degrees below three and to count the exceptions of degrees three and four. -/

noncomputable section
namespace PosSplit.Selberg
open Polynomial Finset
open scoped Classical

variable {S : Finset R} {L : ℕ}

private theorem frob_dvd {p : R} (hp : Irreducible p) {d : ℕ} (hd : p.natDegree ∣ d) :
    p ∣ X ^ (2^d) - X := by
  have h := hp.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd
  rwa [show Nat.card F = 2 from Nat.card_zmod 2] at h

theorem three_le_degree (hS : S ∈ sets (X * smallMod) L) {p : R} (hp : p ∈ S) :
    3 ≤ p.natDegree := by
  obtain ⟨hir,hc⟩ := (mem_sets.mp hS).1 p hp
  by_contra! hlo
  have he : p.natDegree ∣ 2 := by
    have hpos := hir.natDegree_pos
    interval_cases p.natDegree <;> decide
  have hd : (X^(2^2) - X : R) ∣ X * smallMod := by
    have hneg : (-1 : R) = 1 := by
      simpa only [map_neg, map_one] using congrArg (C : F →+* R) (by decide : (-1:F) = 1)
    refine ⟨X+1, ?_⟩
    rw [smallMod, phi3, show (X + 1 : R) = X - 1 by rw [sub_eq_add_neg, hneg]]
    ring
  exact hir.not_isUnit (hc.symm.isUnit_of_dvd (dvd_trans (frob_dvd hir he) hd))

private theorem degree_card (hS : S ∈ sets (X * smallMod) L) (d : ℕ) (hd : 0 < d) :
    1 + (S.filter fun p => p.natDegree = d).card * d ≤ 2 ^ d := by
  let T := S.filter fun p => p.natDegree = d
  have ht : T ∈ sets (X * smallMod) L := mem_sets_of_subset (filter_subset _ _) hS
  have hdeg : deg T = T.card * d := by
    unfold deg
    rw [sum_congr rfl (g:=fun _ => d) (fun _ hp => (mem_filter.mp hp).2)]
    simp [T]
  have hdiv : (∏ p ∈ T, p) ∣ X ^ (2^d) - X := by
    apply (product_dvd_iff (fun p hp => ((mem_sets.mp ht).1 p hp).1) _).mpr
    intro p hp
    exact frob_dvd ((mem_sets.mp ht).1 p hp).1 (dvd_of_eq (mem_filter.mp hp).2)
  have h2 : 1 < 2^d := one_lt_pow₀ (by decide) hd.ne'
  have hx : (X : R) ∣ X ^ (2^d) - X :=
    dvd_sub (dvd_pow_self _ (by omega)) dvd_rfl
  have h := natDegree_le_of_dvd ((prod_coprime_of_mem_sets ht).of_mul_left_left.mul_dvd hx hdiv)
    (X_pow_sub_X_ne_zero h2)
  rw [natDegree_mul X_ne_zero (prod_ne_zero ht), natDegree_X, natDegree_prod_eq_deg ht, hdeg,
    natDegree_X_pow_sub_X h2] at h
  exact h

theorem degree_three_card (hS : S ∈ sets (X * smallMod) L) :
    (S.filter fun p => p.natDegree = 3).card ≤ 2 := by
  have h := degree_card hS 3 (by decide)
  omega

theorem degree_four_card (hS : S ∈ sets (X * smallMod) L) :
    (S.filter fun p => p.natDegree = 4).card ≤ 3 := by
  have h := degree_card hS 4 (by decide)
  omega

private theorem large_local {x : ℝ} (hx : 32 ≤ x) :
    (3 * (x - 1)⁻¹)^3 * x^2 ≤ 1 := by
  have hx' : 0 < x - 1 := by linarith
  field_simp
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ x - 30 by linarith)]

private theorem local_cost {p : R} (hd : 3 ≤ p.natDegree) :
    (3 * b p)^3 * size p^2 ≤
      (if p.natDegree = 3 then 6 else 1) * (if p.natDegree = 4 then 9/4 else 1) := by
  by_cases h3 : p.natDegree = 3
  · norm_num [b,size,h3]
  by_cases h4 : p.natDegree = 4
  · norm_num [b,size,h4]
  rw [ite_eq_right h3, ite_eq_right h4, one_mul]
  apply large_local
  unfold size
  calc
    (32 : ℝ) = 2^5 := by norm_num
    _ ≤ 2^p.natDegree := pow_le_pow_right₀ (by norm_num) (by omega)

private theorem prod_cost (hS : S ∈ sets (X * smallMod) L) :
    (∏ p ∈ S, 3 * b p)^3 * ((2:ℝ)^deg S)^2 ≤ 8^3 := by
  have hs (p : R) (hp : p ∈ S) : 0 < b p := b_pos ((mem_sets.mp hS).1 p hp).1
  have h₁ : (∏ p ∈ S, (3 * b p)^3 * size p^2) ≤
      ∏ p ∈ S, (if p.natDegree = 3 then (6:ℝ) else 1) *
        (if p.natDegree = 4 then 9/4 else 1) := by
    refine Finset.prod_le_prod₀ ?_ fun p hp => local_cost (three_le_degree hS hp)
    intro p hp
    have := hs p hp
    positivity
  have hsz : (∏ p ∈ S, size p) = (2:ℝ)^deg S := prod_pow_eq_pow_sum S natDegree _
  rw [prod_mul_distrib, prod_pow, prod_pow, hsz] at h₁
  conv_rhs at h₁ => rw [prod_mul_distrib, ← prod_filter, ← prod_filter, prod_const, prod_const]
  refine h₁.trans ?_
  calc
    _ ≤ (6:ℝ)^2 * (9/4 : ℝ)^3 :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) (degree_three_card hS))
        (pow_le_pow_right₀ (by norm_num) (degree_four_card hS)) (by positivity) (by positivity)
    _ ≤ _ := by norm_num

theorem prod_b_decay (hS : S ∈ sets (X * smallMod) L) :
    (∏ p ∈ S, 3 * b p) ≤ min 1 (8 * (2:ℝ)^(-2 * (deg S : ℝ) / 3)) := by
  have hs (p : R) (hp : p ∈ S) : 0 ≤ 3 * b p :=
    mul_nonneg (by norm_num) (b_pos ((mem_sets.mp hS).1 p hp).1).le
  apply le_min
  · refine Finset.prod_le_one₀ hs fun p hp => ?_
    have h : 8 ≤ size p := by
      unfold size
      exact (by norm_num : (8:ℝ) ≤ 2^3).trans
        (pow_le_pow_right₀ (by norm_num) (three_le_degree hS hp))
    rw [b, ← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < size p - 1)]
    linarith
  · apply (pow_le_pow_iff_left₀ (prod_nonneg hs) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
    rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show (-2 * (deg S : ℝ) / 3) * ((3:ℕ):ℝ) = -((deg S:ℝ) * ((2:ℕ):ℝ)) by push_cast; ring,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    exact prod_cost hS

end PosSplit.Selberg

end

/-!
A Brun–Titchmarsh bound for binary polynomials. Each nonempty centered
product averages to zero in a progression by exact CRT counting. Thus
only the constant term of the squared weight contributes.
-/

noncomputable section
namespace PosSplit.Selberg
open Polynomial Finset
open scoped Classical

private theorem sum_prod_divisible {n L : ℕ} {M r : R} {S : Finset R}
    (hM : M ≠ 0) (hn : M.natDegree + L ≤ n) (hS : S ∈ sets M L) :
    (∑ G ∈ (monics n).filter (fun G => M ∣ G - r),
      ∏ p ∈ S, size p * (if p ∣ G then (1:ℝ) else 0)) = (2:ℝ)^(n-M.natDegree) := by
  let D := ∏ p ∈ S, p
  have hd : D.natDegree = deg S := natDegree_prod_eq_deg hS
  have he : M.natDegree + D.natDegree ≤ n :=
    (Nat.add_le_add_left (hd.trans_le (mem_sets.mp hS).2) _).trans hn
  have hprod (G : R) : (∏ p ∈ S, size p * (if p ∣ G then (1:ℝ) else 0)) =
      if D ∣ G then (2:ℝ)^D.natDegree else 0 := by
    have hir : ∀ p ∈ S, Irreducible p := fun p hp => ((mem_sets.mp hS).1 p hp).1
    rw [prod_mul_distrib, prod_boole, hd]
    simp only [D, product_dvd_iff hir G, size, deg, prod_pow_eq_pow_sum, mul_ite, mul_one, mul_zero]
  simp_rw [hprod]
  rw [← sum_filter, sum_const, nsmul_eq_mul,
    card_monics_mod_dvd hM (prod_ne_zero hS) (prod_coprime_of_mem_sets hS) he]
  push_cast
  rw [← pow_add, Nat.sub_add_cancel (by omega : D.natDegree ≤ n-M.natDegree)]

theorem sum_a_zero {n L : ℕ} {M r : R} {S : Finset R}
    (hM : M ≠ 0) (hn : M.natDegree + L ≤ n) (hS : S ∈ sets M L) (hne : S.Nonempty) :
    ∑ G ∈ (monics n).filter (fun G => M ∣ G - r), ∏ p ∈ S, a p G = 0 := by
  simp only [a, sub_eq_add_neg (_ : ℝ) _]
  simp_rw [prod_add]
  rw [sum_comm]
  have hz : (∑ T ∈ S.powerset, (∏ _ ∈ T, (1:ℝ)) * ∏ _ ∈ S \ T, (-1:ℝ)) = 0 := by
    rw [← prod_add]
    obtain ⟨p,hp⟩ := hne
    exact prod_eq_zero hp (by norm_num)
  conv_rhs => rw [← mul_zero ((2:ℝ)^(n-M.natDegree)), ← hz, mul_sum]
  apply sum_congr rfl
  intro T hT
  rw [← sum_mul, sum_prod_divisible hM hn (mem_sets_of_subset (mem_powerset.mp hT) hS)]
  simp

theorem bt_B {n L : ℕ} {M r : R} (hM : M ≠ 0)
    (hn : M.natDegree + 2*L ≤ n) (hL : L < n) :
    (((primes n).filter (fun G => M ∣ G-r)).card : ℝ) * B M L ≤ (2:ℝ)^(n-M.natDegree) := by
  let E := (monics n).filter (fun G => M ∣ G-r)
  let T := (primes n).filter (fun G => M ∣ G-r)
  have hsub : T ⊆ E :=
    fun _ hg => mem_filter.mpr ⟨(mem_primes.mp (mem_filter.mp hg).1).1, (mem_filter.mp hg).2⟩
  obtain ⟨c,hc,_,he⟩ := V_sq M L
  have heval : ∑ G ∈ E, V M L G ^ 2 = (2:ℝ)^(n-M.natDegree) * B M L := by
    simp_rw [he]
    rw [sum_comm, sum_eq_single ∅]
    · simp only [prod_empty, mul_one, sum_const, nsmul_eq_mul, E, hc,
        card_monics_mod hM (show M.natDegree ≤ n by omega), Nat.cast_pow, Nat.cast_ofNat]
    · intro S hS hne
      rw [← mul_sum, sum_a_zero hM hn hS (nonempty_iff_ne_empty.mpr hne), mul_zero]
    · exact fun h => False.elim (h (empty_mem_sets _ _))
  have hprime : ∑ G ∈ T, V M L G ^ 2 = (T.card : ℝ) * B M L ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun G hG => by rw [V_prime M (mem_filter.mp hG).1 hL]
  apply le_of_mul_le_mul_right _ (B_pos M L)
  rw [mul_assoc, ← sq, ← hprime, ← heval]
  exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _

theorem bt {n L : ℕ} {M r : R} {S : Finset R} (hM : M ≠ 0)
    (hn : M.natDegree + 2*L ≤ n) (hL : L < n)
    (hS : ∀ p ∈ S, Irreducible p) (hdiv : ∀ p : R, Irreducible p → p ∣ M → p ∈ S) :
    (((primes n).filter (fun G => M ∣ G-r)).card : ℝ) * (L+1:ℕ) *
      ((2:ℝ)^M.natDegree * ∏ p ∈ S, (1-1/(2:ℝ)^p.natDegree)) ≤ (2:ℝ)^n := by
  have h := bt_B (r:=r) hM hn hL
  have hh := (mul_le_mul_of_nonneg_left (B_lower L hS hdiv) (Nat.cast_nonneg _)).trans h
  have hhh := mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 2^M.natDegree)
  rw [← pow_add, Nat.sub_add_cancel (by omega : M.natDegree ≤ n)] at hhh
  push_cast
  exact le_trans (le_of_eq (by ring)) hhh

end PosSplit.Selberg

end
