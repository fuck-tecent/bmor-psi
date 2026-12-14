import Conjectures.Tfc.Tf076.CertChecker
import Conjectures.Tfc.Tf076.HighBlock
import Conjectures.Tfc.Q4LaurentResidualCoefficients

namespace Tf076KroneckerSound

open MeasureTheory Real Filter Topology
open scoped ENNReal BigOperators
open Route255Helpers Route255Banach Route255CertData Route255Cert Route255Linearize
open Tf076CertChecker Tf076RefBoost Tf076HighBlock

/-! ### Section 1: Box Membership and Exact Inverse KMat of CMat -/

noncomputable def inBox (b : Box) (x : Fin 3 → ℝ) : Prop :=
  (b.l0 : ℝ) / (2 : ℝ) ^ b.s0 ≤ x 0 ∧ x 0 ≤ (b.u0 : ℝ) / (2 : ℝ) ^ b.s0 ∧
  (b.l1 : ℝ) / (2 : ℝ) ^ b.s1 ≤ x 1 ∧ x 1 ≤ (b.u1 : ℝ) / (2 : ℝ) ^ b.s1 ∧
  (b.l2 : ℝ) / (2 : ℝ) ^ b.s2 ≤ x 2 ∧ x 2 ≤ (b.u2 : ℝ) / (2 : ℝ) ^ b.s2

noncomputable def KMat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(k00 : ℝ) / (denK : ℝ), (k01 : ℝ) / (denK : ℝ), (k02 : ℝ) / (denK : ℝ);
     (k01 : ℝ) / (denK : ℝ), (k11 : ℝ) / (denK : ℝ), (k12 : ℝ) / (denK : ℝ);
     (k02 : ℝ) / (denK : ℝ), (k12 : ℝ) / (denK : ℝ), (k22 : ℝ) / (denK : ℝ)]

lemma KMat_isHermitian : KMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [KMat]

lemma KMat_mul_CMat : KMat * CMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three, KMat, CMat,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      denK, k00, k01, k02, k11, k12, k22,
      Fin.isValue, ↓reduceIte]; norm_num)

/-! ### Section 2: Polynomial Kronecker Encoding and Unpack Soundness -/

private lemma nat_pow_eq (a b : Nat) : Nat.pow a b = a ^ b := rfl
private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl

def valPair (p : Nat × Nat) : Int := (p.1 : Int) - (p.2 : Int)

lemma valPair_add (a b : Nat × Nat) : valPair (addPair a b) = valPair a + valPair b := by
  dsimp only [valPair, addPair]; push_cast; ring

lemma valPair_mul (a b : Nat × Nat) : valPair (mulPair a b) = valPair a * valPair b := by
  dsimp only [valPair, mulPair]; push_cast; ring

lemma valPair_scale (k : Nat) (a : Nat × Nat) : valPair (scalePair k a) = (k : Int) * valPair a := by
  dsimp only [valPair, scalePair]; push_cast; ring

noncomputable def polyOfList (cs : List Int) : Polynomial Int :=
  ∑ k ∈ Finset.range cs.length, Polynomial.C (cs.getD k 0) * Polynomial.X ^ k

lemma coeff_polyOfList (cs : List Int) (k : Nat) : (polyOfList cs).coeff k = cs.getD k 0 := by
  dsimp only [polyOfList]
  change (Polynomial.lcoeff Int k) (∑ j ∈ Finset.range cs.length, Polynomial.C (cs.getD j 0) * Polynomial.X ^ j) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k < cs.length
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; rw [ite_eq_right (Ne.symm hjk), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · have h0 : cs.getD k 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hk)]; rfl
    rw [h0]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjlt : j < cs.length := Finset.mem_range.mp hj
    rw [ite_eq_right (by omega : k ≠ j), mul_zero]

lemma natDegree_polyOfList_le (cs : List Int) (n : Nat) (h : cs.length ≤ n + 1) :
    (polyOfList cs).natDegree ≤ n := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [coeff_polyOfList, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

lemma eval_polyOfList_cons (a : Int) (as : List Int) (x : Int) :
    (polyOfList (a :: as)).eval x = a + x * (polyOfList as).eval x := by
  dsimp only [polyOfList]
  change (Polynomial.evalRingHom x) _ = a + x * (Polynomial.evalRingHom x) _
  rw [List.length_cons, map_sum, map_sum, Finset.sum_range_succ', Finset.mul_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, pow_zero, mul_one,
    List.getD_cons_zero, List.getD_cons_succ, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_succ']; ring

lemma valPair_packPair (cs : List Int) :
    valPair (packPair cs) = (polyOfList cs).eval (X144 : Int) := by
  induction cs with
  | nil => simp [packPair, valPair, polyOfList]
  | cons c cs ih =>
    rw [eval_polyOfList_cons, ← ih]
    have hfold : packPair (c :: cs) =
        match c with
        | Int.ofNat a => (a + X144 * (packPair cs).1, X144 * (packPair cs).2)
        | Int.negSucc a => (X144 * (packPair cs).1, (a + 1) + X144 * (packPair cs).2) := rfl
    rw [hfold]
    cases c with
    | ofNat a =>
      dsimp only [valPair]; rw [Int.ofNat_eq_natCast]; push_cast; ring
    | negSucc a =>
      dsimp only [valPair]; rw [Int.negSucc_eq]; push_cast; ring

def polyL1 (P : Polynomial Int) : Nat :=
  ∑ k ∈ P.support, (P.coeff k).natAbs

lemma polyL1_eq_sum_range (P : Polynomial Int) (N : Nat) (hN : P.natDegree < N) :
    polyL1 P = ∑ k ∈ Finset.range N, (P.coeff k).natAbs := by
  dsimp only [polyL1]
  refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => ?_)
  · rw [Finset.mem_range]
    exact lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp k hk) hN
  · rw [Polynomial.mem_support_iff, not_not] at hk
    rw [hk]; rfl

lemma coeff_natAbs_le_polyL1 (P : Polynomial Int) (k : Nat) :
    (P.coeff k).natAbs ≤ polyL1 P := by
  by_cases hk : k ∈ P.support
  · dsimp only [polyL1]
    exact Finset.single_le_sum (f := fun j => (P.coeff j).natAbs) (fun _ _ => Nat.zero_le _) hk
  · rw [Polynomial.mem_support_iff, not_not] at hk
    rw [hk]; exact Nat.zero_le _

lemma polyL1_add_le (P Q : Polynomial Int) : polyL1 (P + Q) ≤ polyL1 P + polyL1 Q := by
  set N := max P.natDegree Q.natDegree + 1
  have hP : P.natDegree < N := by omega
  have hQ : Q.natDegree < N := by omega
  have hPQ : (P + Q).natDegree < N := lt_of_le_of_lt (Polynomial.natDegree_add_le P Q) (by omega)
  rw [polyL1_eq_sum_range (P + Q) N hPQ, polyL1_eq_sum_range P N hP, polyL1_eq_sum_range Q N hQ,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Polynomial.coeff_add]
  exact Int.natAbs_add_le _ _

lemma polyL1_C_mul (c : Int) (P : Polynomial Int) :
    polyL1 (Polynomial.C c * P) = c.natAbs * polyL1 P := by
  set N := P.natDegree + 1
  have hP : P.natDegree < N := by omega
  have hCP : (Polynomial.C c * P).natDegree < N :=
    lt_of_le_of_lt (Polynomial.natDegree_C_mul_le c P) hP
  rw [polyL1_eq_sum_range (Polynomial.C c * P) N hCP, polyL1_eq_sum_range P N hP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_C_mul, Int.natAbs_mul]

lemma polyL1_X_pow_mul (r : Nat) (P : Polynomial Int) :
    polyL1 (Polynomial.X ^ r * P) = polyL1 P := by
  set N := P.natDegree + 1
  have hP : P.natDegree < N := by omega
  have hXP : (Polynomial.X ^ r * P).natDegree < N + r := by
    by_cases hP0 : P = 0
    · subst hP0; simp; omega
    · have h1 := Polynomial.natDegree_mul_le (p := (Polynomial.X : Polynomial Int) ^ r) (q := P)
      rw [Polynomial.natDegree_X_pow] at h1; omega
  rw [polyL1_eq_sum_range (Polynomial.X ^ r * P) (N + r) hXP, polyL1_eq_sum_range P N hP]
  rw [show N + r = r + N by omega, Finset.sum_range_add]
  have hz : ∑ k ∈ Finset.range r, ((Polynomial.X ^ r * P).coeff k).natAbs = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Polynomial.coeff_X_pow_mul', ite_eq_right (by have := Finset.mem_range.mp hk; omega)]; rfl
  rw [hz, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_X_pow_mul', ite_eq_left (by omega : r ≤ r + k), show r + k - r = k by omega]

lemma polyL1_mul_le (P Q : Polynomial Int) : polyL1 (P * Q) ≤ polyL1 P * polyL1 Q := by
  set N := P.natDegree + Q.natDegree + 1
  have hP : P.natDegree < N := by omega
  have hQ : Q.natDegree < N := by omega
  have hPQ : (P * Q).natDegree < N := lt_of_le_of_lt (Polynomial.natDegree_mul_le) (by omega)
  rw [polyL1_eq_sum_range (P * Q) N hPQ, polyL1_eq_sum_range P N hP, polyL1_eq_sum_range Q N hQ]
  have hstep1 : ∑ k ∈ Finset.range N, ((P * Q).coeff k).natAbs ≤
      ∑ k ∈ Finset.range N, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, (P.coeff x.1).natAbs * (Q.coeff x.2).natAbs := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Polynomial.coeff_mul]
    have htri : ∀ s : Finset (Nat × Nat), (∑ x ∈ s, P.coeff x.1 * Q.coeff x.2).natAbs ≤
        ∑ x ∈ s, (P.coeff x.1).natAbs * (Q.coeff x.2).natAbs := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        calc (P.coeff a.1 * Q.coeff a.2 + ∑ x ∈ s, P.coeff x.1 * Q.coeff x.2).natAbs
            ≤ (P.coeff a.1 * Q.coeff a.2).natAbs + (∑ x ∈ s, P.coeff x.1 * Q.coeff x.2).natAbs :=
              Int.natAbs_add_le _ _
          _ = (P.coeff a.1).natAbs * (Q.coeff a.2).natAbs + (∑ x ∈ s, P.coeff x.1 * Q.coeff x.2).natAbs := by
              rw [Int.natAbs_mul]
          _ ≤ _ := Nat.add_le_add_left ih _
    exact htri _
  have hdisj : Set.PairwiseDisjoint (Finset.range N : Set Nat) Finset.HasAntidiagonal.antidiagonal := by
    intro k1 _ k2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx1 hx2
    exact hne (by omega)
  have hbiu : ∑ k ∈ Finset.range N, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, (P.coeff x.1).natAbs * (Q.coeff x.2).natAbs =
      ∑ x ∈ (Finset.range N).biUnion Finset.HasAntidiagonal.antidiagonal, (P.coeff x.1).natAbs * (Q.coeff x.2).natAbs :=
    (Finset.sum_biUnion hdisj).symm
  have hsub : (Finset.range N).biUnion Finset.HasAntidiagonal.antidiagonal ⊆ Finset.range N ×ˢ Finset.range N := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨k, hk, hxk⟩ := hx
    rw [Finset.mem_range] at hk
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxk
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    omega
  have hstep2 : ∑ x ∈ (Finset.range N).biUnion Finset.HasAntidiagonal.antidiagonal, (P.coeff x.1).natAbs * (Q.coeff x.2).natAbs ≤
      ∑ x ∈ Finset.range N ×ˢ Finset.range N, (P.coeff x.1).natAbs * (Q.coeff x.2).natAbs :=
    Finset.sum_le_sum_of_subset hsub
  have hprod : ∑ x ∈ Finset.range N ×ˢ Finset.range N, (P.coeff x.1).natAbs * (Q.coeff x.2).natAbs =
      (∑ i ∈ Finset.range N, (P.coeff i).natAbs) * (∑ j ∈ Finset.range N, (Q.coeff j).natAbs) := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
  omega

lemma xpAt_eq : ∀ (d : Nat), d ≤ 7 → xpAt d = X144 ^ (2 ^ d)
  | 0, _ => by change XP0 = X144 ^ 1; dsimp only [XP0]; ring
  | 1, _ => by change XP1 = X144 ^ 2; dsimp only [XP1, XP0]; ring
  | 2, _ => by change XP2 = X144 ^ 4; dsimp only [XP2, XP1, XP0]; ring
  | 3, _ => by change XP3 = X144 ^ 8; dsimp only [XP3, XP2, XP1, XP0]; ring
  | 4, _ => by
    have h3 : XP3 = X144 ^ 8 := by dsimp only [XP3, XP2, XP1, XP0]; ring
    change XP4 = X144 ^ 16; dsimp only [XP4]; rw [h3]; ring
  | 5, _ => by
    have h3 : XP3 = X144 ^ 8 := by dsimp only [XP3, XP2, XP1, XP0]; ring
    have h4 : XP4 = X144 ^ 16 := by dsimp only [XP4]; rw [h3]; ring
    change XP5 = X144 ^ 32; dsimp only [XP5]; rw [h4]; ring
  | 6, _ => by
    have h3 : XP3 = X144 ^ 8 := by dsimp only [XP3, XP2, XP1, XP0]; ring
    have h4 : XP4 = X144 ^ 16 := by dsimp only [XP4]; rw [h3]; ring
    have h5 : XP5 = X144 ^ 32 := by dsimp only [XP5]; rw [h4]; ring
    change XP6 = X144 ^ 64; dsimp only [XP6]; rw [h5]; ring
  | 7, _ => by
    have h3 : XP3 = X144 ^ 8 := by dsimp only [XP3, XP2, XP1, XP0]; ring
    have h4 : XP4 = X144 ^ 16 := by dsimp only [XP4]; rw [h3]; ring
    have h5 : XP5 = X144 ^ 32 := by dsimp only [XP5]; rw [h4]; ring
    have h6 : XP6 = X144 ^ 64 := by dsimp only [XP6]; rw [h5]; ring
    change XP7 = X144 ^ 128; dsimp only [XP7]; rw [h6]; ring
  | _ + 8, hd => by omega

lemma unpackPow2_append (d : Nat) (v : Nat) (acc : List Int) :
    unpackPow2 d v acc = unpackPow2 d v [] ++ acc := by
  induction d generalizing v acc with
  | zero => simp [unpackPow2]
  | succ d ih =>
    dsimp only [unpackPow2]
    rw [ih (Nat.mod v (xpAt d)) (unpackPow2 d (Nat.div v (xpAt d)) acc),
      ih (Nat.div v (xpAt d)) acc,
      ih (Nat.mod v (xpAt d)) (unpackPow2 d (Nat.div v (xpAt d)) []),
      List.append_assoc]

lemma unpackPow2_length (d : Nat) (v : Nat) (acc : List Int) :
    (unpackPow2 d v acc).length = 2 ^ d + acc.length := by
  induction d generalizing v acc with
  | zero => simp [unpackPow2]; omega
  | succ d ih =>
    dsimp only [unpackPow2]
    rw [ih, ih]
    have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    omega

lemma X144_pos : 0 < X144 := by change 0 < 2 ^ 144; positivity

lemma unpackPow2_getD (d : Nat) (hd : d ≤ 8) (v : Nat) (k : Nat) (hk : k < 2 ^ d) :
    (unpackPow2 d v []).getD k 0 = Int.ofNat ((v / (X144 ^ k)) % X144) - Int.ofNat H144 := by
  induction d generalizing v k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [unpackPow2, nat_mod_eq]
  | succ d ih =>
    have hxp : xpAt d = X144 ^ (2 ^ d) := xpAt_eq d (by omega)
    dsimp only [unpackPow2]
    rw [unpackPow2_append, hxp, nat_mod_eq, nat_div_eq]
    have hlen1 : (unpackPow2 d (v % X144 ^ (2 ^ d)) []).length = 2 ^ d := by
      rw [unpackPow2_length]; simp
    by_cases hklo : k < 2 ^ d
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD, ih (by omega) _ k hklo]
      congr 2
      have hdvd : X144 ^ (k + 1) ∣ X144 ^ (2 ^ d) := Nat.pow_dvd_pow X144 (by omega)
      obtain ⟨q, hq⟩ := hdvd
      have hXpos : 0 < X144 ^ k := pow_pos X144_pos k
      have hdecomp : v = X144 ^ (2 ^ d) * (v / X144 ^ (2 ^ d)) + v % X144 ^ (2 ^ d) :=
        (Nat.div_add_mod v (X144 ^ (2 ^ d))).symm
      have hmul : X144 ^ (2 ^ d) * (v / X144 ^ (2 ^ d)) =
          X144 ^ k * (X144 * q * (v / X144 ^ (2 ^ d))) := by
        rw [hq, pow_succ]; ring
      have hdiv_eq : v / X144 ^ k =
          X144 * (q * (v / X144 ^ (2 ^ d))) + (v % X144 ^ (2 ^ d)) / X144 ^ k := by
        conv_lhs => rw [hdecomp, hmul]
        rw [Nat.mul_add_div hXpos]; ring
      rw [hdiv_eq, Nat.mul_add_mod]
    · have hklt2 : k - 2 ^ d < 2 ^ d := by
        have h2p : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen1,
        ← List.getD_eq_getElem?_getD, ih (by omega) _ (k - 2 ^ d) hklt2]
      rw [Nat.div_div_eq_div_mul, ← pow_add, show 2 ^ d + (k - 2 ^ d) = k by omega]

lemma depthFor_pow_ge (n : Nat) (hn : n ≤ 256) : n ≤ 2 ^ depthFor n ∧ depthFor n ≤ 8 := by
  dsimp only [depthFor]
  split_ifs <;> omega

lemma geom_sum_X144 (m : Nat) :
    (Nat.div (Nat.pow X144 m - 1) X144m1 : Int) = ∑ j ∈ Finset.range m, (X144 : Int) ^ j := by
  have hXm1_pos : 0 < X144m1 := by dsimp only [X144m1, X144]; decide
  have hXge1 : 1 ≤ X144 := by dsimp only [X144]; decide
  have hmul : X144m1 * (∑ j ∈ Finset.range m, X144 ^ j) = X144 ^ m - 1 := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h1 : 1 ≤ X144 ^ k := Nat.one_le_pow k X144 X144_pos
      have h2 : X144m1 + 1 = X144 := by dsimp only [X144m1]; omega
      have h3 : X144 ^ (k + 1) = X144 ^ k * X144 := pow_succ X144 k
      zify [h1, hXge1, Nat.one_le_pow (k + 1) X144 X144_pos] at h2 h3 ⊢
      nlinarith
  have hdiv : (X144 ^ m - 1) / X144m1 = ∑ j ∈ Finset.range m, X144 ^ j := by
    rw [← hmul, Nat.mul_div_cancel_left _ hXm1_pos]
  rw [nat_pow_eq, nat_div_eq, hdiv]; push_cast; rfl

lemma baseX_extract_digit (m : Nat) (d : Nat → Nat) (hd : ∀ j, j < m → d j < X144)
    (k : Nat) (hk : k < m) :
    ((∑ j ∈ Finset.range m, d j * X144 ^ j) / (X144 ^ k)) % X144 = d k := by
  have hsplit := Finset.sum_range_add_sum_Ico (fun j => d j * X144 ^ j) (show k ≤ m by omega)
  rw [← hsplit]
  have hlo_all : ∀ r, r ≤ m → ∑ j ∈ Finset.range r, d j * X144 ^ j < X144 ^ r := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hrm
      rw [Finset.sum_range_succ]
      have hr : d r ≤ X144 - 1 := Nat.le_sub_one_of_lt (hd r (by omega))
      have h1 : ∑ j ∈ Finset.range r, d j * X144 ^ j < X144 ^ r := ih (by omega)
      have h2 : d r * X144 ^ r ≤ (X144 - 1) * X144 ^ r := Nat.mul_le_mul_right _ hr
      have hX1 : 1 ≤ X144 := by dsimp only [X144]; decide
      have h3 : (X144 - 1) * X144 ^ r + X144 ^ r = X144 ^ (r + 1) := by
        rw [pow_succ']; zify [hX1]; ring
      omega
  have hlo_lt : ∑ j ∈ Finset.range k, d j * X144 ^ j < X144 ^ k := hlo_all k (le_of_lt hk)
  have hIco : ∑ j ∈ Finset.Ico k m, d j * X144 ^ j =
      d k * X144 ^ k + X144 ^ (k + 1) * ∑ j ∈ Finset.Ico (k + 1) m, d j * X144 ^ (j - (k + 1)) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hk, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjge : k + 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hpow : X144 ^ j = X144 ^ (k + 1) * X144 ^ (j - (k + 1)) := by
      rw [← pow_add, show k + 1 + (j - (k + 1)) = j by omega]
    rw [hpow]; ring
  rw [hIco]
  set lo := ∑ j ∈ Finset.range k, d j * X144 ^ j
  set hi := ∑ j ∈ Finset.Ico (k + 1) m, d j * X144 ^ (j - (k + 1))
  have hrew : lo + (d k * X144 ^ k + X144 ^ (k + 1) * hi) =
      lo + (d k + X144 * hi) * X144 ^ k := by
    rw [pow_succ]; ring
  rw [hrew, Nat.add_mul_div_right _ _ (pow_pos X144_pos k), Nat.div_eq_of_lt hlo_lt, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd k hk)]

lemma unpackHalf_spec (P : Polynomial Int) (p : Nat × Nat) (halfIdx : Nat)
    (hdeg : P.natDegree ≤ 2 * halfIdx)
    (hval : valPair p = P.eval (X144 : Int))
    (hbd : ∀ j ≤ 2 * halfIdx, (P.coeff j).natAbs < H144)
    (hlen_le : halfIdx + 1 ≤ 256) :
    (unpackHalf p halfIdx).length = halfIdx + 1 ∧
    ∀ k : Nat, (unpackHalf p halfIdx).getD k 0 = P.coeff (halfIdx + k) := by
  have h2H : 2 * H144 = X144 := by change 2 * 2 ^ 143 = 2 ^ 144; ring
  let d : Nat → Nat := fun j => (P.coeff j + (H144 : Int)).toNat
  have hd_cast (j : Nat) (hj : j ≤ 2 * halfIdx) : (d j : Int) = P.coeff j + (H144 : Int) := by
    have hlt := hbd j hj
    have hnn : 0 ≤ P.coeff j + (H144 : Int) := by omega
    exact Int.toNat_of_nonneg hnn
  have hd_lt (j : Nat) (hj : j < 2 * halfIdx + 1) : d j < X144 := by
    have hlt := hbd j (by omega)
    have hc := hd_cast j (by omega)
    omega
  have hsum_eq : ((p.1 : Int) + (H144 : Int) * (Nat.div (Nat.pow X144 (2 * halfIdx + 1) - 1) X144m1 : Int) - (p.2 : Int)) =
      ∑ j ∈ Finset.range (2 * halfIdx + 1), (d j : Int) * (X144 : Int) ^ j := by
    have hpeval : P.eval (X144 : Int) = ∑ j ∈ Finset.range (2 * halfIdx + 1), P.coeff j * (X144 : Int) ^ j := by
      rw [Polynomial.eval_eq_sum_range' (show P.natDegree < 2 * halfIdx + 1 by omega)]
    rw [geom_sum_X144, Finset.mul_sum]
    have hvp : (p.1 : Int) - (p.2 : Int) = P.eval (X144 : Int) := hval
    have hcomb : ((p.1 : Int) + ∑ j ∈ Finset.range (2 * halfIdx + 1), (H144 : Int) * (X144 : Int) ^ j - (p.2 : Int)) =
        P.eval (X144 : Int) + ∑ j ∈ Finset.range (2 * halfIdx + 1), (H144 : Int) * (X144 : Int) ^ j := by linarith
    rw [hcomb, hpeval, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hd_cast j (by have := Finset.mem_range.mp hj; omega)]; ring
  have hnat_val : p.1 + H144 * Nat.div (Nat.pow X144 (2 * halfIdx + 1) - 1) X144m1 - p.2 =
      ∑ j ∈ Finset.range (2 * halfIdx + 1), d j * X144 ^ j := by
    have hnn : 0 ≤ (∑ j ∈ Finset.range (2 * halfIdx + 1), (d j : Int) * (X144 : Int) ^ j) :=
      Finset.sum_nonneg fun j _ => by positivity
    have hle : p.2 ≤ p.1 + H144 * Nat.div (Nat.pow X144 (2 * halfIdx + 1) - 1) X144m1 := by
      zify; linarith
    zify [hle]
    simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using hsum_eq
  obtain ⟨hdp_ge, hdp_le⟩ := depthFor_pow_ge (halfIdx + 1) hlen_le
  dsimp only [unpackHalf]
  rw [hnat_val]
  constructor
  · rw [List.length_take, unpackPow2_length]; simp; omega
  · intro k
    by_cases hk : k ≤ halfIdx
    · rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
        ← List.getD_eq_getElem?_getD, unpackPow2_getD _ hdp_le _ k (by omega),
        nat_div_eq, nat_pow_eq, Nat.div_div_eq_div_mul, ← pow_add,
        baseX_extract_digit (2 * halfIdx + 1) d hd_lt (halfIdx + k) (by omega)]
      have hc := hd_cast (halfIdx + k) (by omega)
      simp only [Int.ofNat_eq_natCast]
      omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_right (by omega)]
      have h0 : P.coeff (halfIdx + k) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0]; rfl

/-! ### Section 3: Laurent Algebra Bridge, Band Lift, and checkSchur Soundness -/

private lemma coeff_finset_sum_laurent {ι : Type*} (s : Finset ι) (f : ι → Q4Laurent.R) (j : Int) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

private lemma coeff_single_zero_mul (c : ℚ) (p : Q4Laurent.R) (j : Int) :
    (AddMonoidAlgebra.single (0 : Int) c * p).coeff j = c * p.coeff j := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, ha, hb, mul_add]
  | single i r =>
    rw [AddMonoidAlgebra.single_mul_single, zero_add]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, mul_ite, mul_zero]

noncomputable def toLaurent (P : Polynomial Int) (half : Nat) (scale : ℚ) : Q4Laurent.R :=
  ∑ k ∈ Finset.range (2 * half + 1),
    AddMonoidAlgebra.single ((k : Int) - (half : Int)) ((P.coeff k : ℚ) / scale)

lemma coeff_toLaurent (P : Polynomial Int) (half : Nat) (scale : ℚ) (j : Int) :
    (toLaurent P half scale).coeff j =
      if 0 ≤ j + (half : Int) ∧ j + (half : Int) ≤ 2 * (half : Int) then
        (P.coeff (j + (half : Int)).toNat : ℚ) / scale
      else 0 := by
  dsimp only [toLaurent]
  rw [coeff_finset_sum_laurent]
  simp_rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hj : 0 ≤ j + (half : Int) ∧ j + (half : Int) ≤ 2 * (half : Int)
  · rw [ite_eq_left hj]
    let k0 : Nat := (j + (half : Int)).toNat
    have hk0_lt : k0 < 2 * half + 1 := by omega
    rw [Finset.sum_eq_single k0]
    · have heq : (k0 : Int) - (half : Int) = j := by dsimp only [k0]; omega
      rw [ite_eq_left heq]
    · intro k _ hne
      have hne' : (k : Int) - (half : Int) ≠ j := by
        intro he; apply hne; dsimp only [k0]; omega
      rw [ite_eq_right hne']
    · intro hnot; exact absurd (Finset.mem_range.mpr hk0_lt) hnot
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hklt : k < 2 * half + 1 := Finset.mem_range.mp hk
    rw [ite_eq_right (by omega : (k : Int) - (half : Int) ≠ j)]

lemma toLaurent_add (P Q : Polynomial Int) (half : Nat) (scale : ℚ) :
    toLaurent (P + Q) half scale = toLaurent P half scale + toLaurent Q half scale := by
  ext j
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_toLaurent, coeff_toLaurent, coeff_toLaurent]
  split_ifs
  · rw [Polynomial.coeff_add, Int.cast_add, add_div]
  · ring

lemma toLaurent_C_mul (c : Int) (P : Polynomial Int) (half : Nat) (scale : ℚ) :
    toLaurent (Polynomial.C c * P) half scale =
      AddMonoidAlgebra.single 0 (c : ℚ) * toLaurent P half scale := by
  ext j
  rw [coeff_single_zero_mul, coeff_toLaurent, coeff_toLaurent]
  split_ifs
  · rw [Polynomial.coeff_C_mul, Int.cast_mul, mul_div_assoc]
  · ring

lemma toLaurent_X_pow_mul (r : Nat) (P : Polynomial Int) (h : Nat) (hdeg : P.natDegree ≤ 2 * h)
    (scale : ℚ) :
    toLaurent (Polynomial.X ^ r * P) (h + r) scale = toLaurent P h scale := by
  ext j
  rw [coeff_toLaurent, coeff_toLaurent]
  by_cases hj : 0 ≤ j + (h : Int) ∧ j + (h : Int) ≤ 2 * (h : Int)
  · have hj2 : 0 ≤ j + ((h + r : Nat) : Int) ∧ j + ((h + r : Nat) : Int) ≤ 2 * ((h + r : Nat) : Int) := by
      omega
    rw [ite_eq_left hj, ite_eq_left hj2]
    have hidx : (j + ((h + r : Nat) : Int)).toNat = r + (j + (h : Int)).toNat := by omega
    rw [hidx, Polynomial.coeff_X_pow_mul', ite_eq_left (by omega : r ≤ r + (j + (h : Int)).toNat),
      show r + (j + (h : Int)).toNat - r = (j + (h : Int)).toNat by omega]
  · rw [ite_eq_right hj]
    by_cases hj2 : 0 ≤ j + ((h + r : Nat) : Int) ∧ j + ((h + r : Nat) : Int) ≤ 2 * ((h + r : Nat) : Int)
    · rw [ite_eq_left hj2]
      by_cases hlt : (j + ((h + r : Nat) : Int)).toNat < r
      · rw [Polynomial.coeff_X_pow_mul', ite_eq_right (by omega)]; simp
      · rw [Polynomial.coeff_X_pow_mul', ite_eq_left (by omega)]
        have hgt : 2 * h < (j + ((h + r : Nat) : Int)).toNat - r := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    · rw [ite_eq_right hj2]

lemma toLaurent_mul (P Q : Polynomial Int) (h1 h2 : Nat)
    (hP : P.natDegree ≤ 2 * h1) (hQ : Q.natDegree ≤ 2 * h2) (s1 s2 : ℚ) :
    toLaurent (P * Q) (h1 + h2) (s1 * s2) = toLaurent P h1 s1 * toLaurent Q h2 s2 := by
  dsimp only [toLaurent]
  rw [Finset.sum_mul]
  have hrhs : (∑ k1 ∈ Finset.range (2 * h1 + 1),
        AddMonoidAlgebra.single ((k1 : Int) - (h1 : Int)) ((P.coeff k1 : ℚ) / s1) *
        ∑ k2 ∈ Finset.range (2 * h2 + 1),
          AddMonoidAlgebra.single ((k2 : Int) - (h2 : Int)) ((Q.coeff k2 : ℚ) / s2)) =
      ∑ k1 ∈ Finset.range (2 * h1 + 1), ∑ k2 ∈ Finset.range (2 * h2 + 1),
        AddMonoidAlgebra.single (((k1 + k2 : Nat) : Int) - ((h1 + h2 : Nat) : Int))
          (((P.coeff k1 * Q.coeff k2 : Int) : ℚ) / (s1 * s2)) := by
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k2 _ => ?_
    rw [AddMonoidAlgebra.single_mul_single]
    congr 1
    · push_cast; ring
    · push_cast; ring
  rw [hrhs]
  ext j
  rw [coeff_finset_sum_laurent, coeff_finset_sum_laurent]
  simp_rw [coeff_finset_sum_laurent, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hj : 0 ≤ j + ((h1 + h2 : Nat) : Int) ∧ j + ((h1 + h2 : Nat) : Int) ≤ 2 * ((h1 + h2 : Nat) : Int)
  · let k0 : Nat := (j + ((h1 + h2 : Nat) : Int)).toNat
    have hk0_lt : k0 < 2 * (h1 + h2) + 1 := by omega
    rw [Finset.sum_eq_single k0]
    · have heq : (k0 : Int) - ((h1 + h2 : Nat) : Int) = j := by dsimp only [k0]; omega
      rw [ite_eq_left heq, Polynomial.coeff_mul, Int.cast_sum, Finset.sum_div]
      symm
      have hsum_anti : ∑ k1 ∈ Finset.range (2 * h1 + 1), ∑ k2 ∈ Finset.range (2 * h2 + 1),
            (if ((k1 + k2 : Nat) : Int) - ((h1 + h2 : Nat) : Int) = j then
              ((P.coeff k1 * Q.coeff k2 : Int) : ℚ) / (s1 * s2) else 0) =
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k0, ((P.coeff x.1 * Q.coeff x.2 : Int) : ℚ) / (s1 * s2) := by
        rw [← Finset.sum_product']
        refine (Finset.sum_subset_zero_on_sdiff
          (s₁ := Finset.HasAntidiagonal.antidiagonal k0 ∩ (Finset.range (2 * h1 + 1) ×ˢ Finset.range (2 * h2 + 1)))
          (f := fun x => ((P.coeff x.1 * Q.coeff x.2 : Int) : ℚ) / (s1 * s2))
          Finset.inter_subset_right ?_ ?_).symm.trans ?_
        · intro x hx
          rw [Finset.mem_sdiff, Finset.mem_inter, not_and_or] at hx
          have hnot : x ∉ Finset.HasAntidiagonal.antidiagonal k0 := by
            rcases hx.2 with h1' | h2'
            · exact h1'
            · exact absurd hx.1 h2'
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hnot
          rw [ite_eq_right (by intro he; apply hnot; dsimp only [k0]; omega)]
        · intro x hx
          have hxa : x ∈ Finset.HasAntidiagonal.antidiagonal k0 := (Finset.mem_inter.mp hx).1
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxa
          rw [ite_eq_left (by dsimp only [k0] at hxa; omega)]
        · refine Finset.sum_subset Finset.inter_subset_left fun x hx hnot => ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
          rw [Finset.mem_inter, not_and_or, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hnot
          have hout : ¬ (x.1 < 2 * h1 + 1 ∧ x.2 < 2 * h2 + 1) := by
            rcases hnot with h1' | h2'
            · exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr hx) h1'
            · exact h2'
          by_cases hx1 : x.1 < 2 * h1 + 1
          · have hx2 : 2 * h2 < x.2 := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < x.2)]; simp
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < x.1)]; simp
      exact hsum_anti
    · intro k _ hne
      rw [ite_eq_right (by intro he; apply hne; dsimp only [k0]; omega)]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk0_lt) hnot
  · symm
    have hL : ∑ k ∈ Finset.range (2 * (h1 + h2) + 1),
        (if (k : Int) - ((h1 + h2 : Nat) : Int) = j then ((P * Q).coeff k : ℚ) / (s1 * s2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hklt : k < 2 * (h1 + h2) + 1 := Finset.mem_range.mp hk
      rw [ite_eq_right (by omega : (k : Int) - ((h1 + h2 : Nat) : Int) ≠ j)]
    rw [hL]
    refine Finset.sum_eq_zero fun k1 hk1 => Finset.sum_eq_zero fun k2 hk2 => ?_
    have h1lt := Finset.mem_range.mp hk1
    have h2lt := Finset.mem_range.mp hk2
    rw [ite_eq_right (by omega : ((k1 + k2 : Nat) : Int) - ((h1 + h2 : Nat) : Int) ≠ j)]

lemma toLaurent_scale (P : Polynomial Int) (half : Nat) (s1 s2 : ℚ) (h : s2 ≠ 0) :
    toLaurent P half (s1 * s2) = AddMonoidAlgebra.single 0 (1 / s2) * toLaurent P half s1 := by
  ext j
  rw [coeff_single_zero_mul, coeff_toLaurent, coeff_toLaurent]
  split_ifs
  · field_simp [h]
  · ring

lemma toLaurent_pow (P : Polynomial Int) (h : Nat) (hP : P.natDegree ≤ 2 * h) (s : ℚ) (n : Nat) :
    toLaurent (P ^ n) (n * h) (s ^ n) = (toLaurent P h s) ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero, zero_mul]
    ext j
    rw [coeff_toLaurent]
    change (if 0 ≤ j + 0 ∧ j + 0 ≤ 2 * (0 : Int) then ((1 : Polynomial Int).coeff (j + 0).toNat : ℚ) / 1 else 0) =
      (AddMonoidAlgebra.single (0 : Int) (1 : ℚ)).coeff j
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hj : j = 0
    · subst hj; simp
    · rw [ite_eq_right (by omega), ite_eq_right (Ne.symm hj)]
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, show (n + 1) * h = n * h + h by ring]
    have hPn : (P ^ n).natDegree ≤ 2 * (n * h) := by
      have h1 := Polynomial.natDegree_pow_le (p := P) (n := n)
      have h2 : n * P.natDegree ≤ n * (2 * h) := Nat.mul_le_mul_left n hP
      have h3 : n * (2 * h) = 2 * (n * h) := by ring
      omega
    rw [toLaurent_mul (P ^ n) P (n * h) h hPn hP (s ^ n) s, ih]

lemma toLaurent_rev_of_sym (P : Polynomial Int) (half : Nat)
    (hsym : ∀ k ≤ 2 * half, P.coeff (2 * half - k) = P.coeff k) (scale : ℚ) :
    ∀ j : Int, (toLaurent P half scale).coeff (-j) = (toLaurent P half scale).coeff j := by
  intro j
  rw [coeff_toLaurent, coeff_toLaurent]
  by_cases hj : 0 ≤ j + (half : Int) ∧ j + (half : Int) ≤ (2 * half : Int)
  · have hnj : 0 ≤ -j + (half : Int) ∧ -j + (half : Int) ≤ (2 * half : Int) := by omega
    rw [ite_eq_left hj, ite_eq_left hnj]
    have hidx : (-j + (half : Int)).toNat = 2 * half - (j + (half : Int)).toNat := by omega
    rw [hidx, hsym _ (by omega)]
  · have hnj : ¬ (0 ≤ -j + (half : Int) ∧ -j + (half : Int) ≤ (2 * half : Int)) := by omega
    rw [ite_eq_right hj, ite_eq_right hnj]

lemma abs_E_le_l1Sym (P : Polynomial Int) (half : Nat) (scale : ℚ) (hscale : 0 < scale)
    (hsym : ∀ k ≤ 2 * half, P.coeff (2 * half - k) = P.coeff k)
    (L : List Int) (hLlen : L.length = half + 1) (hL : ∀ k, L.getD k 0 = P.coeff (half + k))
    (θ : ℝ) :
    |Q4Laurent.E (toLaurent P half scale) θ| ≤ (l1Sym L : ℝ) / (scale : ℝ) := by
  have hL_fold : ∀ (xs : List Int) (acc : Nat),
      xs.foldl (fun s c => s + c.natAbs) acc = acc + ∑ i ∈ Finset.range xs.length, (xs.getD i 0).natAbs := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons a as ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      rw [ih (acc + a.natAbs), Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]; omega
  have hl1_eq : l1Sym L = (P.coeff half).natAbs + 2 * ∑ k ∈ Finset.Ico 1 (half + 1), (P.coeff (half + k)).natAbs := by
    cases hLc : L with
    | nil => rw [hLc] at hLlen; simp at hLlen
    | cons a as =>
      rw [hLc] at hLlen hL
      have ha : a = P.coeff half := by have := hL 0; simpa using this
      have has_len : as.length = half := by simp at hLlen; omega
      dsimp only [l1Sym]
      rw [hL_fold as 0, zero_add, has_len, ha]
      congr 2
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
      · intro i1 _ i2 _ he; omega
      · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _
        have := hL (i + 1)
        simp only [List.getD_cons_succ] at this
        rw [this]
  have hE_eq : Q4Laurent.E (toLaurent P half scale) θ =
      ∑ k ∈ Finset.range (2 * half + 1),
        (((P.coeff k : ℚ) / scale : ℚ) : ℝ) * Real.cos (((k : Int) - (half : Int) : ℝ) * θ) := by
    dsimp only [toLaurent]
    have hlin : ∀ s : Finset Nat,
        Q4Laurent.E (∑ k ∈ s, AddMonoidAlgebra.single ((k : Int) - (half : Int)) ((P.coeff k : ℚ) / scale)) θ =
        ∑ k ∈ s, (((P.coeff k : ℚ) / scale : ℚ) : ℝ) * Real.cos (((k : Int) - (half : Int) : ℝ) * θ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Q4Laurent.E_add, Q4Laurent.E_single, ih]
        push_cast; rfl
    exact hlin _
  rw [hE_eq]
  have habs_sum : |∑ k ∈ Finset.range (2 * half + 1),
        (((P.coeff k : ℚ) / scale : ℚ) : ℝ) * Real.cos (((k : Int) - (half : Int) : ℝ) * θ)| ≤
      (∑ k ∈ Finset.range (2 * half + 1), ((P.coeff k).natAbs : ℝ)) / (scale : ℝ) := by
    have hsc_pos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hscale
    rw [Finset.sum_div]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, Rat.cast_div, Rat.cast_intCast, abs_div, abs_of_pos hsc_pos, ← Int.cast_abs, ← Nat.cast_natAbs]
    have hcos : |Real.cos (((k : Int) - (half : Int) : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one _
    have hnn : 0 ≤ ((P.coeff k).natAbs : ℝ) / (scale : ℝ) := by positivity
    simpa using mul_le_mul_of_nonneg_left hcos hnn
  have hsum_sym : ∑ k ∈ Finset.range (2 * half + 1), (P.coeff k).natAbs = l1Sym L := by
    rw [hl1_eq]
    have hsp1 := Finset.sum_range_add_sum_Ico (fun k => (P.coeff k).natAbs) (show half ≤ 2 * half + 1 by omega)
    rw [← hsp1, Finset.sum_eq_sum_Ico_succ_bot (show half < 2 * half + 1 by omega)]
    have hlo : ∑ k ∈ Finset.range half, (P.coeff k).natAbs =
        ∑ j ∈ Finset.Ico 1 (half + 1), (P.coeff (half + j)).natAbs := by
      refine Finset.sum_bij (fun k _ => half - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
      · intro k1 hk1 k2 hk2 he; rw [Finset.mem_range] at hk1 hk2; omega
      · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨half - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        rw [Finset.mem_range] at hk
        have h1 : half + (half - k) = 2 * half - k := by omega
        rw [h1, hsym k (by omega)]
    have hhi : ∑ k ∈ Finset.Ico (half + 1) (2 * half + 1), (P.coeff k).natAbs =
        ∑ j ∈ Finset.Ico 1 (half + 1), (P.coeff (half + j)).natAbs := by
      refine Finset.sum_bij (fun k _ => k - half) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_Ico]; omega
      · intro k1 hk1 k2 hk2 he; rw [Finset.mem_Ico] at hk1 hk2; omega
      · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨half + j, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro k hk
        rw [Finset.mem_Ico] at hk
        rw [show half + (k - half) = k by omega]
    rw [hlo, hhi]; omega
  refine le_trans habs_sum ?_
  rw [← Nat.cast_sum, hsum_sym]

lemma uCoeffs_getD (L : List Int) (k : Nat) :
    (uCoeffs L).getD k 0 = L.getD k 0 - L.getD (k + 2) 0 := by
  induction L generalizing k with
  | nil => simp [uCoeffs]
  | cons a rest ih =>
    match rest with
    | [] =>
      cases k with
      | zero => simp [uCoeffs]
      | succ k => simp [uCoeffs]
    | [b] =>
      cases k with
      | zero => simp [uCoeffs]
      | succ k =>
        cases k with
        | zero => simp [uCoeffs]
        | succ k => simp [uCoeffs]
    | b :: c :: tail =>
      dsimp only [uCoeffs]
      cases k with
      | zero => simp
      | succ k =>
        simp only [List.getD_cons_succ]
        exact ih k

lemma uCoeffs_length (L : List Int) : (uCoeffs L).length = L.length := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    match rest with
    | [] => rfl
    | [b] => rfl
    | b :: c :: tail =>
      dsimp only [uCoeffs]
      simp only [List.length_cons] at ih ⊢
      omega

lemma resSqSumAux_sound (fuel k : Nat) (ws ns : List Int)
    (hw : ws.length ≤ fuel) (hn : ns.length ≤ fuel) :
    (∑ j ∈ Finset.range fuel,
      (246 / (123 + 20 * (((k + j : Nat) : ℝ) + 1))) *
        ((((k + j : Nat) : ℝ) + 1) * (ws.getD j 0 : ℝ) - (ns.getD j 0 : ℝ)) ^ 2) ≤
      (resSqSumAux fuel k ws ns : ℝ) := by
  induction fuel generalizing k ws ns with
  | zero => simp [resSqSumAux]
  | succ fuel ih =>
    dsimp only [resSqSumAux]
    cases ws with
    | nil =>
      cases ns with
      | nil =>
        simp only [List.getD_nil, Int.cast_zero, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero, Nat.cast_zero, le_refl]
      | cons n0 nrest =>
        rw [Finset.sum_range_succ']
        simp only [List.getD_nil, List.getD_cons_zero, List.getD_cons_succ, Int.cast_zero]
        have htail := ih (k + 1) [] nrest (by simp) (by simp at hn; omega)
        have hshift : ∑ j ∈ Finset.range fuel,
            (246 / (123 + 20 * (((k + (j + 1) : Nat) : ℝ) + 1))) *
              ((((k + (j + 1) : Nat) : ℝ) + 1) * (0 : ℝ) - (nrest.getD j 0 : ℝ)) ^ 2 =
            ∑ j ∈ Finset.range fuel,
            (246 / (123 + 20 * (((k + 1 + j : Nat) : ℝ) + 1))) *
              ((((k + 1 + j : Nat) : ℝ) + 1) * (([] : List Int).getD j 0 : ℝ) - (nrest.getD j 0 : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show k + (j + 1) = k + 1 + j by omega]; simp
        have h0 : (246 / (123 + 20 * (((k + 0 : Nat) : ℝ) + 1))) *
            ((((k + 0 : Nat) : ℝ) + 1) * (0 : ℝ) - (n0 : ℝ)) ^ 2 ≤
            (((if (((k : Int) + 1) * 0 - n0).natAbs == 0 then (0 : Nat) else
              Nat.div (246 * (((k : Int) + 1) * 0 - n0).natAbs * (((k : Int) + 1) * 0 - n0).natAbs +
                (123 + 20 * (k + 1)) - 1) (123 + 20 * (k + 1))) : Nat) : ℝ) := by
          set rk : Nat := (((k : Int) + 1) * 0 - n0).natAbs
          have hrk_sq : ((((k + 0 : Nat) : ℝ) + 1) * (0 : ℝ) - (n0 : ℝ)) ^ 2 = (rk : ℝ) ^ 2 := by
            have h1 : (rk : ℝ) = |((((k : Int) + 1) * 0 - n0 : Int) : ℝ)| := by
              dsimp only [rk]; rw [Nat.cast_natAbs, Int.cast_abs]
            rw [h1, sq_abs]; push_cast; ring
          rw [hrk_sq]
          by_cases hr0 : rk = 0
          · rw [hr0]; simp
          · have hbeq : (rk == 0) = false := beq_false_of_ne hr0
            rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
            set den : Nat := 123 + 20 * (k + 1)
            have hden_pos : 0 < den := by dsimp only [den]; omega
            have hdiv_ge : 246 * rk * rk ≤ den * Nat.div (246 * rk * rk + den - 1) den := by
              rw [nat_div_eq]
              have hdm := Nat.div_add_mod (246 * rk * rk + den - 1) den
              have hmlt := Nat.mod_lt (246 * rk * rk + den - 1) hden_pos
              omega
            have hdivR : (246 : ℝ) * (rk : ℝ) * (rk : ℝ) ≤ (den : ℝ) * (Nat.div (246 * rk * rk + den - 1) den : ℝ) := by
              exact_mod_cast hdiv_ge
            have hdenR : (den : ℝ) = 123 + 20 * (((k + 0 : Nat) : ℝ) + 1) := by dsimp only [den]; push_cast; ring
            rw [← hdenR, div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hden_pos)]
            linarith [show (246 : ℝ) * (rk : ℝ) ^ 2 = 246 * (rk : ℝ) * (rk : ℝ) by ring]
        rw [hshift]
        conv_rhs => rw [Nat.cast_add]
        exact (add_le_add htail h0).trans_eq (add_comm _ _)
    | cons w0 wrest =>
      rw [Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      have htail := ih (k + 1) wrest ns.tail (by simp at hw; omega) (by cases ns <;> simp at hn ⊢ <;> omega)
      have hshift : ∑ j ∈ Finset.range fuel,
          (246 / (123 + 20 * (((k + (j + 1) : Nat) : ℝ) + 1))) *
            ((((k + (j + 1) : Nat) : ℝ) + 1) * (wrest.getD j 0 : ℝ) - (ns.getD (j + 1) 0 : ℝ)) ^ 2 =
          ∑ j ∈ Finset.range fuel,
          (246 / (123 + 20 * (((k + 1 + j : Nat) : ℝ) + 1))) *
            ((((k + 1 + j : Nat) : ℝ) + 1) * (wrest.getD j 0 : ℝ) - (ns.tail.getD j 0 : ℝ)) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show k + (j + 1) = k + 1 + j by omega]
        cases ns <;> simp
      have h0 : (246 / (123 + 20 * (((k + 0 : Nat) : ℝ) + 1))) *
          ((((k + 0 : Nat) : ℝ) + 1) * (w0 : ℝ) - (ns.getD 0 0 : ℝ)) ^ 2 ≤
          (((if (((k : Int) + 1) * w0 - ns.headD 0).natAbs == 0 then (0 : Nat) else
            Nat.div (246 * (((k : Int) + 1) * w0 - ns.headD 0).natAbs * (((k : Int) + 1) * w0 - ns.headD 0).natAbs +
              (123 + 20 * (k + 1)) - 1) (123 + 20 * (k + 1))) : Nat) : ℝ) := by
        have hhd : ns.getD 0 0 = ns.headD 0 := by cases ns <;> rfl
        rw [hhd]
        set rk : Nat := (((k : Int) + 1) * w0 - ns.headD 0).natAbs
        have hrk_sq : ((((k + 0 : Nat) : ℝ) + 1) * (w0 : ℝ) - (ns.headD 0 : ℝ)) ^ 2 = (rk : ℝ) ^ 2 := by
          have h1 : (rk : ℝ) = |((((k : Int) + 1) * w0 - ns.headD 0 : Int) : ℝ)| := by
            dsimp only [rk]; rw [Nat.cast_natAbs, Int.cast_abs]
          rw [h1, sq_abs]; push_cast; ring
        rw [hrk_sq]
        by_cases hr0 : rk = 0
        · rw [hr0]; simp
        · have hbeq : (rk == 0) = false := beq_false_of_ne hr0
          rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
          set den : Nat := 123 + 20 * (k + 1)
          have hden_pos : 0 < den := by dsimp only [den]; omega
          have hdiv_ge : 246 * rk * rk ≤ den * Nat.div (246 * rk * rk + den - 1) den := by
            rw [nat_div_eq]
            have hdm := Nat.div_add_mod (246 * rk * rk + den - 1) den
            have hmlt := Nat.mod_lt (246 * rk * rk + den - 1) hden_pos
            omega
          have hdivR : (246 : ℝ) * (rk : ℝ) * (rk : ℝ) ≤ (den : ℝ) * (Nat.div (246 * rk * rk + den - 1) den : ℝ) := by
            exact_mod_cast hdiv_ge
          have hdenR : (den : ℝ) = 123 + 20 * (((k + 0 : Nat) : ℝ) + 1) := by dsimp only [den]; push_cast; ring
          rw [← hdenR, div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hden_pos)]
          linarith [show (246 : ℝ) * (rk : ℝ) ^ 2 = 246 * (rk : ℝ) * (rk : ℝ) by ring]
      rw [hshift]
      conv_rhs => rw [Nat.cast_add]
      exact (add_le_add htail h0).trans_eq (add_comm _ _)

lemma checkVertex_sound (dl0 du0 dl1 du1 dl2 du2 g0 g1 g2 es : Int) (M : ℝ) (hM : 0 < M)
    (b0 b1 b2 : Bool)
    (hchk : checkVertex dl0 du0 dl1 du1 dl2 du2 g0 g1 g2 es b0 b1 b2 = true) :
    let l : Fin 3 → ℝ := ![((dl0 : ℝ) / M), ((dl1 : ℝ) / M), ((dl2 : ℝ) / M)]
    let u : Fin 3 → ℝ := ![((du0 : ℝ) / M), ((du1 : ℝ) / M), ((du2 : ℝ) / M)]
    let G : Fin 3 → ℝ := ![((g0 : ℝ) / M), ((g1 : ℝ) / M), ((g2 : ℝ) / M)]
    let E : ℝ := (es : ℝ) / M
    let d : Fin 3 → ℝ := fun i => if (![b0, b1, b2] i) then u i else l i
    let Y : Fin 3 → ℝ := ΛMat.mulVec d - G
    (∑ i : Fin 3, d i * Y i) - (∑ i : Fin 3, Y i * (KMat.mulVec Y) i) +
      E * (∑ i : Fin 3, |2 * (KMat.mulVec Y) i - d i|) < 0 := by
  intro l u G E d Y
  dsimp only [checkVertex] at hchk
  have hint : denK * ((if b0 then du0 else dl0) * ((if b0 then du0 else dl0) - g0) +
      (if b1 then du1 else dl1) * (2 * (if b1 then du1 else dl1) - g1) +
      (if b2 then du2 else dl2) * (3 * (if b2 then du2 else dl2) - g2)) -
      (((if b0 then du0 else dl0) - g0) * (k00 * ((if b0 then du0 else dl0) - g0) +
        k01 * (2 * (if b1 then du1 else dl1) - g1) + k02 * (3 * (if b2 then du2 else dl2) - g2)) +
      (2 * (if b1 then du1 else dl1) - g1) * (k01 * ((if b0 then du0 else dl0) - g0) +
        k11 * (2 * (if b1 then du1 else dl1) - g1) + k12 * (3 * (if b2 then du2 else dl2) - g2)) +
      (3 * (if b2 then du2 else dl2) - g2) * (k02 * ((if b0 then du0 else dl0) - g0) +
        k12 * (2 * (if b1 then du1 else dl1) - g1) + k22 * (3 * (if b2 then du2 else dl2) - g2))) +
      es * (absInt (2 * (k00 * ((if b0 then du0 else dl0) - g0) +
        k01 * (2 * (if b1 then du1 else dl1) - g1) + k02 * (3 * (if b2 then du2 else dl2) - g2)) -
          denK * (if b0 then du0 else dl0)) +
        absInt (2 * (k01 * ((if b0 then du0 else dl0) - g0) +
        k11 * (2 * (if b1 then du1 else dl1) - g1) + k12 * (3 * (if b2 then du2 else dl2) - g2)) -
          denK * (if b1 then du1 else dl1)) +
        absInt (2 * (k02 * ((if b0 then du0 else dl0) - g0) +
        k12 * (2 * (if b1 then du1 else dl1) - g1) + k22 * (3 * (if b2 then du2 else dl2) - g2)) -
          denK * (if b2 then du2 else dl2))) < 0 := of_decide_eq_true hchk
  set d0 : Int := if b0 then du0 else dl0
  set d1 : Int := if b1 then du1 else dl1
  set d2 : Int := if b2 then du2 else dl2
  set y0 : Int := d0 - g0
  set y1 : Int := 2 * d1 - g1
  set y2 : Int := 3 * d2 - g2
  set ky0 : Int := k00 * y0 + k01 * y1 + k02 * y2
  set ky1 : Int := k01 * y0 + k11 * y1 + k12 * y2
  set ky2 : Int := k02 * y0 + k12 * y1 + k22 * y2
  have hdenK_pos : (0 : ℝ) < (denK : ℝ) := by dsimp only [denK]; norm_num
  have hd0 : d 0 = (d0 : ℝ) / M := by dsimp only [d, d0, l, u]; cases b0 <;> simp
  have hd1 : d 1 = (d1 : ℝ) / M := by dsimp only [d, d1, l, u]; cases b1 <;> simp
  have hd2 : d 2 = (d2 : ℝ) / M := by dsimp only [d, d2, l, u]; cases b2 <;> simp
  have hY0 : Y 0 = (y0 : ℝ) / M := by
    dsimp only [Y, ΛMat, G, y0]
    simp [Matrix.mulVec_diagonal, hd0]; ring
  have hY1 : Y 1 = (y1 : ℝ) / M := by
    dsimp only [Y, ΛMat, G, y1]
    simp [Matrix.mulVec_diagonal, hd1]; ring
  have hY2 : Y 2 = (y2 : ℝ) / M := by
    dsimp only [Y, ΛMat, G, y2]
    simp [Matrix.mulVec_diagonal, hd2]; ring
  have hKY0 : (KMat.mulVec Y) 0 = (ky0 : ℝ) / ((denK : ℝ) * M) := by
    dsimp only [KMat, Matrix.mulVec, dotProduct, ky0]
    rw [Fin.sum_univ_three]; simp [hY0, hY1, hY2]; field_simp [hdenK_pos.ne', hM.ne']
  have hKY1 : (KMat.mulVec Y) 1 = (ky1 : ℝ) / ((denK : ℝ) * M) := by
    dsimp only [KMat, Matrix.mulVec, dotProduct, ky1]
    rw [Fin.sum_univ_three]; simp [hY0, hY1, hY2]; field_simp [hdenK_pos.ne', hM.ne']
  have hKY2 : (KMat.mulVec Y) 2 = (ky2 : ℝ) / ((denK : ℝ) * M) := by
    dsimp only [KMat, Matrix.mulVec, dotProduct, ky2]
    rw [Fin.sum_univ_three]; simp [hY0, hY1, hY2]; field_simp [hdenK_pos.ne', hM.ne']
  have habs_cast (z : Int) : (absInt z : ℝ) = |(z : ℝ)| := by
    dsimp only [absInt]; rw [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_natAbs, Int.cast_abs]
  have ha0 : |2 * (KMat.mulVec Y) 0 - d 0| = (absInt (2 * ky0 - denK * d0) : ℝ) / ((denK : ℝ) * M) := by
    rw [hKY0, hd0, habs_cast]
    have hrew : 2 * ((ky0 : ℝ) / ((denK : ℝ) * M)) - (d0 : ℝ) / M =
        ((2 * ky0 - denK * d0 : Int) : ℝ) / ((denK : ℝ) * M) := by
      push_cast; field_simp [hdenK_pos.ne', hM.ne']
    rw [hrew, abs_div, abs_of_pos (mul_pos hdenK_pos hM)]
  have ha1 : |2 * (KMat.mulVec Y) 1 - d 1| = (absInt (2 * ky1 - denK * d1) : ℝ) / ((denK : ℝ) * M) := by
    rw [hKY1, hd1, habs_cast]
    have hrew : 2 * ((ky1 : ℝ) / ((denK : ℝ) * M)) - (d1 : ℝ) / M =
        ((2 * ky1 - denK * d1 : Int) : ℝ) / ((denK : ℝ) * M) := by
      push_cast; field_simp [hdenK_pos.ne', hM.ne']
    rw [hrew, abs_div, abs_of_pos (mul_pos hdenK_pos hM)]
  have ha2 : |2 * (KMat.mulVec Y) 2 - d 2| = (absInt (2 * ky2 - denK * d2) : ℝ) / ((denK : ℝ) * M) := by
    rw [hKY2, hd2, habs_cast]
    have hrew : 2 * ((ky2 : ℝ) / ((denK : ℝ) * M)) - (d2 : ℝ) / M =
        ((2 * ky2 - denK * d2 : Int) : ℝ) / ((denK : ℝ) * M) := by
      push_cast; field_simp [hdenK_pos.ne', hM.ne']
    rw [hrew, abs_div, abs_of_pos (mul_pos hdenK_pos hM)]
  have hcast : ((denK * (d0 * y0 + d1 * y1 + d2 * y2) - (y0 * ky0 + y1 * ky1 + y2 * ky2) +
      es * (absInt (2 * ky0 - denK * d0) + absInt (2 * ky1 - denK * d1) + absInt (2 * ky2 - denK * d2)) : Int) : ℝ) < 0 := by
    exact_mod_cast hint
  have hscale_eq : (∑ i : Fin 3, d i * Y i) - (∑ i : Fin 3, Y i * (KMat.mulVec Y) i) +
      E * (∑ i : Fin 3, |2 * (KMat.mulVec Y) i - d i|) =
      ((denK * (d0 * y0 + d1 * y1 + d2 * y2) - (y0 * ky0 + y1 * ky1 + y2 * ky2) +
        es * (absInt (2 * ky0 - denK * d0) + absInt (2 * ky1 - denK * d1) + absInt (2 * ky2 - denK * d2)) : Int) : ℝ) /
      ((denK : ℝ) * M ^ 2) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
      ha0, ha1, ha2, hd0, hd1, hd2, hY0, hY1, hY2, hKY0, hKY1, hKY2]
    dsimp only [E]; push_cast; field_simp [hdenK_pos.ne', hM.ne']
  rw [hscale_eq]
  exact div_neg_of_neg_of_pos hcast (mul_pos hdenK_pos (sq_pos_of_pos hM))

set_option maxHeartbeats 1600000 in
theorem checkSchur_sound (b : Box) (sp : Nat) (y : List Int)
    (hchk : checkSchur b sp y = true)
    (W_cand : FieldT)
    (hcand : ∀ k : Nat, ((k : ℝ) + 1) * cfFun W_cand k = cfFun (nsFun W_cand) k)
    (hmem : inBox b (fun i : Fin 3 => cfFun W_cand i.val)) : False := by
  dsimp only [checkSchur] at hchk
  by_cases hemp : y.isEmpty = true
  · rw [hemp] at hchk; simp at hchk
  simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hchk
  set d : Nat := y.length - 1
  by_cases hd42 : 42 < d
  · simp [hd42] at hchk
  simp only [hd42, ↓reduceIte] at hchk
  set D : Nat := Nat.pow 2 sp
  set D2 : Nat := D * D
  set D4 : Nat := D2 * D2
  set denW : Nat := 256 * D4 * D
  set l1y : Nat := l1Sym y
  by_cases hovf : H144 ≤ 1024 * (D4 * l1y + l1y * l1y * l1y * l1y * l1y)
  · simp [hovf] at hchk
  simp only [hovf, ↓reduceIte] at hchk
  have hylen_pos : 1 ≤ y.length := by
    cases y with
    | nil => simp at hemp
    | cons _ _ => simp
  have hylen : y.length = d + 1 := by dsimp only [d]; omega
  set sym := y.tail.reverse ++ y
  have hsym_len : sym.length = 2 * d + 1 := by
    dsimp only [sym]; rw [List.length_append, List.length_reverse, List.length_tail, hylen]; omega
  -- Define integer polynomials corresponding to the Kronecker pairs
  let Py : Polynomial Int := polyOfList sym
  let Pv : Polynomial Int := Polynomial.C 1 + Polynomial.C 2 * Polynomial.X + Polynomial.X ^ 2
  let Pmv : Polynomial Int := Polynomial.C (-1) + Polynomial.C 2 * Polynomial.X - Polynomial.X ^ 2
  set halfW : Nat := 5 * d + 4
  set halfN : Nat := 3 * d + 1
  let PW : Polynomial Int := Polynomial.C ((256 * D4 : Nat) : Int) * (Polynomial.X ^ (4 * d + 4) * Py) + Pv ^ 4 * Py ^ 5
  let PN : Polynomial Int := Polynomial.C ((320 * D2 : Nat) : Int) * (Pv * Py ^ 3)
  have hPy_deg : Py.natDegree ≤ 2 * d := natDegree_polyOfList_le sym (2 * d) (by omega)
  have hPv_deg : Pv.natDegree ≤ 2 := by
    dsimp only [Pv]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · simp
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · simp
  have hPmv_deg : Pmv.natDegree ≤ 2 := by
    dsimp only [Pmv]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · simp
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · simp
  have hPW_deg : PW.natDegree ≤ 2 * halfW := by
    dsimp only [PW, halfW]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans (Polynomial.natDegree_mul_le) ?_
      rw [Polynomial.natDegree_X_pow]; omega
    · refine le_trans (Polynomial.natDegree_mul_le) ?_
      have h1 : (Pv ^ 4).natDegree ≤ 4 * Pv.natDegree := Polynomial.natDegree_pow_le
      have h2 : (Py ^ 5).natDegree ≤ 5 * Py.natDegree := Polynomial.natDegree_pow_le
      omega
  have hPN_deg : PN.natDegree ≤ 2 * halfN := by
    dsimp only [PN, halfN]
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans (Polynomial.natDegree_mul_le) ?_
    have h2 : (Py ^ 3).natDegree ≤ 3 * Py.natDegree := Polynomial.natDegree_pow_le
    omega
  have hPvPW_deg : (Pv * PW).natDegree ≤ 2 * (halfW + 1) := by
    refine le_trans Polynomial.natDegree_mul_le (by omega)
  have hPmvPW_deg : (Pmv * PW).natDegree ≤ 2 * (halfW + 1) := by
    refine le_trans Polynomial.natDegree_mul_le (by omega)
  -- Symmetry of Py, Pv, Pmv, PW, PN, Pv*PW, Pmv*PW
  have hPy_sym : ∀ k ≤ 2 * d, Py.coeff (2 * d - k) = Py.coeff k := by
    intro k hk
    dsimp only [Py]; rw [coeff_polyOfList, coeff_polyOfList]
    have hyt_len : y.tail.length = d := by rw [List.length_tail, hylen]; omega
    have hrev_getD (j : Nat) (hj : j < d) : y.tail.reverse.getD j 0 = y.getD (d - j) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega)]
      rw [List.getElem?_tail]; congr 2; omega
    dsimp only [sym]
    by_cases hkd : k < d
    · have hlhs : (y.tail.reverse ++ y).getD (2 * d - k) 0 = y.getD (d - k) 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_reverse, hyt_len]; omega),
          List.length_reverse, hyt_len, ← List.getD_eq_getElem?_getD, show 2 * d - k - d = d - k by omega]
      have hrhs : (y.tail.reverse ++ y).getD k 0 = y.getD (d - k) 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_reverse, hyt_len]; omega),
          ← List.getD_eq_getElem?_getD, hrev_getD k hkd]
      rw [hlhs, hrhs]
    · by_cases hkeq : k = d
      · subst hkeq; rw [show 2 * d - d = d by omega]
      · have hlt2 : 2 * d - k < d := by omega
        have hlhs : (y.tail.reverse ++ y).getD (2 * d - k) 0 = y.getD (k - d) 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_reverse, hyt_len]; omega),
            ← List.getD_eq_getElem?_getD, hrev_getD (2 * d - k) hlt2, show d - (2 * d - k) = k - d by omega]
        have hrhs : (y.tail.reverse ++ y).getD k 0 = y.getD (k - d) 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_reverse, hyt_len]; omega),
            List.length_reverse, hyt_len, ← List.getD_eq_getElem?_getD]
        rw [hlhs, hrhs]
  have hsym_mul : ∀ (A B : Polynomial Int) (h1 h2 : Nat),
      A.natDegree ≤ 2 * h1 → B.natDegree ≤ 2 * h2 →
      (∀ k ≤ 2 * h1, A.coeff (2 * h1 - k) = A.coeff k) →
      (∀ k ≤ 2 * h2, B.coeff (2 * h2 - k) = B.coeff k) →
      ∀ k ≤ 2 * (h1 + h2), (A * B).coeff (2 * (h1 + h2) - k) = (A * B).coeff k := by
    intro A B h1 h2 hA hB hsA hsB k hk
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
    have hsum_anti (m : Nat) : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, A.coeff x.1 * B.coeff x.2 =
        ∑ i ∈ Finset.range (2 * h1 + 1), ∑ j ∈ Finset.range (2 * h2 + 1),
          if i + j = m then A.coeff i * B.coeff j else 0 := by
      symm
      rw [← Finset.sum_product']
      refine (Finset.sum_subset_zero_on_sdiff
        (s₁ := Finset.HasAntidiagonal.antidiagonal m ∩ (Finset.range (2 * h1 + 1) ×ˢ Finset.range (2 * h2 + 1)))
        (f := fun x => A.coeff x.1 * B.coeff x.2)
        Finset.inter_subset_right ?_ ?_).symm.trans ?_
      · intro x hx
        rw [Finset.mem_sdiff, Finset.mem_inter, not_and_or] at hx
        have hnot : x ∉ Finset.HasAntidiagonal.antidiagonal m := by rcases hx.2 with h1' | h2'; exact h1'; exact absurd hx.1 h2'
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hnot; rw [ite_eq_right hnot]
      · intro x hx
        rw [ite_eq_left (Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_inter.mp hx).1)]
      · refine Finset.sum_subset Finset.inter_subset_left fun x hx hnot => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [Finset.mem_inter, not_and_or, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hnot
        have hout : ¬ (x.1 < 2 * h1 + 1 ∧ x.2 < 2 * h2 + 1) := by
          rcases hnot with h1' | h2'; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr hx) h1'; exact h2'
        by_cases hx1 : x.1 < 2 * h1 + 1
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < x.2), mul_zero]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < x.1), zero_mul]
    rw [hsum_anti, hsum_anti]
    refine Finset.sum_bij (fun i _ => 2 * h1 - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i1 hi1 i2 hi2 he; rw [Finset.mem_range] at hi1 hi2; omega
    · intro i hi; rw [Finset.mem_range] at hi; exact ⟨2 * h1 - i, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      rw [Finset.mem_range] at hi
      refine Finset.sum_bij (fun j _ => 2 * h2 - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 he; rw [Finset.mem_range] at hj1 hj2; omega
      · intro j hj; rw [Finset.mem_range] at hj; exact ⟨2 * h2 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_range] at hj
        have hiff : i + j = 2 * (h1 + h2) - k ↔ (2 * h1 - i) + (2 * h2 - j) = k := by omega
        by_cases he : i + j = 2 * (h1 + h2) - k
        · rw [ite_eq_left he, ite_eq_left (hiff.mp he), hsA i (by omega), hsB j (by omega)]
        · rw [ite_eq_right he, ite_eq_right (mt hiff.mpr he)]
  have hPv_sym : ∀ k ≤ 2 * 1, Pv.coeff (2 * 1 - k) = Pv.coeff k := by
    intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;>
      simp [Pv, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hPmv_sym : ∀ k ≤ 2 * 1, Pmv.coeff (2 * 1 - k) = Pmv.coeff k := by
    intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;>
      simp [Pmv, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hsym_pow : ∀ (A : Polynomial Int) (h : Nat), A.natDegree ≤ 2 * h →
      (∀ k ≤ 2 * h, A.coeff (2 * h - k) = A.coeff k) →
      ∀ n k, k ≤ 2 * (n * h) → (A ^ n).coeff (2 * (n * h) - k) = (A ^ n).coeff k := by
    intro A h hA hsA n
    induction n with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0; simp
    | succ n ih =>
      intro k hk
      rw [show (n + 1) * h = n * h + h by ring] at hk ⊢
      rw [pow_succ]
      have hAn : (A ^ n).natDegree ≤ 2 * (n * h) := by
        have h1 := Polynomial.natDegree_pow_le (p := A) (n := n)
        have h2 := Nat.mul_le_mul_left n hA
        have h3 : n * (2 * h) = 2 * (n * h) := by ring
        omega
      exact hsym_mul (A ^ n) A (n * h) h hAn hA ih hsA k hk
  have hPW_sym : ∀ k ≤ 2 * halfW, PW.coeff (2 * halfW - k) = PW.coeff k := by
    intro k hk
    dsimp only [PW]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    congr 1
    · congr 1
      have h1 : (Polynomial.X ^ (4 * d + 4) * Py).coeff (2 * halfW - k) =
          (Polynomial.X ^ (4 * d + 4) * Py).coeff k := by
        rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
        by_cases h1 : 4 * d + 4 ≤ k
        · by_cases h2 : k ≤ 6 * d + 4
          · rw [ite_eq_left h1, ite_eq_left (by omega),
              show 2 * halfW - k - (4 * d + 4) = 2 * d - (k - (4 * d + 4)) by omega]
            exact hPy_sym (k - (4 * d + 4)) (by omega)
          · rw [ite_eq_left h1, ite_eq_right (by omega),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        · rw [ite_eq_right h1, ite_eq_left (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact h1
    · have h1 := hsym_mul (Pv ^ 4) (Py ^ 5) (4 * 1) (5 * d)
        (le_trans Polynomial.natDegree_pow_le (by omega))
        (le_trans Polynomial.natDegree_pow_le (by omega))
        (hsym_pow Pv 1 hPv_deg hPv_sym 4) (hsym_pow Py d hPy_deg hPy_sym 5) k (by omega)
      simpa only [show 4 * 1 + 5 * d = halfW by omega] using h1
  have hPvPW_sym : ∀ k ≤ 2 * (halfW + 1), (Pv * PW).coeff (2 * (halfW + 1) - k) = (Pv * PW).coeff k := by
    intro k hk
    have h1 := hsym_mul Pv PW 1 halfW hPv_deg hPW_deg hPv_sym hPW_sym k (by omega)
    simpa only [show 1 + halfW = halfW + 1 by omega] using h1
  have hPmvPW_sym : ∀ k ≤ 2 * (halfW + 1), (Pmv * PW).coeff (2 * (halfW + 1) - k) = (Pmv * PW).coeff k := by
    intro k hk
    have h1 := hsym_mul Pmv PW 1 halfW hPmv_deg hPW_deg hPmv_sym hPW_sym k (by omega)
    simpa only [show 1 + halfW = halfW + 1 by omega] using h1
  -- L1 norm bounds (< H144)
  have hPy_l1 : polyL1 Py = l1y := by
    have hfold : ∀ (xs : List Int) (acc : Nat),
        xs.foldl (fun s c => s + c.natAbs) acc = acc + ∑ i ∈ Finset.range xs.length, (xs.getD i 0).natAbs := by
      intro xs; induction xs with
      | nil => intro acc; simp
      | cons a as ih =>
        intro acc; simp only [List.foldl_cons, List.length_cons]
        rw [ih (acc + a.natAbs), Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ]; omega
    rw [polyL1_eq_sum_range Py (2 * d + 1) (by omega)]
    dsimp only [Py]; simp_rw [coeff_polyOfList]
    have hsp := Finset.sum_range_add_sum_Ico (fun k => (sym.getD k 0).natAbs) (show d ≤ 2 * d + 1 by omega)
    rw [← hsp]
    have hyt_len : y.tail.length = d := by rw [List.length_tail, hylen]; omega
    have hlo : ∑ k ∈ Finset.range d, (sym.getD k 0).natAbs =
        ∑ j ∈ Finset.range d, (y.tail.getD j 0).natAbs := by
      refine Finset.sum_bij (fun k _ => d - 1 - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 he; rw [Finset.mem_range] at hk1 hk2; omega
      · intro j hj; rw [Finset.mem_range] at hj; exact ⟨d - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        rw [Finset.mem_range] at hk
        dsimp only [sym]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_reverse, hyt_len]; omega),
          List.getElem?_reverse (by omega), hyt_len, ← List.getD_eq_getElem?_getD]
    have hhi : ∑ k ∈ Finset.Ico d (2 * d + 1), (sym.getD k 0).natAbs =
        (y.getD 0 0).natAbs + ∑ j ∈ Finset.range d, (y.tail.getD j 0).natAbs := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : d < 2 * d + 1)]
      congr 1
      · dsimp only [sym]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_reverse, hyt_len]),
          List.length_reverse, hyt_len, Nat.sub_self, ← List.getD_eq_getElem?_getD]
      · refine Finset.sum_bij (fun k _ => k - (d + 1)) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
        · intro k1 hk1 k2 hk2 he; rw [Finset.mem_Ico] at hk1 hk2; omega
        · intro j hj; rw [Finset.mem_range] at hj; exact ⟨j + d + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro k hk
          rw [Finset.mem_Ico] at hk
          dsimp only [sym]
          have h1 : (y.tail.reverse ++ y).getD k 0 = y.getD (k - d) 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_reverse, hyt_len]; omega),
              List.length_reverse, hyt_len, ← List.getD_eq_getElem?_getD]
          have h2 : y.tail.getD (k - (d + 1)) 0 = y.getD (k - d) 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_tail]
            congr 2; omega
          rw [h1, h2]
    rw [hlo, hhi]
    cases hyc : y with
    | nil => rw [hyc] at hemp; simp at hemp
    | cons y0 yrest =>
      rw [hyc] at hyt_len
      dsimp only [l1y, l1Sym]
      rw [hyc]; dsimp only [l1Sym, List.tail_cons]
      simp only [List.getD_cons_zero]
      rw [hfold yrest 0, zero_add]
      have hyrl : yrest.length = d := by simpa using hyt_len
      rw [hyrl]; ring
  have hPv_l1 : polyL1 Pv = 4 := by
    rw [polyL1_eq_sum_range Pv 3 (by omega), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Pv, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hPmv_l1 : polyL1 Pmv = 4 := by
    rw [polyL1_eq_sum_range Pmv 3 (by omega), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Pmv, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hpow_l1 : ∀ (A : Polynomial Int) (n : Nat), polyL1 (A ^ n) ≤ (polyL1 A) ^ n := by
    intro A n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, polyL1_eq_sum_range 1 1 (by simp), Finset.sum_range_one]; simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact le_trans (polyL1_mul_le _ _) (Nat.mul_le_mul_right _ ih)
  have hPW_l1 : polyL1 PW ≤ 256 * (D4 * l1y + l1y * l1y * l1y * l1y * l1y) := by
    dsimp only [PW]
    calc polyL1 _ ≤ polyL1 (Polynomial.C ((256 * D4 : Nat) : Int) * (Polynomial.X ^ (4 * d + 4) * Py)) +
            polyL1 (Pv ^ 4 * Py ^ 5) := polyL1_add_le _ _
      _ ≤ 256 * D4 * l1y + polyL1 (Pv ^ 4) * polyL1 (Py ^ 5) := by
          rw [polyL1_C_mul, polyL1_X_pow_mul, Int.natAbs_natCast, hPy_l1]
          exact Nat.add_le_add_left (polyL1_mul_le _ _) _
      _ ≤ 256 * D4 * l1y + 4 ^ 4 * l1y ^ 5 := by
          have h1 := hpow_l1 Pv 4; rw [hPv_l1] at h1
          have h2 := hpow_l1 Py 5; rw [hPy_l1] at h2
          exact Nat.add_le_add_left (Nat.mul_le_mul h1 h2) _
      _ = 256 * (D4 * l1y + l1y * l1y * l1y * l1y * l1y) := by ring
  have hPvPW_l1 : polyL1 (Pv * PW) < H144 := by
    have h1 : polyL1 (Pv * PW) ≤ 4 * (256 * (D4 * l1y + l1y * l1y * l1y * l1y * l1y)) := by
      have hm := polyL1_mul_le Pv PW
      rw [hPv_l1] at hm
      exact le_trans hm (Nat.mul_le_mul_left 4 hPW_l1)
    omega
  have hPmvPW_l1 : polyL1 (Pmv * PW) < H144 := by
    have h1 : polyL1 (Pmv * PW) ≤ 4 * (256 * (D4 * l1y + l1y * l1y * l1y * l1y * l1y)) := by
      have hm := polyL1_mul_le Pmv PW
      rw [hPmv_l1] at hm
      exact le_trans hm (Nat.mul_le_mul_left 4 hPW_l1)
    omega
  have hPW_l1_lt : polyL1 PW < H144 := by omega
  have hPN_l1_lt : polyL1 PN < H144 := by
    dsimp only [PN]
    have h1 : polyL1 (Polynomial.C ((320 * D2 : Nat) : Int) * (Pv * Py ^ 3)) ≤ 1280 * D2 * l1y ^ 3 := by
      rw [polyL1_C_mul, Int.natAbs_natCast]
      have hpy3 : polyL1 (Py ^ 3) ≤ l1y ^ 3 := by have := hpow_l1 Py 3; rwa [hPy_l1] at this
      have h2 : polyL1 (Pv * Py ^ 3) ≤ 4 * l1y ^ 3 := by
        have hm := polyL1_mul_le Pv (Py ^ 3)
        rw [hPv_l1] at hm
        exact le_trans hm (Nat.mul_le_mul_left 4 hpy3)
      calc 320 * D2 * polyL1 (Pv * Py ^ 3) ≤ 320 * D2 * (4 * l1y ^ 3) := Nat.mul_le_mul_left _ h2
        _ = 1280 * D2 * l1y ^ 3 := by ring
    have hamgm : 2 * D2 * l1y ^ 3 ≤ D4 * l1y + l1y * l1y * l1y * l1y * l1y := by
      have hsq : (0 : Int) ≤ ((D2 : Int) - (l1y : Int) ^ 2) ^ 2 * (l1y : Int) := by positivity
      have hD4 : (D4 : Int) = (D2 : Int) * (D2 : Int) := by dsimp only [D4]; push_cast; ring
      zify; nlinarith
    have h1280 : 1280 * D2 * l1y ^ 3 = 640 * (2 * D2 * l1y ^ 3) := by ring
    omega
  -- Evaluate valPair on pV, pMV, pV4, py, pW, pN
  have hv_pV : valPair pV = Pv.eval (X144 : Int) := by
    dsimp only [valPair, pV, Pv, XP1, XP0]; simp; ring
  have hv_pMV : valPair pMV = Pmv.eval (X144 : Int) := by
    dsimp only [valPair, pMV, Pmv, XP1, XP0]; simp; ring
  have hv_pV4 : valPair pV4 = (Pv ^ 4).eval (X144 : Int) := by
    dsimp only [pV4, pV2]; rw [valPair_mul, valPair_mul, hv_pV, Polynomial.eval_pow]; ring
  set py := packPair sym
  set py2 := mulPair py py
  set py3 := mulPair py py2
  set py5 := mulPair py2 py3
  set shiftY := Nat.pow X144 (4 * d + 4)
  set pW := addPair (scalePair (256 * D4 * shiftY) py) (mulPair pV4 py5)
  set pN := scalePair (320 * D2) (mulPair pV py3)
  have hv_py : valPair py = Py.eval (X144 : Int) := valPair_packPair sym
  have hv_pW : valPair pW = PW.eval (X144 : Int) := by
    dsimp only [pW, PW, py5, py3, py2, shiftY]
    simp only [nat_pow_eq, valPair_add, valPair_scale, valPair_mul, hv_pV4, hv_py,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Nat.cast_mul, Nat.cast_pow]; ring
  have hv_pN : valPair pN = PN.eval (X144 : Int) := by
    dsimp only [pN, PN, py3, py2]
    rw [valPair_scale, valPair_mul, valPair_mul, valPair_mul, hv_pV, hv_py]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Nat.cast_mul]; ring
  -- Unpack remaining guards from hchk and define unpacked lists
  set vW := unpackHalf (mulPair pV pW) (halfW + 1)
  by_cases hvW_bad : 12 * denW < l1Sym vW
  · simp [hvW_bad] at hchk
  simp only [hvW_bad, ↓reduceIte] at hchk
  set mvW := unpackHalf (mulPair pMV pW) (halfW + 1)
  by_cases hmvW_bad : 48 * denW < 25 * l1Sym mvW
  · simp [hmvW_bad] at hchk
  simp only [hmvW_bad, ↓reduceIte] at hchk
  set Wc := unpackHalf pW halfW
  set Nc := unpackHalf pN halfN
  -- Unpack specifications
  obtain ⟨hvW_len, hvW_getD⟩ : vW.length = (halfW + 1) + 1 ∧
      ∀ k : Nat, vW.getD k 0 = (Pv * PW).coeff ((halfW + 1) + k) :=
    unpackHalf_spec (Pv * PW) (mulPair pV pW) (halfW + 1) hPvPW_deg
      (by rw [valPair_mul, hv_pV, hv_pW, Polynomial.eval_mul])
      (fun j _ => lt_of_le_of_lt (coeff_natAbs_le_polyL1 _ j) hPvPW_l1) (by omega)
  obtain ⟨hmvW_len, hmvW_getD⟩ : mvW.length = (halfW + 1) + 1 ∧
      ∀ k : Nat, mvW.getD k 0 = (Pmv * PW).coeff ((halfW + 1) + k) :=
    unpackHalf_spec (Pmv * PW) (mulPair pMV pW) (halfW + 1) hPmvPW_deg
      (by rw [valPair_mul, hv_pMV, hv_pW, Polynomial.eval_mul])
      (fun j _ => lt_of_le_of_lt (coeff_natAbs_le_polyL1 _ j) hPmvPW_l1) (by omega)
  obtain ⟨hWc_len, hWc_getD⟩ : Wc.length = halfW + 1 ∧
      ∀ k : Nat, Wc.getD k 0 = PW.coeff (halfW + k) :=
    unpackHalf_spec PW pW halfW hPW_deg hv_pW
      (fun j _ => lt_of_le_of_lt (coeff_natAbs_le_polyL1 _ j) hPW_l1_lt) (by omega)
  obtain ⟨hNc_len, hNc_getD⟩ : Nc.length = halfN + 1 ∧
      ∀ k : Nat, Nc.getD k 0 = PN.coeff (halfN + k) :=
    unpackHalf_spec PN pN halfN hPN_deg hv_pN
      (fun j _ => lt_of_le_of_lt (coeff_natAbs_le_polyL1 _ j) hPN_l1_lt) (by omega)
  -- Construct Laurent polynomials and continuous test field W_test
  have hD_nat_pos : 0 < D := by dsimp only [D]; rw [nat_pow_eq]; positivity
  have hD_pos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD_nat_pos
  have hD2_pos : (0 : ℚ) < (D2 : ℚ) := by dsimp only [D2]; push_cast; positivity
  have hD4_pos : (0 : ℚ) < (D4 : ℚ) := by dsimp only [D4]; push_cast; positivity
  have hdenW_pos : (0 : ℚ) < (denW : ℚ) := by dsimp only [denW]; push_cast; positivity
  let yL : Q4Laurent.R := toLaurent Py d (D : ℚ)
  let vL : Q4Laurent.R := AddMonoidAlgebra.single (-1) (1 / 4) + AddMonoidAlgebra.single 0 (1 / 2) +
      AddMonoidAlgebra.single 1 (1 / 4)
  have hvL_eq : toLaurent Pv 1 4 = vL := by
    ext j
    rw [coeff_toLaurent]
    simp only [Nat.cast_one]
    conv_rhs =>
      dsimp only [vL]
      rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, Finsupp.add_apply,
        AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hj : 0 ≤ j + (1 : Int) ∧ j + (1 : Int) ≤ 2 * (1 : Int)
    · rw [ite_eq_left hj]
      have : j = -1 ∨ j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl | rfl <;>
        norm_num [Pv, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    · rw [ite_eq_right hj, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  have hmvL_eq : toLaurent Pmv 1 4 = AddMonoidAlgebra.single 0 1 - vL := by
    ext j
    rw [coeff_toLaurent]
    simp only [Nat.cast_one]
    conv_rhs =>
      dsimp only [vL]
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, Finsupp.add_apply,
        AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hj : 0 ≤ j + (1 : Int) ∧ j + (1 : Int) ≤ 2 * (1 : Int)
    · rw [ite_eq_left hj]
      have : j = -1 ∨ j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl | rfl <;>
        norm_num [Pmv, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    · rw [ite_eq_right hj, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  let WL : Q4Laurent.R := yL + vL ^ 4 * yL ^ 5
  let NL : Q4Laurent.R := 5 * vL * yL ^ 3
  have hWL_eq : toLaurent PW halfW (denW : ℚ) = WL := by
    dsimp only [PW, WL, yL]
    rw [toLaurent_add, toLaurent_C_mul]
    have hden_eq1 : (denW : ℚ) = (D : ℚ) * ((256 * D4 : Nat) : ℚ) := by
      dsimp only [denW, D4, D2]; push_cast; ring
    have hden_eq2 : (denW : ℚ) = 4 ^ 4 * (D : ℚ) ^ 5 := by
      dsimp only [denW, D4, D2]; push_cast; ring
    have h256D4_ne : ((256 * D4 : Nat) : ℚ) ≠ 0 := by push_cast; positivity
    have hpart1 : AddMonoidAlgebra.single 0 (((256 * D4 : Nat) : Int) : ℚ) *
        toLaurent (Polynomial.X ^ (4 * d + 4) * Py) halfW (denW : ℚ) = toLaurent Py d (D : ℚ) := by
      rw [show halfW = d + (4 * d + 4) by omega,
        toLaurent_X_pow_mul (4 * d + 4) Py d hPy_deg (denW : ℚ),
        hden_eq1, toLaurent_scale Py d (D : ℚ) ((256 * D4 : Nat) : ℚ) h256D4_ne]
      rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, add_zero]
      have h1 : (((256 * D4 : Nat) : Int) : ℚ) * (1 / ((256 * D4 : Nat) : ℚ)) = 1 := by
        rw [Int.cast_natCast]; field_simp [h256D4_ne]
      rw [h1]; exact one_mul _
    have hpart2 : toLaurent (Pv ^ 4 * Py ^ 5) halfW (denW : ℚ) = vL ^ 4 * (toLaurent Py d (D : ℚ)) ^ 5 := by
      rw [show halfW = 4 * 1 + 5 * d by omega, hden_eq2]
      rw [toLaurent_mul (Pv ^ 4) (Py ^ 5) (4 * 1) (5 * d)
        (le_trans Polynomial.natDegree_pow_le (by omega))
        (le_trans Polynomial.natDegree_pow_le (by omega)) (4 ^ 4) ((D : ℚ) ^ 5),
        toLaurent_pow Pv 1 hPv_deg 4 4, toLaurent_pow Py d hPy_deg (D : ℚ) 5, hvL_eq]
    rw [hpart1, hpart2]
  have hNL_eq : toLaurent PN halfN (denW : ℚ) = NL := by
    dsimp only [PN, NL, yL]
    rw [toLaurent_C_mul]
    have hden_eq : (denW : ℚ) = (4 * (D : ℚ) ^ 3) * ((64 * D2 : Nat) : ℚ) := by
      dsimp only [denW, D4, D2]; push_cast; ring
    have h64D2_ne : ((64 * D2 : Nat) : ℚ) ≠ 0 := by push_cast; positivity
    rw [show halfN = 1 + 3 * d by omega, hden_eq,
      toLaurent_scale (Pv * Py ^ 3) (1 + 3 * d) (4 * (D : ℚ) ^ 3) ((64 * D2 : Nat) : ℚ) h64D2_ne,
      toLaurent_mul Pv (Py ^ 3) 1 (3 * d) hPv_deg (le_trans Polynomial.natDegree_pow_le (by omega)) 4 ((D : ℚ) ^ 3),
      toLaurent_pow Py d hPy_deg (D : ℚ) 3, hvL_eq, ← mul_assoc, AddMonoidAlgebra.single_mul_single, add_zero]
    have h5 : (((320 * D2 : Nat) : Int) : ℚ) * (1 / ((64 * D2 : Nat) : ℚ)) = 5 := by
      push_cast; field_simp [hD2_pos.ne']; ring
    rw [h5, show AddMonoidAlgebra.single (0 : Int) (5 : ℚ) = (5 : Q4Laurent.R) from rfl, mul_assoc]
  have hvWL_eq : toLaurent (Pv * PW) (halfW + 1) (4 * (denW : ℚ)) = vL * WL := by
    rw [show halfW + 1 = 1 + halfW by omega,
      toLaurent_mul Pv PW 1 halfW hPv_deg hPW_deg 4 (denW : ℚ), hvL_eq, hWL_eq]
  have hmvWL_eq : toLaurent (Pmv * PW) (halfW + 1) (4 * (denW : ℚ)) = (AddMonoidAlgebra.single 0 1 - vL) * WL := by
    rw [show halfW + 1 = 1 + halfW by omega,
      toLaurent_mul Pmv PW 1 halfW hPmv_deg hPW_deg 4 (denW : ℚ), hmvL_eq, hWL_eq]
  -- Apply Q4LaurentResidualCoefficients to yL
  have hyL_sym : ∀ j : Int, yL.coeff (-j) = yL.coeff j := toLaurent_rev_of_sym Py d hPy_sym (D : ℚ)
  obtain ⟨heval_WN, hres_int⟩ := Conjectures.Tfc.Q4LaurentResidualCoefficients yL hyL_sym
  have hrev_y : Q4Laurent.rev yL = yL := by ext j; exact (Q4Laurent.rev_coeff yL j).trans (hyL_sym j)
  have hrev_v : Q4Laurent.rev vL = vL := by
    dsimp only [vL]
    simp only [map_add, Q4Laurent.rev_single, neg_neg, neg_zero]
    abel
  have hrev_W : Q4Laurent.rev WL = WL := by dsimp only [WL]; simp only [map_add, map_mul, map_pow, hrev_y, hrev_v]
  have hrev_N : Q4Laurent.rev NL = NL := by dsimp only [NL]; simp only [map_mul, map_pow, map_ofNat, hrev_y, hrev_v]
  -- Define continuous test field W_test
  let W_test : FieldT := ⟨fun t => Q4Laurent.E WL (Real.arccos t.val),
    (Q4Laurent.E_cont WL).comp (Real.continuous_arccos.comp continuous_subtype_val)⟩
  let N_test : FieldT := ⟨fun t => Q4Laurent.E NL (Real.arccos t.val),
    (Q4Laurent.E_cont NL).comp (Real.continuous_arccos.comp continuous_subtype_val)⟩
  -- Pointwise physical band check + unclipped identity nsFun W_test = N_test
  have hns_eq : ∀ t : ISet, nsFun W_test t = N_test t := by
    intro t
    set θ := Real.arccos t.val
    have hcos : Real.cos θ = t.val := Real.cos_arccos t.property.1 t.property.2
    have hv_eq : vFun t = (1 + Real.cos θ) / 2 := by dsimp only [vFun]; rw [hcos]
    have hWN := heval_WN θ
    have hEv : Q4Laurent.E vL θ = vFun t := by
      dsimp only [vL]; rw [Q4Laurent.E_add, Q4Laurent.E_add, Q4Laurent.E_single, Q4Laurent.E_single, Q4Laurent.E_single]
      rw [hv_eq]; norm_num; ring
    have hEmv : Q4Laurent.E (AddMonoidAlgebra.single 0 1 - vL) θ = 1 - vFun t := by
      have hsub : AddMonoidAlgebra.single (0 : Int) (1 : ℚ) - vL + vL = AddMonoidAlgebra.single 0 1 := sub_add_cancel _ _
      have h1 := congrArg (fun p => Q4Laurent.E p θ) hsub
      rw [Q4Laurent.E_add, Q4Laurent.E_single, hEv] at h1
      simp only [Rat.cast_one, Int.cast_zero, zero_mul, Real.cos_zero, mul_one] at h1
      linarith
    have hvW_b : |vFun t * W_test t| ≤ 3 := by
      have heq : vFun t * W_test t = Q4Laurent.E (vL * WL) θ := by
        rw [Q4Laurent.E_mul vL WL hrev_W θ, hEv]; rfl
      rw [heq, ← hvWL_eq]
      have hb := abs_E_le_l1Sym (Pv * PW) (halfW + 1) (4 * (denW : ℚ)) (by positivity) hPvPW_sym
        vW hvW_len hvW_getD θ
      have hle : (l1Sym vW : ℝ) ≤ 12 * (denW : ℝ) := by exact_mod_cast (not_lt.mp hvW_bad)
      have hsc : ((4 * (denW : ℚ) : ℚ) : ℝ) = 4 * (denW : ℝ) := by push_cast; ring
      rw [hsc] at hb
      have hdenR : (0 : ℝ) < (denW : ℝ) := by exact_mod_cast hdenW_pos
      exact le_trans hb ((div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (denW : ℝ))).mpr (by linarith))
    have hmvW_b : |(1 - vFun t) * W_test t| ≤ 12 / 25 := by
      have heq : (1 - vFun t) * W_test t = Q4Laurent.E ((AddMonoidAlgebra.single 0 1 - vL) * WL) θ := by
        rw [Q4Laurent.E_mul _ WL hrev_W θ, hEmv]; rfl
      rw [heq, ← hmvWL_eq]
      have hb := abs_E_le_l1Sym (Pmv * PW) (halfW + 1) (4 * (denW : ℚ)) (by positivity) hPmvPW_sym
        mvW hmvW_len hmvW_getD θ
      have hle : 25 * (l1Sym mvW : ℝ) ≤ 48 * (denW : ℝ) := by exact_mod_cast (not_lt.mp hmvW_bad)
      have hsc : ((4 * (denW : ℚ) : ℚ) : ℝ) = 4 * (denW : ℝ) := by push_cast; ring
      rw [hsc] at hb
      have hdenR : (0 : ℝ) < (denW : ℝ) := by exact_mod_cast hdenW_pos
      exact le_trans hb ((div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (denW : ℝ))).mpr (by linarith))
    have hWval : W_test t = Q4Laurent.E yL θ + (vFun t) ^ 4 * (Q4Laurent.E yL θ) ^ 5 := by
      change Q4Laurent.E WL θ = _; rw [hv_eq]; exact hWN.1
    have hNval : N_test t = 5 * vFun t * (Q4Laurent.E yL θ) ^ 3 := by
      change Q4Laurent.E NL θ = _; rw [hv_eq]; exact hWN.2
    have hunt := srcFun_untrimmed t (W_test t) hvW_b hmvW_b
    change srcFun t (W_test t) = N_test t
    rw [hunt, hNval]
    have hwy : wFun (vFun t * W_test t) = vFun t * Q4Laurent.E yL θ := by
      have harg : vFun t * W_test t = (vFun t * Q4Laurent.E yL θ) + (vFun t * Q4Laurent.E yL θ) ^ 5 := by
        rw [hWval]; ring
      rw [harg]; exact w_g _
    rw [hwy]
    by_cases hvz : vFun t = 0
    · rw [ite_eq_left hvz, hvz]; ring
    · rw [ite_eq_right hvz]; field_simp [hvz]
  -- Moments of W_test and nsFun W_test match uCoeffs Wc and uCoeffs Nc
  set cfW := uCoeffs Wc
  set cfN := uCoeffs Nc
  have hcfW_eq (k : Nat) : cfFun W_test k = ((cfW.getD k 0 : Int) : ℝ) / (denW : ℝ) := by
    dsimp only [cfFun]
    rw [integral_mu_eq (fun t => W_test t * UFun k t) (W_test.continuous.mul (continuous_U k))]
    have hcongr : (∫ θ in (0 : ℝ)..Real.pi, (W_test (cosI θ) * UFun k (cosI θ)) * Real.sin θ ^ 2) =
        ∫ θ in (0 : ℝ)..Real.pi, Q4Laurent.E WL θ * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) * Real.sin θ ^ 2 := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      change Q4Laurent.E WL (Real.arccos (Real.cos θ)) * _ * _ = _
      rw [Real.arccos_cos hθ.1 hθ.2]; rfl
    rw [hcongr, Q4Laurent.moment WL hrev_W k]
    have h1 : (WL.coeff (k : Int) : ℚ) = (Wc.getD k 0 : ℚ) / (denW : ℚ) := by
      rw [← hWL_eq, coeff_toLaurent, hWc_getD k]
      by_cases hk : k ≤ halfW
      · rw [ite_eq_left (by omega : 0 ≤ (k : Int) + (halfW : Int) ∧ (k : Int) + (halfW : Int) ≤ 2 * (halfW : Int))]
        rw [show ((k : Int) + (halfW : Int)).toNat = halfW + k by omega]
      · rw [ite_eq_right (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    have h2 : (WL.coeff ((k : Int) + 2) : ℚ) = (Wc.getD (k + 2) 0 : ℚ) / (denW : ℚ) := by
      rw [← hWL_eq, coeff_toLaurent, hWc_getD (k + 2)]
      by_cases hk : k + 2 ≤ halfW
      · rw [ite_eq_left (by omega : 0 ≤ ((k : Int) + 2) + (halfW : Int) ∧ ((k : Int) + 2) + (halfW : Int) ≤ 2 * (halfW : Int))]
        rw [show (((k : Int) + 2) + (halfW : Int)).toNat = halfW + (k + 2) by omega]
      · rw [ite_eq_right (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    rw [h1, h2, ← sub_div, Rat.cast_div, Rat.cast_sub, Rat.cast_intCast, Rat.cast_intCast, Rat.cast_natCast,
      uCoeffs_getD Wc k, Int.cast_sub]
  have hcfN_eq (k : Nat) : cfFun (nsFun W_test) k = ((cfN.getD k 0 : Int) : ℝ) / (denW : ℝ) := by
    have heq : cfFun (nsFun W_test) k = cfFun N_test k :=
      congrArg (fun f => cfFun f k) (funext hns_eq)
    rw [heq]
    dsimp only [cfFun]
    rw [integral_mu_eq (fun t => N_test t * UFun k t) (N_test.continuous.mul (continuous_U k))]
    have hcongr : (∫ θ in (0 : ℝ)..Real.pi, (N_test (cosI θ) * UFun k (cosI θ)) * Real.sin θ ^ 2) =
        ∫ θ in (0 : ℝ)..Real.pi, Q4Laurent.E NL θ * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) * Real.sin θ ^ 2 := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      change Q4Laurent.E NL (Real.arccos (Real.cos θ)) * _ * _ = _
      rw [Real.arccos_cos hθ.1 hθ.2]; rfl
    rw [hcongr, Q4Laurent.moment NL hrev_N k]
    have h1 : (NL.coeff (k : Int) : ℚ) = (Nc.getD k 0 : ℚ) / (denW : ℚ) := by
      rw [← hNL_eq, coeff_toLaurent, hNc_getD k]
      by_cases hk : k ≤ halfN
      · rw [ite_eq_left (by omega : 0 ≤ (k : Int) + (halfN : Int) ∧ (k : Int) + (halfN : Int) ≤ 2 * (halfN : Int))]
        rw [show ((k : Int) + (halfN : Int)).toNat = halfN + k by omega]
      · rw [ite_eq_right (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    have h2 : (NL.coeff ((k : Int) + 2) : ℚ) = (Nc.getD (k + 2) 0 : ℚ) / (denW : ℚ) := by
      rw [← hNL_eq, coeff_toLaurent, hNc_getD (k + 2)]
      by_cases hk : k + 2 ≤ halfN
      · rw [ite_eq_left (by omega : 0 ≤ ((k : Int) + 2) + (halfN : Int) ∧ ((k : Int) + 2) + (halfN : Int) ≤ 2 * (halfN : Int))]
        rw [show (((k : Int) + 2) + (halfN : Int)).toNat = halfN + (k + 2) by omega]
      · rw [ite_eq_right (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    rw [h1, h2, ← sub_div, Rat.cast_div, Rat.cast_sub, Rat.cast_intCast, Rat.cast_intCast, Rat.cast_natCast,
      uCoeffs_getD Nc k, Int.cast_sub]
  -- Residuals vanish for n ≥ halfW + 1
  let ρ : Nat → ℝ := fun n => cfFun (nsFun W_test) (n + 3) - ((n : ℝ) + 4) * cfFun W_test (n + 3)
  have hρ_zero : ∀ n : Nat, halfW + 1 ≤ n → ρ n = 0 := by
    intro n hn
    dsimp only [ρ]
    rw [hcfW_eq (n + 3), hcfN_eq (n + 3)]
    have hw0 : cfW.getD (n + 3) 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [uCoeffs_length, hWc_len]; omega)]; rfl
    have hn0 : cfN.getD (n + 3) 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [uCoeffs_length, hNc_len]; dsimp only [halfW, halfN]; omega)]; rfl
    rw [hw0, hn0]; simp
  have hres_sum : Summable (fun n : Nat => (ρ n) ^ 2 / ((n : ℝ) + 4)) :=
    summable_of_ne_finset_zero (s := Finset.range (halfW + 1)) fun n hn => by
      rw [Finset.mem_range] at hn; rw [hρ_zero n (not_lt.mp hn)]; simp
  -- Apply HighBlock.schur_eq_exists_err
  obtain ⟨Dmat, evec, hDpos, hCDpos, he_le, heq_schur⟩ := schur_eq_exists_err W_cand W_test hcand hres_sum
  -- Bound 11 * r ≤ eNum / denW
  set cfW1 := cfW.tail
  set cfW2 := cfW1.tail
  set cfN1 := cfN.tail
  set cfN2 := cfN1.tail
  set rSqCeil := resSqSumAux (halfW + 1) 3 cfW2.tail cfN2.tail
  set eNum : Int := Int.ofNat (Nat.sqrt (121 * rSqCeil) + 1)
  have hdenW_Rpos : (0 : ℝ) < (denW : ℝ) := by exact_mod_cast hdenW_pos
  have hr_bound : 11 * Real.sqrt (∑' n : Nat, (246 / (123 + 20 * ((n : ℝ) + 4))) * (ρ n) ^ 2) ≤
      (eNum : ℝ) / (denW : ℝ) := by
    have htsum_fin : (∑' n : Nat, (246 / (123 + 20 * ((n : ℝ) + 4))) * (ρ n) ^ 2) =
        ∑ n ∈ Finset.range (halfW + 1), (246 / (123 + 20 * ((n : ℝ) + 4))) * (ρ n) ^ 2 := by
      refine tsum_eq_sum fun n hn => ?_
      rw [Finset.mem_range] at hn; rw [hρ_zero n (not_lt.mp hn)]; ring
    have htail3_getD (L : List Int) (j : Nat) : L.tail.tail.tail.getD j 0 = L.getD (j + 3) 0 := by
      cases L with
      | nil => simp
      | cons _ l1 => cases l1 with
        | nil => simp
        | cons _ l2 => cases l2 with
          | nil => simp
          | cons _ l3 => simp
    have haux := resSqSumAux_sound (halfW + 1) 3 cfW2.tail cfN2.tail
      (by
        have hlen : cfW.length = halfW + 1 := by rw [uCoeffs_length, hWc_len]
        have : cfW.tail.tail.tail.length ≤ cfW.length := by simp; omega
        exact le_trans this (by omega))
      (by
        have hlen : cfN.length = halfN + 1 := by rw [uCoeffs_length, hNc_len]
        have : cfN.tail.tail.tail.length ≤ cfN.length := by simp; omega
        exact le_trans this (by omega))
    have hsum_le : (∑ n ∈ Finset.range (halfW + 1), (246 / (123 + 20 * ((n : ℝ) + 4))) * (ρ n) ^ 2) ≤
        (rSqCeil : ℝ) / (denW : ℝ) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hdenW_Rpos), Finset.sum_mul]
      refine le_trans (le_of_eq ?_) haux
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [ρ, cfW2, cfW1, cfN2, cfN1]
      rw [htail3_getD cfW n, htail3_getD cfN n, hcfW_eq (n + 3), hcfN_eq (n + 3)]
      have hcast1 : ((3 + n : Nat) : ℝ) + 1 = (n : ℝ) + 4 := by push_cast; ring
      rw [hcast1]
      have hden_ne : (denW : ℝ) ≠ 0 := hdenW_Rpos.ne'
      have hsq : (((cfN.getD (n + 3) 0 : Int) : ℝ) / (denW : ℝ) -
          ((n : ℝ) + 4) * (((cfW.getD (n + 3) 0 : Int) : ℝ) / (denW : ℝ))) ^ 2 * (denW : ℝ) ^ 2 =
          (((n : ℝ) + 4) * ((cfW.getD (n + 3) 0 : Int) : ℝ) - ((cfN.getD (n + 3) 0 : Int) : ℝ)) ^ 2 := by
        field_simp [hden_ne]; ring
      rw [mul_assoc, hsq]
    rw [htsum_fin]
    have hsqrt_le : (11 * Real.sqrt (∑ n ∈ Finset.range (halfW + 1), (246 / (123 + 20 * ((n : ℝ) + 4))) * (ρ n) ^ 2)) ^ 2 ≤
        ((eNum : ℝ) / (denW : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun n _ => by positivity), div_pow]
      have hlt_sq : 121 * rSqCeil < (Nat.sqrt (121 * rSqCeil) + 1) ^ 2 := by
        simpa [sq] using Nat.lt_succ_sqrt (121 * rSqCeil)
      have hltR : (121 : ℝ) * (rSqCeil : ℝ) ≤ (eNum : ℝ) ^ 2 := by
        dsimp only [eNum]; rw [Int.ofNat_eq_natCast]; exact_mod_cast (le_of_lt hlt_sq)
      calc (11 : ℝ) ^ 2 * (∑ n ∈ Finset.range (halfW + 1), (246 / (123 + 20 * ((n : ℝ) + 4))) * (ρ n) ^ 2)
          ≤ 121 * ((rSqCeil : ℝ) / (denW : ℝ) ^ 2) := by
            have := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 121)
            linarith
        _ = (121 * (rSqCeil : ℝ)) / (denW : ℝ) ^ 2 := by ring
        _ ≤ (eNum : ℝ) ^ 2 / (denW : ℝ) ^ 2 := div_le_div_of_nonneg_right hltR (sq_nonneg _)
    have hrhs_nn : 0 ≤ (eNum : ℝ) / (denW : ℝ) := by
      dsimp only [eNum]; rw [Int.ofNat_eq_natCast]; positivity
    have hlhs_nn : 0 ≤ 11 * Real.sqrt (∑ n ∈ Finset.range (halfW + 1), (246 / (123 + 20 * ((n : ℝ) + 4))) * (ρ n) ^ 2) := by
      positivity
    nlinarith
  -- Apply Q4SchurVertexExclusion!
  set sm := max b.s0 (max b.s1 b.s2)
  set S : Int := Int.ofNat (Nat.pow 2 sm)
  set denWI : Int := Int.ofNat denW
  set f0 : Int := Int.ofNat (Nat.pow 2 (sm - b.s0))
  set f1 : Int := Int.ofNat (Nat.pow 2 (sm - b.s1))
  set f2 : Int := Int.ofNat (Nat.pow 2 (sm - b.s2))
  set x0 := cfW.headD 0
  set x1 := cfW1.headD 0
  set x2 := cfW2.headD 0
  set n0 := cfN.headD 0
  set n1 := cfN1.headD 0
  set n2 := cfN2.headD 0
  set g0 := n0 - x0
  set g1 := n1 - 2 * x1
  set g2 := n2 - 3 * x2
  set dl0 := b.l0 * f0 * denWI - x0 * S
  set du0 := b.u0 * f0 * denWI - x0 * S
  set dl1 := b.l1 * f1 * denWI - x1 * S
  set du1 := b.u1 * f1 * denWI - x1 * S
  set dl2 := b.l2 * f2 * denWI - x2 * S
  set du2 := b.u2 * f2 * denWI - x2 * S
  set M : ℝ := (S : ℝ) * (denW : ℝ)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by dsimp only [S]; rw [Int.ofNat_eq_natCast, nat_pow_eq]; positivity
  have hM_pos : 0 < M := mul_pos hS_pos hdenW_Rpos
  let lVec : Fin 3 → ℝ := ![((dl0 : ℝ) / M), ((dl1 : ℝ) / M), ((dl2 : ℝ) / M)]
  let uVec : Fin 3 → ℝ := ![((du0 : ℝ) / M), ((du1 : ℝ) / M), ((du2 : ℝ) / M)]
  let GVec : Fin 3 → ℝ := fun i => cfFun (nsFun W_test) i.val - ((i.val : ℝ) + 1) * cfFun W_test i.val
  let dVec : Fin 3 → ℝ := fun i => cfFun W_cand i.val - cfFun W_test i.val
  -- Match headD with getD 0, 1, 2
  have hheadD0 (L : List Int) : L.headD 0 = L.getD 0 0 := by cases L <;> rfl
  have hheadD1 (L : List Int) : L.tail.headD 0 = L.getD 1 0 := by
    cases L with | nil => rfl | cons _ t => cases t <;> rfl
  have hheadD2 (L : List Int) : L.tail.tail.headD 0 = L.getD 2 0 := by
    cases L with | nil => rfl | cons _ t1 => cases t1 with | nil => rfl | cons _ t2 => cases t2 <;> rfl
  have hx0_eq : x0 = cfW.getD 0 0 := hheadD0 cfW
  have hx1_eq : x1 = cfW.getD 1 0 := hheadD1 cfW
  have hx2_eq : x2 = cfW.getD 2 0 := hheadD2 cfW
  have hn0_eq : n0 = cfN.getD 0 0 := hheadD0 cfN
  have hn1_eq : n1 = cfN.getD 1 0 := hheadD1 cfN
  have hn2_eq : n2 = cfN.getD 2 0 := hheadD2 cfN
  have hG_eq : GVec = ![(((g0 * S : Int) : ℝ) / M), (((g1 * S : Int) : ℝ) / M), (((g2 * S : Int) : ℝ) / M)] := by
    ext i; fin_cases i
    · change cfFun (nsFun W_test) 0 - ((0 : ℝ) + 1) * cfFun W_test 0 = (((g0 * S : Int) : ℝ) / M)
      dsimp only [g0, M]; rw [hcfN_eq 0, hcfW_eq 0, ← hn0_eq, ← hx0_eq]
      push_cast; field_simp [hS_pos.ne', hdenW_Rpos.ne']; ring
    · change cfFun (nsFun W_test) 1 - ((1 : ℝ) + 1) * cfFun W_test 1 = (((g1 * S : Int) : ℝ) / M)
      dsimp only [g1, M]; rw [hcfN_eq 1, hcfW_eq 1, ← hn1_eq, ← hx1_eq]
      push_cast; field_simp [hS_pos.ne', hdenW_Rpos.ne']; ring
    · change cfFun (nsFun W_test) 2 - ((2 : ℝ) + 1) * cfFun W_test 2 = (((g2 * S : Int) : ℝ) / M)
      dsimp only [g2, M]; rw [hcfN_eq 2, hcfW_eq 2, ← hn2_eq, ← hx2_eq]
      push_cast; field_simp [hS_pos.ne', hdenW_Rpos.ne']; ring
  have hd_in : ∀ i : Fin 3, lVec i ≤ dVec i ∧ dVec i ≤ uVec i := by
    obtain ⟨hl0, hu0, hl1, hu1, hl2, hu2⟩ := hmem
    dsimp only at hl0 hu0 hl1 hu1 hl2 hu2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hl0 hu0 hl1 hu1 hl2 hu2
    have hpow_eq (s : Nat) (hs : s ≤ sm) : (2 : ℝ) ^ s * ((Nat.pow 2 (sm - s) : Nat) : ℝ) = (S : ℝ) := by
      dsimp only [S]; rw [Int.ofNat_eq_natCast, nat_pow_eq, nat_pow_eq]; push_cast
      rw [← pow_add, show s + (sm - s) = sm by omega]
    intro i; fin_cases i
    · have hp := hpow_eq b.s0 (le_max_left _ _)
      have hle : lVec 0 = (b.l0 : ℝ) / (2 : ℝ) ^ b.s0 - cfFun W_test 0 := by
        change (dl0 : ℝ) / M = _
        dsimp only [dl0, f0, denWI, M]; rw [hcfW_eq 0, ← hx0_eq]
        simp only [Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        rw [← hp]; field_simp [hS_pos.ne', hdenW_Rpos.ne']
      have hue : uVec 0 = (b.u0 : ℝ) / (2 : ℝ) ^ b.s0 - cfFun W_test 0 := by
        change (du0 : ℝ) / M = _
        dsimp only [du0, f0, denWI, M]; rw [hcfW_eq 0, ← hx0_eq]
        simp only [Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        rw [← hp]; field_simp [hS_pos.ne', hdenW_Rpos.ne']
      change lVec 0 ≤ cfFun W_cand 0 - cfFun W_test 0 ∧ cfFun W_cand 0 - cfFun W_test 0 ≤ uVec 0
      rw [hle, hue]; constructor <;> linarith
    · have hp := hpow_eq b.s1 (le_trans (le_max_left _ _) (le_max_right _ _))
      have hle : lVec 1 = (b.l1 : ℝ) / (2 : ℝ) ^ b.s1 - cfFun W_test 1 := by
        change (dl1 : ℝ) / M = _
        dsimp only [dl1, f1, denWI, M]; rw [hcfW_eq 1, ← hx1_eq]
        simp only [Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        rw [← hp]; field_simp [hS_pos.ne', hdenW_Rpos.ne']
      have hue : uVec 1 = (b.u1 : ℝ) / (2 : ℝ) ^ b.s1 - cfFun W_test 1 := by
        change (du1 : ℝ) / M = _
        dsimp only [du1, f1, denWI, M]; rw [hcfW_eq 1, ← hx1_eq]
        simp only [Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        rw [← hp]; field_simp [hS_pos.ne', hdenW_Rpos.ne']
      change lVec 1 ≤ cfFun W_cand 1 - cfFun W_test 1 ∧ cfFun W_cand 1 - cfFun W_test 1 ≤ uVec 1
      rw [hle, hue]; constructor <;> linarith
    · have hp := hpow_eq b.s2 (le_trans (le_max_right _ _) (le_max_right _ _))
      have hle : lVec 2 = (b.l2 : ℝ) / (2 : ℝ) ^ b.s2 - cfFun W_test 2 := by
        change (dl2 : ℝ) / M = _
        dsimp only [dl2, f2, denWI, M]; rw [hcfW_eq 2, ← hx2_eq]
        simp only [Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        rw [← hp]; field_simp [hS_pos.ne', hdenW_Rpos.ne']
      have hue : uVec 2 = (b.u2 : ℝ) / (2 : ℝ) ^ b.s2 - cfFun W_test 2 := by
        change (du2 : ℝ) / M = _
        dsimp only [du2, f2, denWI, M]; rw [hcfW_eq 2, ← hx2_eq]
        simp only [Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        rw [← hp]; field_simp [hS_pos.ne', hdenW_Rpos.ne']
      change lVec 2 ≤ cfFun W_cand 2 - cfFun W_test 2 ∧ cfFun W_cand 2 - cfFun W_test 2 ≤ uVec 2
      rw [hle, hue]; constructor <;> linarith
  have hlu : ∀ i : Fin 3, lVec i ≤ uVec i := fun i => le_trans (hd_in i).1 (hd_in i).2
  let rParam : ℝ := (eNum : ℝ) / (11 * (denW : ℝ))
  have hrParam_nn : 0 ≤ rParam := by
    dsimp only [rParam, eNum]; rw [Int.ofNat_eq_natCast]; positivity
  have hE_eq : (0 : ℝ) + 11 * (rParam + 0) = ((eNum * S : Int) : ℝ) / M := by
    dsimp only [rParam, M]; push_cast; field_simp [hS_pos.ne', hdenW_Rpos.ne']; ring
  have hverts : ∀ bv : Fin 3 → Bool,
      let dv : Fin 3 → ℝ := fun i => if bv i then uVec i else lVec i
      let Yv : Fin 3 → ℝ := ΛMat.mulVec dv - GVec
      (∑ i : Fin 3, dv i * Yv i) - (∑ i : Fin 3, Yv i * (KMat.mulVec Yv) i) +
        (0 + 11 * (rParam + 0)) * (∑ i : Fin 3, |2 * (KMat.mulVec Yv) i - dv i|) < 0 := by
    intro bv
    dsimp only [checkAllVertices] at hchk
    simp only [Bool.and_eq_true] at hchk
    have hbv : checkVertex dl0 du0 dl1 du1 dl2 du2 (g0 * S) (g1 * S) (g2 * S) (eNum * S) (bv 0) (bv 1) (bv 2) = true := by
      cases h0 : bv 0 <;> cases h1 : bv 1 <;> cases h2 : bv 2
      · exact hchk.1.1.1.1.1.1.1
      · exact hchk.1.1.1.1.1.1.2
      · exact hchk.1.1.1.1.1.2
      · exact hchk.1.1.1.1.2
      · exact hchk.1.1.1.2
      · exact hchk.1.1.2
      · exact hchk.1.2
      · exact hchk.2
    have hvs := checkVertex_sound dl0 du0 dl1 du1 dl2 du2 (g0 * S) (g1 * S) (g2 * S) (eNum * S) M hM_pos
      (bv 0) (bv 1) (bv 2) hbv
    have hbv_eq : (fun i : Fin 3 => if bv i then uVec i else lVec i) =
        fun i : Fin 3 => if ![bv 0, bv 1, bv 2] i then uVec i else lVec i := by
      ext i; fin_cases i <;> rfl
    rw [hG_eq, hE_eq, hbv_eq]
    exact hvs
  have hexcl := Conjectures.Tfc.Q4SchurVertexExclusion CMat KMat Dmat lVec uVec GVec rParam 0
    CMat_posDef KMat_isHermitian KMat_mul_CMat CMat_sub_ΛMat_posDef.posSemidef hDpos hCDpos
    hlu hrParam_nn le_rfl hverts dVec hd_in
  refine hexcl ⟨evec, fun i => ?_, heq_schur⟩
  have hE2 : (0 : ℝ) + 11 * (rParam + 0) = (eNum : ℝ) / (denW : ℝ) := by
    dsimp only [rParam]; ring
  rw [hE2]
  exact le_trans (he_le i) hr_bound

end Tf076KroneckerSound

