import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportShortBound

/- DivCode -/
namespace Chowla02
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical

/-- The leading coefficient restores the unit lost by normalization. -/
theorem divCode_injective :
    Function.Injective (fun b : R3 => (b.leadingCoeff, normalizedFactors b)) := by
  intro b d he
  obtain ⟨hl,hf⟩ := Prod.mk.inj he
  calc
    b = C b.leadingCoeff * (normalizedFactors b).prod :=
      (leadingCoeff_mul_prod_normalizedFactors b).symm
    _ = C d.leadingCoeff * (normalizedFactors d).prod := by rw [hl,hf]
    _ = d := leadingCoeff_mul_prod_normalizedFactors d

variable {U : R3}

/-- The submultisets of the normalized factorization encode every divisor
up to its leading coefficient, with multiplicities retained. -/
theorem divCode_finset (hU : U ≠ 0) {A : Finset R3} (hA : ∀ b ∈ A, b ∣ U) :
    A.card ≤ 3 * (normalizedFactors U).powerset.toFinset.card := by
  let T := (univ : Finset (ZMod 3)) ×ˢ (normalizedFactors U).powerset.toFinset
  have hc : T.card = 3 * (normalizedFactors U).powerset.toFinset.card := by
    unfold T
    rw [card_product, card_univ, ZMod.card]
  rw [← hc]
  refine card_le_card_of_injOn _ ?_ divCode_injective.injOn
  intro b hb
  have hd := hA b hb
  have hn : b ≠ 0 := ne_zero_of_dvd_ne_zero hU hd
  exact mem_product.mpr ⟨mem_univ _, Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr
    ((dvd_iff_normalizedFactors_le_normalizedFactors hn hU).mp hd))⟩

theorem divCode (hU : U ≠ 0) (n : ℕ) :
    (shortDivs n U).card ≤ 3 * (normalizedFactors U).powerset.toFinset.card :=
  divCode_finset hU (fun _ hb => (mem_filter.mp hb).2)

end Chowla02

/- DivDegree -/
namespace Chowla02
open Polynomial UniqueFactorizationMonoid
open scoped Classical

/-- The leading unit of a nonmonic polynomial contributes zero degrees.
Repeated normalized factors occur with their full multiplicities. -/
theorem divDegree_sum (U : R3) :
    ((normalizedFactors U).map natDegree).sum = U.natDegree :=
  Polynomial.sum_natDegree_normalizedFactors U

/-- Charge one degree for each occurrence and k-1 additional degrees for
each occurrence outside the short box. -/
theorem divDegree_multiset (L : Multiset R3) (k : ℕ) (hL : ∀ P ∈ L, Irreducible P) :
    L.card + (L.filter fun P => P ∉ basisBox k).card * (k-1) ≤
      (L.map natDegree).sum := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons P L ih =>
    have hp := hL P (Multiset.mem_cons_self _ _)
    have hd := hp.natDegree_pos
    have ht := ih (fun Q hQ => hL Q (Multiset.mem_cons.mpr (Or.inr hQ)))
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    by_cases hm : P ∉ basisBox k
    · have hk : k ≤ P.natDegree := by
        apply le_of_not_gt
        exact fun h => hm ((basisBox_mem k P).mpr ((natDegree_lt_iff_degree_lt hp.ne_zero).mp h))
      rw [Multiset.filter_cons_of_pos (p := fun Q : R3 => Q ∉ basisBox k) (a := P) L hm,
        Multiset.card_cons, Nat.add_mul, one_mul]
      omega
    · rw [Multiset.filter_cons_of_neg (p := fun Q : R3 => Q ∉ basisBox k) (a := P) L hm]
      omega

theorem divDegree_budget {U : R3} (hU : U ≠ 0) (k : ℕ) :
    let L := normalizedFactors U
    L.card + (L.filter fun P => P ∉ basisBox k).card * (k-1) ≤ U.natDegree := by
  have hi : ∀ P ∈ normalizedFactors U, Irreducible P :=
    fun _ hP => ((Polynomial.mem_normalizedFactors_iff hU).mp hP).1
  exact (divDegree_multiset _ k hi).trans_eq (divDegree_sum U)

theorem divDegree {U : R3} (hU : U ≠ 0) (k : ℕ) (hk : 0 < k) :
    let L := normalizedFactors U
    L.card ≤ U.natDegree ∧ (L.filter fun P => ¬ P ∈ basisBox k).card ≤ U.natDegree / k := by
  let L := normalizedFactors U
  let E := L.filter fun P => P ∉ basisBox k
  have hc : E.card ≤ L.card := Multiset.card_le_card (Multiset.filter_le _ _)
  have hd : L.card + E.card * (k-1) ≤ U.natDegree := divDegree_budget hU k
  change L.card ≤ U.natDegree ∧ E.card ≤ U.natDegree / k
  refine ⟨(Nat.le_add_right _ _).trans hd, (Nat.le_div_iff_mul_le hk).mpr ?_⟩
  calc
    E.card * k = E.card * ((k-1) + 1) := by rw [Nat.sub_add_cancel hk]
    _ = E.card + E.card * (k-1) := by rw [Nat.mul_add, mul_one, add_comm]
    _ ≤ U.natDegree := (Nat.add_le_add_right hc _).trans hd

end Chowla02

/- DivSmall -/
namespace Chowla02
open scoped Classical

/-- A submultiset supported on S is determined by its multiplicities there.
Repeated equal factors do not create additional choices of representatives. -/
theorem divSmall (L : Multiset R3) (S : Finset R3) :
    (L.filter (fun P => P ∈ S)).powerset.toFinset.card ≤ (L.card+1)^S.card := by
  let T := (L.filter (fun P => P ∈ S)).powerset.toFinset
  have hsub (t : T) : t.val ≤ L.filter (fun P => P ∈ S) :=
    Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp t.property)
  have hle (t : T) : t.val ≤ L := (hsub t).trans (Multiset.filter_le _ _)
  let code (t : T) (P : S) : Fin (L.card+1) :=
    ⟨t.val.count P.val, Nat.lt_succ_of_le
      ((Multiset.count_le_of_le P.val (hle t)).trans (Multiset.count_le_card P.val L))⟩
  have hout (t : T) (P : R3) (hp : P ∉ S) : t.val.count P = 0 := by
    apply Multiset.count_eq_zero_of_notMem
    intro h
    exact hp (Multiset.mem_filter.mp (Multiset.mem_of_le (hsub t) h)).2
  have hinj : Function.Injective code := by
    intro t u he
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro P
    by_cases hp : P ∈ S
    · exact congrArg Fin.val (congrFun he ⟨P,hp⟩)
    rw [hout t P hp, hout u P hp]
  have hc := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe] at hc
  exact hc

end Chowla02

/- DivSplit -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

theorem divSplit (L : Multiset R3) (S : Finset R3) :
    L.powerset.toFinset.card ≤
      (L.filter (fun P => P ∈ S)).powerset.toFinset.card *
        2^(L.filter (fun P => ¬P ∈ S)).card := by
  let p (P : R3) := P ∈ S
  let q (P : R3) := ¬P ∈ S
  let A := (L.filter p).powerset.toFinset
  let B := (L.filter q).powerset.toFinset
  have hb : B.card ≤ 2^(L.filter q).card :=
    (Multiset.toFinset_card_le _).trans_eq (Multiset.card_powerset _)
  refine le_trans ?_ (Nat.mul_le_mul_left A.card hb)
  rw [← card_product]
  refine card_le_card_of_injOn (fun M : Multiset R3 => (M.filter p,M.filter q)) ?_ ?_
  · intro M hm
    have h := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp hm)
    exact mem_product.mpr ⟨Multiset.mem_toFinset.mpr
      (Multiset.mem_powerset.mpr (Multiset.filter_le_filter p h)),
      Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr (Multiset.filter_le_filter q h))⟩
  · intro M _ N _ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have hx (U : Multiset R3) : U.filter p + U.filter q = U := Multiset.filter_add_not p U
    exact (hx M).symm.trans ((congrArg₂ (· + ·) h₁ h₂).trans (hx N))

end Chowla02

/- DivPoly -/
namespace Chowla02
open Polynomial Finset

/-- A fixed polynomial cost fits under any prescribed positive
exponential rate, with an explicit threshold. -/
theorem divPoly (C j k n : ℕ) (hk : 0 < k)
    (hn : (C+2*(k*(j+1)))*(k*(j+1)) ≤ n) :
    C*(n+1)^j ≤ 3^(n/k) := by
  let L := k*(j+1)
  let w := n/L
  have hl : 0 < L := by unfold L; positivity
  have hw : C+2*L ≤ w := (Nat.le_div_iff_mul_le hl).mpr hn
  have hn' : n+1 ≤ (w+1)*L := by
    have h : n < (w+1)*L := (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self w)
    omega
  have hv : n+1 ≤ w*w := by
    refine hn'.trans ?_
    have h₁ : w+1 ≤ 2*w := by omega
    have h₂ : 2*L ≤ w := by omega
    refine (Nat.mul_le_mul_right L h₁).trans ?_
    rw [Nat.mul_comm 2 w, Nat.mul_assoc]
    exact Nat.mul_le_mul_left w h₂
  have hx : n+1 ≤ 3^w := hv.trans (var_square_le_three_pow (by omega))
  have hc : C ≤ 3^w := by
    have h₁ : w ≤ w*w := Nat.le_mul_of_pos_right w (by omega)
    exact (show C ≤ w by omega).trans (h₁.trans (var_square_le_three_pow (by omega)))
  refine (Nat.mul_le_mul hc (Nat.pow_le_pow_left hx j)).trans ?_
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le hk).mpr
  rw [show (w+w*j)*k = w*L by unfold L; ring]
  exact Nat.div_mul_le_self n L

end Chowla02

/- DivUniform -/
namespace Chowla02
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

theorem divCount {U : R3} (hU : U ≠ 0) {A : Finset R3} (hA : ∀ b ∈ A, b ∣ U)
    (k : ℕ) (hk : 0 < k) :
    A.card ≤ 3 * ((U.natDegree+1)^(3^k) * 2^(U.natDegree/k)) := by
  let L := normalizedFactors U
  refine (divCode_finset hU hA).trans (Nat.mul_le_mul_left 3 ?_)
  refine (divSplit L (basisBox k)).trans (Nat.mul_le_mul ?_ ?_)
  · refine (divSmall L (basisBox k)).trans ?_
    rw [basisBox_card]
    exact Nat.pow_le_pow_left (Nat.add_le_add_right (divDegree hU k hk).1 _) _
  · exact Nat.pow_le_pow_right (by decide) (divDegree hU k hk).2

def divThreshold (C k : ℕ) : ℕ :=
  let j := 3^(2*k*C)
  let L := (2*k)*(j+1)
  (3*(C+1)^j+2*L)*L

/-- The finite divisor set may include all leading coefficients. -/
theorem divUniform {C k n : ℕ} (hC : 0 < C) (hk : 0 < k)
    (hn : divThreshold C k ≤ n)
    {U : R3} (hU : U ≠ 0) (hd : U.natDegree ≤ C*n)
    {A : Finset R3} (hA : ∀ b ∈ A, b ∣ U) :
    A.card ≤ 3^(n/k) := by
  let K := 2*k*C
  let j := 3^K
  have hK : 0 < K := by unfold K; positivity
  have h₁ : 3*(U.natDegree+1)^j ≤ 3^(n/(2*k)) := by
    have ht := divPoly (3*(C+1)^j) j (2*k) n (by omega) hn
    rw [mul_assoc, ← mul_pow] at ht
    exact (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (show
        U.natDegree+1 ≤ (C+1)*(n+1) by nlinarith) j)).trans ht
  have hu : U.natDegree/K ≤ n/(2*k) := by
    refine (Nat.div_le_div_right hd).trans_eq ?_
    rw [show K = C*(2*k) by unfold K; ring, Nat.mul_div_mul_left _ _ hC]
  have h₂ : 2^(U.natDegree/K) ≤ 3^(n/(2*k)) :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans (Nat.pow_le_pow_right (by decide) hu)
  refine (divCount hU hA K hK).trans ?_
  rw [← mul_assoc]
  refine (Nat.mul_le_mul h₁ h₂).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le hk).mpr
  rw [← two_mul, mul_right_comm, mul_comm (2*k)]
  exact Nat.div_mul_le_self n (2*k)

end Chowla02

/- Local source credit: Chowla02, Task02Divisors.lean. The proof text is included here. -/
